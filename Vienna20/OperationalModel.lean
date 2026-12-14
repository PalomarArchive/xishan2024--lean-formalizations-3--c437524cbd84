module

public import Vienna20.RateSeparation
public import Vienna20.QuantumChannel
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.MetricSpace.Defs

@[expose] public section


/-! The finite-dimensional operational meaning of a protocol and an
achievable deterministic asymptotic rate. -/
namespace Vienna20.Operational
open scoped BigOperators Matrix
open Matrix Filter

abbrev Dim := ℕ × ℕ
abbrev Wire (d : Dim) := Fin d.1 × Fin d.2
abbrev Sq (d : Dim) := Matrix (Wire d) (Wire d) ℂ

def powerDim (d : Dim) (n : ℕ) : Dim := (d.1^n, d.2^n)
def tensorDim (d s : Dim) : Dim := (d.1*s.1,d.2*s.2)

noncomputable def wordEquiv (d n : ℕ) : Fin (d^n) ≃ (Fin n → Fin d) :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Fin d) = d^n)).symm

noncomputable def tensorPower {d : Dim} (X : Sq d) (n : ℕ) : Sq (powerDim d n) :=
  fun x y => ∏ t : Fin n, X (wordEquiv d.1 n x.1 t,wordEquiv d.2 n x.2 t)
    (wordEquiv d.1 n y.1 t,wordEquiv d.2 n y.2 t)

/-- Includes the positive convex weights by absorbing them into the factors. -/
def Separable {d : Dim} (X : Sq d) : Prop :=
  ∃ r : ℕ, ∃ A : Fin r → Fin d.1 → ℂ, ∃ B : Fin r → Fin d.2 → ℂ,
    let Y : Matrix (Wire d) (Fin r) ℂ := fun k j => A j k.1 * B j k.2
    X = Y * Yᴴ

structure Density (d : Dim) where
  mat : Sq d
  positive : Quantum.GramPositive mat
  normed : trace mat = 1

abbrev State := Σ d, Density d
abbrev Entangled := {x : State // ¬ Separable x.2.mat}

/-- The trace distance is half the trace norm, in its finite-dimensional
unitary-dual form. A separate lemma is needed for contractivity. -/
noncomputable def traceDistance {d : Dim} (X Y : Sq d) : ℝ :=
  (sSup {v : ℝ | ∃ U : Sq d, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    v = ‖trace (U * (X-Y))‖}) / 2

/-- A channel is represented by its action, not a chosen Kraus list. -/
structure Channel (i o : Dim) where
  action : Sq i →ₗ[ℂ] Sq o
  cptp : ∃ r : ℕ, ∃ K : Fin r → Matrix (Wire o) (Wire i) ℂ,
    (∑ j, (K j)ᴴ * K j) = 1 ∧ ∀ X, action X = Quantum.krausMap K X

/-- Allows arbitrary finite dimensions at each input/output stage. -/
structure Stage where
  input : Dim
  output : Dim
  channel : Channel input output

abbrev Protocol := ℕ → Stage

def Stage.run (s : Stage) {d : Dim} (h : s.input = d) (X : Sq d) : Sq s.output :=
  s.channel.action (cast (congrArg Sq h.symm) X)

noncomputable def errorAt (p : Protocol) (a b : Entangled) (r : ℝ) (n : ℕ) : ℝ :=
  if h : (p n).input = powerDim a.val.1 n ∧ (p n).output = powerDim b.val.1 ⌊r*n⌋₊ then
    traceDistance (cast (congrArg Sq h.2) ((p n).run h.1 (tensorPower a.val.2.mat n)))
      (tensorPower b.val.2.mat ⌊r*n⌋₊)
  else 1

/-- Exactly the input tensor power and floor-rate output tensor power. -/
def Achieves (p : Protocol) (a b : Entangled) (r : ℝ) : Prop :=
  (∀ n, (p n).input = powerDim a.val.1 n ∧
    (p n).output = powerDim b.val.1 ⌊r*n⌋₊) ∧
  Tendsto (errorAt p a b r) atTop (nhds 0)

def splitWire {d s : Dim} (x : Wire (tensorDim d s)) : Wire d × Wire s :=
  let a := (finProdFinEquiv : Fin d.1 × Fin s.1 ≃ Fin (d.1*s.1)).symm x.1
  let b := (finProdFinEquiv : Fin d.2 × Fin s.2 ≃ Fin (d.2*s.2)).symm x.2
  ((a.1,b.1),(a.2,b.2))

def joinWire {d s : Dim} (x : Wire d × Wire s) : Wire (tensorDim d s) :=
  (finProdFinEquiv (x.1.1,x.2.1),finProdFinEquiv (x.1.2,x.2.2))

/-- The channel tensored with identity on arbitrary local spectators,
represented by its exact action on each spectator-index block. -/
noncomputable def Channel.withSpectators {i o : Dim} (L : Channel i o) (s : Dim)
    (X : Sq (tensorDim i s)) : Sq (tensorDim o s) := fun a b =>
  let (a₀,aₛ) := splitWire (d:=o) (s:=s) a
  let (b₀,bₛ) := splitWire (d:=o) (s:=s) b
  let Xab : Sq i := fun x y => X (joinWire (d:=i) (s:=s) (x,aₛ))
    (joinWire (d:=i) (s:=s) (y,bₛ))
  L.action Xab a₀ b₀

/-- Vanishing of the worst-case separability error, uniformly including
spectator dimensions. This epsilon expression needs no convention for
unbounded or empty supremum sets. -/
def UniformlyNonEntangling (p : Protocol) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ (s : Dim) (X : Density (tensorDim (p n).input s)), Separable X.mat →
      ∃ Y : Density (tensorDim (p n).output s), Separable Y.mat ∧
        traceDistance ((p n).channel.withSpectators s X.mat) Y.mat ≤ ε

/-- The deterministic physical no-least question with the uniform
non-entangling restriction. The stronger published target can additionally
restrict the eligible classes to the ones with the stated closure and
LOCC-inclusion properties. No claim of proving either is made here. -/
def NoLeastUniform : Prop :=
  ¬ ∃ C : Set Protocol, IsLeastReversible Achieves
    (fun C => ∀ p ∈ C, UniformlyNonEntangling p) C

end Vienna20.Operational
