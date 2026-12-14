module
public import Lean
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.ByContra
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.GCongr
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Sion
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

public import Vienna20.ChannelComposition
public import Vienna20.TomographyNorm
public import Vienna20.SamplingCutoff
public import Vienna20.TensorPowerState
public import Vienna20.PartialTrace
public import Vienna20.BellDensity
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

namespace Vienna20.Operational
open Matrix Finset Filter
open scoped Matrix Kronecker Topology
noncomputable section
variable {i o d m s t : Dim}

theorem Density.ext_mat {X Y : Density d} (h : X.mat = Y.mat) : X = Y := by
  cases X
  cases Y
  congr

def Channel.ofKraus {α : Type} [Fintype α]
    (K : α → Matrix (Wire o) (Wire i) ℂ) (h : ∑ a, (K a)ᴴ * K a = 1) : Channel i o where
  action := {
    toFun := Quantum.krausMap K
    map_add' := Quantum.krausMap_linear_add K
    map_smul' := Quantum.krausMap_linear_smul K }
  cptp := by
    let e := (Fintype.equivFin α).symm
    refine ⟨_, K ∘ e, (e.sum_comp (fun a => (K a)ᴴ * K a)).trans h, ?_⟩
    exact fun X => (e.sum_comp (fun a => K a * X * (K a)ᴴ)).symm

theorem channel_extend_cptp (L : Channel i o) (s : Dim) :
    ∃ r : ℕ, ∃ K : Fin r → Matrix (Wire (tensorDim o s)) (Wire (tensorDim i s)) ℂ,
      (∑ j, (K j)ᴴ * K j) = 1 ∧ ∀ X, L.withSpectators s X = Quantum.krausMap K X := by
  obtain ⟨r,K,hK,hL⟩ := L.cptp
  let A := fun a => Quantum.amp (Wire s) (K a)
  let u := splitWireEquiv i s
  let v := splitWireEquiv o s
  refine ⟨r,fun a => (A a).submatrix v u,?_,?_⟩
  · have h : ∑ a, (A a)ᴴ * A a = 1 := Quantum.amp_complete K hK
    simp only [conjTranspose_submatrix, submatrix_mul_equiv]
    rw [← submatrix_one_equiv (α:=ℂ) u, ← h]
    ext x y
    simp only [Matrix.sum_apply, submatrix_apply]
  · intro X
    change L.withSpectators s X = _
    let Z := X.submatrix u.symm u.symm
    have hX : X = Z.submatrix u u := by
      ext x y
      simp [Z]
    ext x y
    rw [L.withSpectators_kraus K hL]
    change Quantum.krausMap A Z (v x) (v y) =
      Quantum.krausMap (fun a => (A a).submatrix v u) X x y
    rw [hX]
    simp only [Quantum.krausMap, Matrix.sum_apply, conjTranspose_submatrix,
      submatrix_mul_equiv, submatrix_apply]
def Channel.extend (L : Channel i o) (s : Dim) : Channel (tensorDim i s) (tensorDim o s) where
  action := {
    toFun := L.withSpectators s
    map_add' := by
      intro X Y
      ext a b
      let block (Z : Sq (tensorDim i s)) (u v : Wire s) : Sq i :=
        fun x y => Z (joinWire (x,u)) (joinWire (y,v))
      exact congrArg (fun Z : Sq o => Z (splitWire a).1 (splitWire b).1)
        (map_add L.action (block X (splitWire a).2 (splitWire b).2)
          (block Y (splitWire a).2 (splitWire b).2))
    map_smul' := by
      intro r X
      ext a b
      let B : Sq i := fun x y => X (joinWire (x,(splitWire (d:=o) (s:=s) a).2))
        (joinWire (y,(splitWire (d:=o) (s:=s) b).2))
      exact congrArg (fun Z : Sq o => Z (splitWire a).1 (splitWire b).1)
        (map_smul L.action r B) }
  cptp := channel_extend_cptp L s

theorem Channel.extend_map (K : Channel i o) (s : Dim) (X : Density (tensorDim i s)) :
    (K.extend s).mapDensity X = K.mapDensityWithSpectators s X := rfl

theorem channel_permute_add (e : Wire o ≃ Wire i) (X Y : Sq i) :
    (X + Y).submatrix e e = X.submatrix e e + Y.submatrix e e := rfl
theorem channel_permute_smul (e : Wire o ≃ Wire i) (a : ℂ) (X : Sq i) :
    (a • X).submatrix e e = a • X.submatrix e e := rfl
theorem channel_permute_cptp (e : Wire o ≃ Wire i) :
    ∃ r : ℕ, ∃ K : Fin r → Matrix (Wire o) (Wire i) ℂ,
      (∑ j, (K j)ᴴ * K j) = 1 ∧ ∀ X : Sq i, X.submatrix e e = Quantum.krausMap K X := by
  let P : Matrix (Wire o) (Wire i) ℂ := (1 : Sq i).submatrix e id
  refine ⟨1,fun _ => P,?_,?_⟩
  · simp only [Fin.sum_univ_one, P, conjTranspose_submatrix, conjTranspose_one,
      submatrix_mul_equiv, one_mul, submatrix_id_id]
  · intro X
    change X.submatrix e e = _
    simp only [Quantum.krausMap, Fin.sum_univ_one, P, conjTranspose_submatrix, conjTranspose_one]
    have h : (1 : Sq i).submatrix e id * X = X.submatrix e id := by
      simpa using submatrix_mul_equiv (1 : Sq i) X e (Equiv.refl _) id
    rw [h]
    simpa using (submatrix_mul_equiv X (1 : Sq i) e (Equiv.refl _) e).symm

def Channel.permute (e : Wire o ≃ Wire i) : Channel i o where
  action := {
    toFun := fun X => X.submatrix e e
    map_add' := channel_permute_add e
    map_smul' := channel_permute_smul e }
  cptp := channel_permute_cptp e

def exchange (d s : Dim) : Wire (tensorDim s d) ≃ Wire (tensorDim d s) :=
  (splitWireEquiv s d).trans ((Equiv.prodComm _ _).trans (splitWireEquiv d s).symm)

def Channel.parallel (L : Channel i o) (K : Channel d m) :
    Channel (tensorDim i d) (tensorDim o m) :=
  (Channel.permute (exchange m o)).serial ((K.extend o).serial
    ((Channel.permute (exchange o d)).serial (L.extend d)))

def regroup (d s t : Dim) : Wire (tensorDim d (tensorDim s t)) ≃
    Wire (tensorDim (tensorDim d s) t) :=
  (splitWireEquiv d (tensorDim s t)).trans
    (((Equiv.refl _).prodCongr (splitWireEquiv s t)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
    (((splitWireEquiv d s).symm.prodCongr (Equiv.refl _)).trans
      (splitWireEquiv (tensorDim d s) t).symm)))

def Density.permute (X : Density i) (e : Wire o ≃ Wire i) : Density o :=
  (Channel.permute e).mapDensity X

theorem Density.undo (X : Density i) (e : Wire o ≃ Wire i) :
    (X.permute e).permute e.symm = X := by
  apply Density.ext_mat
  ext a b
  change X.mat (e (e.symm a)) (e (e.symm b)) = _
  simp

theorem Density.permute_contracts (X Y : Density i) (e : Wire o ≃ Wire i) :
    traceDistance (X.permute e).mat (Y.permute e).mat ≤ traceDistance X.mat Y.mat :=
  traceDistance_contracts (Channel.permute e) X Y

theorem regroup_output (K : Channel i o) (X : Density (tensorDim (tensorDim i s) t)) :
    ((K.extend s).mapDensityWithSpectators t X).permute (regroup o s t) =
      K.mapDensityWithSpectators (tensorDim s t) (X.permute (regroup i s t)) := by
  apply Density.ext_mat
  ext a b
  change K.withSpectators s
    (fun x y => X.mat (joinWire (x,(splitWire (d:=tensorDim o s) (s:=t) (regroup o s t a)).2))
      (joinWire (y,(splitWire (d:=tensorDim o s) (s:=t) (regroup o s t b)).2)))
    (splitWire (d:=tensorDim o s) (s:=t) (regroup o s t a)).1
    (splitWire (d:=tensorDim o s) (s:=t) (regroup o s t b)).1 =
    K.withSpectators (tensorDim s t)
      (fun x y => X.mat (regroup i s t x) (regroup i s t y)) a b
  simp only [regroup, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    Equiv.prodAssoc_symm_apply, splitWireEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    Channel.withSpectators, split_join]

def LocalPermutation (e : Wire o ≃ Wire i) : Prop :=
  (∀ a b c, (e (a,b)).1 = (e (a,c)).1) ∧ (∀ a b c, (e (a,b)).2 = (e (c,b)).2)

inductive LocalTree : (i o : Dim) → (Sq i → Sq o) → Prop
  | relabel {i o : Dim} (e : Wire o ≃ Wire i) (he : LocalPermutation e) :
      LocalTree i o (Channel.permute e).action
  | alice {a b c k : ℕ} {o : Dim} (M : Fin k → Matrix (Fin c) (Fin a) ℂ)
      (h : ∑ j, (M j)ᴴ * M j = 1)
      (T : Fin k → Sq (c,b) → Sq o) (ht : ∀ j, LocalTree (c,b) o (T j)) :
      LocalTree (a,b) o (fun X => ∑ j, T j
        (Quantum.amp (Fin b) (M j) * X * (Quantum.amp (Fin b) (M j))ᴴ))
  | bob {a b c k : ℕ} {o : Dim} (M : Fin k → Matrix (Fin c) (Fin b) ℂ)
      (h : ∑ j, (M j)ᴴ * M j = 1)
      (T : Fin k → Sq (a,c) → Sq o) (ht : ∀ j, LocalTree (a,c) o (T j)) :
      LocalTree (a,b) o (fun X => ∑ j, T j
        (((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j) * X *
          ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ M j)ᴴ))

def LOCC (K : Channel i o) : Prop :=
  ∃ T : ℕ → Sq i → Sq o, (∀ n, LocalTree i o (T n)) ∧
    ∀ X a b, Tendsto (fun n => T n X a b) atTop (𝓝 (K.action X a b))

theorem permute_LOCC (e : Wire o ≃ Wire i) (h : LocalPermutation e) :
    LOCC (Channel.permute e) :=
  ⟨fun _ => (Channel.permute e).action, fun _ => .relabel e h, fun _ _ _ => tendsto_const_nhds⟩

def GainBound (E : EntanglementFunctional) (K : Channel i o) (ε : ℝ) : Prop :=
  ∀ (s : Dim) (X : Density (tensorDim i s)),
    E ⟨_, K.mapDensityWithSpectators s X⟩ - E ⟨_, X⟩ ≤ ε

def SepBound (K : Channel i o) (ε : ℝ) : Prop :=
  ∀ (s : Dim) (X : Density (tensorDim i s)), Separable X.mat →
    ∃ Y : Density (tensorDim o s), Separable Y.mat ∧
      traceDistance (K.mapDensityWithSpectators s X).mat Y.mat ≤ ε

def bounded (E : EntanglementFunctional) (K : Channel i o) (ε : ℝ) : Prop :=
  GainBound E K ε ∧ SepBound K ε

theorem member_iff (E : EntanglementFunctional) (p : Protocol) :
    p ∈ currencyClass E ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, bounded E (p n).channel ε := by
  exact ⟨fun h ε he => (h.1 ε he).and (h.2 ε he),
    fun h => ⟨fun ε he => (h ε he).mono fun _ hn => hn.1,
      fun ε he => (h ε he).mono fun _ hn => hn.2⟩⟩

variable {E : EntanglementFunctional} {ε δ : ℝ}

theorem bounded.serial {K : Channel i m} {L : Channel m o}
    (h : bounded E K ε) (g : bounded E L δ) : bounded E (L.serial K) (ε + δ) := by
  refine ⟨fun s X => serial_pointwise_gain E L K s X ε δ (h.1 s X) (g.1 s _), ?_⟩
  intro s X hX
  obtain ⟨Y,hy,ht⟩ := h.2 s X hX
  obtain ⟨Z,hz,hu⟩ := g.2 s Y hy
  refine ⟨Z,hz,?_⟩
  rw [serial_mapDensityWithSpectators]
  have hc := (traceDistance_contracts (L.extend s) (K.mapDensityWithSpectators s X) Y).trans ht
  simp only [Channel.extend_map] at hc
  rw [traceDistance_eq_effectDistance] at hc hu ⊢
  exact (effectDistance_triangle _ _ _).trans (add_le_add hc hu)

def barycenter {k : ℕ} (w : Fin k → ℝ) (X : Fin k → Density d) : Sq d :=
  ∑ j, (w j : ℂ) • (X j).mat

theorem gram_mixture {k : ℕ} (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j)
    (X : Fin k → Density d) : Quantum.GramPositive (barycenter w X) := by
  choose r V hV using fun j => (X j).positive
  let α := Σ j, Fin (r j)
  let e := (Fintype.equivFin α).symm
  let P : Matrix (Wire d) α ℂ := fun i a => (Real.sqrt (w a.1) : ℂ) * V a.1 i a.2
  refine ⟨_,P.submatrix id e,?_⟩
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  ext a b
  simp only [barycenter, Matrix.sum_apply, hV, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, smul_eq_mul, α, Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  have h : (Real.sqrt (w j) : ℂ) * star (Real.sqrt (w j) : ℂ) = (w j : ℂ) := by
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hw j)]
  dsimp only [P]
  rw [StarMul.star_mul]
  linear_combination -V j a x * star (V j b x) * h

def blend {k : ℕ} (w : Fin k → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (X : Fin k → Density d) : Density d where
  mat := barycenter w X
  positive := gram_mixture w hw X
  normed := by simp only [barycenter, trace_sum, trace_smul, Density.normed, smul_eq_mul,
    mul_one, ← Complex.ofReal_sum, hs, Complex.ofReal_one]

structure MeasureLaws (E : EntanglementFunctional) : Prop where
  nonneg : ∀ x, 0 ≤ E x
  zero : ∀ x, Separable x.2.mat → E x = 0
  localMono : ∀ {i o} (K : Channel i o), LOCC K → ∀ X, E ⟨o,K.mapDensity X⟩ ≤ E ⟨i,X⟩
  completeMono : ∀ {i o} (K : Channel i o), LOCC K → GainBound E K 0
  convex : ∀ {d k} (w : Fin k → ℝ), (∀ j, 0 ≤ w j) → (∑ j, w j) = 1 →
    ∀ (X : Fin k → Density d) (Y : Density d), Y.mat = barycenter w X →
      E ⟨_,Y⟩ ≤ ∑ j, w j * E ⟨_,X j⟩
  additive : ∀ {d} (X : Density d) (n : ℕ),
    E ⟨_,tensorPowerDensity X n⟩ = n * E ⟨_,X⟩
  lsc : ∀ {d} (Y : Density d) (δ : ℝ), 0 < δ →
    ∃ η : ℝ, 0 < η ∧ ∀ X : Density d, traceDistance X.mat Y.mat ≤ η →
      E ⟨_,Y⟩ - δ ≤ E ⟨_,X⟩

def Faithful (E : EntanglementFunctional) : Prop := ∀ a : Entangled, 0 < E a.val

theorem Faithful.sep (f : Faithful E) {X : Density d} (h : E ⟨_,X⟩ ≤ 0) :
    Separable X.mat := by
  by_contra hn
  exact (f ⟨⟨_,X⟩,hn⟩).not_ge h

theorem MeasureLaws.relabel (h : MeasureLaws E) (X : Density i) (e : Wire o ≃ Wire i)
    (h₁ : LocalPermutation e) (h₂ : LocalPermutation e.symm) :
    E ⟨_,X.permute e⟩ = E ⟨_,X⟩ := by
  refine le_antisymm (h.localMono _ (permute_LOCC e h₁) X) ?_
  have h' : E ⟨_,(X.permute e).permute e.symm⟩ ≤ E ⟨_,X.permute e⟩ :=
    h.localMono _ (permute_LOCC e.symm h₂) _
  rwa [Density.undo] at h'

theorem regroup_local (d s t : Dim) : LocalPermutation (regroup d s t) ∧
    LocalPermutation (regroup d s t).symm :=
  ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩,⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩

theorem bounded.extend (h : MeasureLaws E) (f : Faithful E) {K : Channel i o}
    (hK : bounded E K ε) (s : Dim) : bounded E (K.extend s) ε := by
  constructor
  · intro t X
    have he := hK.1 _ (X.permute (regroup i s t))
    rw [← regroup_output, h.relabel _ _ (regroup_local o s t).1 (regroup_local o s t).2,
      h.relabel _ _ (regroup_local i s t).1 (regroup_local i s t).2] at he
    exact he
  · intro t X hx
    have hx' : Separable (X.permute (regroup i s t)).mat := by
      apply f.sep
      rw [h.relabel _ _ (regroup_local i s t).1 (regroup_local i s t).2, h.zero _ hx]
    obtain ⟨Y,hy,hd⟩ := hK.2 _ _ hx'
    let e := regroup o s t
    refine ⟨Y.permute e.symm, f.sep ?_, ?_⟩
    · rw [h.relabel _ _ (regroup_local o s t).2 (regroup_local o s t).1, h.zero _ hy]
    · rw [← regroup_output] at hd
      have hh := (Density.permute_contracts _ _ e.symm).trans hd
      rwa [Density.undo] at hh

theorem trace_self (X : Density d) : traceDistance X.mat X.mat = 0 := by
  rw [traceDistance_eq_effectDistance]
  apply le_antisymm
  · apply csSup_le (effectDistance_nonempty X X)
    rintro _ ⟨F,_,rfl⟩
    simp
  · exact le_csSup (effectDistance_bound X X) ⟨0,zero_isEffect,by simp⟩

theorem local_bound (h : MeasureLaws E) (f : Faithful E) (K : Channel i o)
    (hl : LOCC K) (hε : 0 ≤ ε) : bounded E K ε := by
  refine ⟨fun s X => (h.completeMono K hl s X).trans hε,?_⟩
  intro s X hx
  have hh := h.completeMono K hl s X
  rw [h.zero ⟨_,X⟩ hx, sub_zero] at hh
  exact ⟨_,f.sep hh, (trace_self _).le.trans hε⟩

theorem bounded.parallel (h : MeasureLaws E) (f : Faithful E) {L : Channel i o} {K : Channel d m}
    (hl : bounded E L ε) (hk : bounded E K δ) : bounded E (L.parallel K) (ε + δ) := by
  have hs (x y) := local_bound h f _ (permute_LOCC (exchange x y)
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩) le_rfl
  simpa only [add_zero, Channel.parallel] using
    ((((hl.extend h f d).serial (hs o d)).serial (hk.extend h f o)).serial (hs m o))

def Mixed {k : ℕ} (w : Fin k → ℝ) (F : Fin k → Channel i o) (K : Channel i o) : Prop :=
  (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ ∀ X, K.action X = ∑ j, (w j : ℂ) • (F j).action X

theorem Mixed.extend {k : ℕ} {w : Fin k → ℝ} {F : Fin k → Channel i o} {K : Channel i o}
    (H : Mixed w F K) (s : Dim) (X : Density (tensorDim i s)) :
    (K.mapDensityWithSpectators s X).mat =
      barycenter w (fun j => (F j).mapDensityWithSpectators s X) := by
  ext a b
  let u := (splitWire (d:=o) (s:=s) a).2
  let v := (splitWire (d:=o) (s:=s) b).2
  let B : Sq i := fun x y => X.mat (joinWire (x,u)) (joinWire (y,v))
  have h := congrArg (fun Z : Sq o => Z (splitWire a).1 (splitWire b).1) (H.2.2 B)
  simp only [Matrix.sum_apply, Matrix.smul_apply] at h
  simp only [barycenter, Matrix.sum_apply, Matrix.smul_apply]
  exact h

theorem convex_trace {k : ℕ} {w : Fin k → ℝ} (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (X Y : Fin k → Density d) {U V : Density d}
    (hu : U.mat = barycenter w X) (hv : V.mat = barycenter w Y)
    (hd : ∀ j, traceDistance (X j).mat (Y j).mat ≤ ε) : traceDistance U.mat V.mat ≤ ε := by
  rw [traceDistance_eq_effectDistance]
  apply csSup_le (effectDistance_nonempty U V)
  rintro _ ⟨A,ha,rfl⟩
  let g (Z : Density d) := (trace (A * Z.mat)).re
  have lin (Z : Fin k → Density d) : (trace (A * barycenter w Z)).re = ∑ j, w j * g (Z j) := by
    simp only [barycenter, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
      smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, g]
  rw [hu,hv,lin,lin,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, w j * ε := by
      apply sum_le_sum
      intro j _
      rw [← mul_sub,abs_mul,abs_of_nonneg (hw j)]
      apply mul_le_mul_of_nonneg_left _ (hw j)
      have h := hd j
      rw [traceDistance_eq_effectDistance] at h
      exact (le_csSup (effectDistance_bound (X j) (Y j)) ⟨A,ha,rfl⟩).trans h
    _ = ε := by rw [← sum_mul,hs,one_mul]

theorem bounded.mixed (h : MeasureLaws E) (f : Faithful E) {k : ℕ} {w : Fin k → ℝ}
    {F : Fin k → Channel i o} {K : Channel i o} (hm : Mixed w F K)
    (hf : ∀ j, bounded E (F j) ε) : bounded E K ε := by
  have hw := hm.1
  have hs := hm.2.1
  constructor
  · intro s X
    apply sub_le_iff_le_add.mpr
    refine (h.convex w hw hs _ _ (hm.extend s X)).trans ?_
    calc
      _ ≤ ∑ j, w j * (ε + E ⟨_,X⟩) := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp ((hf j).1 s X)) (hw j)
      _ = _ := by rw [← sum_mul,hs,one_mul]
  · intro s X hx
    choose Y hy hd using fun j => (hf j).2 s X hx
    refine ⟨blend w hw hs Y,f.sep ?_,convex_trace hw hs _ Y (hm.extend s X) rfl hd⟩
    refine (h.convex w hw hs Y _ rfl).trans ?_
    have hz (j) := h.zero ⟨_,Y j⟩ (hy j)
    simp only [hz, mul_zero, sum_const_zero, le_refl]

def sequence {I O : ℕ → Dim} (K : ∀ n, Channel (I n) (O n)) : Protocol :=
  fun n => ⟨_,_,K n⟩

structure Eligible (C : Set Protocol) : Prop where
  uniform : ∀ p ∈ C, UniformlyNonEntangling p
  localOps : ∀ p : Protocol, (∀ n, LOCC (p n).channel) → p ∈ C
  serial : ∀ {I J O : ℕ → Dim} (K : ∀ n, Channel (I n) (J n)) (L : ∀ n, Channel (J n) (O n)),
    sequence K ∈ C → sequence L ∈ C → sequence (I:=I) (O:=O) (fun n => (L n).serial (K n)) ∈ C
  parallel : ∀ {I J O P : ℕ → Dim} (K : ∀ n, Channel (I n) (O n)) (L : ∀ n, Channel (J n) (P n)),
    sequence K ∈ C → sequence L ∈ C →
      (fun n => Stage.mk _ _ ((K n).parallel (L n))) ∈ C
  spectators : ∀ p ∈ C, ∀ S : ℕ → Dim, (fun n => Stage.mk _ _ ((p n).channel.extend (S n))) ∈ C
  mixture : ∀ {I O : ℕ → Dim} {k : ℕ} (w : ℕ → Fin k → ℝ)
    (F : Fin k → ∀ n, Channel (I n) (O n)) (K : ∀ n, Channel (I n) (O n)),
    (∀ j, sequence (F j) ∈ C) → (∀ n, Mixed (w n) (fun j => F j n) (K n)) → sequence K ∈ C

theorem currency_eligible (h : MeasureLaws E) (f : Faithful E) : Eligible (currencyClass E) where
  uniform := currencyClass_uniform E
  localOps p hp := (member_iff E p).mpr fun _ hε =>
    Eventually.of_forall fun n => local_bound h f _ (hp n) hε.le
  serial K L hK hL := by
    apply (member_iff E _).mpr
    intro ε hε
    filter_upwards [(member_iff E _).mp hK _ (half_pos hε),
      (member_iff E _).mp hL _ (half_pos hε)] with n hk hl
    simpa only [add_halves] using! hk.serial hl
  parallel K L hK hL := by
    apply (member_iff E _).mpr
    intro ε hε
    filter_upwards [(member_iff E _).mp hK _ (half_pos hε),
      (member_iff E _).mp hL _ (half_pos hε)] with n hk hl
    simpa only [add_halves] using! hk.parallel h f hl
  spectators p hp S := by
    apply (member_iff E _).mpr
    intro ε hε
    filter_upwards [(member_iff E _).mp hp ε hε] with n hn
    exact hn.extend h f (S n)
  mixture w F K hf hm := by
    apply (member_iff E _).mpr
    intro ε hε
    have H : ∀ᶠ n in atTop, ∀ j, bounded E (F j n) ε :=
      eventually_all.mpr fun j => (member_iff E _).mp (hf j) ε hε
    filter_upwards [H] with n hn
    exact bounded.mixed h f (hm n) hn

def trivial (d : Dim) : Wire (tensorDim d (1,1)) ≃ Wire d :=
  letI : Unique (Wire (1,1)) := ⟨⟨(0,0)⟩,fun _ => Prod.ext (Fin.eq_zero _) (Fin.eq_zero _)⟩
  (splitWireEquiv d (1,1)).trans (Equiv.prodUnique _ _)

theorem unamplified {K : Channel i o} (h : MeasureLaws E) (hg : GainBound E K ε)
    (X : Density i) : E ⟨_,K.mapDensity X⟩ - E ⟨_,X⟩ ≤ ε := by
  have hl (d : Dim) : LocalPermutation (trivial d) ∧ LocalPermutation (trivial d).symm :=
    ⟨⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩⟩
  have hd : K.mapDensityWithSpectators (1,1) (X.permute (trivial i)) =
      (K.mapDensity X).permute (trivial o) := by
    apply Density.ext_mat
    ext a b
    change K.withSpectators (1,1) (fun x y => X.mat (trivial i x) (trivial i y)) a b =
      K.action X.mat (trivial o a) (trivial o b)
    have he (d : Dim) (x : Wire (tensorDim d (1,1))) :
        trivial d x = (splitWire (d:=d) (s:=(1,1)) x).1 := rfl
    simp only [Channel.withSpectators, he, split_join]
  have hb := hg _ (X.permute (trivial i))
  rwa [hd, h.relabel _ _ (hl o).1 (hl o).2,h.relabel _ _ (hl i).1 (hl i).2] at hb

section Marginals
variable {α : Type} [Fintype α] [DecidableEq α]

def projectKraus (e : Wire i ≃ Wire d × α) (t : α) : Matrix (Wire d) (Wire i) ℂ :=
  fun a u => if e u = (a,t) then 1 else 0

theorem project_complete (e : Wire i ≃ Wire d × α) :
    ∑ t, (projectKraus e t)ᴴ * projectKraus e t = 1 := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, projectKraus]
  rw [sum_comm, ← Fintype.sum_prod_type (fun j : Wire d × α =>
    star (if e a = j then (1:ℂ) else 0) * if e b = j then 1 else 0)]
  simp [Matrix.one_apply, mul_ite, eq_comm]

def discard (e : Wire i ≃ Wire d × α) := Channel.ofKraus _ (project_complete e)

theorem discard_entry (e : Wire i ≃ Wire d × α) (X : Density i) (a b : Wire d) :
    ((discard e).mapDensity X).mat a b = ∑ t, X.mat (e.symm (a,t)) (e.symm (b,t)) := by
  change Quantum.krausMap (projectKraus e) X.mat a b = _
  simp only [Quantum.krausMap, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    projectKraus, ← Equiv.eq_symm_apply, ite_mul, one_mul, zero_mul, sum_ite_eq']
  simp [apply_ite star, mul_ite]

variable {n : ℕ}

def siteEquiv (d : Dim) {n : ℕ} (j : Fin n) :
    Wire (powerDim d n) ≃ Wire d × ({a : Fin n // a ≠ j} → Wire d) :=
  (wordWire d n).trans (Equiv.funSplitAt j (Wire d))

def marginal (X : Density (powerDim d n)) (j : Fin n) : Density d :=
  (discard (siteEquiv d j)).mapDensity X

theorem marginal_power (X : Density d) (j : Fin n) :
    marginal (tensorPowerDensity X n) j = X := by
  apply Density.ext_mat
  ext a b
  rw [marginal, discard_entry]
  let S := {a : Fin n // a ≠ j}
  have h (t : S → Wire d) :
      (tensorPowerDensity X n).mat ((siteEquiv d j).symm (a,t)) ((siteEquiv d j).symm (b,t)) =
      X.mat a b * ∏ l, X.mat (t l) (t l) := by
    dsimp only [tensorPowerDensity]
    rw [tensorPower_as_word, Fintype.prod_eq_mul_prod_subtype_ne _ j]
    simp [siteEquiv, Equiv.funSplitAt_symm_apply]
    refine Or.inl (prod_congr rfl ?_)
    intro x _
    simp [x.property]
  simp_rw [h]
  rw [← mul_sum, ← Fintype.prod_sum (fun (_ : S) (x : Wire d) => X.mat x x)]
  have ht : ∑ x, X.mat x x = 1 := X.normed
  simp [ht]

def Superadditive (E : EntanglementFunctional) : Prop :=
  ∀ {d : Dim} {n : ℕ} (X : Density (powerDim d n)),
    ∑ j : Fin n, E ⟨_,marginal X j⟩ ≤ E ⟨_,X⟩

theorem output_bound (h : MeasureLaws E) (hs : Superadditive E)
    (Y : Density d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (m : ℕ) (X : Density (powerDim d m)),
      traceDistance X.mat (tensorPower Y.mat m) ≤ η →
        m * (E ⟨_,Y⟩ - δ) ≤ E ⟨_,X⟩ := by
  obtain ⟨η,hη,hl⟩ := h.lsc Y δ hδ
  refine ⟨η,hη,fun m X hx => le_trans ?_ (hs X)⟩
  calc
    _ = ∑ _j : Fin m, (E ⟨_,Y⟩ - δ) := by simp [nsmul_eq_mul, mul_sub]
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      apply hl
      have hc : traceDistance (marginal X j).mat (marginal (tensorPowerDensity Y m) j).mat ≤ η :=
        (traceDistance_contracts (discard (siteEquiv d j)) X (tensorPowerDensity Y m)).trans hx
      rwa [marginal_power] at hc

end Marginals

def Stage.transmit (L : Stage) (hi : L.input = i) (ho : L.output = o)
    (X : Density i) : Density o :=
  ho ▸ L.channel.mapDensity (hi.symm ▸ X)

theorem Stage.transmit_mat (L : Stage) (hi : L.input = i) (ho : L.output = o)
    (X : Density i) : (L.transmit hi ho X).mat = cast (congrArg Sq ho) (L.run hi X.mat) := by
  subst i o
  rfl

theorem Stage.transmit_gain (L : Stage) (hi : L.input = i) (ho : L.output = o)
    (h : MeasureLaws E) (hg : GainBound E L.channel ε) (X : Density i) :
    E ⟨_,L.transmit hi ho X⟩ - E ⟨_,X⟩ ≤ ε := by
  subst i o
  exact unamplified h hg X

theorem converse (h : MeasureLaws E) (hs : Superadditive E) (f : Faithful E)
    (a b : Entangled) (r : ℝ) (hr : 0 < r)
    (hp : ∃ p ∈ currencyClass E, Achieves p a b r) : r ≤ E a.val / E b.val := by
  obtain ⟨p,hm,ht,he⟩ := hp
  apply (le_div_iff₀ (f b)).mpr
  by_contra! hn
  let δ := (r * E b.val - E a.val) / (2*r)
  have hd : 0 < δ := div_pos (sub_pos.mpr hn) (by positivity)
  have hgap : E a.val < r * (E b.val - δ) := by
    have hδ : r * δ = (r * E b.val - E a.val) / 2 := by dsimp [δ]; field_simp
    linarith
  obtain ⟨η,hη,hy⟩ := output_bound h hs b.val.2 hd
  have hh := (tendsto_nat_floor_mul_div_atTop hr.le).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have h₁ : Tendsto (fun n : ℕ => (⌊r*n⌋₊ : ℝ)/n * (E b.val - δ)) atTop
      (𝓝 (r * (E b.val - δ))) := hh.mul tendsto_const_nhds
  have h₂ : Tendsto (fun n : ℕ => E a.val + 1 / (n : ℝ)) atTop (𝓝 (E a.val)) := by
    simpa using tendsto_const_nhds (x:=E a.val) |>.add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  apply hgap.not_ge
  apply le_of_tendsto_of_tendsto h₁ h₂
  filter_upwards [hm.1 1 one_pos,he.eventually (gt_mem_nhds hη),
    eventually_gt_atTop 0] with n hg hx hn0
  have hdim := ht n
  let X := tensorPowerDensity a.val.2 n
  let Y := (p n).transmit hdim.1 hdim.2 X
  have hx' : traceDistance Y.mat (tensorPower b.val.2.mat ⌊r*n⌋₊) ≤ η := by
    simp only [errorAt, dite_eq_left hdim] at hx
    rw [show Y.mat = _ from Stage.transmit_mat _ _ _ _]
    exact le_of_lt hx
  have hgain := (p n).transmit_gain hdim.1 hdim.2 h hg X
  rw [show E ⟨_,X⟩ = (n:ℝ) * E a.val from h.additive _ _] at hgain
  have hb := (hy _ Y hx').trans (sub_le_iff_le_add.mp hgain)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  rw [div_mul_eq_mul_div, div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
  linarith only [hb]

end
end Vienna20.Operational


namespace Vienna20.Operational
open Matrix Finset Filter Sampling
open scoped Matrix Kronecker Topology
noncomputable section
variable {i o d m s t : Dim} {n k : ℕ}

section Probability
variable {β : Type} [Fintype β] [DecidableEq β]

def iid (μ : β → ℝ) (x : Fin n → β) : ℝ := ∏ j, μ (x j)

omit [DecidableEq β] in
theorem iid_total (μ : β → ℝ) (hs : ∑ b, μ b = 1) :
    ∑ x : Fin n → β, iid μ x = 1 := by
  unfold iid
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : β) => μ b)]
  simp [hs]

def centered (μ : β → ℝ) (a b : β) := (if b = a then 1 else 0) - μ a

theorem orthogonal_sites (μ : β → ℝ) (hs : ∑ b, μ b = 1) (a : β) (i j : Fin n) (h : j ≠ i) :
    ∑ x : Fin n → β, iid μ x * (centered μ a (x i) * centered μ a (x j)) = 0 := by
  have hz : ∑ b, μ b * centered μ a b = 0 := by
    simp only [centered, mul_sub, sum_sub_distrib, ← sum_mul, hs]
    simp [mul_ite]
  let f (l : Fin n) (b : β) :=
    μ b * ((if i = l then centered μ a b else 1) * (if j = l then centered μ a b else 1))
  have he (x : Fin n → β) : iid μ x * (centered μ a (x i) * centered μ a (x j)) =
      ∏ l, f l (x l) := by simp only [iid, f, prod_mul_distrib, Fintype.prod_ite_eq]
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  exact prod_eq_zero (mem_univ i) (by simpa [f,h] using hz)

theorem iid_square (μ : β → ℝ) (hm : ∀ b, 0 ≤ μ b) (hs : ∑ b, μ b = 1)
    (a : β) (S : Finset (Fin n)) :
    ∑ x : Fin n → β, iid μ x * (∑ i ∈ S, centered μ a (x i))^2 ≤ (S.card : ℝ) := by
  have h1 : μ a ≤ 1 := (single_le_sum (fun b _ => hm b) (mem_univ a)).trans_eq hs
  have hv (i : Fin n) : ∑ x : Fin n → β,
      iid μ x * (centered μ a (x i) * centered μ a (x i)) ≤ 1 := by
    refine le_trans (b := ∑ x : Fin n → β, iid μ x) ?_ (iid_total μ hs).le
    apply sum_le_sum
    intro x _
    apply mul_le_of_le_one_right (prod_nonneg (fun j _ => hm (x j)))
    have hm' := hm a
    unfold centered
    split <;> nlinarith
  simp only [sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ S, (1:ℝ) := by
      apply sum_le_sum
      intro i hi
      rw [sum_comm, sum_eq_single_of_mem i hi (fun j _ ne => orthogonal_sites μ hs a i j ne)]
      exact hv i
    _ = _ := by simp

def passes (μ : β → ℝ) (a : ℝ) (k : ℕ) (x : Fin n → β) (S : Finset (Fin n)) : Prop :=
  ∀ b, |sampleFrequency (labelSet univ x b) k S - μ b| ≤ a

open scoped Classical in
def coins (μ : β → ℝ) (a : ℝ) (k : ℕ) (x : Fin n → β) :=
  average univ k (fun S => if passes μ a k x S then 1 else 0)

theorem average_normalized (hkn : k ≤ n) :
    average (univ : Finset (Fin n)) k (fun _ => 1) = 1 := by
  have hp : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  simp [average,div_self hp.ne']

omit [Fintype β] in
theorem coins_bounds (μ : β → ℝ) (a : ℝ) (hkn : k ≤ n) (x : Fin n → β) :
    0 ≤ coins μ a k x ∧ coins μ a k x ≤ 1 := by
  classical
  constructor
  · unfold coins average
    exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  · refine le_trans ?_ (average_normalized hkn).le
    apply average_mono_on
    intro S _
    split <;> norm_num

theorem pass_law (μ : β → ℝ) (a : ℝ) (w : (Fin n → β) → ℝ) :
    ∑ z ∈ accepted univ id univ μ k a, splitWeight univ k w z =
      ∑ x, coins μ a k x * w x := by
  classical
  unfold accepted
  rw [sum_filter, Finset.product_eq_sprod, sum_product]
  apply sum_congr rfl
  intro x _
  unfold coins average
  rw [div_mul_eq_mul_div, sum_mul, sum_div]
  apply sum_congr rfl
  intro S _
  simp only [passes, id, splitWeight]
  split <;> rename_i hx <;> simp [hx]

theorem expected_rejection (μ : β → ℝ) (hm : ∀ b, 0 ≤ μ b) (hs : ∑ b, μ b = 1)
    {a : ℝ} (ha : 0 < a) (hk : 0 < k) (hkn : k ≤ n) :
    1 - ∑ x : Fin n → β, coins μ a k x * iid μ x ≤ (Fintype.card β : ℝ) / (k * a^2) := by
  classical
  let U : Finset (Fin n) := univ
  let D : ℝ := (k : ℝ)^2 * a^2
  have hd : 0 < D := by unfold D; positivity
  let q (S : Finset (Fin n)) (x : Fin n → β) := if passes μ a k x S then (0:ℝ) else 1
  have hS (S : Finset (Fin n)) (hS : S ∈ U.powersetCard k) :
      ∑ x, q S x * iid μ x ≤ (Fintype.card β : ℝ) / (k * a^2) := by
    have hcard : S.card = k := (mem_powersetCard.mp hS).2
    let d (x : Fin n → β) (b : β) := (∑ i ∈ S, centered μ b (x i))^2
    have bound (x : Fin n → β) : q S x * D ≤ ∑ b, d x b := by
      unfold q
      split
      · simp only [zero_mul]
        exact sum_nonneg fun _ _ => sq_nonneg _
      · rename_i hx
        unfold passes at hx
        push Not at hx
        obtain ⟨b,hb⟩ := hx
        rw [one_mul]
        refine le_trans ?_ (single_le_sum (f:=d x) (fun _ _ => sq_nonneg _) (mem_univ b))
        have ht : ∑ i ∈ S, centered μ b (x i) =
            (k:ℝ) * (sampleFrequency (labelSet U x b) k S - μ b) := by
          have hsub : S ∩ labelSet U x b = S.filter (fun i => x i = b) := by
            ext i; simp [U,labelSet]
          simp only [centered, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, sampleFrequency,
            hsub, sum_boole, mul_sub, mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
        rw [show d x b = _ from congrArg (fun z : ℝ => z^2) ht, mul_pow]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs (sampleFrequency
          (labelSet U x b) k S - μ b)]) (sq_nonneg _)
    calc
      _ ≤ (∑ x : Fin n → β, ∑ b, iid μ x * d x b) / D := by
        apply (le_div_iff₀ hd).mpr
        rw [sum_mul]
        apply sum_le_sum
        intro x _
        rw [mul_comm (q S x), mul_assoc, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (bound x) (prod_nonneg fun j _ => hm (x j))
      _ ≤ (∑ _b : β, (S.card:ℝ)) / D := by
        rw [sum_comm]
        exact div_le_div_of_nonneg_right (sum_le_sum fun b _ => iid_square μ hm hs b S) hd.le
      _ = _ := by
        rw [hcard,sum_const,card_univ,nsmul_eq_mul]
        dsimp [D]
        field_simp
  have he (x : Fin n → β) : iid μ x - coins μ a k x * iid μ x =
      (∑ S ∈ U.powersetCard k, q S x * iid μ x) / (U.card.choose k : ℝ) := by
    conv_lhs => lhs; rw [← one_mul (iid μ x), ← average_normalized hkn]
    unfold coins average
    rw [← sub_mul, ← sub_div, ← sum_sub_distrib, div_mul_eq_mul_div, sum_mul]
    congr 1
    apply sum_congr rfl
    intro S _
    unfold q
    split <;> simp
  conv_lhs => lhs; rw [← iid_total (n:=n) μ hs]
  rw [← sum_sub_distrib]
  simp_rw [he]
  rw [← sum_div, sum_comm]
  have hc : (0:ℝ) < U.card.choose k := by
    simp only [U,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hkn
  refine (div_le_iff₀ hc).mpr ?_
  have H := sum_le_sum hS
  rw [sum_const,card_powersetCard,nsmul_eq_mul,mul_comm (↑(U.card.choose k) : ℝ)] at H
  exact H

end Probability
end
end Vienna20.Operational



namespace Vienna20.Operational
open Matrix Finset Filter Sampling
open scoped Matrix Kronecker Topology
noncomputable section
variable {i o d m s t : Dim} {n k : ℕ}

theorem make_preparation {P : Sq i} (hp : Quantum.GramPositive P) (Y : Density o) :
    ∃ k : ℕ, ∃ K : Fin k → Matrix (Wire o) (Wire i) ℂ,
      (∑ j, (K j)ᴴ * K j) = P ∧ ∀ X, Quantum.krausMap K X = trace (P * X) • Y.mat := by
  obtain ⟨r,M,rfl⟩ := hp
  obtain ⟨l,V,hV⟩ := Y.positive
  let K (q : Fin r × Fin l) : Matrix (Wire o) (Wire i) ℂ :=
    fun a b => V a q.2 * star (M b q.1)
  let e := (finProdFinEquiv : Fin r × Fin l ≃ Fin (r*l)).symm
  refine ⟨r*l, fun j => K (e j), ?_,?_⟩
  · rw [e.sum_comp (fun j => (K j)ᴴ * K j), Fintype.sum_prod_type]
    have hn : ∑ j, ∑ a, V a j * star (V a j) = 1 := by
      rw [sum_comm]
      have h := Y.normed
      rw [hV] at h
      exact h
    ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    apply sum_congr rfl
    intro j _
    conv_rhs => rw [← mul_one (M a j * _), ← hn]
    simp only [K, StarMul.star_mul,star_star,mul_sum]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    ring
  · intro X
    change (∑ j, K (e j) * X * (K (e j))ᴴ) = _
    rw [e.sum_comp (fun j => K j * X * (K j)ᴴ), Fintype.sum_prod_type,hV]
    ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, trace, Matrix.diag]
    simp only [K,StarMul.star_mul,star_star]
    rw [sum_comm]
    conv_rhs => rw [mul_sum]
    apply sum_congr rfl
    intro u _
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro j _
    ring

theorem test_exists (P : Sq i) (hp : Effect P) (Y Z : Density o) :
    ∃ K : Channel i o, ∀ X, K.action X =
      trace (P*X) • Y.mat + trace ((1-P)*X) • Z.mat := by
  obtain ⟨r,A,hA,gA⟩ := make_preparation hp.1 Y
  obtain ⟨l,B,hB,gB⟩ := make_preparation hp.2 Z
  let C : Fin r ⊕ Fin l → Matrix (Wire o) (Wire i) ℂ := Sum.elim A B
  have hc : ∑ j, (C j)ᴴ * C j = 1 := by
    simp only [Fintype.sum_sum_type,C,Sum.elim_inl,Sum.elim_inr,hA,hB,add_sub_cancel]
  refine ⟨Channel.ofKraus C hc, fun X => ?_⟩
  change Quantum.krausMap C X = _
  rw [← gA, ← gB]
  simp only [Quantum.krausMap,Fintype.sum_sum_type,C,Sum.elim_inl,Sum.elim_inr]

def testing (P : Sq i) (hp : Effect P) (Y Z : Density o) := (test_exists P hp Y Z).choose

theorem testing_apply (P : Sq i) (hp : Effect P) (Y Z : Density o) (X : Sq i) :
    (testing P hp Y Z).action X = trace (P*X) • Y.mat + trace ((1-P)*X) • Z.mat :=
  (test_exists P hp Y Z).choose_spec X

def productMatrix (Y : Sq d) (Z : Sq s) : Sq (tensorDim d s) :=
  (Y ⊗ₖ Z).submatrix (splitWireEquiv d s) (splitWireEquiv d s)

def productDensity (Y : Density d) (Z : Density s) : Density (tensorDim d s) where
  mat := productMatrix Y.mat Z.mat
  positive := by
    obtain ⟨r,A,hA⟩ := Y.positive
    obtain ⟨l,B,hB⟩ := Z.positive
    rw [hA,hB,productMatrix]
    apply reindex_gramPositive (splitWireEquiv d s) (X:=(A*Aᴴ) ⊗ₖ (B*Bᴴ))
    let e : Fin (r*l) ≃ Fin r × Fin l := finProdFinEquiv.symm
    refine ⟨r*l,(A ⊗ₖ B).submatrix id e,?_⟩
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id, conjTranspose_kronecker,
      ← mul_kronecker_mul]
  normed := by
    exact (reindex_trace (splitWireEquiv d s) (Y.mat ⊗ₖ Z.mat)).trans
      (by rw [trace_kronecker,Y.normed,Z.normed,mul_one])

def conditionalBlock (P : Sq i) (X : Density (tensorDim i s)) : Sq s :=
  fun a b => trace (P * (Matrix.of fun u v => X.mat (joinWire (u,a)) (joinWire (v,b))))

theorem testing_joint (P : Sq i) (hp : Effect P) (Y Z : Density o)
    (X : Density (tensorDim i s)) {p : ℝ} (U V : Density s)
    (hu : conditionalBlock P X = (p : ℂ) • U.mat)
    (hv : conditionalBlock (1-P) X = ((1-p:ℝ):ℂ) • V.mat) :
    ((testing P hp Y Z).mapDensityWithSpectators s X).mat =
      (p:ℂ) • (productDensity Y U).mat + ((1-p:ℝ):ℂ) • (productDensity Z V).mat := by
  ext a b
  let x := splitWire (d:=o) (s:=s) a
  let y := splitWire (d:=o) (s:=s) b
  let R : Sq i := fun u v => X.mat (joinWire (u,x.2)) (joinWire (v,y.2))
  have h1 : trace (P * R) = p * U.mat x.2 y.2 := congrArg (fun Q : Sq s => Q x.2 y.2) hu
  have h2 : trace ((1-P) * R) = ((1-p:ℝ):ℂ) * V.mat x.2 y.2 :=
    congrArg (fun Q : Sq s => Q x.2 y.2) hv
  change (testing P hp Y Z).action R x.1 y.1 =
    p * (Y.mat x.1 y.1 * U.mat x.2 y.2) + ((1-p:ℝ):ℂ) * (Z.mat x.1 y.1 * V.mat x.2 y.2)
  rw [testing_apply,h1,h2,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply]
  simp only [smul_eq_mul]
  ring

theorem reject_state (X : Density d) : ∃ Y : Density d, Separable Y.mat := by
  have he : Nonempty (Wire d) := by
    by_contra! hn
    simpa [trace,Matrix.diag] using X.normed
  obtain ⟨a,b⟩ := he.some
  let A (x : Fin d.1) : ℂ := if x = a then 1 else 0
  let B (x : Fin d.2) : ℂ := if x = b then 1 else 0
  let Y : Matrix (Wire d) (Fin 1) ℂ := fun k _ => A k.1 * B k.2
  have h : trace (Y * Yᴴ) = 1 := by
    simp only [trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_one,
      Fintype.sum_prod_type]
    simp [Y,A,B,mul_ite,apply_ite star]
  exact ⟨⟨_,⟨1,Y,rfl⟩,h⟩,1,fun _ => A, fun _ => B,rfl⟩

end
end Vienna20.Operational



namespace Vienna20.Operational
open Matrix Finset Filter Sampling
open scoped Matrix Kronecker Topology
noncomputable section
variable {i o d m s t : Dim} {n k : ℕ}

abbrev Outcomes (d : Dim) (n : ℕ) := Fin n → PairOutcome d

def columnWord (x : Outcomes d n) (u : Wire (powerDim d n)) : ℂ :=
  ∏ j, tomographyColumn (x j) (wordWire d n u j) ()

def wordEffect (x : Outcomes d n) : Sq (powerDim d n) :=
  fun u v => columnWord x u * star (columnWord x v)

def eventEffect (q : Outcomes d n → ℝ) : Sq (powerDim d n) :=
  ∑ x, (q x : ℂ) • wordEffect x

theorem wordEffect_entry (x : Outcomes d n) (u v : Wire (powerDim d n)) :
    wordEffect x u v = ∏ j, tomographyEffect (x j) (wordWire d n u j) (wordWire d n v j) := by
  simp only [wordEffect,columnWord,tomographyEffect,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_unique,prod_mul_distrib,star_prod]

theorem event_positive (q : Outcomes d n → ℝ) (hq : ∀ x, 0 ≤ q x) :
    Quantum.GramPositive (eventEffect q) := by
  let e := (Fintype.equivFin (Outcomes d n)).symm
  let A : Matrix (Wire (powerDim d n)) (Outcomes d n) ℂ :=
    fun u x => (Real.sqrt (q x) : ℂ) * columnWord x u
  refine ⟨_,A.submatrix id e,?_⟩
  rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id]
  ext u v
  simp only [eventEffect, Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  apply sum_congr rfl
  intro x _
  have h : (Real.sqrt (q x):ℂ) * star (Real.sqrt (q x):ℂ) = (q x:ℂ) := by
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hq x)]
  dsimp only [A,wordEffect]
  rw [StarMul.star_mul]
  linear_combination -columnWord x u * star (columnWord x v) * h

theorem word_positive (x : Outcomes d n) : Quantum.GramPositive (wordEffect x) := by
  let V : Matrix (Wire (powerDim d n)) (Fin 1) ℂ := fun u _ => columnWord x u
  refine ⟨1,V,?_⟩
  ext a b
  rw [Matrix.mul_apply,Fin.sum_univ_one,Matrix.conjTranspose_apply]
  rfl

theorem trace_word_power (X : Density d) (x : Outcomes d n) :
    trace (wordEffect x * tensorPower X.mat n) = ∏ j, tomographyMap X.mat (x j) := by
  let f (j : Fin n) (u v : Wire d) := tomographyEffect (x j) u v * X.mat v u
  have h (u : Wire (powerDim d n)) :
      ∑ v, wordEffect x u v * tensorPower X.mat n v u =
      ∏ j, ∑ v, f j (wordWire d n u j) v := by
    simp only [wordEffect_entry,tensorPower_as_word,← prod_mul_distrib]
    rw [(wordWire d n).sum_comp (fun v => ∏ j, f j (wordWire d n u j) (v j))]
    exact (Fintype.prod_sum _).symm
  simp only [trace,Matrix.diag,Matrix.mul_apply,h]
  rw [(wordWire d n).sum_comp (fun u => ∏ j, ∑ v, f j (u j) v)]
  exact (Fintype.prod_sum (fun j u => ∑ v, f j u v)).symm

def law (X : Density d) (b : PairOutcome d) := (tomographyMap X.mat b).re

theorem law_real (X : Density d) (b : PairOutcome d) : (law X b : ℂ) = tomographyMap X.mat b := by
  have h : (tomographyMap X.mat b).im = 0 := by
    apply trace_product_hermitian_real _ (gram_hermitian X.positive)
    simp [tomographyEffect, IsHermitian,conjTranspose_mul]
  exact Complex.ext rfl (by simpa using h.symm)

theorem law_nonneg (X : Density d) (b : PairOutcome d) : 0 ≤ law X b := by
  refine gram_trace_product (tomographyEffect b) X.mat ?_ X.positive
  let V : Matrix (Wire d) (Fin 1) ℂ := fun i _ => tomographyColumn b i ()
  refine ⟨1,V,?_⟩
  ext a c
  rw [tomographyEffect,Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_one,Fintype.sum_unique]
  rfl

theorem occupied (X : Density d) : Nonempty (Fin d.1) ∧ Nonempty (Fin d.2) := by
  have he : Nonempty (Wire d) := by
    by_contra! hn
    simpa [trace, Matrix.diag] using X.normed
  exact ⟨⟨he.some.1⟩,⟨he.some.2⟩⟩

theorem tomography_sum (X : Density d) : ∑ x : PairOutcome d, tomographyEffect x = 1 := by
  have := (occupied X).1
  have := (occupied X).2
  exact Quantum.pairTomography_complete

theorem law_sum (X : Density d) : ∑ b, law X b = 1 := by
  change ∑ b, (trace (tomographyEffect b * X.mat)).re = 1
  rw [← Complex.re_sum,← trace_sum,← Matrix.sum_mul,tomography_sum X,one_mul,X.normed]
  rfl

theorem law_le (X : Density d) (b : PairOutcome d) : law X b ≤ 1 :=
  (single_le_sum (fun j _ => law_nonneg X j) (mem_univ b)).trans_eq (law_sum X)

theorem word_sum (X : Density d) : ∑ x : Outcomes d n, wordEffect x = 1 := by
  ext a b
  simp only [Matrix.sum_apply,wordEffect_entry]
  rw [← Fintype.prod_sum (fun (j : Fin n) (x : PairOutcome d) =>
    tomographyEffect x (wordWire d n a j) (wordWire d n b j))]
  simp_rw [← Matrix.sum_apply,tomography_sum X,Matrix.one_apply]
  by_cases he : a = b
  · simp [he]
  · have h : ∃ j, wordWire d n a j ≠ wordWire d n b j := by
      by_contra! h
      exact he ((wordWire d n).injective (funext h))
    obtain ⟨j,hj⟩ := h
    rw [ite_eq_right he]
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

theorem event_bound (X : Density d) (q : Outcomes d n → ℝ) (hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1) :
    Effect (eventEffect q) := by
  refine ⟨event_positive q fun x => (hq x).1,?_⟩
  have he : 1 - eventEffect q = eventEffect (fun x => 1 - q x) := by
    simp only [eventEffect,Complex.ofReal_sub, Complex.ofReal_one,sub_smul,one_smul,
      sum_sub_distrib,word_sum X]
  rw [he]
  exact event_positive _ fun x => sub_nonneg.mpr (hq x).2

def wordLaw (X : Density (powerDim d n)) (x : Outcomes d n) := (trace (wordEffect x * X.mat)).re

theorem wordLaw_nonneg (X : Density (powerDim d n)) (x : Outcomes d n) :
    0 ≤ wordLaw X x := gram_trace_product _ _ (word_positive x) X.positive

theorem wordLaw_sum (Y : Density d) (X : Density (powerDim d n)) : ∑ x, wordLaw X x = 1 := by
  unfold wordLaw
  rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul,word_sum Y,one_mul,X.normed]
  rfl

theorem test_power (X : Density d) (q : Outcomes d n → ℝ) :
    trace (eventEffect q * tensorPower X.mat n) =
    ((∑ x, q x * iid (law X) x : ℝ) : ℂ) := by
  simp only [eventEffect,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,
    trace_word_power,Complex.ofReal_sum,Complex.ofReal_mul,iid,Complex.ofReal_prod,law_real]

def sampleChannel (X : Density d) (Y Z : Density o) (a : ℝ) (hkn : k ≤ n) :=
  testing (eventEffect (coins (law X) a k)) (event_bound (n:=n) X _ (coins_bounds _ _ hkn)) Y Z

theorem sample_error (X : Density d) (Y Z : Density o) {a : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hkn : k ≤ n) :
    traceDistance ((sampleChannel X Y Z a hkn).mapDensity (tensorPowerDensity X n)).mat Y.mat ≤
      (Fintype.card (PairOutcome d) : ℝ) / (k * a^2) := by
  let q : Outcomes d n → ℝ := coins (law X) a k
  let p := ∑ x, q x * iid (law X) x
  have hq : p ≤ 1 := by
    refine le_trans (b:=∑ x : Outcomes d n, iid (law X) x) ?_ (iid_total _ (law_sum X)).le
    apply sum_le_sum
    intro x _
    exact mul_le_of_le_one_left (prod_nonneg fun j _ => law_nonneg X (x j))
      (coins_bounds _ _ hkn x).2
  have h1 : trace (eventEffect q * tensorPower X.mat n) = (p:ℂ) := test_power _ _
  have h2 : trace ((1-eventEffect q) * tensorPower X.mat n) = ((1-p:ℝ):ℂ) := by
    rw [Matrix.sub_mul,one_mul,trace_sub,h1,tensorPower_trace,X.normed,one_pow]
    push_cast
    rfl
  rw [traceDistance_eq_effectDistance]
  apply le_trans _ (expected_rejection (law X) (law_nonneg X) (law_sum X) ha hk hkn)
  apply effectDistance_replaced_branch _ _ Z Y Y (sub_nonneg.mpr hq)
  · change (testing (eventEffect q) _ Y Z).action (tensorPower X.mat n) = _
    rw [testing_apply,h1,h2,sub_sub_cancel,add_comm]
  · rw [← add_smul, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_smul]

end
end Vienna20.Operational



namespace Vienna20.Operational
open Matrix Finset Filter Sampling
open scoped Matrix Kronecker Topology
noncomputable section
variable {i o d m s t : Dim} {n k : ℕ}

theorem conditional_gram {P : Sq i} (h : Quantum.GramPositive P) (X : Density (tensorDim i s)) :
    Quantum.GramPositive (conditionalBlock P X) := by
  obtain ⟨r,M,rfl⟩ := h
  let N : Fin r → Matrix (Wire i) Unit ℂ := fun j a _ => M a j
  let T := X.mat.submatrix (splitWireEquiv i s).symm (splitWireEquiv i s).symm
  have ht : Quantum.GramPositive T := reindex_gramPositive (splitWireEquiv i s).symm X.positive
  have he : conditionalBlock (M*Mᴴ) X = Quantum.conditionalSpectator N T := by
    ext a b
    simp only [conditionalBlock,trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.of_apply,Quantum.conditionalSpectator,Matrix.sum_apply,Quantum.conditionalTerm_entries,
      sum_mul]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro y _
    change M x j * star (M y j) * X.mat (joinWire (y,a)) (joinWire (x,b)) =
      star (M y j) * X.mat (joinWire (y,a)) (joinWire (x,b)) * M x j
    ring
  rw [he]
  exact Quantum.conditionalSpectator_gramPositive N ht

theorem block_one (X : Density (tensorDim i s)) :
    trace (conditionalBlock (1 : Sq i) X) = 1 := by
  simp only [conditionalBlock,Matrix.one_mul,trace,Matrix.diag,Matrix.of_apply]
  rw [sum_comm]
  let f (x : Wire i × Wire s) := X.mat (joinWire x) (joinWire x)
  rw [← Fintype.sum_prod_type f]
  exact ((splitWireEquiv i s).symm.sum_comp fun x => X.mat x x).trans X.normed

theorem block_sub (P : Sq i) (X : Density (tensorDim i s)) :
    conditionalBlock (1-P) X = conditionalBlock (1:Sq i) X - conditionalBlock P X := by
  ext a b
  simp only [conditionalBlock,Matrix.sub_mul,trace_sub,Matrix.sub_apply]

theorem normalize_gram {P : Sq d} (h : Quantum.GramPositive P) (D : Density d) :
    ∃ U : Density d, P = ((trace P).re : ℂ) • U.mat := by
  have h0 := Quantum.gram_trace_re_nonnegative h
  have hc : ((trace P).re : ℂ) = trace P := by
    have he := trace_product_hermitian_real (A:=(1:Sq d)) (X:=P)
      (by simp [IsHermitian]) (gram_hermitian h)
    rw [one_mul] at he
    exact Complex.ext rfl (by simpa using he.symm)
  rcases eq_or_lt_of_le h0 with he | hp
  · refine ⟨D,?_⟩
    rw [← he,Complex.ofReal_zero, zero_smul]
    obtain ⟨r,V,hv⟩ := h
    rw [hv] at he ⊢
    have ha : ∑ i, ∑ j, Complex.normSq (V i j) = 0 := by
      simp only [trace, Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Complex.re_sum] at he
      simpa [Complex.normSq_apply, Complex.mul_re] using he.symm
    have hv0 : V = 0 := by
      ext i j
      apply Complex.normSq_eq_zero.mp
      exact (sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (V i j))).mp
        ((sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ =>
          Complex.normSq_nonneg (V i j)))).mp ha i (mem_univ i)) j (mem_univ j)
    rw [hv0, Matrix.zero_mul]
  · let c : ℂ := (Real.sqrt (trace P).re : ℂ)⁻¹
    have hc' : star c * c = (trace P)⁻¹ := by
      dsimp [c]
      rw [map_inv₀,← mul_inv]
      congr 1
      simp [← Complex.ofReal_mul, Real.mul_self_sqrt hp.le,hc]
    have hg : Quantum.GramPositive ((trace P)⁻¹ • P) := by
      obtain ⟨r,V,hv⟩ := h
      refine ⟨r,c • V,?_⟩
      rw [conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hc', ← hv]
    have ht : trace P ≠ 0 := by rw [← hc]; exact_mod_cast hp.ne'
    refine ⟨⟨_,hg,by rw [trace_smul,smul_eq_mul,inv_mul_cancel₀ ht]⟩,?_⟩
    change P = ((trace P).re:ℂ) • ((trace P)⁻¹ • P)
    rw [hc,smul_smul,mul_inv_cancel₀ ht,one_smul]

def blockLaw (X : Density (tensorDim (powerDim d n) s)) (x : Outcomes d n) : ℝ :=
  (trace (conditionalBlock (wordEffect x) X)).re

theorem blockLaw_nonneg (X : Density (tensorDim (powerDim d n) s)) (x : Outcomes d n) :
    0 ≤ blockLaw X x :=
  Quantum.gram_trace_re_nonnegative (conditional_gram (word_positive x) X)

theorem block_event (q : Outcomes d n → ℝ) (X : Density (tensorDim (powerDim d n) s)) :
    conditionalBlock (eventEffect q) X = ∑ x, q x • conditionalBlock (wordEffect x) X := by
  ext a b
  simp only [conditionalBlock,eventEffect, Matrix.sum_mul,trace_sum,Matrix.smul_mul,
    trace_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Complex.real_smul]

theorem blockLaw_sum (D : Density d) (X : Density (tensorDim (powerDim d n) s)) :
    ∑ x, blockLaw X x = 1 := by
  have he := block_event (fun _ : Outcomes d n => 1) X
  simp only [eventEffect, Complex.ofReal_one, one_smul, word_sum D] at he
  unfold blockLaw
  rw [← Complex.re_sum,← trace_sum,← he,block_one]
  rfl

def mass (q : Outcomes d n → ℝ) (X : Density (tensorDim (powerDim d n) s)) :=
  ∑ x, q x * blockLaw X x

theorem mass_trace (q : Outcomes d n → ℝ) (X : Density (tensorDim (powerDim d n) s)) :
    (trace (conditionalBlock (eventEffect q) X)).re = mass q X := by
  rw [block_event]
  simp only [trace_sum,trace_smul,Complex.re_sum,Complex.smul_re,smul_eq_mul,mass,blockLaw]

theorem replace_test (q : Outcomes d n → ℝ) (h : Effect (eventEffect q))
    (X : Density (tensorDim (powerDim d n) s)) (Y Z : Density o) :
    traceDistance ((testing (eventEffect q) h Y Z).mapDensityWithSpectators s X).mat
      ((testing (eventEffect q) h Z Z).mapDensityWithSpectators s X).mat ≤ mass q X := by
  have hD := block_one X
  let D : Density s := ⟨_,conditional_gram (P:=1)
    (by simpa using (zero_isEffect (d:=powerDim d n)).2) X,hD⟩
  obtain ⟨U,hu⟩ := normalize_gram (conditional_gram h.1 X) D
  obtain ⟨V,hv⟩ := normalize_gram (conditional_gram h.2 X) D
  rw [mass_trace] at hu
  have ht : (trace (conditionalBlock (1-eventEffect q) X)).re = 1 - mass q X := by
    rw [block_sub, trace_sub, hD, Complex.sub_re, Complex.one_re,mass_trace]
  rw [ht] at hv
  rw [traceDistance_eq_effectDistance]
  exact effectDistance_replaced_branch _ _ _ _ _
    (by rw [← mass_trace]; exact Quantum.gram_trace_re_nonnegative (conditional_gram h.1 X))
    (testing_joint _ h Y Z X U V hu hv) (testing_joint _ h Z Z X U V hu hv)

end
end Vienna20.Operational



namespace Vienna20.Operational
open Matrix Finset Filter Sampling
open scoped Matrix Kronecker Topology
noncomputable section
variable {i o d m s t : Dim} {n k : ℕ}

abbrev Price (d : Dim) := Sq d →ₗ[ℝ] ℝ

def total (d : Dim) : Price d where
  toFun := fun X => (trace X).re
  map_add' := by simp
  map_smul' := by simp [trace_smul]

def price (c : PairOutcome d → ℝ) : Price d where
  toFun := fun X => ∑ b, c b * (tomographyMap X b).re
  map_add' := by simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro r X
    change ∑ b, c b * (tomographyMap (r • X) b).re = r * ∑ b, c b * (tomographyMap X b).re
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    change c b * (trace (tomographyEffect b * (r • X))).re =
      r * (c b * (trace (tomographyEffect b * X)).re)
    rw [Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul,mul_left_comm]

def restrictPrice (T : Price (tensorDim o s)) (Y : Density o) : Price s where
  toFun := fun V => T (productMatrix Y.mat V)
  map_add' := by
    intro X Z
    have h : productMatrix Y.mat (X+Z) = productMatrix Y.mat X + productMatrix Y.mat Z := by
      ext a b
      simp [productMatrix, kronecker_add]
    rw [h,map_add]
  map_smul' := by
    intro r X
    have h : productMatrix Y.mat (r • X) = r • productMatrix Y.mat X := by
      ext a b
      change Y.mat _ _ * (r • X _ _) = r • (Y.mat _ _ * X _ _)
      rw [mul_smul_comm]
    rw [h,map_smul]
    rfl

def Minorant (E : EntanglementFunctional) (W : Price d) :=
  ∀ X : Density d, W X.mat ≤ E ⟨_,X⟩

def Valid (E : EntanglementFunctional) (W : Outcomes d n → Price s) :=
  ∀ X : Density (tensorDim (powerDim d n) s),
    ∑ x, W x (conditionalBlock (wordEffect x) X) ≤ E ⟨_,X⟩

structure DualLaws (E : EntanglementFunctional) : Prop where
  support : ∀ {d} (X : Density d) (δ : ℝ), 0 < δ →
    ∃ c, Minorant E (price c) ∧ E ⟨_,X⟩ - δ < price c X.mat
  product : ∀ {d s} (Y : Density d) (V : Density s),
    E ⟨_,productDensity Y V⟩ ≤ E ⟨_,Y⟩ + E ⟨_,V⟩
  sum : ∀ {d s n} (c : Fin n → PairOutcome d → ℝ) (W : Price s),
    (∀ i, Minorant E (price (c i))) → Minorant E W →
    Valid E (fun x : Outcomes d n => W + (∑ i, c i (x i)) • total s)
  feedback : ∀ {d s n} (j : Fin n) (W : Outcomes d n → Price s),
    (∀ b, Valid E (fun x => W (Function.update x j b))) → Valid E W

variable {E : EntanglementFunctional}

theorem control (H : DualLaws E) (S : Finset (Fin n)) (W : Outcomes d n → Price s)
    (h : ∀ z : Outcomes d n, Valid E (fun x => W (fun j => if j ∈ S then z j else x j))) :
    Valid E W := by
  induction S using Finset.induction_on generalizing W with
  | empty =>
    intro X
    by_cases he : Nonempty (Outcomes d n)
    · simpa using h he.some X
    · have := not_nonempty_iff.mp he
      have hz : IsEmpty (Wire (tensorDim (powerDim d n) s)) := by
        refine ⟨fun a => he ⟨fun j => ?_⟩⟩
        let u := wordWire d n (splitWire a).1 j
        exact ((u.1,u.1,0),(u.2,u.2,0))
      simpa [trace,Matrix.diag] using X.normed
  | @insert j S hj ih =>
    apply H.feedback j
    intro b
    apply ih
    intro z
    have he (x : Outcomes d n) :
        Function.update (fun i => if i ∈ S then z i else x i) j b =
        (fun i => if i ∈ insert j S then Function.update z j b i else x i) := by
      funext i
      by_cases e : i = j
      · subst i; simp
      · simp [e]
    simp_rw [he]
    exact h _

def payout (c : PairOutcome d → ℝ) (S : Finset (Fin n)) (x : Outcomes d n) :=
  ∑ j ∈ univ \ S, c (x j)

theorem price_zero (h : MeasureLaws E) (d : Dim) :
    Minorant E (price (fun _ : PairOutcome d => 0)) := by
  intro X
  simpa [price] using h.nonneg ⟨_,X⟩

theorem restricted (H : DualLaws E) (T : Price (tensorDim o s)) (ht : Minorant E T)
    (Y : Density o) : Minorant E (restrictPrice T Y - E ⟨_,Y⟩ • total s) := by
  intro V
  have he : total s V.mat = 1 := by change (trace V.mat).re = _; rw [V.normed]; rfl
  rw [LinearMap.sub_apply, LinearMap.smul_apply, he,smul_eq_mul,mul_one,sub_le_iff_le_add,
    add_comm]
  exact (ht (productDensity Y V)).trans (H.product Y V)

theorem valid_branch (h : MeasureLaws E) (H : DualLaws E) (S : Finset (Fin n))
    (c : PairOutcome d → ℝ) (hc : Minorant E (price c)) (W : Price s) (hw : Minorant E W) :
    Valid E (fun x : Outcomes d n => W + payout c S x • total s) := by
  let v (j : Fin n) := if j ∈ S then (fun _ : PairOutcome d => (0:ℝ)) else c
  have hv (j) : Minorant E (price (v j)) := by
    unfold v
    split
    · exact price_zero h _
    · exact hc
  have he (x : Outcomes d n) : ∑ j, v j (x j) = payout c S x := by
    unfold payout
    rw [show univ \ S = univ.filter (fun i => i ∉ S) by ext; simp, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hh : i ∈ S <;> simp [v,hh]
  have hf := H.sum v W hv hw
  simp_rw [he] at hf
  exact hf

open scoped Classical in
theorem valid_test (h : MeasureLaws E) (H : DualLaws E)
    (S : Finset (Fin n)) (μ c : PairOutcome d → ℝ) (a : ℝ)
    (hc : Minorant E (price c)) (A B : Price s) (ha : Minorant E A) (hb : Minorant E B) :
    Valid E (fun x : Outcomes d n => if passes μ a k x S then A + payout c S x • total s else B) := by
  classical
  apply control H S
  intro z
  let u (x : Outcomes d n) := fun j => if j ∈ S then z j else x j
  have he (x : Outcomes d n) : passes μ a k (u x) S ↔ passes μ a k z S := by
    have hl (b) : S ∩ labelSet univ (u x) b = S ∩ labelSet univ z b := by
      ext i
      by_cases hi : i ∈ S <;> simp [labelSet,u,hi]
    simp only [passes,sampleFrequency,hl]
  have hp (x : Outcomes d n) : payout c S (u x) = payout c S x := by
    apply sum_congr rfl
    intro j hj
    simp [u,(mem_sdiff.mp hj).2]
  change Valid E (fun x => if passes μ a k (u x) S then A + payout c S (u x) • total s else B)
  simp_rw [hp,he]
  by_cases hpass : passes μ a k z S
  · simpa only [hpass,↓reduceIte] using valid_branch h H S c hc A ha
  · have hh := valid_branch (n:=n) h H S _ (price_zero h d) B hb
    simpa [hpass,payout] using hh

end
end Vienna20.Operational



namespace Vienna20.Operational
open Matrix Finset Filter Sampling
open scoped Matrix Kronecker Topology
noncomputable section
variable {i o d m s t : Dim} {n k : ℕ}

abbrev population (n : ℕ) := (univ : Finset (Fin n))

def reward (μ c : PairOutcome d → ℝ) (a : ℝ) (k : ℕ) (w : Outcomes d n → ℝ) :=
  ∑ z ∈ accepted (population n) id univ μ k a,
    splitWeight (population n) k w z * payout c z.2 z.1

open scoped Classical in
theorem integrate_test (μ c : PairOutcome d → ℝ) (a e u : ℝ) (hkn : k ≤ n)
    (w A B : Outcomes d n → ℝ)
    (h : ∀ S ∈ (population n).powersetCard k,
      ∑ x, (if passes μ a k x S then A x - e*w x + payout c S x * w x else B x) ≤ u) :
    (∑ x, (coins μ a k x * A x + (1 - coins μ a k x) * B x)) + reward μ c a k w ≤
      u + (∑ x, coins μ a k x * w x) * e := by
  classical
  let U := population n
  let r (S : Finset (Fin n)) (x : Outcomes d n) :=
    if passes μ a k x S then A x - e*w x + payout c S x * w x else B x
  have hu : average U k (fun S => ∑ x, r S x) ≤ u := by
    have hc : average U k (fun _ => u) = u := by
      have hp : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
      simp [average, U,population, nsmul_eq_mul,mul_div_cancel_left₀ _ hp.ne']
    exact (average_mono_on U k _ (fun _ => u) h).trans_eq hc
  rw [← sub_le_iff_le_add]
  refine le_trans (le_of_eq ?_) hu
  unfold reward accepted
  rw [sum_filter,Finset.product_eq_sprod,sum_product,← sum_add_distrib,sum_mul,← sum_sub_distrib,
    average,sum_comm, sum_div]
  apply sum_congr rfl
  intro x _
  have h1 : 1 - coins μ a k x = average U k (fun S =>
      1 - if passes μ a k x S then 1 else 0) := by
    conv_lhs => lhs; rw [← average_normalized hkn]
    rw [coins,average,average,average,sum_sub_distrib,sub_div]
  rw [h1,coins,average,average]
  simp only [U,population,div_mul_eq_mul_div,sum_mul,sum_div,← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  simp only [r, splitWeight,id]
  by_cases hh : passes μ a k x S
  · simp only [passes] at hh
    simp [passes,hh]
    ring
  · simp only [passes] at hh
    simp only [passes,hh,↓reduceIte]
    ring

theorem restrict_sum (P : Sq i) (h : Effect P) (Y Z : Density o)
    (X : Density (tensorDim i s)) (T : Price (tensorDim o s)) :
    T ((testing P h Y Z).mapDensityWithSpectators s X).mat =
      restrictPrice T Y (conditionalBlock P X) + restrictPrice T Z (conditionalBlock (1-P) X) := by
  change _ = T (productMatrix Y.mat (conditionalBlock P X)) +
    T (productMatrix Z.mat (conditionalBlock (1-P) X))
  rw [← map_add]
  apply congrArg T
  ext a b
  let x := splitWire (d:=o) (s:=s) a
  let y := splitWire (d:=o) (s:=s) b
  let R : Sq i := fun u v => X.mat (joinWire (u,x.2)) (joinWire (v,y.2))
  change (testing P h Y Z).action R x.1 y.1 =
    Y.mat x.1 y.1 * trace (P * R) + Z.mat x.1 y.1 * trace ((1-P) * R)
  rw [testing_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_comm (trace _),mul_comm (trace _)]

theorem event_complement (D : Density d) (q : Outcomes d n → ℝ) :
    1 - eventEffect q = eventEffect (fun x => 1 - q x) := by
  simp only [eventEffect,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,
    sum_sub_distrib,word_sum D]

theorem test_budget (E : EntanglementFunctional) (h : MeasureLaws E) (H : DualLaws E)
    (D : Density d) (Y Z : Density o) (hz : Separable Z.mat)
    (c : PairOutcome d → ℝ) (hc : Minorant E (price c)) (a : ℝ) (hkn : k ≤ n)
    (X : Density (tensorDim (powerDim d n) s)) :
    E ⟨_,(sampleChannel D Y Z a hkn).mapDensityWithSpectators s X⟩ +
      reward (law D) c a k (blockLaw X) ≤
      E ⟨_,X⟩ + mass (coins (law D) a k) X * E ⟨_,Y⟩ := by
  classical
  let V := (sampleChannel D Y Z a hkn).mapDensityWithSpectators s X
  let w := blockLaw X
  let q : Outcomes d n → ℝ := coins (law D) a k
  let B (x : Outcomes d n) := conditionalBlock (wordEffect x) X
  by_contra! he
  let δ := E ⟨_,V⟩ + reward (law D) c a k w - (E ⟨_,X⟩ + mass q X * E ⟨_,Y⟩)
  obtain ⟨b,hb,ht⟩ := H.support V δ (sub_pos.mpr he)
  let T := price b
  let L := restrictPrice T Y
  let R := restrictPrice T Z
  have hr : Minorant E R := by
    have hr' := restricted H T hb Z
    rw [h.zero ⟨_,Z⟩ hz,zero_smul,sub_zero] at hr'
    exact hr'
  have hi := integrate_test (law D) c a (E ⟨_,Y⟩) (E ⟨_,X⟩) hkn w
    (fun x => L (B x)) (fun x => R (B x)) (by
      intro S _
      have hv := valid_test (k:=k) h H S (law D) c a hc _ R (restricted H T hb Y) hr X
      refine le_trans (le_of_eq ?_) hv
      apply sum_congr rfl
      intro x _
      by_cases hpass : passes (law D) a k x S
      · simp only [hpass,↓reduceIte,LinearMap.add_apply,LinearMap.sub_apply,
          LinearMap.smul_apply,smul_eq_mul]
        rfl
      · simp only [hpass,↓reduceIte]
        rfl)
  have hout : T V.mat = ∑ x, (q x * L (B x) + (1 - q x) * R (B x)) := by
    unfold V sampleChannel
    rw [restrict_sum, event_complement D,block_event,block_event,sum_add_distrib]
    simp only [map_sum,map_smul,smul_eq_mul,L,R,q,B]
  exact (show T V.mat + reward (law D) c a k w ≤ E ⟨_,X⟩ + mass q X * E ⟨_,Y⟩ by
    rw [hout]; exact hi).not_gt (by
      change E ⟨_,V⟩ - δ < T V.mat at ht
      unfold δ at ht
      linarith only [ht])

end
end Vienna20.Operational



namespace Vienna20.Operational
open Matrix Finset Filter Sampling
open scoped Matrix Kronecker Topology
noncomputable section
variable {i o d m s t : Dim} {n k : ℕ}

def magnitude (c : PairOutcome d → ℝ) := ∑ b, |c b|

theorem magnitude_nonneg (c : PairOutcome d → ℝ) : 0 ≤ magnitude c :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem payout_sum (c : PairOutcome d → ℝ) (x : Outcomes d n) (S : Finset (Fin n))
    (hk : k < n) :
    payout c S x = ((n-k:ℕ):ℝ) * ∑ b, c b *
      remainderFrequency (population n) (labelSet (population n) x b) k S := by
  have hp : (0:ℝ) < (n-k:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  unfold payout
  rw [mul_sum]
  have h (b) : (↑(n-k:ℕ):ℝ) * (c b *
      remainderFrequency (population n) (labelSet (population n) x b) k S) =
      ∑ i ∈ univ \ S, if x i = b then c b else 0 := by
    have he : (univ \ S) ∩ labelSet (population n) x b =
        (univ \ S).filter (fun i => x i = b) := by ext; simp [labelSet,population]
    rw [remainderFrequency,← sum_filter,sum_const,nsmul_eq_mul]
    simp only [population,card_univ,Fintype.card_fin] at he ⊢
    rw [he,mul_left_comm,mul_div_cancel₀ _ hp.ne',mul_comm]
  simp_rw [h]
  rw [sum_comm]
  simp

def tail (d : Dim) (n k : ℕ) (a : ℝ) :=
  (Fintype.card (PairOutcome d):ℝ) * (2 * Real.exp (-(k:ℝ) *
    (remainderFraction (population n) k * a)^2 / 4))

theorem reward_floor (D : Density d) (c : PairOutcome d → ℝ) {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1) (hk : 0 < k) (hkn : k < n)
    (X : Density (tensorDim (powerDim d n) s)) :
    ((n-k:ℕ):ℝ) * (mass (coins (law D) a k) X * (price c D.mat - 2 * a * magnitude c) -
      magnitude c * tail d n k a) ≤ reward (law D) c a k (blockLaw X) := by
  classical
  let U := population n
  let T := accepted U id univ (law D) k a
  let w := splitWeight U k (blockLaw X)
  let p := ∑ z ∈ T, w z
  let f (b : PairOutcome d) (z : Outcomes d n × Finset (Fin n)) :=
    remainderFrequency U (labelSet U z.1 b) k z.2
  let v (b) := ∑ z ∈ T, w z * f b z
  have hw (z) (_ : z ∈ T) : 0 ≤ w z :=
    div_nonneg (blockLaw_nonneg X _) (by positivity)
  have hp : 0 ≤ p := sum_nonneg hw
  have hη : 0 ≤ tail d n k a := by unfold tail; positivity
  have hc (b : PairOutcome d) : |p * law D b - v b| ≤ p * (2*a) + tail d n k a := by
    rcases hp.eq_or_lt with hz | hp'
    · have hv : v b = 0 := sum_eq_zero fun z h =>
        by rw [(sum_eq_zero_iff_of_nonneg hw).mp hz.symm z h,zero_mul]
      simpa [← hz,hv] using hη
    have ht : |v b / p - law D b| ≤ 2*a + tail d n k a / p :=
      conditional_remainder_mean U id univ (blockLaw X) (law D)
        (fun x _ => blockLaw_nonneg X x) (blockLaw_sum D X) hk
        (by simpa [U,population] using hkn) ha.le ha' b (law_nonneg D b) (law_le D b) hp'
    have hmul := mul_le_mul_of_nonneg_left ht hp'.le
    rw [← abs_of_pos hp', ← abs_mul, abs_of_pos hp', mul_sub, mul_add,
      mul_div_cancel₀ _ hp'.ne', mul_div_cancel₀ _ hp'.ne',abs_sub_comm] at hmul
    exact hmul
  have hsum : p * (price c D.mat - 2*a*magnitude c) - magnitude c * tail d n k a ≤
      ∑ b, c b * v b := by
    have hb : ∑ b, (c b * (p * law D b - v b)) ≤
        ∑ b, |c b| * (p * (2*a) + tail d n k a) := by
      apply sum_le_sum
      intro b _
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hc b) (abs_nonneg _)
    have he : price c D.mat = ∑ b, c b * law D b := rfl
    simp only [mul_sub,mul_left_comm (c _) p, sum_sub_distrib,← mul_sum,← sum_mul] at hb
    rw [he,magnitude]
    linarith only [hb]
  have he : mass (coins (law D) a k) X = p := (pass_law _ _ _).symm
  rw [he]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ ↑(n-k:ℕ))).trans_eq ?_
  change _ = ∑ z ∈ T, w z * payout c z.2 z.1
  simp_rw [payout_sum c _ _ hkn]
  simp only [v,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro b _
  dsimp [f,U]
  ring

end
end Vienna20.Operational



namespace Vienna20.Operational
open Matrix Finset Filter Sampling
open scoped Matrix Kronecker Topology
noncomputable section
variable {i o d m s t : Dim} {n k : ℕ}

variable {E : EntanglementFunctional}

theorem stage_estimate (h : MeasureLaws E) (H : DualLaws E) (f : Faithful E)
    (D : Density d) (Y Z : Density o) (hz : Separable Z.mat)
    {c : PairOutcome d → ℝ} (hc : Minorant E (price c))
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hk : 0 < k) (hkn : k < n)
    (hgap : E ⟨_,Y⟩ ≤ ((n-k:ℕ):ℝ) * (price c D.mat - 2*a*magnitude c))
    (hy : 1 ≤ E ⟨_,Y⟩) {ε : ℝ} (he : ((n-k:ℕ):ℝ) * (magnitude c * tail d n k a) ≤ ε) :
    bounded E (sampleChannel D Y Z a hkn.le) ε := by
  let q : Outcomes d n → ℝ := coins (law D) a k
  let N : ℝ := ↑(n-k:ℕ)
  let L := price c D.mat - 2*a*magnitude c
  have hp {s} (X : Density (tensorDim (powerDim d n) s)) : 0 ≤ mass q X :=
    sum_nonneg fun x _ => mul_nonneg (coins_bounds _ _ hkn.le x).1 (blockLaw_nonneg X x)
  have hr {s} (X : Density (tensorDim (powerDim d n) s)) :
      mass q X * E ⟨_,Y⟩ - ε ≤ reward (law D) c a k (blockLaw X) := by
    refine le_trans ?_ (reward_floor D c ha ha' hk hkn X)
    change mass q X * E ⟨_,Y⟩ - ε ≤ N * (mass q X * L - magnitude c * tail d n k a)
    rw [mul_sub,mul_left_comm N (mass q X)]
    exact sub_le_sub (mul_le_mul_of_nonneg_left hgap (hp X)) he
  constructor
  · intro s X
    have hu := test_budget E h H D Y Z hz c hc a hkn.le X
    have hl := hr X
    unfold q at hl
    linarith only [hu,hl]
  · intro s X hx
    let V := (sampleChannel D Z Z a hkn.le).mapDensityWithSpectators s X
    have hz' := h.zero ⟨_,Z⟩ hz
    have hx' := h.zero ⟨_,X⟩ hx
    have h0 := test_budget E h H D Z Z hz _ (price_zero h d) a hkn.le X
    have hv : E ⟨_,V⟩ ≤ 0 := by
      simpa only [hz',hx',reward,payout,mul_zero,sum_const_zero,add_zero] using h0
    refine ⟨V,f.sep hv,(replace_test q (event_bound D q (coins_bounds _ _ hkn.le)) X Y Z).trans ?_⟩
    have h1 := test_budget E h H D Z Z hz c hc a hkn.le X
    rw [hx',hz',mul_zero,add_zero] at h1
    have hr' := hr X
    have hh := mul_le_mul_of_nonneg_left hy (hp X)
    change E ⟨_,V⟩ + reward (law D) c a k (blockLaw X) ≤ 0 at h1
    linarith only [h1,h.nonneg ⟨_,V⟩,hh,hr']

def copies (u : ℝ) (n : ℕ) := ⌊u*n⌋₊

theorem count_le {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1) (n : ℕ) : copies γ n ≤ n := by
  have h : γ * (n:ℝ) ≤ n := mul_le_of_le_one_left (by positivity) hγ'.le
  exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ γ * (n:ℝ))).trans h

theorem count_tendsto {γ : ℝ} (hγ : 0 < γ) : Tendsto (copies γ) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)

theorem count_split {γ : ℝ} (hg : 0 < γ) (hg' : γ < 1) :
    ∀ᶠ n in atTop, 0 < copies γ n ∧ copies γ n < n := by
  filter_upwards [(count_tendsto hg).eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n h hn
  refine ⟨h,?_⟩
  have hh := (Nat.floor_le (by positivity : 0 ≤ γ * (n:ℝ))).trans_lt
    (mul_lt_of_lt_one_left (by positivity) hg')
  exact_mod_cast hh

theorem choose_tolerance {x y z : ℝ} (hxy : x < y) (hz : 0 ≤ z) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ x < y - 2*a*z := by
  let a := min 1 ((y-x)/(4*(z+1)))
  have ha : 0 < a := by unfold a; exact lt_min one_pos (div_pos (by linarith) (by positivity))
  have hb : a * (4*(z+1)) ≤ y - x := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨a,ha,min_le_left _ _,by nlinarith⟩

theorem choose_split {x y : ℝ} (hx : 0 < x) (h : x < y) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ x < (1-γ)*y := by
  have hy := hx.trans h
  refine ⟨(y-x)/(2*y),div_pos (by linarith) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith),?_⟩
  have he : (y-x)/(2*y)*y = (y-x)/2 := by field_simp
  linarith

theorem lower (h : MeasureLaws E) (H : DualLaws E) (f : Faithful E)
    (u v : Entangled) (r : ℝ) (hr : 0 < r) (hr' : r < E u.val / E v.val) :
    ∃ p ∈ currencyClass E, Achieves p u v r := by
  let D := u.val.2
  let V := v.val.2
  let y := r * E v.val
  have hy : 0 < y := mul_pos hr (f v)
  have hgap : y < E u.val := (lt_div_iff₀ (f v)).mp hr'
  obtain ⟨c,hc,hpr⟩ := H.support D (E u.val - y) (sub_pos.mpr hgap)
  have hc' : y < price c D.mat := by
    change E u.val - (E u.val - y) < price c D.mat at hpr
    linarith
  obtain ⟨a,ha,ha',hca⟩ := choose_tolerance hc' (magnitude_nonneg c)
  let L := price c D.mat - 2*a*magnitude c
  have hl : 0 < L := hy.trans hca
  obtain ⟨γ,hg,hg',hL⟩ := choose_split hy hca
  let Y := fun n => tensorPowerDensity V (copies r n)
  choose Z hz using fun n => reject_state (Y n)
  let K := fun n => sampleChannel D (Y n) (Z n) a (count_le hg hg' n)
  let p : Protocol := fun n => ⟨_,_,K n⟩
  refine ⟨p, (member_iff E p).mpr ?_, fun _ => ⟨rfl,rfl⟩, ?_⟩
  · let l : ℝ := Fintype.card (PairOutcome u.val.1)
    obtain ⟨κ,hκ,_,hlim,ht⟩ := sampled_tail_cutoff (h:=l) (by dsimp [l]; positivity) ha hg hg'
    have htend : Tendsto (fun n : ℕ => (n:ℝ)*κ n*(magnitude c*a)) atTop (𝓝 0) := by
      simpa using hlim.mul_const (magnitude c*a)
    have hY (n) : E ⟨_,Y n⟩ = (copies r n : ℝ) * E v.val := h.additive V _
    obtain ⟨m,hm⟩ := exists_nat_gt (1/E v.val)
    intro ε hε
    filter_upwards [count_split hg hg',ht,htend.eventually (gt_mem_nhds hε),
      (count_tendsto hr).eventually (eventually_ge_atTop m)] with n hkn ht' hn hm'
    refine stage_estimate h H f D (Y n) (Z n) (hz n) hc ha ha' hkn.1 hkn.2 ?_ ?_ ?_
    · have h₁ := Nat.floor_le (by positivity : 0 ≤ r*(n:ℝ))
      have h₂ := Nat.floor_le (by positivity : 0 ≤ γ*(n:ℝ))
      rw [hY,Nat.cast_sub hkn.2.le]
      calc
        _ ≤ r*n*E v.val := mul_le_mul_of_nonneg_right h₁ (f v).le
        _ = n*y := by unfold y; ring
        _ ≤ n*((1-γ)*L) := mul_le_mul_of_nonneg_left hL.le (by positivity)
        _ = ((n:ℝ)-γ*n)*L := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left h₂ _) hl.le
    · rw [hY, ← div_le_iff₀ (f v)]
      exact hm.le.trans (by exact_mod_cast hm')
    · have htail : tail u.val.1 n (copies γ n) a ≤ a * κ n := by
        simpa only [tail, copies, remainderFraction, population,card_univ,Fintype.card_fin,l] using ht'
      have h₁ : ((n-copies γ n:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
      have h₂ := mul_le_mul_of_nonneg_left htail (magnitude_nonneg c)
      have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ ((n-copies γ n:ℕ):ℝ))
      refine h₃.trans ?_
      calc
        _ ≤ (n:ℝ) * (magnitude c * (a * κ n)) :=
          mul_le_mul_of_nonneg_right h₁ (mul_nonneg (magnitude_nonneg c) (mul_nonneg ha.le (hκ n).le))
        _ = n*κ n*(magnitude c*a) := by ring
        _ ≤ ε := le_of_lt hn
  · have hu : Tendsto (fun n : ℕ => (Fintype.card (PairOutcome u.val.1):ℝ) /
        ((copies γ n:ℝ)*a^2)) atTop (𝓝 0) := by
      exact tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp (count_tendsto hg)).atTop_mul_const (by positivity))
    apply squeeze_zero' _ _ hu
    · exact Eventually.of_forall fun n => by
        have hh : (p n).input = powerDim u.val.1 n ∧
            (p n).output = powerDim v.val.1 ⌊r*n⌋₊ := ⟨rfl,rfl⟩
        rw [errorAt,dite_eq_left hh]
        change 0 ≤ traceDistance ((K n).mapDensity (tensorPowerDensity D n)).mat (Y n).mat
        rw [traceDistance_eq_effectDistance]
        exact le_csSup (effectDistance_bound _ _) ⟨0,zero_isEffect,by simp⟩
    · filter_upwards [count_split hg hg'] with n hkn
      have hh : (p n).input = powerDim u.val.1 n ∧
          (p n).output = powerDim v.val.1 ⌊r*n⌋₊ := ⟨rfl,rfl⟩
      rw [errorAt,dite_eq_left hh]
      exact sample_error D (Y n) (Z n) ha hkn.1 (count_le hg hg' n)

theorem operational_rates (h : MeasureLaws E) (H : DualLaws E) (f : Faithful E)
    (hs : Superadditive E) :
    RateCut Achieves (currencyClass E) (fun a => E a.val) :=
  ⟨f,converse h hs f,lower h H f⟩

end
end Vienna20.Operational


namespace Vienna20.Operational
open Matrix Finset Filter Sampling
open scoped Matrix Kronecker Topology
noncomputable section
variable {i o d m s t : Dim} {n k : ℕ}

variable {E : EntanglementFunctional}

def epi (E : EntanglementFunctional) (d : Dim) : Set ((PairOutcome d → ℝ) × ℝ) :=
  {p | ∃ X : Density d, p.1 = law X ∧ E ⟨_,X⟩ ≤ p.2}

theorem epi_convex (h : MeasureLaws E) (d : Dim) : Convex ℝ (epi E d) := by
  rintro p ⟨X,hp,hX⟩ q ⟨Y,hq,hY⟩ a b ha hb hab
  let w : Fin 2 → ℝ := ![a,b]
  let V : Fin 2 → Density d := ![X,Y]
  have hw : ∀ j, 0 ≤ w j := by intro j; fin_cases j; exact ha; exact hb
  have hs : ∑ j, w j = 1 := by rw [Fin.sum_univ_two]; exact hab
  let U := blend w hw hs V
  refine ⟨U,?_,?_⟩
  · have he : U.mat = (a:ℂ) • X.mat + (b:ℂ) • Y.mat := by
      change barycenter w V = _
      rw [barycenter,Fin.sum_univ_two]
      rfl
    change a • p.1 + b • q.1 = _
    rw [hp,hq]
    ext j
    simp only [law,he,map_add,map_smul,Pi.add_apply,Pi.smul_apply,Complex.add_re,smul_eq_mul,
      Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]
  · refine (h.convex w hw hs V U rfl).trans ?_
    rw [Fin.sum_univ_two]
    exact add_le_add (mul_le_mul_of_nonneg_left hX ha) (mul_le_mul_of_nonneg_left hY hb)

theorem below_epi (h : MeasureLaws E) (D : Density d) {δ : ℝ} (hδ : 0 < δ) :
    (law D,E ⟨_,D⟩ - δ) ∉ closure (epi E d) := by
  have := (occupied D).1
  have := (occupied D).2
  obtain ⟨K,hK,ht⟩ := traceDistance_tomography_bound (d:=d)
  obtain ⟨η,hη,hl⟩ := h.lsc D (δ/2) (by positivity)
  let r := min (δ/2) (η / (K+1))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  intro he
  obtain ⟨p,⟨X,hp,hx⟩,hd⟩ := Metric.mem_closure_iff.mp he r hr
  rw [Prod.dist_eq,max_lt_iff] at hd
  have hd' : traceDistance X.mat D.mat ≤ η := by
    refine (ht X D r hr.le ?_).trans ?_
    · intro j
      have h1 := (dist_le_pi_dist (law D) p.1 j).trans hd.1.le
      rw [hp,Real.dist_eq,abs_sub_comm] at h1
      exact h1
    · have he' := (le_div_iff₀ (by positivity : 0 < K+1)).mp
        (show r ≤ η/(K+1) from min_le_right _ _)
      nlinarith
  have hv := hd.2.trans_le (show r ≤ δ/2 from min_le_left _ _)
  rw [Real.dist_eq,abs_lt] at hv
  change -(δ/2) < E ⟨_,D⟩ - δ - p.2 ∧ _ at hv
  linarith [hl X hd']

theorem supporting_price (h : MeasureLaws E) (D : Density d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c, Minorant E (price c) ∧ E ⟨_,D⟩ - δ < price c D.mat := by
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_point_closed (epi_convex h d).closure
    isClosed_closure (below_epi h D hδ)
  let t := f (0,1)
  let g (x : PairOutcome d → ℝ) := f (x,0)
  have hs (x : PairOutcome d → ℝ) (y : ℝ) : f (x,y) = g x + y*t := by
    rw [show (x,y) = (x,0) + y • ((0,1) : (PairOutcome d → ℝ) × ℝ) by simp,
      map_add,map_smul]
    rfl
  have hE (X : Density d) : u < g (law X) + E ⟨_,X⟩ * t := by
    rw [← hs]
    exact hu _ (subset_closure ⟨X,rfl,le_rfl⟩)
  rw [hs] at hf
  have ht : 0 < t := by
    by_contra! ht
    nlinarith [hE D]
  let e (b : PairOutcome d) : PairOutcome d → ℝ := Pi.single b 1
  let c := fun b => (u - g (e b)) / t
  have hp (X : Density d) : price c X.mat = (u - g (law X)) / t := by
    have he : ∑ b, law X b • (e b,(0:ℝ)) = (law X,0) := by
      apply Prod.ext
      · simp only [Prod.fst_sum,Prod.smul_fst]
        have h1 (b) : law X b • e b = Pi.single b (law X b) := by
          ext j
          by_cases hj : j = b <;> simp [e,hj]
        simp only [h1,univ_sum_single]
      · simp only [Prod.snd_sum,Prod.smul_snd, smul_zero, sum_const_zero]
    have h2 : ∑ b, g (e b) * law X b = g (law X) := by
      replace he := congrArg f he
      simp only [map_sum,map_smul,smul_eq_mul] at he
      simpa only [g,mul_comm (law X _)] using he
    change ∑ b, ((u - g (e b)) / t) * law X b = _
    simp only [div_mul_eq_mul_div,← sum_div,sub_mul,sum_sub_distrib,← mul_sum,law_sum,mul_one,h2]
  refine ⟨c,fun X => ?_,?_⟩
  · rw [hp,div_le_iff₀ ht]
    linarith only [hE X]
  · rw [hp,lt_div_iff₀ ht]
    linarith only [hf]

end
end Vienna20.Operational



namespace Vienna20.Operational
open Matrix Finset Filter Sampling
open scoped Matrix Kronecker Topology
noncomputable section
variable {i o d m s t : Dim} {n k : ℕ}

def assemble (j : Fin n) {α : Type} (b : α) (x : {l : Fin n // l ≠ j} → α) :
    Fin n → α := (Equiv.funSplitAt j α).symm (b,x)

theorem sum_by_site (j : Fin n) {α M : Type} [Fintype α] [AddCommMonoid M]
    (f : (Fin n → α) → M) :
    ∑ x, f x = ∑ b, ∑ y, f (assemble j b y) := by
  rw [← (Equiv.funSplitAt j α).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

@[simp] theorem assemble_here (j : Fin n) {α : Type} (b : α)
    (x : {l : Fin n // l ≠ j} → α) : assemble j b x j = b := by
  simp [assemble, Equiv.funSplitAt_symm_apply]

@[simp] theorem assemble_other (j : Fin n) {α : Type} (b : α)
    (x : {l : Fin n // l ≠ j} → α) (l : {l : Fin n // l ≠ j}) : assemble j b x l = x l := by
  simp [assemble, Equiv.funSplitAt_symm_apply,l.property]

theorem sum_effect_site (D : Density d) (j : Fin n) (b : PairOutcome d)
    (u v : Wire (powerDim d n)) :
    ∑ y, wordEffect (assemble j b y) u v =
      tomographyEffect b (wordWire d n u j) (wordWire d n v j) *
        if (siteEquiv d j u).2 = (siteEquiv d j v).2 then 1 else 0 := by
  let I := {l : Fin n // l ≠ j}
  let g (l : I) (a : PairOutcome d) :=
    tomographyEffect a (wordWire d n u l) (wordWire d n v l)
  have h (y : I → PairOutcome d) :
      wordEffect (assemble j b y) u v = tomographyEffect b (wordWire d n u j)
        (wordWire d n v j) * ∏ l, g l (y l) := by
    rw [wordEffect_entry, Fintype.prod_eq_mul_prod_subtype_ne _ j,assemble_here]
    simp only [assemble_other,g]
    rfl
  simp_rw [h]
  rw [← mul_sum, ← Fintype.prod_sum g]
  congr 1
  simp only [g, ← Matrix.sum_apply,tomography_sum D,Matrix.one_apply]
  split
  · rename_i hh
    exact prod_eq_one fun l _ => ite_eq_left (congrFun hh l)
  · rename_i hh
    obtain ⟨l,hl⟩ := Function.ne_iff.mp hh
    exact prod_eq_zero (mem_univ l) (ite_eq_right hl)

theorem reduce_word (D : Density d) (X : Density (powerDim d n)) (j : Fin n) (b : PairOutcome d) :
    ∑ y, wordLaw X (assemble j b y) = law (marginal X j) b := by
  let e := siteEquiv d j
  let G := ∑ y, wordEffect (assemble j b y)
  have he (u v : Wire d × ({l : Fin n // l ≠ j} → Wire d)) :
      G (e.symm u) (e.symm v) = tomographyEffect b u.1 v.1 *
        if u.2 = v.2 then 1 else 0 := by
    unfold G
    rw [Matrix.sum_apply, sum_effect_site D]
    change tomographyEffect b (e (e.symm u)).1 (e (e.symm v)).1 *
      (if (e (e.symm u)).2 = (e (e.symm v)).2 then 1 else 0) = _
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  unfold wordLaw law
  rw [← Complex.re_sum,← trace_sum,← Matrix.sum_mul]
  congr 1
  change trace (G * X.mat) = trace (tomographyEffect b * (marginal X j).mat)
  simp only [trace,Matrix.diag,Matrix.mul_apply,marginal,discard_entry]
  rw [← e.symm.sum_comp (fun u => ∑ v, G u v * X.mat v u), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  simp_rw [← e.symm.sum_comp (fun v => G (e.symm (u,_)) v * X.mat v (e.symm (u,_)))]
  simp only [Fintype.sum_prod_type,he,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
    sum_ite_eq,mul_sum,mem_univ,↓reduceIte]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]

def baseState (X : Density (tensorDim i s)) : Density i :=
  (discard (splitWireEquiv i s)).mapDensity X

def spectator (X : Density (tensorDim i s)) : Density s where
  mat := conditionalBlock (1:Sq i) X
  positive := conditional_gram (P:=1) (by simpa using (zero_isEffect (d:=i)).2) X
  normed := block_one X

theorem base_word (X : Density (tensorDim (powerDim d n) s)) (x : Outcomes d n) :
    blockLaw X x = wordLaw (baseState X) x := by
  simp only [blockLaw,wordLaw,conditionalBlock,trace,Matrix.diag,Matrix.mul_apply,
    Matrix.of_apply,baseState,discard_entry,mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  rfl

def StrongPairs (E : EntanglementFunctional) : Prop :=
  ∀ {d s n} (X : Density (tensorDim (powerDim d n) s)),
    E ⟨_,spectator X⟩ + (∑ j : Fin n, E ⟨_,marginal (baseState X) j⟩) ≤ E ⟨_,X⟩

theorem minorants_add {E : EntanglementFunctional} (h : StrongPairs E)
    (c : Fin n → PairOutcome d → ℝ) (W : Price s)
    (hc : ∀ i, Minorant E (price (c i))) (hw : Minorant E W) :
    Valid E (fun x : Outcomes d n => W + (∑ i, c i (x i)) • total s) := by
  intro X
  have hX := h X
  by_cases hn : n = 0
  · subst n
    have he : (∑ x : Outcomes d 0, conditionalBlock (wordEffect x) X) = (spectator X).mat := by
      have ht : ∀ x : Outcomes d 0, wordEffect x = 1 := by
        intro x
        ext a b
        have hab : a = b := (wordWire d 0).injective (funext (fun i => Fin.elim0 i))
        subst b
        simp [wordEffect_entry]
      simp [ht,spectator]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_smul, add_zero,
      ← map_sum,he] at hX ⊢
    exact (hw _).trans hX
  have j : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
  let D := marginal (baseState X) j
  have hspec : (∑ x, conditionalBlock (wordEffect x) X) = (spectator X).mat := by
    have ht := (block_event (fun _ : Outcomes d n => 1) X).symm
    simp only [one_smul,eventEffect,Complex.ofReal_one,word_sum D] at ht
    exact ht
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,sum_add_distrib,
    ← map_sum,hspec]
  refine le_trans (add_le_add (hw _) ?_) hX
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro l _
  refine le_trans (le_of_eq ?_) (hc l _)
  change ∑ x : Outcomes d n, c l (x l) * blockLaw X x =
    ∑ b, c l b * law (marginal (baseState X) l) b
  simp_rw [base_word,← reduce_word D]
  rw [sum_by_site l]
  simp only [assemble_here,mul_sum]

end
end Vienna20.Operational



namespace Vienna20.Operational
open Matrix Finset Filter Sampling
open scoped Matrix Kronecker Topology
noncomputable section
variable {i o d m s t : Dim} {n k : ℕ}

def measureSite (j : Fin n) (u : Wire d) (b : PairOutcome d) : Sq (powerDim d n) :=
  fun a v =>
    if a = (siteEquiv d j).symm (u,(siteEquiv d j v).2)
    then star (tomographyColumn b (wordWire d n v j) ()) else 0

def branchMatrix (A : Sq i) (X : Density (tensorDim i s)) : Sq (tensorDim i s) :=
  fun x y =>
    let a := splitWire (d:=i) (s:=s) x
    let b := splitWire (d:=i) (s:=s) y
    let V : Sq i := fun l r => X.mat (joinWire (l,a.2)) (joinWire (r,b.2))
    (A * V * Aᴴ) a.1 b.1

theorem branch_gram (A : Sq i) (X : Density (tensorDim i s)) :
    Quantum.GramPositive (branchMatrix A X) := by
  let e := splitWireEquiv i s
  let U := Quantum.amp (Wire s) A
  let Z := X.mat.submatrix e.symm e.symm
  have hz : Quantum.GramPositive Z := reindex_gramPositive e.symm X.positive
  have he : branchMatrix A X = (U * Z * Uᴴ).submatrix e e := by
    ext x y
    have hh := Quantum.spectatorBlock_mul_amp (U * Z) Aᴴ (e x).2 (e y).2
    rw [← Quantum.amp_star,Quantum.spectatorBlock_amp_mul] at hh
    exact congrArg (fun V : Sq i => V (e x).1 (e y).1) hh.symm
  rw [he]
  exact reindex_gramPositive e (gram_conj _ hz)

theorem site_complete (D : Density d) (j : Fin n) (u : Wire d) :
    ∑ b, (measureSite j u b)ᴴ * measureSite j u b = 1 := by
  ext x y
  let e := siteEquiv d j
  have hs (b : PairOutcome d) :
      ((measureSite j u b)ᴴ * measureSite j u b) x y =
        if (e x).2 = (e y).2 then tomographyEffect b (e x).1 (e y).1 else 0 := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,measureSite,
      apply_ite star,star_zero,star_star,ite_mul,zero_mul,sum_ite_eq', mem_univ,↓reduceIte,
      Equiv.apply_eq_iff_eq,Prod.mk.injEq,true_and,mul_ite,mul_zero]
    simp [tomographyEffect,Matrix.mul_apply,e,siteEquiv,eq_comm]
  rw [Matrix.sum_apply]
  simp_rw [hs]
  by_cases h : (e x).2 = (e y).2
  · simp only [h,↓reduceIte,← Matrix.sum_apply,tomography_sum D,Matrix.one_apply]
    have ht : (e x).1 = (e y).1 ↔ x = y :=
      ⟨fun p => e.injective (Prod.ext p h),fun p => by rw [p]⟩
    simp [ht]
  · have ht : x ≠ y := fun p => h (by rw [p])
    simp [h,ht]

theorem branch_entry (A P : Sq i) (X Y : Density (tensorDim i s))
    (p : ℝ) (he : branchMatrix A X = (p:ℂ) • Y.mat) :
    conditionalBlock (Aᴴ * P * A) X = p • conditionalBlock P Y := by
  ext a b
  let V : Sq i := fun l r => X.mat (joinWire (l,a)) (joinWire (r,b))
  let U : Sq i := fun l r => Y.mat (joinWire (l,a)) (joinWire (r,b))
  have h : A * V * Aᴴ = (p:ℂ) • U := by
    ext l r
    have hv := congrArg (fun M : Sq (tensorDim i s) =>
      M (joinWire (l,a)) (joinWire (r,b))) he
    simp only [branchMatrix,split_join,Matrix.smul_apply] at hv
    exact hv
  change trace (Aᴴ * P * A * V) = p • trace (P * U)
  rw [Matrix.mul_assoc,Matrix.mul_assoc, trace_mul_comm Aᴴ,Matrix.mul_assoc,
    h,Matrix.mul_smul,trace_smul,Complex.coe_smul]

theorem site_pullback (D : Density d) (j : Fin n) (u : Wire d) (b : PairOutcome d)
    (y : {l : Fin n // l ≠ j} → PairOutcome d) :
    ∑ a, (measureSite j u b)ᴴ * wordEffect (assemble j a y) * measureSite j u b =
    wordEffect (assemble j b y) := by
  let e := siteEquiv d j
  let v (x : Wire (powerDim d n)) := e.symm (u,(e x).2)
  let m (x : Wire (powerDim d n)) := tomographyColumn b (wordWire d n x j) ()
  let R (x z : Wire (powerDim d n)) := ∏ l : {l : Fin n // l ≠ j},
    tomographyEffect (y l) (wordWire d n x l) (wordWire d n z l)
  have ht (a) (x z : Wire (powerDim d n)) :
      wordEffect (assemble j a y) x z = tomographyEffect a (e x).1 (e z).1 * R x z := by
    rw [wordEffect_entry, Fintype.prod_eq_mul_prod_subtype_ne _ j,assemble_here]
    simp only [assemble_other]
    rfl
  have hr (x z : Wire (powerDim d n)) : R (v x) (v z) = R x z := by
    apply prod_congr rfl
    intro l _
    change tomographyEffect (y l) ((e (v x)).2 l) ((e (v z)).2 l) = _
    simp only [v,Equiv.apply_symm_apply]
    rfl
  ext x z
  have hs (a : PairOutcome d) :
      ((measureSite j u b)ᴴ * wordEffect (assemble j a y) * measureSite j u b) x z =
      m x * wordEffect (assemble j a y) (v x) (v z) * star (m z) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,measureSite,apply_ite star,star_zero,
      star_star,ite_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
    rfl
  have hu (x) : (e (v x)).1 = u := by simp [v]
  rw [Matrix.sum_apply]
  simp only [hs,ht,hu,hr,← sum_mul,← mul_sum,← Matrix.sum_apply,tomography_sum D,
    Matrix.one_apply_eq,one_mul]
  rw [tomographyEffect, Matrix.mul_apply, Fintype.sum_unique,Matrix.conjTranspose_apply]
  change m x * R x z * star (m z) = m x * star (m z) * R x z
  ring

def SiteMonotone (E : EntanglementFunctional) : Prop :=
  ∀ {d s n} (X : Density (tensorDim (powerDim d n) s)) (j : Fin n) (u : Wire d)
    (p : PairOutcome d → ℝ) (Y : PairOutcome d → Density (tensorDim (powerDim d n) s)),
    (∀ b, branchMatrix (measureSite j u b) X = (p b:ℂ) • (Y b).mat) →
    ∑ b, p b * E ⟨_,Y b⟩ ≤ E ⟨_,X⟩

theorem site_feedback {E : EntanglementFunctional} (h : SiteMonotone E)
    (j : Fin n) (W : Outcomes d n → Price s)
    (hw : ∀ b, Valid E (fun x => W (Function.update x j b))) : Valid E W := by
  intro X
  let D := marginal (baseState X) j
  let u := ((occupied D).1.some,(occupied D).2.some)
  let K := measureSite j u
  let p := fun b => (trace (branchMatrix (K b) X)).re
  choose Y hY using fun b => normalize_gram (branch_gram (K b) X) X
  rw [sum_by_site j]
  refine le_trans ?_ (h X j u p Y hY)
  apply sum_le_sum
  intro b _
  have hp : 0 ≤ p b := Quantum.gram_trace_re_nonnegative (branch_gram (K b) X)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hw b (Y b)) hp)
  rw [sum_by_site j, sum_comm (s:=univ) (t:=univ) (f:=fun a y =>
    W (Function.update (assemble j a y) j b) (conditionalBlock (wordEffect (assemble j a y)) (Y b))),
    mul_sum]
  apply sum_congr rfl
  intro y _
  have he (a : PairOutcome d) : Function.update (assemble j a y) j b = assemble j b y := by
    funext l
    by_cases hl : l = j
    · subst l; simp
    · simp [hl,assemble,Equiv.funSplitAt_symm_apply]
  simp_rw [he]
  rw [← map_sum, ← smul_eq_mul, ← map_smul, ← site_pullback D j u b y]
  apply congrArg (W (assemble j b y))
  rw [smul_sum]
  have hs (A : PairOutcome d → Sq (powerDim d n)) :
      conditionalBlock (∑ i, A i) X = ∑ i, conditionalBlock (A i) X := by
    ext a b
    simp only [conditionalBlock, Matrix.sum_mul, trace_sum,Matrix.sum_apply]
  rw [hs]
  exact sum_congr rfl fun _ _ => branch_entry _ _ _ _ _ (hY b)

end
end Vienna20.Operational



namespace Vienna20.Operational
open Matrix Finset Filter Sampling
open scoped Matrix Kronecker Topology
noncomputable section
variable {i o d m s t : Dim} {n k : ℕ}

structure AdditiveMeasure (E : EntanglementFunctional) : Prop extends MeasureLaws E where
  subadditive : ∀ {d s} (Y : Density d) (V : Density s),
    E ⟨_,productDensity Y V⟩ ≤ E ⟨_,Y⟩ + E ⟨_,V⟩
  strong : StrongPairs E
  oneSite : SiteMonotone E

variable {E F : EntanglementFunctional}

theorem AdditiveMeasure.dual (h : AdditiveMeasure E) : DualLaws E where
  support := supporting_price h.toMeasureLaws
  product := h.subadditive
  sum := minorants_add h.strong
  feedback := site_feedback h.oneSite

theorem AdditiveMeasure.pairs (h : AdditiveMeasure E) : Superadditive E := by
  intro d n X
  let i := powerDim d n
  let e := trivial i
  let V := X.permute e
  have hb : baseState V = X := by
    apply Density.ext_mat
    ext a b
    rw [baseState,discard_entry]
    let _ : Unique (Wire (1,1)) := ⟨⟨(0,0)⟩,fun _ => Prod.ext (Fin.eq_zero _) (Fin.eq_zero _)⟩
    rw [Fintype.sum_unique]
    change X.mat (splitWire (d:=i) (s:=(1,1)) (joinWire (a,default))).1
      (splitWire (d:=i) (s:=(1,1)) (joinWire (b,default))).1 = _
    rw [split_join,split_join]
  have hl : LocalPermutation e := ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  have ht := h.strong V
  rw [hb] at ht
  exact (le_add_of_nonneg_left (h.nonneg ⟨_,spectator V⟩)).trans
    (ht.trans (h.localMono _ (permute_LOCC e hl) X))

def interpolate (E F : EntanglementFunctional) (t : ℝ) : EntanglementFunctional :=
  fun X => (1-t) * E X + t * F X

theorem interpolate_faithful (hf : Faithful E) (h : MeasureLaws F)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) : Faithful (interpolate E F t) :=
  fun X => add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') (hf X))
    (mul_nonneg ht (h.nonneg X.val))

theorem interpolate_measure (h : AdditiveMeasure E) (g : AdditiveMeasure F)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) : AdditiveMeasure (interpolate E F t) := by
  have hs := (sub_pos.mpr ht').le
  have combine {a b c d : ℝ} (ha : a ≤ b) (hc : c ≤ d) :
      (1-t)*a + t*c ≤ (1-t)*b + t*d :=
    add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hc ht)
  refine {
    nonneg := fun x => add_nonneg (mul_nonneg hs (h.nonneg x)) (mul_nonneg ht (g.nonneg x))
    zero := fun x hx => by simp [interpolate,h.zero x hx,g.zero x hx]
    localMono := fun K hk X => combine (h.localMono K hk X) (g.localMono K hk X)
    completeMono := fun K hk s X => sub_nonpos.mpr
      (combine (sub_nonpos.mp (h.completeMono K hk s X)) (sub_nonpos.mp (g.completeMono K hk s X)))
    convex := ?_
    additive := ?_
    lsc := ?_
    subadditive := ?_
    strong := ?_
    oneSite := ?_ }
  · intro d k w hw hu X Y hy
    have hb := combine (h.convex w hw hu X Y hy) (g.convex w hw hu X Y hy)
    refine hb.trans_eq ?_
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold interpolate
    ring
  · intro d X n
    rw [interpolate,h.additive,g.additive,interpolate]
    ring
  · intro d Y δ hd
    obtain ⟨a,ha,he⟩ := h.lsc Y δ hd
    obtain ⟨b,hb,hf⟩ := g.lsc Y δ hd
    refine ⟨min a b,lt_min ha hb,fun X hx => ?_⟩
    obtain ⟨hu,hv⟩ := le_min_iff.mp hx
    unfold interpolate
    linarith only [combine (he X hu) (hf X hv)]
  · intro d s Y V
    unfold interpolate
    linarith only [combine (h.subadditive Y V) (g.subadditive Y V)]
  · intro d s n X
    have hh := combine (h.strong X) (g.strong X)
    simp only [interpolate,sum_add_distrib,← mul_sum]
    linarith only [hh]
  · intro d s n X j u p Y hv
    have hh := combine (h.oneSite X j u p Y hv) (g.oneSite X j u p Y hv)
    refine le_trans (le_of_eq ?_) hh
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    unfold interpolate
    ring

def ClassFormula (E F : EntanglementFunctional) (C : ℝ → Set Protocol) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t < 1 →
    Eligible (C t) ∧ Reversible Achieves (C t) ∧
    ∀ a b : Entangled, rate Achieves (C t) a b =
      ((1-t) * E a.val + t * F a.val) / ((1-t) * E b.val + t * F b.val)

def Separation (C : ℝ → Set Protocol) : Prop :=
  ∀ S : Set Protocol, S ⊆ C 0 → S ⊆ C (1 / ((2 : ℕ) : ℝ)) →
    ∃ a b : Entangled, rate Achieves S a b * rate Achieves S b a ≤ 1 / ((2 : ℕ) : ℝ)

def NoLeastClosed : Prop := ¬∃ C, IsLeastReversible Achieves Eligible C

def NoLeast : Prop := ¬∃ C, IsLeastReversible Achieves (fun _ => True) C

theorem separation_no_least {C : ℝ → Set Protocol} (h : ClassFormula E F C)
    (hs : Separation C) {R : Set Protocol → Prop} (hr : ∀ S, Eligible S → R S) :
    ¬∃ S, IsLeastReversible Achieves R S := by
  rintro ⟨S,_,rev,least⟩
  have h₀ := h 0 le_rfl zero_lt_one
  have h₁ := h (1/2) (by norm_num) (by norm_num)
  obtain ⟨a,b,hab⟩ := hs S (least _ (hr _ h₀.1) h₀.2.1) (least _ (hr _ h₁.1) h₁.2.1)
  rw [rev.2] at hab
  norm_num at hab

theorem class_formula (h : AdditiveMeasure E) (g : AdditiveMeasure F) (f : Faithful E) :
    ClassFormula E F (fun t => currencyClass (interpolate E F t)) := by
  intro t ht ht'
  have h₁ := interpolate_measure h g ht ht'
  have h₂ := interpolate_faithful f g.toMeasureLaws ht ht'
  have cut := operational_rates h₁.toMeasureLaws h₁.dual h₂ h₁.pairs
  exact ⟨currency_eligible h₁.toMeasureLaws h₂, cut.reversible, cut.eq⟩

theorem separate_classes {C : ℝ → Set Protocol} (h : ClassFormula E F C) (f : Faithful E)
    (he : E bellState.val = 1) (hf : F bellState.val = 1) (hp : F tilesState.val = 0) :
    Separation C := by
  intro S hs ht
  change S ⊆ C (1/2) at ht
  refine ⟨tilesState,bellState,?_⟩
  change rate Achieves S tilesState bellState * rate Achieves S bellState tilesState ≤ (1/2:ℝ)
  have h₀ := h 0 le_rfl zero_lt_one
  have h₁ := h (1/2) (by norm_num) (by norm_num)
  refine (roundtrip_le_of_subsets hs ht h₀.2.1 h₁.2.1 _ _).trans ?_
  rw [h₁.2.2,h₀.2.2,he,hf,hp]
  have hpos := f tilesState
  field_simp
  norm_num

def FamilyTheorem (E F : EntanglementFunctional) : Prop :=
  (∃ C : ℝ → Set Protocol, ClassFormula E F C ∧ Separation C) ∧
    NoLeast ∧ NoLeastUniform ∧ NoLeastClosed

theorem family_theorem (h : AdditiveMeasure E) (g : AdditiveMeasure F) (f : Faithful E)
    (he : E bellState.val = 1) (hf : F bellState.val = 1) (hp : F tilesState.val = 0) :
    FamilyTheorem E F := by
  have hform := class_formula h g f
  have hsep := separate_classes hform f he hf hp
  exact ⟨⟨_,hform,hsep⟩,separation_no_least hform hsep (fun _ _ => True.intro),
    separation_no_least hform hsep (fun _ H => H.uniform),
    separation_no_least hform hsep (fun _ H => H)⟩

end
end Vienna20.Operational
