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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section


/-! A finite-dimensional quantum-channel layer. Positive matrices are
represented by Gram factors, and complete positivity quantifies over
every finite spectator index type. -/
namespace Vienna20.Quantum
open scoped BigOperators Matrix Kronecker
open Matrix

variable {I J S Q : Type*}

/-- Gram form of finite-dimensional positive semidefiniteness. -/
def GramPositive (X : Matrix I I ℂ) : Prop :=
  ∃ (r : ℕ) (Y : Matrix I (Fin r) ℂ), X = Y * Yᴴ

def krausMap [Fintype I] [Fintype Q] (K : Q → Matrix J I ℂ) (X : Matrix I I ℂ) :
    Matrix J J ℂ :=
  ∑ q, K q * X * (K q)ᴴ

def amp (S : Type*) [DecidableEq S] (A : Matrix J I ℂ) :
    Matrix (J × S) (I × S) ℂ :=
  A ⊗ₖ (1 : Matrix S S ℂ)

theorem amp_star [DecidableEq S] (A : Matrix J I ℂ) :
    (amp S A)ᴴ = amp S Aᴴ := by
  ext ⟨i,s⟩ ⟨j,t⟩
  simp only [amp, conjTranspose_apply, kronecker_apply]
  by_cases h : s = t
  · subst t
    simp
  · simp [h, Ne.symm h]

theorem amp_mul {H : Type*} [Fintype I] [Fintype S] [DecidableEq S]
    (A : Matrix J I ℂ) (B : Matrix I H ℂ) :
    amp S A * amp S B = amp S (A * B) := by
  unfold amp
  rw [← mul_kronecker_mul, one_mul]

theorem amp_sum [Fintype Q] [DecidableEq S] (K : Q → Matrix J I ℂ) :
    (∑ q, amp S (K q)) = amp S (∑ q, K q) := by
  ext ⟨j,s⟩ ⟨i,t⟩
  simp only [amp, Matrix.sum_apply, kronecker_apply, Finset.sum_mul]

theorem amp_one [DecidableEq I] [DecidableEq S] :
    amp S (1 : Matrix I I ℂ) = 1 := one_kronecker_one

theorem krausMap_linear_add [Fintype I] [Fintype Q] (K : Q → Matrix J I ℂ)
    (X Y : Matrix I I ℂ) : krausMap K (X + Y) = krausMap K X + krausMap K Y := by
  simp only [krausMap, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem krausMap_linear_smul [Fintype I] [Fintype Q] (K : Q → Matrix J I ℂ)
    (c : ℂ) (X : Matrix I I ℂ) : krausMap K (c • X) = c • krausMap K X := by
  simp only [krausMap, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem krausMap_gramPositive [Fintype I] [Fintype Q] (K : Q → Matrix J I ℂ)
    {X : Matrix I I ℂ} (hX : GramPositive X) : GramPositive (krausMap K X) := by
  classical
  obtain ⟨r, Y, rfl⟩ := hX
  let e := Fintype.equivFin (Q × Fin r)
  let Z : Matrix J (Fin (Fintype.card (Q × Fin r))) ℂ :=
    fun j k => (K (e.symm k).1 * Y) j (e.symm k).2
  refine ⟨_, Z, ?_⟩
  have h (q : Q) : K q * (Y * Yᴴ) * (K q)ᴴ = (K q * Y) * (K q * Y)ᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [krausMap, h]
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  change (∑ q, ∑ k : Fin r, (K q * Y) a k * star ((K q * Y) b k)) =
    (∑ k, (K (e.symm k).1 * Y) a (e.symm k).2 *
      star ((K (e.symm k).1 * Y) b (e.symm k).2))
  let f : Q × Fin r → ℂ :=
    fun q => (K q.1 * Y) a q.2 * star ((K q.1 * Y) b q.2)
  change (∑ q, ∑ k : Fin r, f (q,k)) = (∑ k, f (e.symm k))
  rw [← Fintype.sum_prod_type f]
  exact (e.symm.sum_comp f).symm

theorem krausMap_trace_preserving [Fintype I] [Fintype J] [Fintype Q] [DecidableEq I]
    (K : Q → Matrix J I ℂ) (hK : (∑ q, (K q)ᴴ * K q) = 1)
    (X : Matrix I I ℂ) : trace (krausMap K X) = trace X := by
  simp only [krausMap, trace_sum]
  calc
    (∑ q, trace (K q * X * (K q)ᴴ)) = ∑ q, trace ((K q)ᴴ * K q * X) :=
      Finset.sum_congr rfl fun q _ => trace_mul_cycle _ _ _
    _ = trace X := by rw [← trace_sum, ← Matrix.sum_mul, hK, one_mul]

theorem amp_complete [Fintype I] [Fintype J] [Fintype S] [Fintype Q]
    [DecidableEq I] [DecidableEq S]
    (K : Q → Matrix J I ℂ) (hK : (∑ q, (K q)ᴴ * K q) = 1) :
    (∑ q, (amp S (K q))ᴴ * amp S (K q)) = 1 := by
  simp_rw [amp_star, amp_mul]
  rw [amp_sum, hK, amp_one]

/-- A normalized finite Kraus operation is trace preserving and positive
in Gram form on any finite joint input, including non-product inputs. -/
theorem normalized_kraus_amplification [Fintype I] [Fintype J] [Fintype S] [Fintype Q]
    [DecidableEq I] [DecidableEq S]
    (K : Q → Matrix J I ℂ) (hK : (∑ q, (K q)ᴴ * K q) = 1)
    (X : Matrix (I × S) (I × S) ℂ) :
    trace (krausMap (fun q => amp S (K q)) X) = trace X ∧
    (GramPositive X → GramPositive (krausMap (fun q => amp S (K q)) X)) :=
  ⟨krausMap_trace_preserving _ (amp_complete K hK) X, krausMap_gramPositive _⟩

/-- A fixed off- or on-diagonal spectator block of a joint operator. -/
def spectatorBlock {L R : Type*} (X : Matrix (L × S) (R × S) ℂ) (s t : S) :
    Matrix L R ℂ := fun i j => X (i,s) (j,t)

theorem spectatorBlock_amp_mul {L R : Type*} [Fintype I] [Fintype S] [DecidableEq S]
    (K : Matrix L I ℂ) (X : Matrix (I × S) (R × S) ℂ) (s t : S) :
    spectatorBlock (amp S K * X) s t = K * spectatorBlock X s t := by
  ext i j
  simp only [spectatorBlock, Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp [amp, Matrix.one_apply, mul_ite, ite_mul, eq_comm (a := s)]

theorem spectatorBlock_mul_amp {L R : Type*} [Fintype I] [Fintype S] [DecidableEq S]
    (X : Matrix (L × S) (I × S) ℂ) (K : Matrix I R ℂ) (s t : S) :
    spectatorBlock (X * amp S K) s t = spectatorBlock X s t * K := by
  ext i j
  simp only [spectatorBlock, Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp [amp, Matrix.one_apply, mul_ite]

theorem spectatorBlock_krausMap [Fintype I] [Fintype S] [Fintype Q] [DecidableEq S]
    (K : Q → Matrix J I ℂ) (X : Matrix (I × S) (I × S) ℂ) (s t : S) :
    spectatorBlock (krausMap (fun q => amp S (K q)) X) s t =
      krausMap K (spectatorBlock X s t) := by
  simp only [krausMap]
  have h (q : Q) :
      spectatorBlock (amp S (K q) * X * (amp S (K q))ᴴ) s t =
      K q * spectatorBlock X s t * (K q)ᴴ := by
    rw [amp_star, spectatorBlock_mul_amp, spectatorBlock_amp_mul]
  ext a b
  simp only [spectatorBlock, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro q _
  exact congrFun (congrFun (h q) a) b

/-- Trace out the processed system; the spectator marginal remains unchanged
under the full normalized local operation, even for entangled joint inputs. -/
theorem spectator_marginal_unchanged [Fintype I] [Fintype J] [Fintype S] [Fintype Q]
    [DecidableEq I] [DecidableEq S]
    (K : Q → Matrix J I ℂ) (hK : (∑ q, (K q)ᴴ * K q) = 1)
    (X : Matrix (I × S) (I × S) ℂ) (s t : S) :
    trace (spectatorBlock (krausMap (fun q => amp S (K q)) X) s t) =
      trace (spectatorBlock X s t) := by
  rw [spectatorBlock_krausMap, krausMap_trace_preserving K hK]

end Vienna20.Quantum
