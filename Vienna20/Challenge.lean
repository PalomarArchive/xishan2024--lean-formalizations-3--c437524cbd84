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
@[expose] public section
namespace Vienna20
variable {State Protocol : Type*}
/-- Include the zero-rate baseline even when no positive rate is attainable. -/
def rateSet (Achieves : Protocol → State → State → ℝ → Prop)
    (C : Set Protocol) (a b : State) : Set ℝ :=
  { r | r = 0 ∨ (0 < r ∧ ∃ p ∈ C, Achieves p a b r) }
noncomputable def rate (Achieves : Protocol → State → State → ℝ → Prop)
    (C : Set Protocol) (a b : State) : ℝ :=
  sSup (rateSet Achieves C a b)
/-- Only well-defined, finite rate suprema count in the reversible class. -/
def Reversible (A : Protocol → State → State → ℝ → Prop) (C : Set Protocol) : Prop :=
  (∀ a b, BddAbove (rateSet A C a b)) ∧
  (∀ a b, rate A C a b * rate A C b a = 1)
def IsLeastReversible (A : Protocol → State → State → ℝ → Prop)
    (Eligible : Set Protocol → Prop) (C : Set Protocol) : Prop :=
  Eligible C ∧ Reversible A C ∧ ∀ D, Eligible D → Reversible A D → C ⊆ D
end Vienna20
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
namespace Vienna20.Tiles
def V : Fin 5 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![1, -1, 0], ![0, 0, 1], ![0, 1, -1], ![1, 1, 1]]
def perm : Fin 5 → Fin 5 := ![1, 2, 3, 0, 4]
def det3 {R : Type*} [CommRing R] (a b c : Fin 3 → R) : R :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
    a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)
def dot3 {R : Type*} [CommRing R] (a b : Fin 3 → R) : R :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2
theorem every_three_det_nonzero :
    ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → det3 (V i) (V j) (V k) ≠ 0 := by
  decide
theorem perm_injective : Function.Injective perm := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide
def pairing (i : Fin 5) (x : Fin 3 → ℂ) : ℂ :=
  dot3 (fun l => (V i l : ℂ)) x
/-- A nonzero determinant and three vanishing row pairings force x = 0. -/
theorem cramer_zero {R : Type*} [Field R] (a b c x : Fin 3 → R)
    (hd : det3 a b c ≠ 0) (ha : dot3 a x = 0)
    (hb : dot3 b x = 0) (hc : dot3 c x = 0) : x = 0 := by
  funext i
  change x i = 0
  apply (mul_eq_zero.mp (show det3 a b c * x i = 0 from ?_)).resolve_left hd
  have h₀ : det3 a b c * x 0 =
      (b 1 * c 2 - b 2 * c 1) * dot3 a x +
      (a 2 * c 1 - a 1 * c 2) * dot3 b x +
      (a 1 * b 2 - a 2 * b 1) * dot3 c x := by
    unfold det3 dot3; ring
  have h₁ : det3 a b c * x 1 =
      (b 2 * c 0 - b 0 * c 2) * dot3 a x +
      (a 0 * c 2 - a 2 * c 0) * dot3 b x +
      (a 2 * b 0 - a 0 * b 2) * dot3 c x := by
    unfold det3 dot3; ring
  have h₂ : det3 a b c * x 2 =
      (b 0 * c 1 - b 1 * c 0) * dot3 a x +
      (a 1 * c 0 - a 0 * c 1) * dot3 b x +
      (a 0 * b 1 - a 1 * b 0) * dot3 c x := by
    unfold det3 dot3; ring
  fin_cases i
  · simpa [ha, hb, hc] using h₀
  · simpa [ha, hb, hc] using h₁
  · simpa [ha, hb, hc] using h₂
theorem annihilator_card_le_two (x : Fin 3 → ℂ) (hx : x ≠ 0)
    (f : Fin 5 → Fin 5) (hf : Function.Injective f) :
    ((Finset.univ : Finset (Fin 5)).filter (fun i => pairing (f i) x = 0)).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp h
  have hInt := every_three_det_nonzero (f i) (f j) (f k)
    (fun q => hij (hf q)) (fun q => hik (hf q)) (fun q => hjk (hf q))
  have hComplex : det3 (fun l => (V (f i) l : ℂ))
      (fun l => (V (f j) l : ℂ)) (fun l => (V (f k) l : ℂ)) ≠ 0 := by
    unfold det3 at *
    dsimp only
    exact_mod_cast hInt
  exact hx (cramer_zero _ _ _ _ hComplex (Finset.mem_filter.mp hi).2
    (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2)
/-- No nonzero product vector is orthogonal to all five Tiles directions.
All listed coordinates are real, so pairing is the usual bra-ket pairing
with the listed vector in the bra. Unit normalization does not change zero. -/
theorem tiles_unextendible (x y : Fin 3 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ i : Fin 5, pairing i x * pairing (perm i) y ≠ 0 := by
  classical
  by_contra! h
  let A := (Finset.univ : Finset (Fin 5)).filter (fun i => pairing i x = 0)
  let B := (Finset.univ : Finset (Fin 5)).filter (fun i => pairing (perm i) y = 0)
  have hA : A.card ≤ 2 := annihilator_card_le_two x hx id (fun _ _ q => q)
  have hB : B.card ≤ 2 := annihilator_card_le_two y hy perm perm_injective
  have hh : (Finset.univ : Finset (Fin 5)) ⊆ A ∪ B := by
    intro i hi
    rcases (@mul_eq_zero ℂ _ (@IsDomain.to_noZeroDivisors ℂ Complex.instSemiring (@Field.isDomain ℂ Complex.instField)) _ _).mp (h i) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩)
  have hfive : 5 ≤ (A ∪ B).card := by
    simpa using Finset.card_le_card hh
  have hsum := Finset.card_union_le A B
  exact (Nat.not_succ_le_self 4) (hfive.trans (hsum.trans (Nat.add_le_add hA hB)))
end Vienna20.Tiles
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
namespace Vienna20.Tiles
abbrev Ix := Fin 3 × Fin 3
def w (i : Fin 5) (k : Ix) : ℤ := V i k.1 * V (perm i) k.2
def sum9 (f : Ix → ℤ) : ℤ :=
  f (0,0) + f (0,1) + f (0,2) + f (1,0) + f (1,1) + f (1,2) +
    f (2,0) + f (2,1) + f (2,2)
def scale (i : Fin 5) : ℤ := ![9, 9, 9, 9, 2] i
def Q (a b : Ix) : ℤ :=
  (if a = b then 18 else 0) -
    (scale 0 * w 0 a * w 0 b + scale 1 * w 1 a * w 1 b +
      scale 2 * w 2 a * w 2 b + scale 3 * w 3 a * w 3 b + scale 4 * w 4 a * w 4 b)
theorem Q_symmetric : ∀ a b, Q a b = Q b a := by decide
/-- Q/72 = (Q/36)ᵀ · (Q/36), giving the exact Gram certificate for positivity. -/
theorem Q_gram : ∀ a b, sum9 (fun k => Q k a * Q k b) = 18 * Q a b := by decide
theorem Q_trace : sum9 (fun a => Q a a) = 72 := by decide
/-- The (scaled) state annihilates each of the five product directions. -/
theorem Q_kills_tiles : ∀ a i, sum9 (fun b => Q a b * w i b) = 0 := by decide
end Vienna20.Tiles
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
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
end Vienna20.Quantum
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
namespace Vienna20.Quantum
open scoped BigOperators Matrix Kronecker
open Matrix
variable {I J S O A B : Type*}
theorem sum_prod_type_explicit {X Y R : Type*} [Fintype X] [Fintype Y] [AddCommMonoid R]
    (f : X × Y → R) : (∑ xy, f xy) = ∑ x, ∑ y, f (x,y) :=
  Fintype.sum_prod_type f
end Vienna20.Quantum
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
namespace Vienna20.Quantum
open scoped BigOperators Matrix Kronecker
open Matrix Finset
variable {I : Type*} [DecidableEq I]
def basisColumn (i : I) : Matrix I Unit ℂ := fun x _ => if x=i then 1 else 0
end Vienna20.Quantum
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
namespace Vienna20.Tiles
open Matrix Finset
open scoped BigOperators Matrix
open Vienna20.Quantum
theorem sum_ix {R : Type*} [AddCommMonoid R] (f : Ix → R) :
    ∑ k : Ix, f k =
      f (0,0) + f (0,1) + f (0,2) + f (1,0) + f (1,1) + f (1,2) +
        f (2,0) + f (2,1) + f (2,2) := by
  rw [sum_prod_type_explicit]
  simp [Fin.sum_univ_succ, add_assoc]
theorem Q_gram_sum (a b : Ix) : ∑ k : Ix, Q k a * Q k b = 18 * Q a b := by
  simpa [sum_ix, sum9] using Q_gram a b
noncomputable def tilesDensity : Matrix Ix Ix ℂ := fun a b => (Q a b : ℂ) / 72
theorem tilesDensity_trace : trace tilesDensity = 1 := by
  have hs : (∑ a : Ix, Q a a) = 72 := by simpa [sum_ix, sum9] using Q_trace
  have hi : (∑ a : Ix, (Q a a : ℂ)) = 72 := by exact_mod_cast hs
  unfold trace Matrix.diag tilesDensity
  rw [← sum_div, hi]
  norm_num
theorem tilesDensity_gram : GramPositive tilesDensity := by
  let e : Ix ≃ Fin 9 := finProdFinEquiv
  let H : Matrix Ix (Fin 9) ℂ := fun a k => (Q a (e.symm k) : ℂ) / 36
  refine ⟨9,H,?_⟩
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  dsimp only [H]
  have hr (k : Fin 9) : star ((Q b (e.symm k) : ℂ) / 36) = (Q b (e.symm k) : ℂ) / 36 := by
    simp
  simp only [hr]
  rw [← e.sum_comp (fun k : Fin 9 => ((Q a (e.symm k) : ℂ) / 36) * ((Q b (e.symm k) : ℂ) / 36))]
  simp only [Equiv.symm_apply_apply, div_mul_div_comm]
  rw [← sum_div]
  have hq : (∑ k : Ix, (Q a k : ℂ) * (Q b k : ℂ)) = 18 * (Q a b : ℂ) := by
    have h := Q_gram_sum a b
    simp_rw [Q_symmetric a, Q_symmetric b]
    exact_mod_cast h
  rw [hq, tilesDensity]
  ring
def tilesColumn (i : Fin 5) : Matrix Ix Unit ℂ := fun k _ => (w i k : ℂ)
theorem tilesDensity_kills (i : Fin 5) : tilesDensity * tilesColumn i = 0 := by
  ext a u
  have hs : (∑ b : Ix, Q a b * w i b) = 0 := by simpa [sum_ix, sum9] using Q_kills_tiles a i
  have hi : (∑ b : Ix, (Q a b : ℂ) * (w i b : ℂ)) = 0 := by exact_mod_cast hs
  simp only [Matrix.mul_apply, tilesDensity, tilesColumn, div_mul_eq_mul_div, Matrix.zero_apply]
  rw [← sum_div, hi, zero_div]
/-- A finite conic sum of rank-one projectors onto product vectors.
The nonnegative convex weights may be absorbed into the columns. -/
def ProductGram (X : Matrix Ix Ix ℂ) : Prop :=
  ∃ r : ℕ, ∃ A B : Fin r → Fin 3 → ℂ,
    let Y : Matrix Ix (Fin r) ℂ := fun k j => A j k.1 * B j k.2
    X = Y *
      Yᴴ
theorem gram_kernel {D E : Type*} [Fintype D] [Fintype E]
    (M : Matrix D E ℂ) (v : Matrix D Unit ℂ) (h : M * Mᴴ * v = 0) :
    Mᴴ * v = 0 := by
  let z := Mᴴ * v
  have hz : zᴴ * z = 0 := by
    unfold z
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc M Mᴴ v, h, Matrix.mul_zero]
  have hc : ∑ i : E, Complex.normSq (z i ()) = 0 := by
    have hp := congrArg (fun M : Matrix Unit Unit ℂ => (M () ()).re) hz
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Matrix.zero_apply, Complex.zero_re] at hp
    have he (x : ℂ) : (x * star x).re = Complex.normSq x := by
      change (x * (starRingEnd ℂ) x).re = _
      rw [Complex.mul_conj, Complex.ofReal_re]
    simpa only [mul_comm (star _), he] using hp
  ext i u
  have hi := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ (univ : Finset E)) =>
    Complex.normSq_nonneg (z i ()))).mp hc i (mem_univ i)
  cases u
  exact Complex.normSq_eq_zero.mp hi
theorem tilesColumn_product_pairing (i : Fin 5) (a b : Fin 3 → ℂ) :
    ∑ k : Ix, ((w i k : ℂ) * (a k.1 * b k.2)) = pairing i a * pairing (perm i) b := by
  rw [sum_prod_type_explicit]
  simp only [w, Int.cast_mul, pairing, dot3]
  simp [Fin.sum_univ_succ]
  ring
theorem tilesDensity_not_productGram : ¬ ProductGram tilesDensity := by
  rintro ⟨r,A,B,h⟩
  let Y : Matrix Ix (Fin r) ℂ := fun k j => A j k.1 * B j k.2
  have he : tilesDensity = Y * Yᴴ := h
  have hk (i : Fin 5) : Yᴴ * tilesColumn i = 0 :=
    gram_kernel Y (tilesColumn i) (he ▸ tilesDensity_kills i)
  have hh (i : Fin 5) (j : Fin r) :
      pairing i (A j) * pairing (perm i) (B j) = 0 := by
    rw [← tilesColumn_product_pairing]
    have hj := congrArg (fun M : Matrix (Fin r) Unit ℂ => star (M j ())) (hk i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hj
    simpa only [Matrix.zero_apply,
      star_zero, star_sum, StarMul.star_mul, star_star, tilesColumn, Y, star_intCast] using hj
  have hy : Y = 0 := by
    ext ⟨i,k⟩ j
    by_cases ha : A j = 0
    · simp [Y, ha]
    · by_cases hb : B j = 0
      · simp [Y,hb]
      · obtain ⟨m,hm⟩ := tiles_unextendible (A j) (B j) ha hb
        exact False.elim (hm (hh m j))
  rw [hy, Matrix.zero_mul] at he
  have hz := congrArg Matrix.trace he
  rw [tilesDensity_trace, Matrix.trace_zero] at hz
  exact one_ne_zero hz
end Vienna20.Tiles
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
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
unitary-dual form. `TraceDistance` proves contractivity for density operators. -/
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
/-- There is no least reversible class under inclusion among the classes
whose protocols are uniformly asymptotically non-entangling in trace distance. -/
def NoLeastUniform : Prop :=
  ¬ ∃ C : Set Protocol, IsLeastReversible Achieves
    (fun C => ∀ p ∈ C, UniformlyNonEntangling p) C
end Vienna20.Operational
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
namespace Vienna20.Operational
open scoped BigOperators Matrix
open Matrix
noncomputable def tilesState : Entangled :=
  ⟨⟨(3,3), ⟨Tiles.tilesDensity, Tiles.tilesDensity_gram, Tiles.tilesDensity_trace⟩⟩,
    Tiles.tilesDensity_not_productGram⟩
def splitWireEquiv (d s : Dim) : Wire (tensorDim d s) ≃ Wire d × Wire s where
  toFun := splitWire
  invFun := joinWire
  left_inv a := by
    rcases a with ⟨a,b⟩
    exact Prod.ext (finProdFinEquiv.apply_symm_apply a) (finProdFinEquiv.apply_symm_apply b)
  right_inv a := by
    rcases a with ⟨⟨a,b⟩,⟨c,d'⟩⟩
    simp [splitWire,joinWire]
/-- Exact verification that the operational block definition is the
usual Kraus channel tensored with the identity, on every matrix entry. -/
theorem Channel.withSpectators_kraus {i o s : Dim} (L : Channel i o)
    {r : ℕ} (K : Fin r → Matrix (Wire o) (Wire i) ℂ)
    (hK : ∀ X, L.action X = Quantum.krausMap K X)
    (X : Sq (tensorDim i s)) (a b : Wire (tensorDim o s)) :
    L.withSpectators s X a b =
      Quantum.krausMap (fun j => Quantum.amp (Wire s) (K j))
        (fun a b : Wire i × Wire s => X (joinWire a) (joinWire b))
        (splitWire a) (splitWire b) := by
  have h := Quantum.spectatorBlock_krausMap K
    (fun a b : Wire i × Wire s => X (joinWire a) (joinWire b))
    (splitWire (d:=o) (s:=s) a).2 (splitWire (d:=o) (s:=s) b).2
  have hi := congrArg (fun M : Sq o =>
    M (splitWire (d:=o) (s:=s) a).1 (splitWire (d:=o) (s:=s) b).1) h.symm
  rw [← hK] at hi
  exact hi
end Vienna20.Operational
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
namespace Vienna20.Operational
open scoped BigOperators Matrix
open Matrix Filter
theorem reindex_gramPositive {I J : Type*} (e : I ≃ J) {X : Matrix J J ℂ}
    (h : Quantum.GramPositive X) : Quantum.GramPositive (fun i j => X (e i) (e j) : Matrix I I ℂ) := by
  obtain ⟨r,Y,rfl⟩ := h
  refine ⟨r, (fun i k => Y (e i) k), ?_⟩
  ext i j
  rfl
theorem reindex_trace {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (X : Matrix J J ℂ) :
    trace (fun i j => X (e i) (e j) : Matrix I I ℂ) = trace X :=
  e.sum_comp fun j => X j j
/-- The amplified operation maps physical density matrices to density matrices
of the output and spectator, including entangled and correlated inputs. -/
noncomputable def Channel.mapDensityWithSpectators {i o : Dim} (L : Channel i o) (s : Dim)
    (X : Density (tensorDim i s)) : Density (tensorDim o s) where
  mat := L.withSpectators s X.mat
  positive := by
    obtain ⟨r,K,hn,hK⟩ := L.cptp
    let Z : Matrix (Wire i × Wire s) (Wire i × Wire s) ℂ :=
      fun a b => X.mat (joinWire a) (joinWire b)
    have hz : Quantum.GramPositive Z := reindex_gramPositive (splitWireEquiv i s).symm X.positive
    have hout := Quantum.krausMap_gramPositive (fun j => Quantum.amp (Wire s) (K j)) hz
    have h := reindex_gramPositive (splitWireEquiv o s) hout
    have he : L.withSpectators s X.mat =
        (fun a b => (Quantum.krausMap (fun j => Quantum.amp (Wire s) (K j)) Z)
          ((splitWireEquiv o s) a) ((splitWireEquiv o s) b)) := by
      ext a b
      exact L.withSpectators_kraus K hK X.mat a b
    rwa [he]
  normed := by
    obtain ⟨r,K,hn,hK⟩ := L.cptp
    let Z : Matrix (Wire i × Wire s) (Wire i × Wire s) ℂ :=
      fun a b => X.mat (joinWire a) (joinWire b)
    have he : L.withSpectators s X.mat =
        (fun a b => (Quantum.krausMap (fun j => Quantum.amp (Wire s) (K j)) Z)
          ((splitWireEquiv o s) a) ((splitWireEquiv o s) b)) := by
      ext a b
      exact L.withSpectators_kraus K hK X.mat a b
    rw [he, reindex_trace, (Quantum.normalized_kraus_amplification K hn Z).1]
    exact (reindex_trace (splitWireEquiv i s).symm X.mat).trans X.normed
abbrev EntanglementFunctional := State → ℝ
/-- Vanishing absolute gain on the entire block, uniformly over
arbitrary finite local spectators; no per-copy normalization. -/
def UniformlyNoGain (E : EntanglementFunctional) (p : Protocol) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ (s : Dim) (X : Density (tensorDim (p n).input s)),
      E ⟨_,(p n).channel.mapDensityWithSpectators s X⟩ - E ⟨_,X⟩ ≤ ε
/-- The operational class C(E), defined by the two uniform
epsilon limits. -/
def currencyClass (E : EntanglementFunctional) : Set Protocol :=
  {p | UniformlyNoGain E p ∧ UniformlyNonEntangling p}
end Vienna20.Operational
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
namespace Vienna20.Operational
open scoped BigOperators Matrix
open Matrix Finset
noncomputable def bellAmplitude : ℂ := (Real.sqrt (1/2 : ℝ) : ℝ)
noncomputable def bellColumn : Matrix (Wire (2,2)) (Fin 1) ℂ :=
  fun a _ => if a.1 = a.2 then bellAmplitude else 0
noncomputable def bellMatrix : Sq (2,2) := bellColumn * bellColumnᴴ
theorem bell_amplitude_sq : bellAmplitude * star bellAmplitude = 1/2 := by
  change (Real.sqrt (1/2 : ℝ) : ℂ) * (starRingEnd ℂ) (Real.sqrt (1/2 : ℝ) : ℂ) = _
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  norm_num
theorem bellMatrix_trace : trace bellMatrix = 1 := by
  unfold trace Matrix.diag bellMatrix
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_unique,
    Fintype.sum_prod_type]
  simp [bellColumn]
  change 2 * (bellAmplitude * star bellAmplitude) = 1
  rw [bell_amplitude_sq]
  norm_num
theorem bellMatrix_gram : Quantum.GramPositive bellMatrix := ⟨1,bellColumn,rfl⟩
theorem basis_sandwich_one {D E : Type*} [Fintype D] [DecidableEq D]
    (Y : Matrix D E ℂ) (d : D) (j : E) :
    (Yᴴ * Quantum.basisColumn d) j () = star (Y d j) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Quantum.basisColumn, mul_ite]
theorem bellMatrix_entangled : ¬ Separable bellMatrix := by
  rintro ⟨r,A,B,h⟩
  let Y : Matrix (Wire (2,2)) (Fin r) ℂ := fun k j => A j k.1 * B j k.2
  have hY : Y * Yᴴ = bellMatrix := h.symm
  have hkernel (v : Matrix (Wire (2,2)) Unit ℂ) (h : bellColumnᴴ * v = 0) : Yᴴ * v = 0 := by
    apply Tiles.gram_kernel Y
    rw [hY, bellMatrix, Matrix.mul_assoc, h, Matrix.mul_zero]
  have hs (d : Wire (2,2)) (h : d.1 ≠ d.2) :
      bellColumnᴴ * Quantum.basisColumn d = 0 := by
    ext j u
    cases u
    simp [basis_sandwich_one, bellColumn, h]
  have hd : bellColumnᴴ * (Quantum.basisColumn ((0,0) : Wire (2,2)) - Quantum.basisColumn ((1,1) : Wire (2,2))) = 0 := by
    ext j u
    cases u
    simp [Matrix.mul_sub, Matrix.sub_apply, basis_sandwich_one, bellColumn]
  have ho (j : Fin r) : Y (0,1) j = 0 := by
    have h := congrArg (fun M : Matrix (Fin r) Unit ℂ => star (M j ()))
      (hkernel (Quantum.basisColumn (0,1)) (hs (0,1) (by decide)))
    simpa only [basis_sandwich_one, star_star, Matrix.zero_apply, star_zero] using h
  have hp (j : Fin r) : Y (1,0) j = 0 := by
    have h := congrArg (fun M : Matrix (Fin r) Unit ℂ => star (M j ()))
      (hkernel (Quantum.basisColumn (1,0)) (hs (1,0) (by decide)))
    simpa only [basis_sandwich_one, star_star, Matrix.zero_apply, star_zero] using h
  have hq (j : Fin r) : Y (0,0) j = Y (1,1) j := by
    have h := congrArg (fun M : Matrix (Fin r) Unit ℂ => star (M j ())) (hkernel _ hd)
    simp only [Matrix.mul_sub, Matrix.sub_apply, basis_sandwich_one, star_sub, star_star,
      Matrix.zero_apply, star_zero] at h
    exact sub_eq_zero.mp h
  have h00 (j : Fin r) : Y (0,0) j = 0 := by
    have hm : Y (0,0) j * Y (1,1) j = Y (0,1) j * Y (1,0) j := by dsimp [Y]; ring
    rw [← hq j, ho j, hp j, zero_mul, mul_eq_zero] at hm
    exact hm.elim id id
  have hz : Y = 0 := by
    ext ⟨i,j⟩ k
    fin_cases i <;> fin_cases j
    · exact h00 k
    · exact ho k
    · exact hp k
    · exact (hq k).symm.trans (h00 k)
  have htr := congrArg Matrix.trace hY
  rw [hz, Matrix.zero_mul, Matrix.trace_zero, bellMatrix_trace] at htr
  exact zero_ne_one htr
noncomputable def bellState : Entangled :=
  ⟨⟨(2,2),⟨bellMatrix,bellMatrix_gram,bellMatrix_trace⟩⟩,bellMatrix_entangled⟩
end Vienna20.Operational
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
namespace Vienna20.Operational
open scoped BigOperators Matrix
open Matrix Finset
variable {d i o m : Dim}
theorem kraus_product_complete {α β : Type*} [Fintype α] [Fintype β]
    (K : α → Matrix (Wire m) (Wire i) ℂ) (L : β → Matrix (Wire o) (Wire m) ℂ)
    (hK : (∑ a, (K a)ᴴ*K a) = 1) (hL : (∑ a, (L a)ᴴ*L a) = 1) :
    (∑ a : α × β, (L a.2 * K a.1)ᴴ * (L a.2 * K a.1)) = 1 := by
  rw [Fintype.sum_prod_type]
  have h (k : α) (l : β) :
      (L l * K k)ᴴ * (L l * K k) = (K k)ᴴ * ((L l)ᴴ * L l) * K k := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [h]
  calc
    _ = ∑ k, (K k)ᴴ * (∑ l, (L l)ᴴ * L l) * K k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.mul_sum, Matrix.sum_mul]
    _ = 1 := by rw [hL]; simpa only [Matrix.mul_one] using hK
theorem kraus_product_action {α β : Type*} [Fintype α] [Fintype β]
    (K : α → Matrix (Wire m) (Wire i) ℂ) (L : β → Matrix (Wire o) (Wire m) ℂ) (X : Sq i) :
    Quantum.krausMap L (Quantum.krausMap K X) =
      Quantum.krausMap (fun a : α × β => L a.2 * K a.1) X := by
  unfold Quantum.krausMap
  rw [Fintype.sum_prod_type, sum_comm]
  simp_rw [Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
def Channel.serial (L : Channel m o) (K : Channel i m) : Channel i o where
  action := L.action.comp K.action
  cptp := by
    obtain ⟨r,K,hK,haK⟩ := K.cptp
    obtain ⟨s,L,hL,haL⟩ := L.cptp
    let e : Fin r × Fin s ≃ Fin (r*s) := finProdFinEquiv
    let A : Fin r × Fin s → Matrix (Wire o) (Wire i) ℂ := fun j => L j.2 * K j.1
    refine ⟨r*s,A ∘ e.symm,?_ ,?_⟩
    · exact (e.symm.sum_comp (fun a => (A a)ᴴ * A a)).trans (kraus_product_complete K L hK hL)
    · intro X
      simp only [LinearMap.comp_apply, haK, haL, kraus_product_action]
      exact (e.symm.sum_comp fun a => A a * X * (A a)ᴴ).symm
end Vienna20.Operational
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
namespace Vienna20.Operational
open scoped BigOperators Matrix
open Matrix Finset
variable {d : Dim}
def IsUnitary (U : Sq d) : Prop := Uᴴ * U = 1 ∧ U * Uᴴ = 1
theorem gram_hermitian {X : Sq d} (h : Quantum.GramPositive X) : X.IsHermitian := by
  obtain ⟨r,V,rfl⟩ := h
  simp [Matrix.IsHermitian,conjTranspose_mul]
end Vienna20.Operational
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
namespace Vienna20.Operational
open scoped BigOperators Matrix
open Matrix Finset
variable {d : Dim}
noncomputable def wordWire (d : Dim) (n : ℕ) : Wire (powerDim d n) ≃ (Fin n → Wire d) where
  toFun x t := (wordEquiv d.1 n x.1 t,wordEquiv d.2 n x.2 t)
  invFun w := ((wordEquiv d.1 n).symm (fun t => (w t).1), (wordEquiv d.2 n).symm (fun t => (w t).2))
  left_inv x := Prod.ext ((wordEquiv d.1 n).symm_apply_apply x.1) ((wordEquiv d.2 n).symm_apply_apply x.2)
  right_inv w := by ext t <;> simp
theorem tensorPower_as_word (X : Sq d) (n : ℕ) (x y : Wire (powerDim d n)) :
    tensorPower X n x y = ∏ t, X (wordWire d n x t) (wordWire d n y t) := rfl
theorem tensorPower_trace (X : Sq d) (n : ℕ) : trace (tensorPower X n) = (trace X)^n := by
  unfold trace Matrix.diag
  simp only [tensorPower_as_word]
  rw [(wordWire d n).sum_comp (fun f : Fin n → Wire d => ∏ i, X (f i) (f i))]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Wire d) => X i i)]
  simp
theorem tensorPower_gram {X : Sq d} (h : Quantum.GramPositive X) (n : ℕ) :
    Quantum.GramPositive (tensorPower X n) := by
  obtain ⟨r,Z,rfl⟩ := h
  let A : Matrix (Wire (powerDim d n)) (Fin (r^n)) ℂ :=
    fun x j => ∏ t, Z (wordWire d n x t) (wordEquiv r n j t)
  refine ⟨_,A,?_⟩
  ext x y
  simp only [tensorPower_as_word, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Fintype.prod_sum]
  have he := (wordEquiv r n).sum_comp (fun f : Fin n → Fin r =>
    ∏ t, Z (wordWire d n x t) (f t) * star (Z (wordWire d n y t) (f t)))
  rw [← he]
  simp only [A, prod_mul_distrib, star_prod]
noncomputable def tensorPowerDensity (X : Density d) (n : ℕ) : Density (powerDim d n) where
  mat := tensorPower X.mat n
  positive := tensorPower_gram X.positive n
  normed := by rw [tensorPower_trace,X.normed,one_pow]
end Vienna20.Operational
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
namespace Vienna20.Operational
open scoped BigOperators Matrix
open Matrix Finset
variable {I J S : Type*}
noncomputable def traceOutRight [Fintype S] (X : Matrix (I × S) (I × S) ℂ) : Matrix I I ℂ :=
  fun i j => ∑ s, X (i,s) (j,s)
noncomputable def traceOutLeft [Fintype S] (X : Matrix (S × I) (S × I) ℂ) : Matrix I I ℂ :=
  fun i j => ∑ s, X (s,i) (s,j)
theorem traceOutRight_gram [Fintype S] {X : Matrix (I × S) (I × S) ℂ}
    (h : Quantum.GramPositive X) : Quantum.GramPositive (traceOutRight X) := by
  obtain ⟨r,V,rfl⟩ := h
  let e := Fintype.equivFin (S × Fin r)
  let M : Matrix I (Fin (Fintype.card (S × Fin r))) ℂ :=
    fun i j => V (i,(e.symm j).1) (e.symm j).2
  refine ⟨_,M,?_⟩
  ext i j
  simp only [traceOutRight, Matrix.mul_apply, Matrix.conjTranspose_apply, M]
  rw [← Fintype.sum_prod_type (f := fun a : S × Fin r => V (i,a.1) a.2 * star (V (j,a.1) a.2))]
  exact (e.symm.sum_comp fun a => V (i,a.1) a.2 * star (V (j,a.1) a.2)).symm
theorem traceOutLeft_gram [Fintype S] {X : Matrix (S × I) (S × I) ℂ}
    (h : Quantum.GramPositive X) : Quantum.GramPositive (traceOutLeft X) :=
  traceOutRight_gram (reindex_gramPositive (Equiv.prodComm I S) h)
theorem trace_traceOutRight [Fintype I] [Fintype S] (X : Matrix (I × S) (I × S) ℂ) :
    trace (traceOutRight X) = trace X := by
  simp only [trace, Matrix.diag, traceOutRight, Fintype.sum_prod_type]
theorem trace_traceOutLeft [Fintype I] [Fintype S] (X : Matrix (S × I) (S × I) ℂ) :
    trace (traceOutLeft X) = trace X := by
  simp only [trace, Matrix.diag, traceOutLeft, Fintype.sum_prod_type]
  exact sum_comm
structure DensityOn (I : Type*) [Fintype I] where
  mat : Matrix I I ℂ
  positive : Quantum.GramPositive mat
  normed : trace mat = 1
def DensityOn.reindex [Fintype I] [Fintype J] (X : DensityOn I) (e : J ≃ I) : DensityOn J where
  mat := fun i j => X.mat (e i) (e j)
  positive := reindex_gramPositive e X.positive
  normed := (reindex_trace e X.mat).trans X.normed
noncomputable def DensityOn.discardRight [Fintype I] [Fintype S] (X : DensityOn (I × S)) : DensityOn I where
  mat := traceOutRight X.mat
  positive := traceOutRight_gram X.positive
  normed := (trace_traceOutRight X.mat).trans X.normed
noncomputable def DensityOn.discardLeft [Fintype I] [Fintype S] (X : DensityOn (S × I)) : DensityOn I where
  mat := traceOutLeft X.mat
  positive := traceOutLeft_gram X.positive
  normed := (trace_traceOutLeft X.mat).trans X.normed
end Vienna20.Operational
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
namespace Vienna20.Operational
open Matrix Finset Filter
open scoped Matrix Kronecker Topology
noncomputable section
variable {i o d m s t : Dim}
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
variable {E : EntanglementFunctional} {ε δ : ℝ}
def Mixed {k : ℕ} (w : Fin k → ℝ) (F : Fin k → Channel i o) (K : Channel i o) : Prop :=
  (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ ∀ X, K.action X = ∑ j, (w j : ℂ) • (F j).action X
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
end
end Vienna20.Operational
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
namespace Vienna20.Operational
open Matrix Finset Filter
open scoped Matrix Kronecker Topology
noncomputable section
variable {i o d m s t : Dim} {n k : ℕ}
variable {E F : EntanglementFunctional}
def interpolate (E F : EntanglementFunctional) (t : ℝ) : EntanglementFunctional :=
  fun X => (1-t) * E X + t * F X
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
def FamilyTheorem (E F : EntanglementFunctional) : Prop :=
  (∃ C : ℝ → Set Protocol, ClassFormula E F C ∧ Separation C) ∧
    NoLeast ∧ NoLeastUniform ∧ NoLeastClosed
end
end Vienna20.Operational
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
namespace Vienna20.Operational
open Matrix Finset Filter
open scoped Matrix Kronecker Topology
noncomputable section
variable {i o d m s t : Dim} {n k : ℕ}
open scoped ComplexOrder
theorem gram_posSemidef {I : Type*} [Fintype I] {X : Matrix I I ℂ}
    (h : Quantum.GramPositive X) : X.PosSemidef := by
  obtain ⟨r,V,rfl⟩ := h
  exact posSemidef_self_mul_conjTranspose V
structure SpectralData (d : Dim) where
  vec : Sq d
  val : Wire d → ℝ
  orth : IsUnitary vec
  pos : ∀ a, 0 ≤ val a
def SpectralData.op (A : SpectralData d) : Sq d :=
  A.vec * diagonal (fun j => (A.val j : ℂ)) * A.vecᴴ
def spectrum (X : Density d) : SpectralData d where
  vec := (gram_hermitian X.positive).eigenvectorUnitary
  val := (gram_hermitian X.positive).eigenvalues
  orth := ⟨Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _⟩
  pos := (gram_posSemidef X.positive).eigenvalues_nonneg
def partialTranspose (A : Sq d) : Sq d := fun a b => A (a.1,b.2) (b.1,a.2)
def RainsBudget (A : Sq d) : Prop :=
  ∀ U : Sq d, IsUnitary U → ‖trace (U * partialTranspose A)‖ ≤ 1
def overlaps (A B : SpectralData d) (a b : Wire d) : ℝ :=
  Complex.normSq ((A.vecᴴ * B.vec) a b)
def Supports (A B : SpectralData d) : Prop :=
  ∀ a b, A.val a ≠ 0 → B.val b = 0 → overlaps A B a b = 0
def relativeEntropy (A B : SpectralData d) : ℝ :=
  (∑ a, ∑ b, overlaps A B a b * (A.val a * (Real.log (A.val a) - Real.log (B.val b)))) /
    Real.log 2
def rainsValues (x : State) : Set ℝ :=
  {v | ∃ n : ℕ, 0 < n ∧ ∃ B : SpectralData (powerDim x.1 n),
    RainsBudget B.op ∧ Supports (spectrum (tensorPowerDensity x.2 n)) B ∧
    v = relativeEntropy (spectrum (tensorPowerDensity x.2 n)) B / n}
def regularizedRains : EntanglementFunctional := fun x => sInf (rainsValues x)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
def entropyTerm (x : ℝ) : ℝ := -(x * Real.log x) / Real.log 2
def vonNeumann [DecidableEq I] (X : Matrix I I ℂ) : ℝ :=
  (X.charpoly.roots.map (fun z => entropyTerm z.re)).sum
def removeA (X : DensityOn (Wire d × Fin k)) : DensityOn (Fin d.2 × Fin k) :=
  (X.reindex (Equiv.prodAssoc (Fin d.1) (Fin d.2) (Fin k)).symm).discardLeft
def removeB (X : DensityOn (Wire d × Fin k)) : DensityOn (Fin d.1 × Fin k) :=
  (X.reindex ((Equiv.prodAssoc (Fin d.2) (Fin d.1) (Fin k)).symm.trans
    (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)))).discardLeft
def conditionalMutualInfo (X : DensityOn (Wire d × Fin k)) : ℝ :=
  vonNeumann (removeB X).mat + vonNeumann (removeA X).mat -
    vonNeumann X.discardLeft.mat - vonNeumann X.mat
def squashingValues (x : State) : Set ℝ :=
  {r | ∃ k : ℕ, ∃ X : DensityOn (Wire x.1 × Fin k),
     X.discardRight.mat = x.2.mat ∧ r = conditionalMutualInfo X / 2}
def squashedEntanglement : EntanglementFunctional := fun x => sInf (squashingValues x)
end
end Vienna20.Operational
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
namespace Vienna20.Operational
noncomputable section
def TheoremOne : Prop := FamilyTheorem squashedEntanglement regularizedRains
theorem theorem_one_of_measures : TheoremOne := by
  sorry
/-- The classes witnessing Theorem 1 are the operational classes defined by
uniform gain and separability-error bounds for the interpolated measures. -/
theorem concrete_currency_classes :
    ClassFormula squashedEntanglement regularizedRains
      (fun t => currencyClass (interpolate squashedEntanglement regularizedRains t)) ∧
    Separation (fun t => currencyClass (interpolate squashedEntanglement regularizedRains t)) := by
  sorry
theorem witness_values :
    squashedEntanglement bellState.val = 1 ∧ regularizedRains bellState.val = 1 ∧
      regularizedRains tilesState.val = 0 := by
  sorry
end
end Vienna20.Operational
