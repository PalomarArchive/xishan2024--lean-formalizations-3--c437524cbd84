module

public import Vienna20.QuantumSampling
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section


/-! A concrete informationally complete rank-one local measurement. -/
namespace Vienna20.Quantum
open scoped BigOperators Matrix Kronecker
open Matrix Finset

variable {I : Type*} [DecidableEq I]

def basisColumn (i : I) : Matrix I Unit ℂ := fun x _ => if x=i then 1 else 0
def quarterPhase : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]
def phaseColumn (i j : I) (z : ℂ) : Matrix I Unit ℂ :=
  basisColumn i + z • basisColumn j
def rawTomography (o : I × (I × Fin 4)) : Matrix I Unit ℂ :=
  phaseColumn o.1 o.2.1 (quarterPhase o.2.2)

theorem quarterPhase_star_cancel : (∑ h : Fin 4, star (quarterPhase h)) = 0 := by
  simp [Fin.sum_univ_succ, quarterPhase]

theorem quarterPhase_cancel : (∑ h : Fin 4, quarterPhase h) = 0 := by
  simp [Fin.sum_univ_succ, quarterPhase]

theorem quarterPhase_sq (h : Fin 4) : quarterPhase h * star (quarterPhase h) = 1 := by
  fin_cases h <;> simp [quarterPhase]

theorem phase_outer_sum (i j : I) :
    (∑ h : Fin 4, rawTomography (i,j,h) * (rawTomography (i,j,h))ᴴ) =
      (4 : ℂ) • (basisColumn i * (basisColumn i)ᴴ + basisColumn j * (basisColumn j)ᴴ) := by
  ext x y
  simp only [rawTomography, phaseColumn, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_unique,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, basisColumn]
  have hstar (a b : I) : star (if a = b then (1:ℂ) else 0) = (if a = b then 1 else 0) := by
    split_ifs <;> simp
  simp only [star_add, StarMul.star_mul, hstar]
  set xi : ℂ := ite (x=i) 1 0
  set xj : ℂ := ite (x=j) 1 0
  set yi : ℂ := ite (y=i) 1 0
  set yj : ℂ := ite (y=j) 1 0
  have h (p : Fin 4) :
      (xi + quarterPhase p * xj) * (yi + yj * star (quarterPhase p)) =
        xi*yi + xi*yj*star (quarterPhase p) + xj*yi*quarterPhase p + xj*yj := by
    calc
      _ = xi*yi + xi*yj*star (quarterPhase p) + xj*yi*quarterPhase p +
          xj*yj*(quarterPhase p*star (quarterPhase p)) := by ring
      _ = _ := by rw [quarterPhase_sq, mul_one]
  simp_rw [h, sum_add_distrib, ← mul_sum, quarterPhase_star_cancel, quarterPhase_cancel]
  simp [nsmul_eq_mul]
  ring

theorem basis_outer_sum [Fintype I] :
    (∑ i : I, basisColumn i * (basisColumn i)ᴴ) = 1 := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_unique, basisColumn, Matrix.one_apply]
  have h (i : I) : (if x=i then (1:ℂ) else 0) * star (if y=i then 1 else 0) =
      if i=x then (if x=y then 1 else 0) else 0 := by
    by_cases hx : i=x
    · subst i
      by_cases hy : x=y <;> simp [hy, eq_comm]
    · simp [hx, Ne.symm hx]
  simp_rw [h]
  simp

theorem rawTomography_complete [Fintype I] :
    (∑ o : I × (I × Fin 4), rawTomography o * (rawTomography o)ᴴ) =
      ((8 : ℂ) * Fintype.card I) • (1 : Matrix I I ℂ) := by
  rw [sum_prod_type_explicit]
  simp_rw [sum_prod_type_explicit, phase_outer_sum, smul_add, sum_add_distrib]
  have h0 : (∑ i : I, (4 : ℂ) • (basisColumn i * (basisColumn i)ᴴ)) =
      (4 : ℂ) • (1 : Matrix I I ℂ) := by rw [← smul_sum, basis_outer_sum]
  simp only [sum_const, h0, ← smul_sum]
  simp only [← smul_assoc]
  rw [Finset.card_univ]
  module

noncomputable def normFactor (d : ℕ) : ℂ := ((Real.sqrt (8*d : ℝ))⁻¹ : ℝ)

theorem normFactor_mul_star {d : ℕ} (hd : 0 < d) :
    normFactor d * star (normFactor d) = ((8 : ℂ) * d)⁻¹ := by
  have hr : (0:ℝ) ≤ 8*d := by positivity
  have hq : (Real.sqrt (8*d : ℝ)) * (Real.sqrt (8*d : ℝ)) = 8*d :=
    Real.mul_self_sqrt hr
  have heq : (Real.sqrt (8*d : ℝ))⁻¹ * (Real.sqrt (8*d : ℝ))⁻¹ = (8*d : ℝ)⁻¹ := by
    rw [← mul_inv, hq]
  change (((Real.sqrt (8*d : ℝ))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (((Real.sqrt (8*d : ℝ))⁻¹ : ℝ) : ℂ) = _
  rw [Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, heq]
  push_cast
  rfl

noncomputable def localTomography [Fintype I] (o : I × (I × Fin 4)) : Matrix I Unit ℂ :=
  normFactor (Fintype.card I) • rawTomography o

theorem localTomography_complete [Fintype I] [Nonempty I] :
    (∑ o : I × (I × Fin 4), localTomography o * (localTomography o)ᴴ) = 1 := by
  let c := normFactor (Fintype.card I)
  change (∑ o : I × (I × Fin 4), (c • rawTomography o) * (c • rawTomography o)ᴴ) = 1
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sum]
  rw [rawTomography_complete, smul_smul]
  have hd : 0 < Fintype.card I := Fintype.card_pos
  have hc : star c * c = ((8 : ℂ) * Fintype.card I)⁻¹ :=
    (mul_comm _ _).trans (normFactor_mul_star hd)
  rw [hc, inv_mul_cancel₀ (by exact_mod_cast (show (8 * Fintype.card I : ℕ) ≠ 0 by positivity)),
    one_smul]

noncomputable def probe [Fintype I] (X : Matrix I I ℂ) (i j : I) (z : ℂ) : ℂ :=
  Matrix.trace (phaseColumn i j z * (phaseColumn i j z)ᴴ * X)

theorem basisColumn_sandwich [Fintype I] (X : Matrix I I ℂ) (i j : I) :
    ((basisColumn i)ᴴ * X * basisColumn j) default default = X i j := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, basisColumn, mul_ite, ite_mul, eq_comm]

theorem probe_expand [Fintype I] (X : Matrix I I ℂ) (i j : I) (z : ℂ) :
    probe X i j z = X i i + z * X i j + star z * X j i + star z * z * X j j := by
  unfold probe
  rw [← Matrix.trace_mul_cycle (phaseColumn i j z)ᴴ X (phaseColumn i j z)]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_unique]
  simp only [phaseColumn, conjTranspose_add, conjTranspose_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, basisColumn_sandwich]
  ring

theorem localTomography_probe [Fintype I] [Nonempty I] (X : Matrix I I ℂ)
    (o : I × (I × Fin 4)) :
    Matrix.trace (localTomography o * (localTomography o)ᴴ * X) =
      ((8 : ℂ) * Fintype.card I)⁻¹ * probe X o.1 o.2.1 (quarterPhase o.2.2) := by
  rw [localTomography, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, normFactor_mul_star Fintype.card_pos]
  rfl

theorem localTomography_injective [Fintype I] [Nonempty I] {X Y : Matrix I I ℂ}
    (h : ∀ o, Matrix.trace (localTomography o * (localTomography o)ᴴ * X) =
      Matrix.trace (localTomography o * (localTomography o)ᴴ * Y)) : X = Y := by
  have hd : (0:ℕ) < Fintype.card I := Fintype.card_pos
  have hc : (((8 : ℂ) * Fintype.card I)⁻¹) ≠ 0 :=
    inv_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Nat.ne_of_gt hd))
  have he (i j : I) (p : Fin 4) : probe X i j (quarterPhase p) = probe Y i j (quarterPhase p) := by
    have hi := h (i,j,p)
    simp only [localTomography_probe] at hi
    exact mul_left_cancel₀ hc hi
  have hdiag (i : I) : X i i = Y i i := by
    have hi := he i i 0
    simp [quarterPhase, probe_expand] at hi
    linear_combination hi / 4
  ext i j
  have hsum := he i j 0
  have hdiff := he i j 1
  simp [quarterPhase, probe_expand, hdiag] at hsum hdiff
  have hu : X i j + X j i = Y i j + Y j i := by linear_combination hsum
  have hv : Complex.I * (X i j - X j i) = Complex.I * (Y i j - Y j i) := by
    linear_combination hdiff
  have hw := mul_left_cancel₀ Complex.I_ne_zero hv
  linear_combination (hu + hw) / 2

end Vienna20.Quantum
