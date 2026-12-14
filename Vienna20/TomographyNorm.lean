module

public import Vienna20.TraceDistance
public import Vienna20.ProductTomography
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! Quantitative inverse for the local-product informationally complete
measurement in actual trace distance. -/
namespace Vienna20.Operational
open scoped BigOperators Matrix
open Matrix Finset
open Function
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {d : Dim}

theorem norm_tr_unitary_mul {U X : Sq d} (hU : IsUnitary U) :
    ‖trace (U*X)‖ ≤ (Fintype.card (Wire d) : ℝ)^2 * ‖X‖ := by
  unfold trace Matrix.diag
  simp only [Matrix.mul_apply]
  calc
    _ ≤ ∑ i : Wire d, ‖∑ j : Wire d, U i j * X j i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Wire d, ∑ _j : Wire d, ‖X‖ := by
      apply sum_le_sum
      intro i _
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro j _
      rw [norm_mul]
      calc
        _ ≤ 1 * ‖X j i‖ := mul_le_mul_of_nonneg_right (unitary_entry_norm_le hU i j) (norm_nonneg _)
        _ ≤ _ := by simpa using (Matrix.norm_entry_le_entrywise_sup_norm X (i:=j) (j:=i))
    _ = _ := by simp [sq]; ring

theorem traceDistance_le_entrywise (X Y : Density d) :
    traceDistance X.mat Y.mat ≤ ((Fintype.card (Wire d) : ℝ)^2 / 2) * ‖X.mat - Y.mat‖ := by
  unfold traceDistance
  apply (div_le_iff₀ (show (0:ℝ) < 2 by norm_num)).mpr
  have h (v : ℝ) (hv : ∃ U : Sq d, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      v = ‖trace (U * (X.mat - Y.mat))‖) :
      v ≤ (Fintype.card (Wire d) : ℝ)^2 * ‖X.mat - Y.mat‖ := by
    obtain ⟨U,ha,hb,rfl⟩ := hv
    exact norm_tr_unitary_mul ⟨ha,hb⟩
  have hs := csSup_le (s := {v : ℝ | ∃ U : Sq d, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      v = ‖trace (U * (X.mat - Y.mat))‖}) (by
        exact ⟨_, 1, by simp, by simp, rfl⟩) h
  nlinarith only [hs]

abbrev PairOutcome (d : Dim) :=
  Quantum.TomographyOutcome (Fin d.1) × Quantum.TomographyOutcome (Fin d.2)

noncomputable def tomographyColumn (q : PairOutcome d) : Matrix (Wire d) Unit ℂ :=
  Quantum.pairTomography q

noncomputable def tomographyEffect (q : PairOutcome d) : Sq d :=
  tomographyColumn q * (tomographyColumn q)ᴴ

noncomputable def tomographyMap : Sq d →ₗ[ℂ] (PairOutcome d → ℂ) where
  toFun := fun X q => trace (tomographyEffect q * X)
  map_add' := by
    intro X Y
    ext q
    simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' := by
    intro r X
    ext q
    simp [Matrix.trace_smul, smul_eq_mul]

theorem tomographyMap_injective [Nonempty (Fin d.1)] [Nonempty (Fin d.2)] :
    Injective (tomographyMap : Sq d → PairOutcome d → ℂ) := by
  intro X Y h
  apply Quantum.pairTomography_separates X Y
  intro q
  exact congrFun h q

theorem tomography_inverse [Nonempty (Fin d.1)] [Nonempty (Fin d.2)] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X Y : Sq d, ‖X - Y‖ ≤ K * ‖tomographyMap X - tomographyMap Y‖ := by
  let L : Sq d →L[ℂ] (PairOutcome d → ℂ) :=
    ⟨tomographyMap, LinearMap.continuous_of_finiteDimensional _⟩
  have hL : Injective L := tomographyMap_injective
  have hc : IsClosed (Set.range L) := L.toLinearMap.range.closed_of_finiteDimensional
  obtain ⟨K,hK⟩ := L.antilipschitz_of_injective_of_isClosed_range hL hc
  exact ⟨K,K.coe_nonneg,fun X Y => by simpa only [dist_eq_norm] using! hK.le_mul_dist X Y⟩

theorem trace_product_hermitian_real {A X : Sq d} (hA : A.IsHermitian) (hX : X.IsHermitian) :
    (trace (A*X)).im = 0 := by
  have hs : star (trace (A*X)) = trace (A*X) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, hX, trace_mul_comm]
  change (starRingEnd ℂ) (trace (A*X)) = _ at hs
  have hi := congrArg Complex.im hs
  simp only [Complex.conj_im] at hi
  linarith

theorem traceDistance_tomography_bound [Nonempty (Fin d.1)] [Nonempty (Fin d.2)] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (X Y : Density d) (δ : ℝ), 0 ≤ δ →
      (∀ o, |(tomographyMap X.mat o).re - (tomographyMap Y.mat o).re| ≤ δ) →
      traceDistance X.mat Y.mat ≤ K * δ := by
  obtain ⟨K,hK,h⟩ := (tomography_inverse (d:=d))
  let C : ℝ := (Fintype.card (Wire d) : ℝ)^2 / 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C*K,mul_nonneg hC hK,fun X Y δ hδ hh => ?_⟩
  have hi (P : Density d) (q : PairOutcome d) : (tomographyMap P.mat q).im = 0 := by
    apply trace_product_hermitian_real _ (gram_hermitian P.positive)
    simp [tomographyEffect, Matrix.IsHermitian,Matrix.conjTranspose_mul]
  have hp : ‖tomographyMap X.mat - tomographyMap Y.mat‖ ≤ δ := by
    apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro q
    change ‖tomographyMap X.mat q - tomographyMap Y.mat q‖ ≤ δ
    let z := tomographyMap X.mat q - tomographyMap Y.mat q
    have hz : (z.re : ℂ) = z := by
      apply Complex.ext <;> simp [z,Complex.sub_im,hi]
    change ‖z‖ ≤ δ
    rw [← hz, Complex.norm_real, Real.norm_eq_abs]
    exact hh q
  calc
    _ ≤ C * ‖X.mat - Y.mat‖ := traceDistance_le_entrywise X Y
    _ ≤ C * (K * ‖tomographyMap X.mat - tomographyMap Y.mat‖) :=
      mul_le_mul_of_nonneg_left (h X.mat Y.mat) hC
    _ ≤ C*K * δ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hp (mul_nonneg hC hK)

end Vienna20.Operational
