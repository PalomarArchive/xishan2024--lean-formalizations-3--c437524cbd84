module

public import Vienna20.OperationalModel
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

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
