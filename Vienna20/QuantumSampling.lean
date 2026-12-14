module

public import Vienna20.BornLink
public import Vienna20.ConditionalTest

@[expose] public section


/-! Application of the finite sampling theorem to a normalized Born law.
The complete-outcome measurement need not produce independent outcomes. -/
namespace Vienna20.Quantum
open scoped BigOperators Matrix Kronecker
open Matrix Finset

variable {I J S O P A B α β : Type*}

/-- Tensor product of measurement columns, with the trivial domain
indices suppressed. -/
def tensorColumn (m : Matrix I Unit ℂ) (n : Matrix J Unit ℂ) :
    Matrix (I × J) Unit ℂ := fun x _ => m x.1 () * n x.2 ()

theorem tensorColumn_outer (m : Matrix I Unit ℂ) (n : Matrix J Unit ℂ) :
    tensorColumn m n * (tensorColumn m n)ᴴ = (m*mᴴ) ⊗ₖ (n*nᴴ) := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kronecker_apply,
    Fintype.sum_unique, tensorColumn, StarMul.star_mul]
  ring

def tensorMeasurement (M : O → A → Matrix I Unit ℂ) (N : P → B → Matrix J Unit ℂ)
    (o : O × P) (a : A × B) : Matrix (I × J) Unit ℂ :=
  tensorColumn (M o.1 a.1) (N o.2 a.2)

theorem tensorMeasurement_effect [Fintype A] [Fintype B]
    (M : O → A → Matrix I Unit ℂ) (N : P → B → Matrix J Unit ℂ) (o : O × P) :
    measurementEffect (tensorMeasurement M N o) =
      measurementEffect (M o.1) ⊗ₖ measurementEffect (N o.2) := by
  rw [measurementEffect, sum_prod_type_explicit]
  simp only [tensorMeasurement, tensorColumn_outer, sum_kronecker_right, sum_kronecker_left]
  rfl

theorem tensorMeasurement_complete [Fintype O] [Fintype P] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq J]
    (M : O → A → Matrix I Unit ℂ) (N : P → B → Matrix J Unit ℂ)
    (hM : (∑ o, measurementEffect (M o)) = 1)
    (hN : (∑ p, measurementEffect (N p)) = 1) :
    (∑ o, measurementEffect (tensorMeasurement M N o)) = 1 := by
  simp_rw [tensorMeasurement_effect]
  exact product_effects_complete (fun o => measurementEffect (M o)) (fun p => measurementEffect (N p)) hM hN

/-- The compound Born law is represented by first measuring the recorded
factor and then applying an effect to its conditional untouched block. -/
theorem tensorMeasurement_born_law [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    [DecidableEq J] (M : O → A → Matrix I Unit ℂ) (N : P → B → Matrix J Unit ℂ)
    (o : O × P) (X : Matrix (I × J) (I × J) ℂ) :
    trace (measurementEffect (tensorMeasurement M N o) * X) =
      trace (measurementEffect (N o.2) * conditionalSpectator (M o.1) X) := by
  rw [tensorMeasurement_effect, conditionalSpectator_born]

noncomputable def bornWeight [Fintype I] [Fintype S] [Fintype A] [DecidableEq S]
    (M : O → A → Matrix I Unit ℂ) (X : Matrix (I × S) (I × S) ℂ) (o : O) : ℝ :=
  (trace (conditionalSpectator (M o) X)).re

/-- Given the full-word POVM, the actual weights of the complete word can
be taken directly from a Gram-positive normalized joint state. This is
a finite concentration theorem for the Born law, and does not require
tensor-product input states, even when the POVM is a product. -/
theorem born_conditional_remainder_mean [DecidableEq α] [DecidableEq β] [Fintype β]
    [Fintype I] [Fintype S] [Fintype O] [Fintype A] [DecidableEq I] [DecidableEq S]
    (M : O → A → Matrix I Unit ℂ) (hM : (∑ o, measurementEffect (M o)) = 1)
    (X : Matrix (I × S) (I × S) ℂ) (hX : GramPositive X) (hTr : trace X = 1)
    (U : Finset α) (word : O → α → β) (μ : β → ℝ)
    {k : ℕ} (hk : 0 < k) (hkn : k < U.card) {γ : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (a : β) (hμ₀ : 0 ≤ μ a) (hμ₁ : μ a ≤ 1)
    (hp : 0 < ∑ z ∈ Sampling.accepted U word univ μ k γ,
      Sampling.splitWeight U k (bornWeight M X) z) :
    let T := Sampling.accepted U word univ μ k γ
    let p := ∑ z ∈ T, Sampling.splitWeight U k (bornWeight M X) z
    let η := (Fintype.card β : ℝ) *
      (2 * Real.exp (-(k : ℝ) * (Sampling.remainderFraction U k * γ)^2 / 4))
    |(∑ z ∈ T, Sampling.splitWeight U k (bornWeight M X) z *
      Sampling.remainderFrequency U (Sampling.labelSet U (word z.1) a) k z.2) /
        p - μ a| ≤ 2*γ + η/p := by
  obtain ⟨hpos, hsum⟩ := born_weights_normalized M hM X hX hTr
  exact Sampling.conditional_remainder_mean U word univ (bornWeight M X) μ
    (fun o _ => hpos o) hsum hk hkn hγ hγ₁ a hμ₀ hμ₁ hp

end Vienna20.Quantum
