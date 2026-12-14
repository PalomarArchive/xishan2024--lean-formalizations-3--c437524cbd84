module

public import Vienna20.MeasurePrepare
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section


/-! Local measurement leaves the exact conditional block needed for the
Born probabilities of a subsequent measurement on the untouched system. -/
namespace Vienna20.Quantum
open scoped BigOperators Matrix Kronecker
open Matrix Finset

variable {I S A O P : Type*}

def measurementEffect [Fintype A] (M : A → Matrix I Unit ℂ) : Matrix I I ℂ :=
  ∑ a, M a * (M a)ᴴ

/-- Exact Born identity for conditioning on one measurement vector. -/
theorem conditionalTerm_born [Fintype I] [Fintype S] [DecidableEq S]
    (m : Matrix I Unit ℂ) (H : Matrix S S ℂ) (X : Matrix (I × S) (I × S) ℂ) :
    trace (H * conditionalTerm m X) = trace (((m * mᴴ) ⊗ₖ H) * X) := by
  let B := amp S m
  let C := amp S mᴴ
  let D := (1 : Matrix Unit Unit ℂ) ⊗ₖ H
  have h (T : Matrix (Unit × S) (Unit × S) ℂ) :
      trace (H * ununit T) = trace (D * T) := by
    rw [← unit_kronecker_ununit T]
    -- Rewriting T globally creates an extraneous ununit on the left.
    have ht : ununit ((1 : Matrix Unit Unit ℂ) ⊗ₖ ununit T) = ununit T := by
      rw [unit_kronecker_ununit]
    rw [ht]
    unfold D
    rw [← mul_kronecker_mul, Matrix.one_mul, trace_kronecker, trace_one]
    simp
  have hm : B * D * C = (m*mᴴ) ⊗ₖ H := by
    unfold B C D amp
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← mul_kronecker_mul,
      Matrix.mul_one]
  change trace (H * ununit (C * X * B)) = _
  rw [h, ← hm]
  calc
    trace (D * (C * X * B)) = trace ((D * (C * X)) * B) := by simp only [Matrix.mul_assoc]
    _ = trace (B * (D * (C * X))) := trace_mul_comm _ _
    _ = trace ((B * D * C) * X) := by simp only [Matrix.mul_assoc]

/-- If the first result is partially recorded (there are several
unrecorded Kraus vectors), the same identity holds for the entire
conditional untouched operator. -/
theorem conditionalSpectator_born [Fintype I] [Fintype S] [Fintype A] [DecidableEq S]
    (M : A → Matrix I Unit ℂ) (H : Matrix S S ℂ) (X : Matrix (I × S) (I × S) ℂ) :
    trace (H * conditionalSpectator M X) = trace ((measurementEffect M ⊗ₖ H) * X) := by
  rw [conditionalSpectator, Matrix.mul_sum, trace_sum, measurementEffect, ← sum_kronecker_left,
      Matrix.sum_mul, trace_sum]
  exact sum_congr rfl (fun a _ => conditionalTerm_born (M a) H X)

/-- Withholding the second measurement result amounts exactly to replacing
its effect by the identity. No product condition on the input is needed. -/
theorem product_born_marginal [Fintype I] [Fintype S] [Fintype P] [DecidableEq S]
    (E : Matrix I I ℂ) (H : P → Matrix S S ℂ)
    (hH : (∑ p, H p) = 1) (X : Matrix (I × S) (I × S) ℂ) :
    (∑ p, trace ((E ⊗ₖ H p) * X)) = trace ((E ⊗ₖ (1 : Matrix S S ℂ)) * X) := by
  rw [← trace_sum, ← Matrix.sum_mul, sum_kronecker_right, hH]

theorem conditionalSpectator_branch_weight [Fintype I] [Fintype S] [Fintype A]
    [DecidableEq S] (M : A → Matrix I Unit ℂ) (X : Matrix (I × S) (I × S) ℂ) :
    trace (conditionalSpectator M X) = trace ((amp S (measurementEffect M)) * X) := by
  simpa only [Matrix.one_mul, amp] using
    (conditionalSpectator_born M (1 : Matrix S S ℂ) X)

theorem conditionalSpectator_joint_law_marginal [Fintype I] [Fintype S] [Fintype A]
    [Fintype P] [DecidableEq S]
    (M : A → Matrix I Unit ℂ) (H : P → Matrix S S ℂ)
    (hH : (∑ p, H p) = 1) (X : Matrix (I × S) (I × S) ℂ) :
    (∑ p, trace ((measurementEffect M ⊗ₖ H p) * X)) = trace (conditionalSpectator M X) := by
  rw [product_born_marginal _ H hH, conditionalSpectator_branch_weight]
  rfl

/-- Both independent local choices of site measurement have the same
tensor-product joint effect; normalized local effects give a normalized
joint effect family. -/
theorem product_effects_complete [Fintype O] [Fintype P] [DecidableEq I] [DecidableEq S]
    (E : O → Matrix I I ℂ) (H : P → Matrix S S ℂ)
    (hE : (∑ o, E o) = 1) (hH : (∑ p, H p) = 1) :
    (∑ q : O × P, E q.1 ⊗ₖ H q.2) = 1 := by
  rw [sum_prod_type_explicit]
  simp_rw [sum_kronecker_right, hH]
  rw [sum_kronecker_left, hE, one_kronecker_one]

theorem gram_trace_re_nonnegative [Fintype I] {X : Matrix I I ℂ} (h : GramPositive X) :
    0 ≤ (trace X).re := by
  obtain ⟨r,Y,rfl⟩ := h
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro k _
  change 0 ≤ (Y i k * (starRingEnd ℂ) (Y i k)).re
  rw [Complex.mul_conj]
  exact Complex.normSq_nonneg _

/-- Actual normalized probability weights for the complete finite outcome
law of a factored POVM on a Gram-positive unit trace input. -/
theorem born_weights_normalized [Fintype I] [Fintype S] [Fintype A] [Fintype O]
    [DecidableEq I] [DecidableEq S]
    (M : O → A → Matrix I Unit ℂ) (hM : (∑ o, measurementEffect (M o)) = 1)
    (X : Matrix (I × S) (I × S) ℂ) (hx : GramPositive X) (ht : trace X = 1) :
    (∀ o, 0 ≤ (trace (conditionalSpectator (M o) X)).re) ∧
    (∑ o, (trace (conditionalSpectator (M o) X)).re) = 1 := by
  constructor
  · intro o
    exact gram_trace_re_nonnegative (conditionalSpectator_gramPositive (M o) hx)
  · simp_rw [conditionalSpectator_branch_weight]
    rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, amp_sum, hM, amp_one,
      Matrix.one_mul, ht]
    rfl

end Vienna20.Quantum
