module

public import Vienna20.QuantumChannel

@[expose] public section


/-! The quantum operation used by the testing argument: measure, discard the
input, and prepare an outcome-dependent state. In a joint input its
unnormalized state for a fixed outcome is the tensor product of the newly
prepared state and the actual conditional spectator operator. -/
namespace Vienna20.Quantum
open scoped BigOperators Matrix Kronecker
open Matrix

variable {I J S O A B : Type*}

/-- One vector from a factorization of a POVM element and one from the
factorization of the output density matrix give one rank-one Kraus matrix. -/
def measurePrepareKraus (M : O → A → Matrix I Unit ℂ) (V : O → B → Matrix J Unit ℂ)
    (q : O × (A × B)) : Matrix J I ℂ :=
  V q.1 q.2.2 * (M q.1 q.2.1)ᴴ

theorem sum_prod_type_explicit {X Y R : Type*} [Fintype X] [Fintype Y] [AddCommMonoid R]
    (f : X × Y → R) : (∑ xy, f xy) = ∑ x, ∑ y, f (x,y) :=
  Fintype.sum_prod_type f

theorem measurePrepare_complete [Fintype I] [Fintype J] [Fintype O] [Fintype A] [Fintype B]
    [DecidableEq I]
    (M : O → A → Matrix I Unit ℂ) (V : O → B → Matrix J Unit ℂ)
    (hM : (∑ o, ∑ a, M o a * (M o a)ᴴ) = 1)
    (hV : ∀ o, (∑ b, (V o b)ᴴ * V o b) = 1) :
    (∑ q, (measurePrepareKraus M V q)ᴴ * measurePrepareKraus M V q) = 1 := by
  rw [sum_prod_type_explicit]
  simp only [sum_prod_type_explicit, measurePrepareKraus, conjTranspose_mul,
    conjTranspose_conjTranspose]
  have h (o : O) (a : A) :
      (∑ b, M o a * (V o b)ᴴ * (V o b * (M o a)ᴴ)) = M o a * (M o a)ᴴ := by
    simp_rw [← Matrix.mul_assoc]
    calc
      _ = M o a * (∑ b, (V o b)ᴴ * V o b) * (M o a)ᴴ := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        simp_rw [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one]
  -- Normalize associations identically before rewriting each prepared ensemble.
  simp_rw [h]
  exact hM

/-- Remove the trivial system index from a spectator block. -/
def ununit (X : Matrix (Unit × S) (Unit × S) ℂ) : Matrix S S ℂ :=
  fun s t => X ((),s) ((),t)

theorem unit_kronecker_ununit (X : Matrix (Unit × S) (Unit × S) ℂ) :
    (1 : Matrix Unit Unit ℂ) ⊗ₖ ununit X = X := by
  ext ⟨a,s⟩ ⟨b,t⟩
  cases a; cases b
  simp [ununit]

def conditionalTerm [Fintype I] [Fintype S] [DecidableEq S]
    (m : Matrix I Unit ℂ) (X : Matrix (I × S) (I × S) ℂ) : Matrix S S ℂ :=
  ununit (amp S mᴴ * X * amp S m)

def preparedState [Fintype B] (V : B → Matrix J Unit ℂ) : Matrix J J ℂ :=
  ∑ b, V b * (V b)ᴴ

def conditionalSpectator [Fintype I] [Fintype S] [Fintype A] [DecidableEq S]
    (M : A → Matrix I Unit ℂ) (X : Matrix (I × S) (I × S) ℂ) : Matrix S S ℂ :=
  ∑ a, conditionalTerm (M a) X

theorem sum_kronecker_left [Fintype Q] (f : Q → Matrix J I ℂ)
    (A : Matrix S S ℂ) : (∑ q, f q ⊗ₖ A) = (∑ q, f q) ⊗ₖ A := by
  ext ⟨j,s⟩ ⟨i,t⟩
  simp only [Matrix.sum_apply, kronecker_apply, Finset.sum_mul]

theorem sum_kronecker_right [Fintype Q] (A : Matrix J I ℂ)
    (f : Q → Matrix S S ℂ) : (∑ q, A ⊗ₖ f q) = A ⊗ₖ (∑ q, f q) := by
  ext ⟨j,s⟩ ⟨i,t⟩
  simp only [Matrix.sum_apply, kronecker_apply, Finset.mul_sum]

theorem rankOne_measure_prepare_factor [Fintype I] [Fintype S] [DecidableEq S]
    (m : Matrix I Unit ℂ) (v : Matrix J Unit ℂ)
    (X : Matrix (I × S) (I × S) ℂ) :
    amp S (v * mᴴ) * X * (amp S (v * mᴴ))ᴴ =
      (v * vᴴ) ⊗ₖ conditionalTerm m X := by
  have ha :
      amp S (v * mᴴ) * X * (amp S (v * mᴴ))ᴴ =
      amp S v * (amp S mᴴ * X * amp S m) * amp S vᴴ := by
    rw [← amp_mul, conjTranspose_mul, amp_star, amp_star, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [ha]
  change amp S v * (amp S mᴴ * X * amp S m) * amp S vᴴ =
    (v * vᴴ) ⊗ₖ ununit (amp S mᴴ * X * amp S m)
  generalize amp S mᴴ * X * amp S m = T
  have h := unit_kronecker_ununit T
  conv_lhs => rw [← h]
  simp only [amp, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Outcome-resolved identity for arbitrary input and arbitrary spectator. -/
theorem outcome_joint_factor [Fintype I] [Fintype S] [Fintype A] [Fintype B] [DecidableEq S]
    (M : A → Matrix I Unit ℂ) (V : B → Matrix J Unit ℂ)
    (X : Matrix (I × S) (I × S) ℂ) :
    krausMap (fun q : A × B => amp S (V q.2 * (M q.1)ᴴ)) X =
      preparedState V ⊗ₖ conditionalSpectator M X := by
  rw [krausMap, sum_prod_type_explicit]
  simp_rw [rankOne_measure_prepare_factor, sum_kronecker_left, sum_kronecker_right]
  rfl

/-- Summing all branches gives an exact formula without assuming that the
input and spectator were independent. A different output density matrix
can be supplied for accept and reject outcomes. -/
theorem measurePrepare_joint_factor [Fintype I] [Fintype S] [Fintype O] [Fintype A] [Fintype B]
    [DecidableEq S] (M : O → A → Matrix I Unit ℂ) (V : O → B → Matrix J Unit ℂ)
    (X : Matrix (I × S) (I × S) ℂ) :
    krausMap (fun q => amp S (measurePrepareKraus M V q)) X =
      ∑ o, preparedState (V o) ⊗ₖ conditionalSpectator (M o) X := by
  rw [krausMap, sum_prod_type_explicit]
  apply Finset.sum_congr rfl
  intro o _
  exact outcome_joint_factor (M o) (V o) X

theorem measurePrepare_CPTP [Fintype I] [Fintype J] [Fintype S] [Fintype O] [Fintype A]
    [Fintype B] [DecidableEq I] [DecidableEq S]
    (M : O → A → Matrix I Unit ℂ) (V : O → B → Matrix J Unit ℂ)
    (hM : (∑ o, ∑ a, M o a * (M o a)ᴴ) = 1)
    (hV : ∀ o, (∑ b, (V o b)ᴴ * V o b) = 1)
    (X : Matrix (I × S) (I × S) ℂ) :
    let Y := krausMap (fun q => amp S (measurePrepareKraus M V q)) X
    trace Y = trace X ∧ (GramPositive X → GramPositive Y) :=
  normalized_kraus_amplification _ (measurePrepare_complete M V hM hV) X

/-- The conditional operator is positive on the unobserved system, without
conditioning on a positive-probability event or assuming an input product. -/
theorem conditionalSpectator_gramPositive [Fintype I] [Fintype S] [Fintype A]
    [DecidableEq S] (M : A → Matrix I Unit ℂ) {X : Matrix (I × S) (I × S) ℂ}
    (hX : GramPositive X) : GramPositive (conditionalSpectator M X) := by
  let K : A → Matrix S (I × S) ℂ := fun a s js => (amp S (M a)ᴴ) ((),s) js
  have h : conditionalSpectator M X = krausMap K X := by
    ext s t
    simp only [conditionalSpectator, conditionalTerm, krausMap, ununit, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    have hstar := amp_star (S := S) (M a)ᴴ
    rw [conjTranspose_conjTranspose] at hstar
    rw [← hstar]
    simp only [K, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rfl
  rw [h]
  exact krausMap_gramPositive K hX

theorem preparedState_trace_one [Fintype J] [Fintype B]
    (V : B → Matrix J Unit ℂ) (hV : (∑ b, (V b)ᴴ * V b) = 1) :
    trace (preparedState V) = 1 := by
  have hc : krausMap V (1 : Matrix Unit Unit ℂ) = preparedState V := by
    simp only [krausMap, preparedState, Matrix.mul_one]
  rw [← hc, krausMap_trace_preserving V hV, trace_one]
  simp

/-- The branch trace agrees with the weight of the spectator block, so the
spectator block is unnormalized by exactly the actual outcome probability. -/
theorem outcome_trace [Fintype I] [Fintype J] [Fintype S] [Fintype A] [Fintype B]
    [DecidableEq S] (M : A → Matrix I Unit ℂ) (V : B → Matrix J Unit ℂ)
    (hV : (∑ b, (V b)ᴴ * V b) = 1) (X : Matrix (I × S) (I × S) ℂ) :
    trace (krausMap (fun q : A × B => amp S (V q.2 * (M q.1)ᴴ)) X) =
      trace (conditionalSpectator M X) := by
  rw [outcome_joint_factor, trace_kronecker, preparedState_trace_one V hV, one_mul]

/-- Arbitrary accept/reject partition: the two newly prepared states are
tensor-multiplied by the corresponding sums of unnormalized spectator
blocks.  Every outcome is accounted for, including rejected outcomes. -/
theorem binary_test_joint_factor [Fintype I] [Fintype S] [Fintype O] [Fintype A] [Fintype B]
    [DecidableEq S] (pass : O → Prop) [DecidablePred pass]
    (M : O → A → Matrix I Unit ℂ) (yes no : B → Matrix J Unit ℂ)
    (X : Matrix (I × S) (I × S) ℂ) :
    krausMap (fun q => amp S (measurePrepareKraus M (fun o => if pass o then yes else no) q)) X =
      (preparedState yes ⊗ₖ
        (∑ o ∈ Finset.univ.filter pass, conditionalSpectator (M o) X)) +
      (preparedState no ⊗ₖ
        (∑ o ∈ Finset.univ.filter (fun o => ¬pass o), conditionalSpectator (M o) X)) := by
  rw [measurePrepare_joint_factor, ← Finset.sum_filter_add_sum_filter_not (p := pass)]
  trans (∑ o ∈ Finset.univ.filter pass,
    preparedState yes ⊗ₖ conditionalSpectator (M o) X) +
    (∑ o ∈ Finset.univ.filter (fun o => ¬pass o),
      preparedState no ⊗ₖ conditionalSpectator (M o) X)
  · congr 1
    · apply Finset.sum_congr rfl
      intro o ho
      rw [ite_eq_left (Finset.mem_filter.mp ho).2]
    · apply Finset.sum_congr rfl
      intro o ho
      rw [ite_eq_right (Finset.mem_filter.mp ho).2]
  · ext ⟨j,s⟩ ⟨i,t⟩
    simp only [Matrix.add_apply, Matrix.sum_apply, kronecker_apply, Finset.mul_sum]

/-- Replacing the accepted preparation with the failure state changes only
one tensor term. This is the exact algebraic prerequisite for the
trace-distance estimate in the separable-input part of the argument. -/
theorem binary_test_replace_accept [Fintype I] [Fintype S] [Fintype O] [Fintype A]
    [Fintype B] [DecidableEq S] (pass : O → Prop) [DecidablePred pass]
    (M : O → A → Matrix I Unit ℂ) (yes no : B → Matrix J Unit ℂ)
    (X : Matrix (I × S) (I × S) ℂ) :
    krausMap (fun q => amp S (measurePrepareKraus M (fun o => if pass o then yes else no) q)) X -
    krausMap (fun q => amp S (measurePrepareKraus M (fun _ => no) q)) X =
      (preparedState yes - preparedState no) ⊗ₖ
        (∑ o ∈ Finset.univ.filter pass, conditionalSpectator (M o) X) := by
  rw [binary_test_joint_factor pass, measurePrepare_joint_factor,
    sum_kronecker_right, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := pass)]
  have h := kronecker_add (preparedState no)
    (∑ o ∈ Finset.univ.filter pass, conditionalSpectator (M o) X)
    (∑ o ∈ Finset.univ.filter (fun o => ¬pass o), conditionalSpectator (M o) X)
  rw [h, add_sub_add_right_eq_sub]
  ext ⟨j,s⟩ ⟨i,t⟩
  simp [sub_mul]

end Vienna20.Quantum
