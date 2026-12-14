module

public import Vienna20.WithoutReplacementTail
public import Vienna20.AsymptoticBounds

@[expose] public section


/-! Split a fixed complete outcome string into the uniformly sampled and
untouched parts. Uniform pointwise tails therefore do not require the
complete outcome string, or its physical sources, to be independent. -/
namespace Vienna20.Sampling
open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

variable {α : Type*} [DecidableEq α] {β Ω : Type*}

noncomputable def sampleFrequency (F : Finset α) (k : ℕ) (A : Finset α) : ℝ :=
  ((A ∩ F).card : ℝ) / (k : ℝ)

noncomputable def remainderFrequency (U F : Finset α) (k : ℕ) (A : Finset α) : ℝ :=
  (((U \ A) ∩ F).card : ℝ) / ((U.card-k : ℕ) : ℝ)

noncomputable abbrev splitDeviation (U F : Finset α) (k : ℕ) (γ : ℝ)
    (A : Finset α) : Prop :=
  γ ≤ |sampleFrequency F k A - remainderFrequency U F k A|

noncomputable def splitTailEvent (U F : Finset α) (k : ℕ) (γ : ℝ)
    (A : Finset α) : ℝ :=
  if splitDeviation U F k γ A then 1 else 0

theorem count_split (U F A : Finset α) (hFU : F ⊆ U) :
    (A ∩ F).card + ((U \ A) ∩ F).card = F.card := by
  have h : (U \ A) ∩ F = F \ (A ∩ F) := by
    ext i
    simp only [mem_inter, mem_sdiff]
    constructor
    · rintro ⟨⟨_,h⟩,hi⟩
      exact ⟨hi, fun hj => h hj.1⟩
    · rintro ⟨hi,hj⟩
      exact ⟨⟨hFU hi, fun h => hj ⟨h,hi⟩⟩,hi⟩
  rw [h, add_comm, card_sdiff_add_card_eq_card inter_subset_right]

noncomputable def remainderFraction (U : Finset α) (k : ℕ) : ℝ :=
  ((U.card-k : ℕ) : ℝ) / (U.card : ℝ)

theorem remainderFraction_pos (U : Finset α) {k : ℕ} (hkn : k < U.card) :
    0 < remainderFraction U k := by
  unfold remainderFraction
  exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt hkn) (by exact_mod_cast Nat.zero_lt_of_lt hkn)

theorem remainderFraction_le_one (U : Finset α) {k : ℕ} (hkn : k < U.card) :
    remainderFraction U k ≤ 1 := by
  unfold remainderFraction
  exact (div_le_one (by exact_mod_cast Nat.zero_lt_of_lt hkn)).2
    (by exact_mod_cast Nat.sub_le U.card k)

theorem centered_count_split (U F A : Finset α) {k : ℕ}
    (hFU : F ⊆ U) (hk : 0 < k) (hkn : k < U.card) :
    ((A ∩ F).card : ℝ) - k * markedDensity U F =
      ((k : ℝ) * remainderFraction U k) * (sampleFrequency F k A - remainderFrequency U F k A) := by
  have hCounts : ((A ∩ F).card : ℝ) + (((U \ A) ∩ F).card : ℝ) = (F.card : ℝ) := by
    exact_mod_cast count_split U F A hFU
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have hn' : (U.card : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt hkn)
  have hr' : ((U.card-k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hkn)
  unfold markedDensity remainderFraction sampleFrequency remainderFrequency
  rw [← hCounts]
  have hrReal : ((U.card : ℝ) - k) ≠ 0 := by
    rw [← Nat.cast_sub hkn.le]
    exact hr'
  rw [Nat.cast_sub hkn.le]
  field_simp [hk', hn', hrReal]; ring

theorem split_event_eq (U F A : Finset α) {k : ℕ} (hFU : F ⊆ U)
    (hk : 0 < k) (hkn : k < U.card) (γ : ℝ) :
    splitTailEvent U F k γ A = deviationEvent U F k (remainderFraction U k * γ) A := by
  unfold splitTailEvent deviationEvent splitDeviation
  rw [centered_count_split U F A hFU hk hkn, abs_mul]
  have hp : (0 : ℝ) < k * remainderFraction U k :=
    mul_pos (by exact_mod_cast hk) (remainderFraction_pos U hkn)
  rw [abs_of_pos hp, ← mul_assoc]
  simp only [mul_le_mul_iff_of_pos_left hp]

/-- Comparison of sample with actual remaining positions, not with an
independently generated second sample. -/
theorem sample_remainder_tail (U F : Finset α) {k : ℕ}
    (hFU : F ⊆ U) (hk : 0 < k) (hkn : k < U.card) {γ : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    average U k (splitTailEvent U F k γ) ≤
      2 * Real.exp (- (k : ℝ) * (remainderFraction U k * γ)^2 / 4) := by
  have heq : splitTailEvent U F k γ = deviationEvent U F k (remainderFraction U k * γ) :=
    funext (fun A => split_event_eq U F A hFU hk hkn γ)
  rw [heq]
  have hp := remainderFraction_pos U hkn
  have ht := mul_le_mul (remainderFraction_le_one U hkn) hγ₁ hγ (by norm_num : (0:ℝ) ≤ 1)
  rw [one_mul] at ht
  exact binary_deviation_tail _ _ hFU hkn.le (Nat.zero_lt_of_lt hkn) (mul_nonneg hp.le hγ) ht

def labelSet [DecidableEq β] (U : Finset α) (word : α → β) (a : β) : Finset α :=
  U.filter (fun i => word i = a)

noncomputable def wordBad [DecidableEq β] [Fintype β] (U : Finset α) (k : ℕ) (γ : ℝ)
    (word : α → β) (A : Finset α) : ℝ := by
  classical
  exact if ∃ a, splitDeviation U (labelSet U word a) k γ A then 1 else 0

/-- Union bound for all outcomes of a fixed string of local measurement
results. The alphabet and population may be arbitrary finite types. -/
theorem word_tail [DecidableEq β] [Fintype β] (U : Finset α)
    (word : α → β) {k : ℕ} (hk : 0 < k) (hkn : k < U.card) {γ : ℝ} (hγ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) :
    average U k (wordBad U k γ word) ≤
      (Fintype.card β : ℝ) * (2 * Real.exp (-(k : ℝ) * (remainderFraction U k * γ)^2 / 4)) := by
  classical
  have hh := average_mono_on U k (wordBad U k γ word)
    (fun A => ∑ a, splitTailEvent U (labelSet U word a) k γ A) (fun A _ => by
      unfold wordBad
      split_ifs with he
      · obtain ⟨a,ha⟩ := he
        have h1 : splitTailEvent U (labelSet U word a) k γ A = 1 := by
          unfold splitTailEvent
          rw [ite_eq_left ha]
        rw [← h1]
        have hpos (x : β) (_ : x ∈ univ) : 0 ≤ splitTailEvent U (labelSet U word x) k γ A := by
          unfold splitTailEvent
          split_ifs <;> norm_num
        exact single_le_sum hpos (mem_univ a)
      · exact sum_nonneg (fun a _ => by unfold splitTailEvent; split_ifs <;> norm_num))
  have hEq :
      average U k (fun A => ∑ a, splitTailEvent U (labelSet U word a) k γ A) =
      ∑ a, average U k (splitTailEvent U (labelSet U word a) k γ) := by
    unfold average
    rw [sum_comm, sum_div]
  rw [hEq] at hh
  refine hh.trans ?_
  have hi (a : β) : average U k (splitTailEvent U (labelSet U word a) k γ) ≤
      2 * Real.exp (-(k : ℝ) * (remainderFraction U k * γ)^2 / 4) :=
    sample_remainder_tail _ _ (filter_subset _ _) hk hkn hγ hγ₁
  have hj := sum_le_sum (fun a (_ : a ∈ (univ : Finset β)) => hi a)
  simpa using hj

/-- Averaging over an arbitrary finite law on complete outcome strings.
The uniform choice of sample is independent of that law, but no
independence assumptions are made about the coordinates of the word. -/
theorem mixture_tail [DecidableEq β] [Fintype β] (U : Finset α)
    (W : Ω → α → β) (ps : Finset Ω) (w : Ω → ℝ)
    (hw : ∀ z ∈ ps, 0 ≤ w z) (hws : (∑ z ∈ ps, w z) = 1)
    {k : ℕ} (hk : 0 < k) (hkn : k < U.card) {γ : ℝ}
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    (∑ z ∈ ps, w z * average U k (wordBad U k γ (W z))) ≤
      (Fintype.card β : ℝ) * (2 * Real.exp (-(k : ℝ) * (remainderFraction U k * γ)^2 / 4)) := by
  let c := (Fintype.card β : ℝ) * (2 * Real.exp (-(k : ℝ) * (remainderFraction U k * γ)^2 / 4))
  calc
    _ ≤ ∑ z ∈ ps, w z * c :=
      sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left
        (word_tail U (W z) hk hkn hγ hγ₁) (hw z hz))
    _ = c := by rw [← sum_mul, hws, one_mul]

end Vienna20.Sampling
