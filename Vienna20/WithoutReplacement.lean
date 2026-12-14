module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section


/-! Uniform sampling from the k-element subsets of a finite population.
The exact binomial moments are counted by pairs (sample, marked subset).
This file does not assume independence of the sampled binary labels. -/
namespace Vienna20.Sampling
open scoped BigOperators
open Finset

variable {α : Type*} [DecidableEq α]

theorem card_samples_containing (U B : Finset α) {k : ℕ}
    (hB : B ⊆ U) (hBk : B.card ≤ k) :
    ((U.powersetCard k).filter (fun A => B ⊆ A)).card =
      (U.card - B.card).choose (k - B.card) := by
  rw [← card_sdiff_of_subset hB, ← card_powersetCard]
  symm
  apply card_nbij' (fun A => A ∪ B) (fun A => A \ B)
  · intro A hA
    obtain ⟨hAU, hc⟩ := mem_powersetCard.mp hA
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset ?_ hB, ?_⟩,
      subset_union_right⟩
    · exact hAU.trans sdiff_subset
    · rw [card_union_of_disjoint (Disjoint.mono_left hAU sdiff_disjoint), hc]
      exact Nat.sub_add_cancel hBk
  · intro A hA
    obtain ⟨hA, hBA⟩ := mem_filter.mp hA
    obtain ⟨hAU, hc⟩ := mem_powersetCard.mp hA
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hAU Subset.rfl, by rw [card_sdiff_of_subset hBA, hc]⟩
  · intro A hA
    exact union_sdiff_cancel_right (Disjoint.mono_left (mem_powersetCard.mp hA).1 sdiff_disjoint)
  · intro A hA
    exact sdiff_union_of_subset (mem_filter.mp hA).2

theorem card_marked_subsets (A F : Finset α) (r : ℕ) :
    (A ∩ F).card.choose r =
      ∑ B ∈ F.powersetCard r, if B ⊆ A then 1 else 0 := by
  rw [Finset.sum_boole, ← card_powersetCard]
  congr 1
  ext B
  simp only [mem_powersetCard, mem_filter, subset_inter_iff]
  tauto

/-- Exact binomial moment count by summing twice over pairs of subsets. -/
theorem binomial_moment_count (U F : Finset α) {k r : ℕ}
    (hFU : F ⊆ U) (hrk : r ≤ k) :
    (∑ A ∈ U.powersetCard k, (A ∩ F).card.choose r) =
      F.card.choose r * (U.card - r).choose (k - r) := by
  simp_rw [card_marked_subsets]
  rw [Finset.sum_comm]
  rw [← card_powersetCard]
  refine (sum_congr rfl (g := fun _ => (U.card-r).choose (k-r)) ?_).trans ?_
  · intro B hB
    obtain ⟨hBF, hc⟩ := mem_powersetCard.mp hB
    rw [Finset.sum_boole, card_samples_containing U B (hBF.trans hFU) (hc ▸ hrk), hc]
    rfl
  · simp

/-- Probability that a given ordered string of distinct positions lies in
the marked population is no larger than the corresponding probability
under independent marking of each position. -/
theorem desc_ratio_le {m n : ℕ} (hmn : m ≤ n) (hn : 0 < n) :
    ∀ r ≤ m, (m.descFactorial r : ℝ) / (n.descFactorial r : ℝ) ≤
      ((m : ℝ) / (n : ℝ)) ^ r := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    have hrn : r < n := lt_of_lt_of_le hr hmn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hnr : (0 : ℝ) < (n-r : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hrn
    have hcross : (m-r : ℕ) / (n-r : ℕ) ≤ (m : ℝ)/(n : ℝ) := by
      apply (div_le_div_iff₀ hnr hn').2
      rw [Nat.cast_sub (by omega : r ≤ m), Nat.cast_sub (by omega : r ≤ n)]
      have hreal : (m : ℝ) ≤ n := by exact_mod_cast hmn
      nlinarith [mul_nonneg (sub_nonneg.mpr hreal) (show (0 : ℝ) ≤ r by positivity)]
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm, pow_succ']
    exact mul_le_mul hcross (ih (by omega)) (by positivity) (by positivity)

theorem choose_ratio_le {m n r : ℕ} (hmn : m ≤ n) (hn : 0 < n) :
    (m.choose r : ℝ) / (n.choose r : ℝ) ≤ ((m : ℝ)/(n : ℝ)) ^ r := by
  by_cases h : r ≤ m
  · have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
    have hd := desc_ratio_le hmn hn r h
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hfac] at hd
    exact hd
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h), Nat.cast_zero, zero_div]
    positivity

noncomputable def average (U : Finset α) (k : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ A ∈ U.powersetCard k, f A) / (U.card.choose k : ℝ)

theorem average_binomial (U F : Finset α) {k r : ℕ}
    (hFU : F ⊆ U) (hk : k ≤ U.card) (hrk : r ≤ k) (hn : 0 < U.card) :
    average U k (fun A => ((A ∩ F).card.choose r : ℝ)) ≤
      (k.choose r : ℝ) * ((F.card : ℝ)/(U.card : ℝ)) ^ r := by
  have hcc := binomial_moment_count U F hFU hrk
  have hreal : (∑ A ∈ U.powersetCard k, ((A ∩ F).card.choose r : ℝ)) =
      (F.card.choose r : ℝ) * ((U.card-r).choose (k-r) : ℝ) := by
    exact_mod_cast hcc
  have hchoose : (U.card.choose k : ℝ) * (k.choose r : ℝ) =
      (U.card.choose r : ℝ) * ((U.card-r).choose (k-r) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n:=U.card) hrk
  have hpos : (0 : ℝ) < U.card.choose k := by exact_mod_cast Nat.choose_pos hk
  have hposr : (0 : ℝ) < U.card.choose r := by exact_mod_cast Nat.choose_pos (hrk.trans hk)
  have hEq : (F.card.choose r : ℝ) * ((U.card-r).choose (k-r) : ℝ) /
      (U.card.choose k : ℝ) = (k.choose r : ℝ) * ((F.card.choose r : ℝ)/(U.card.choose r : ℝ)) := by
    field_simp
    linear_combination (-(F.card.choose r : ℝ)) * hchoose
  rw [average, hreal, hEq]
  exact mul_le_mul_of_nonneg_left (choose_ratio_le (card_le_card hFU) hn) (by positivity)

/-- Uniform fixed-size subset MGF domination for a marked population. -/
theorem binomial_mgf_bound (U F : Finset α) {k : ℕ}
    (hFU : F ⊆ U) (hk : k ≤ U.card) (hn : 0 < U.card) {t : ℝ} (ht : 0 ≤ t) :
    average U k (fun A => (1+t)^((A ∩ F).card)) ≤
      (1 + (F.card : ℝ)/(U.card : ℝ)*t)^k := by
  have hcast (A : Finset α) (hA : A ∈ U.powersetCard k) : (A ∩ F).card ≤ k := by
    rw [← (mem_powersetCard.mp hA).2]
    exact card_le_card inter_subset_left
  have hpow (A : Finset α) (hA : A ∈ U.powersetCard k) :
      (1+t)^((A ∩ F).card) =
        ∑ r ∈ range (k+1), t^r * ((A ∩ F).card.choose r : ℝ) := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one]
    have hh := hcast A hA
    apply sum_subset (range_mono (by omega))
    intro r hr hr'
    have hp : (A ∩ F).card < r := by
      simp only [mem_range] at hr'
      omega
    simp [Nat.choose_eq_zero_of_lt hp]
  have hp' : (0 : ℝ) < U.card.choose k := by exact_mod_cast Nat.choose_pos hk
  calc
    average U k (fun A => (1+t)^((A ∩ F).card)) =
        ∑ r ∈ range (k+1), t^r * average U k (fun A => ((A ∩ F).card.choose r : ℝ)) := by
      unfold average
      rw [sum_congr rfl hpow, sum_comm, sum_div]
      apply sum_congr rfl
      intro r _
      rw [← mul_sum, mul_div_assoc]
    _ ≤ ∑ r ∈ range (k+1), t^r * ((k.choose r : ℝ) * ((F.card : ℝ)/(U.card : ℝ)) ^ r) := by
      apply sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_left (average_binomial U F hFU hk (Nat.lt_succ_iff.mp (mem_range.mp hr)) hn)
        (by positivity)
    _ = _ := by
      conv_rhs => rw [add_comm, add_pow]
      apply sum_congr rfl
      intro r _
      simp only [one_pow, mul_one, mul_pow]
      ring

end Vienna20.Sampling
