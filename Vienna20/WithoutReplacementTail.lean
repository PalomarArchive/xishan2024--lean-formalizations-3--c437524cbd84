module

public import Vienna20.WithoutReplacement

@[expose] public section


/-! An exponential deviation bound for uniform fixed-size subsets, obtained from a quadratic exponential bound. -/
namespace Vienna20.Sampling
open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

variable {α : Type*} [DecidableEq α]

noncomputable def markedDensity (U F : Finset α) : ℝ := (F.card : ℝ) / (U.card : ℝ)

noncomputable def upperEvent (U F : Finset α) (k : ℕ) (δ : ℝ) (A : Finset α) : ℝ :=
  if (k : ℝ) * (markedDensity U F + δ) ≤ ((A ∩ F).card : ℝ) then 1 else 0

noncomputable def lowerEvent (U F : Finset α) (k : ℕ) (δ : ℝ) (A : Finset α) : ℝ :=
  if ((A ∩ F).card : ℝ) ≤ (k : ℝ) * (markedDensity U F - δ) then 1 else 0

noncomputable def deviationEvent (U F : Finset α) (k : ℕ) (δ : ℝ)
    (A : Finset α) : ℝ :=
  if (k : ℝ) * δ ≤ |((A ∩ F).card : ℝ) - k * markedDensity U F| then 1 else 0

theorem markedDensity_nonneg (U F : Finset α) : 0 ≤ markedDensity U F := by
  unfold markedDensity
  positivity

theorem markedDensity_le_one (U F : Finset α) (hFU : F ⊆ U) (hn : 0 < U.card) :
    markedDensity U F ≤ 1 := by
  have hn' : (0 : ℝ) < U.card := by exact_mod_cast hn
  exact (div_le_one hn').2 (by exact_mod_cast Finset.card_le_card hFU)

theorem average_mono_on (U : Finset α) (k : ℕ) (f g : Finset α → ℝ)
    (hfg : ∀ A ∈ U.powersetCard k, f A ≤ g A) :
    average U k f ≤ average U k g := by
  unfold average
  exact div_le_div_of_nonneg_right (sum_le_sum hfg) (by positivity)

theorem average_exp_bound (U F : Finset α) {k : ℕ}
    (hFU : F ⊆ U) (hk : k ≤ U.card) (hn : 0 < U.card)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    average U k (fun A => Real.exp (θ * ((A ∩ F).card : ℝ))) ≤
      Real.exp (k * (markedDensity U F * θ + θ^2)) := by
  let t := Real.exp θ - 1
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.one_le_exp hθ)
  have hh := binomial_mgf_bound U F hFU hk hn ht
  have hExp (A : Finset α) : (1+t)^((A ∩ F).card) =
      Real.exp (θ * ((A ∩ F).card : ℝ)) := by
    have h : 1+t = Real.exp θ := by dsimp [t]; ring
    rw [h, ← Real.exp_nat_mul, mul_comm]
  simp_rw [hExp] at hh
  refine hh.trans ?_
  change (1 + markedDensity U F * t)^k ≤ _
  have hq := markedDensity_nonneg U F
  have hq₁ := markedDensity_le_one U F hFU hn
  have hRem := Real.abs_exp_sub_one_sub_id_le (show |θ| ≤ 1 by rwa [abs_of_nonneg hθ])
  have ht' : t ≤ θ + θ^2 := by
    dsimp [t]
    linarith [(abs_le.mp hRem).2]
  have hp : markedDensity U F * t ≤ markedDensity U F * θ + θ^2 := by
    calc
      _ ≤ markedDensity U F * (θ + θ^2) := mul_le_mul_of_nonneg_left ht' hq
      _ = markedDensity U F * θ + markedDensity U F * θ^2 := by ring
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hq₁ (sq_nonneg θ)]
  have hBase : 1 + markedDensity U F * t ≤
      Real.exp (markedDensity U F * θ + θ^2) := by
    linarith [Real.add_one_le_exp (markedDensity U F * θ + θ^2)]
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) hBase _

/-- Bound the upper tail for the number of marked elements in the sample. -/
theorem upper_tail (U F : Finset α) {k : ℕ}
    (hFU : F ⊆ U) (hk : k ≤ U.card) (hn : 0 < U.card)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    average U k (upperEvent U F k δ) ≤ Real.exp (- (k : ℝ) * δ^2 / 4) := by
  let θ := δ/2
  let l := θ * (k : ℝ) * (markedDensity U F + δ)
  let r := (k : ℝ) * (markedDensity U F * θ + θ^2)
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ₁ : θ ≤ 1 := by dsimp [θ]; linarith
  have h := average_mono_on U k
    (fun A => upperEvent U F k δ A * Real.exp l)
    (fun A => Real.exp (θ * ((A ∩ F).card : ℝ))) (fun A _ => by
      unfold upperEvent
      split_ifs with hp
      · rw [one_mul, Real.exp_le_exp]
        dsimp [l]
        calc
          θ * k * (markedDensity U F + δ) = θ * (k * (markedDensity U F + δ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hp hθ
      · simp [Real.exp_nonneg])
  have hf : average U k (fun A => upperEvent U F k δ A * Real.exp l) =
      average U k (upperEvent U F k δ) * Real.exp l := by
    rw [average, average, ← sum_mul]
    ring
  rw [hf] at h
  have hb : average U k (upperEvent U F k δ) * Real.exp l ≤ Real.exp r :=
    h.trans (average_exp_bound U F hFU hk hn hθ hθ₁)
  have hx := (le_div_iff₀ (Real.exp_pos l)).2 hb
  rw [← Real.exp_sub] at hx
  have hr : r-l = -(k:ℝ)*δ^2/4 := by dsimp [r,l,θ]; ring
  rwa [hr] at hx

theorem complement_density (U F : Finset α) (hFU : F ⊆ U) (hn : 0 < U.card) :
    markedDensity U (U \ F) = 1 - markedDensity U F := by
  have hn' : (U.card : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold markedDensity
  rw [card_sdiff_of_subset hFU, Nat.cast_sub (card_le_card hFU)]
  field_simp

theorem card_inter_compl (U A F : Finset α) (hAU : A ⊆ U) :
    (A ∩ (U \ F)).card = A.card - (A ∩ F).card := by
  have h : A ∩ (U \ F) = A \ (A ∩ F) := by
    ext i
    simp only [mem_inter, mem_sdiff]
    constructor
    · tauto
    · rintro ⟨hi, hj⟩
      exact ⟨hi, hAU hi, fun k => hj ⟨hi,k⟩⟩
  rw [h, card_sdiff_of_subset inter_subset_left]

theorem lowerEvent_eq_upper_compl (U F A : Finset α) {k : ℕ}
    (hFU : F ⊆ U) (hA : A ∈ U.powersetCard k) (hn : 0 < U.card) (δ : ℝ) :
    lowerEvent U F k δ A = upperEvent U (U \ F) k δ A := by
  obtain ⟨hAU, hc⟩ := mem_powersetCard.mp hA
  unfold lowerEvent upperEvent
  rw [complement_density U F hFU hn, card_inter_compl U A F hAU,
    Nat.cast_sub (card_le_card inter_subset_left), hc]
  congr 1
  apply propext
  constructor <;> intro h <;> nlinarith only [h]

theorem lower_tail (U F : Finset α) {k : ℕ}
    (hFU : F ⊆ U) (hk : k ≤ U.card) (hn : 0 < U.card)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    average U k (lowerEvent U F k δ) ≤ Real.exp (- (k : ℝ) * δ^2 / 4) := by
  have hEq : average U k (lowerEvent U F k δ) = average U k (upperEvent U (U \ F) k δ) := by
    unfold average
    rw [sum_congr rfl (fun A hA => lowerEvent_eq_upper_compl U F A hFU hA hn δ)]
  rw [hEq]
  exact upper_tail _ _ sdiff_subset hk hn hδ hδ₁

/-- A two-sided probability bound for a fixed binary label string,
with uniformly sampled coordinates and no replacement. -/
theorem binary_deviation_tail (U F : Finset α) {k : ℕ}
    (hFU : F ⊆ U) (hk : k ≤ U.card) (hn : 0 < U.card)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    average U k (deviationEvent U F k δ) ≤ 2 * Real.exp (- (k : ℝ) * δ^2 / 4) := by
  have h := average_mono_on U k (deviationEvent U F k δ)
    (fun A => upperEvent U F k δ A + lowerEvent U F k δ A) (fun A _ => by
      unfold deviationEvent upperEvent lowerEvent
      by_cases hu : (k : ℝ) * (markedDensity U F + δ) ≤ ((A ∩ F).card : ℝ)
      · rw [ite_eq_left hu]
        split_ifs <;> norm_num
      by_cases hl : ((A ∩ F).card : ℝ) ≤ (k : ℝ) * (markedDensity U F - δ)
      · rw [ite_eq_left hl, ite_eq_right hu]
        split_ifs <;> norm_num
      have hd : ¬(k : ℝ) * δ ≤ |((A ∩ F).card : ℝ) - k * markedDensity U F| := by
        rw [le_abs]
        push Not at hu hl
        rintro (h | h) <;> nlinarith only [h, hu, hl]
      simp [hu, hl, hd])
  have hf : average U k (fun A => upperEvent U F k δ A + lowerEvent U F k δ A) =
      average U k (upperEvent U F k δ) + average U k (lowerEvent U F k δ) := by
    simp only [average, sum_add_distrib, add_div]
  rw [hf] at h
  linarith [h, upper_tail U F hFU hk hn hδ hδ₁, lower_tail U F hFU hk hn hδ hδ₁]

end Vienna20.Sampling
