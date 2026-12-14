module

public import Vienna20.SampleRemainder

@[expose] public section


/-! Acceptance conditioning for the manuscript's finite sampling test.
A complete outcome string drawn from an arbitrary finite law is split
using an independent uniform k-subset.  The expected remaining empirical
coordinate conditionally on passing obeys the declared bound. -/
namespace Vienna20.Sampling
open scoped BigOperators
open Finset

variable {α : Type*} [DecidableEq α] {β Ω : Type*}

noncomputable def accepted [DecidableEq β] [Fintype β] (U : Finset α)
    (W : Ω → α → β) (ps : Finset Ω) (μ : β → ℝ) (k : ℕ) (γ : ℝ) :
    Finset (Ω × Finset α) := by
  classical
  exact (ps.product (U.powersetCard k)).filter (fun z =>
    ∀ a, |sampleFrequency (labelSet U (W z.1) a) k z.2 - μ a| ≤ γ)

noncomputable def splitWeight (U : Finset α) (k : ℕ) (w : Ω → ℝ)
    (z : Ω × Finset α) : ℝ := w z.1/(U.card.choose k : ℝ)

theorem remainderFrequency_nonneg (U F A : Finset α) (k : ℕ) :
    0 ≤ remainderFrequency U F k A := by
  unfold remainderFrequency
  positivity

theorem remainderFrequency_le_one (U F A : Finset α) {k : ℕ}
    (hkn : k < U.card) (hA : A ∈ U.powersetCard k) :
    remainderFrequency U F k A ≤ 1 := by
  unfold remainderFrequency
  have h : (0 : ℝ) < (U.card-k : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
  apply (div_le_one h).2
  exact_mod_cast ((card_le_card inter_subset_left).trans
    (le_of_eq (by rw [card_sdiff_of_subset (mem_powersetCard.mp hA).1, (mem_powersetCard.mp hA).2])) :
    ((U \ A) ∩ F).card ≤ U.card-k)

noncomputable def badMassTerm [DecidableEq β] [Fintype β]
    (U : Finset α) (W : Ω → α → β) (w : Ω → ℝ) (k : ℕ) (γ : ℝ)
    (z : Ω × Finset α) : ℝ := by
  classical
  exact if ∃ a, splitDeviation U (labelSet U (W z.1) a) k γ z.2
    then splitWeight U k w z else 0

theorem badMassTerm_eq [DecidableEq β] [Fintype β] (U : Finset α) (W : Ω → α → β)
    (w : Ω → ℝ) (k : ℕ) (γ : ℝ) (z : Ω × Finset α) :
    badMassTerm U W w k γ z = splitWeight U k w z * wordBad U k γ (W z.1) z.2 := by
  classical
  unfold badMassTerm wordBad
  split_ifs <;> simp

theorem full_bad_mass_eq_mixture [DecidableEq β] [Fintype β] (U : Finset α)
    (W : Ω → α → β) (ps : Finset Ω) (w : Ω → ℝ) (k : ℕ) (γ : ℝ) :
    (∑ z ∈ ps.product (U.powersetCard k), badMassTerm U W w k γ z) =
      ∑ z ∈ ps, w z * average U k (wordBad U k γ (W z)) := by
  rw [Finset.product_eq_sprod, Finset.sum_product]
  apply sum_congr rfl
  intro z _
  simp only [badMassTerm_eq, splitWeight, average, ← mul_sum]
  ring

/-- Exact finite counterpart of the estimate used for the post-test mean.
`μ` holds the target probability coordinates and the denominator on the
left is the actual probability of the pass event. -/
theorem conditional_remainder_mean [DecidableEq β] [Fintype β] (U : Finset α)
    (W : Ω → α → β) (ps : Finset Ω) (w : Ω → ℝ) (μ : β → ℝ)
    (hw : ∀ z ∈ ps, 0 ≤ w z) (hws : (∑ z ∈ ps, w z) = 1)
    {k : ℕ} (hk : 0 < k) (hkn : k < U.card) {γ : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (a : β) (hμ₀ : 0 ≤ μ a) (hμ₁ : μ a ≤ 1)
    (hp : 0 < ∑ z ∈ accepted U W ps μ k γ, splitWeight U k w z) :
    let P := accepted U W ps μ k γ
    let p := ∑ z ∈ P, splitWeight U k w z
    let η := (Fintype.card β : ℝ) * (2 * Real.exp (-(k : ℝ) * (remainderFraction U k * γ)^2 / 4))
    |(∑ z ∈ P, splitWeight U k w z * remainderFrequency U (labelSet U (W z.1) a) k z.2) /
      p - μ a| ≤ 2 * γ + η/p := by
  classical
  dsimp only
  let P := accepted U W ps μ k γ
  let good : (Ω × Finset α) → Prop := fun z =>
    ¬∃ b, splitDeviation U (labelSet U (W z.1) b) k γ z.2
  let weight := splitWeight U k w
  let remains : (Ω × Finset α) → ℝ :=
    fun z => remainderFrequency U (labelSet U (W z.1) a) k z.2
  let η := (Fintype.card β : ℝ) * (2 * Real.exp (-(k : ℝ) * (remainderFraction U k * γ)^2 / 4))
  have hmem (z : Ω × Finset α) (hz : z ∈ P) :
      z ∈ ps.product (U.powersetCard k) ∧
      ∀ b, |sampleFrequency (labelSet U (W z.1) b) k z.2 - μ b| ≤ γ :=
    mem_filter.mp hz
  have hw' (z : Ω × Finset α) (hz : z ∈ ps.product (U.powersetCard k)) : 0 ≤ weight z :=
    div_nonneg (hw z.1 (mem_product.mp hz).1) (by positivity)
  have hgood (z : Ω × Finset α) (hz : z ∈ P) (hg : good z) :
      |remains z - μ a| ≤ 2 * γ := by
    have hgap : ¬splitDeviation U (labelSet U (W z.1) a) k γ z.2 :=
      fun he => hg ⟨a,he⟩
    change ¬γ ≤ |sampleFrequency (labelSet U (W z.1) a) k z.2 - remains z| at hgap
    have ht := (hmem z hz).2 a
    calc
      _ = |(remains z - sampleFrequency (labelSet U (W z.1) a) k z.2) +
          (sampleFrequency (labelSet U (W z.1) a) k z.2 - μ a)| := by ring_nf
      _ ≤ |remains z - sampleFrequency (labelSet U (W z.1) a) k z.2| +
          |sampleFrequency (labelSet U (W z.1) a) k z.2 - μ a| := abs_add_le _ _
      _ ≤ _ := by rw [abs_sub_comm]; linarith [lt_of_not_ge hgap]
  have hbad : (∑ z ∈ P, if good z then 0 else weight z) ≤ η := by
    calc
      _ = ∑ z ∈ P, badMassTerm U W w k γ z := by
        apply sum_congr rfl
        intro z _
        simp only [good, badMassTerm, weight]
        split_ifs <;> simp_all
      _ ≤ ∑ z ∈ ps.product (U.powersetCard k), badMassTerm U W w k γ z := by
        apply sum_le_sum_of_subset_of_nonneg (fun z hz => (hmem z hz).1)
        intro z hz _
        unfold badMassTerm
        split_ifs
        · exact hw' z hz
        · norm_num
      _ ≤ η := by
        rw [full_bad_mass_eq_mixture]
        exact mixture_tail U W ps w hw hws hk hkn hγ hγ₁
  exact Vienna20.conditional_tomography_coordinate P good weight remains
    (fun z hz => hw' z (hmem z hz).1) hμ₀ hμ₁ hγ
    (fun z _ => remainderFrequency_nonneg _ _ _ _)
    (fun z hz => remainderFrequency_le_one _ _ _ hkn (mem_product.mp (hmem z hz).1).2)
    hgood hbad hp

end Vienna20.Sampling
