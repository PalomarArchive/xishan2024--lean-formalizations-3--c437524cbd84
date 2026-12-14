module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-! The ordered real rate layer of Vienna #20. The relation `Achieves`
is a boundary for the analytic definition of an achievable asymptotic rate.
No existence or optimality of physical protocols is asserted by this relation alone. -/

namespace Vienna20

variable {State Protocol : Type*}

/-- Include the zero-rate baseline even when no positive rate is attainable. -/
def rateSet (Achieves : Protocol → State → State → ℝ → Prop)
    (C : Set Protocol) (a b : State) : Set ℝ :=
  { r | r = 0 ∨ (0 < r ∧ ∃ p ∈ C, Achieves p a b r) }

noncomputable def rate (Achieves : Protocol → State → State → ℝ → Prop)
    (C : Set Protocol) (a b : State) : ℝ :=
  sSup (rateSet Achieves C a b)

theorem rateSet_nonempty (A : Protocol → State → State → ℝ → Prop)
    (C : Set Protocol) (a b : State) : (rateSet A C a b).Nonempty :=
  ⟨0, Or.inl rfl⟩

theorem rateSet_mono (A : Protocol → State → State → ℝ → Prop)
    {C D : Set Protocol} (h : C ⊆ D) (a b : State) :
    rateSet A C a b ⊆ rateSet A D a b := by
  intro r hr
  rcases hr with hz | ⟨hp, p, hC, ha⟩
  · exact Or.inl hz
  · exact Or.inr ⟨hp, p, h hC, ha⟩

theorem rate_nonneg (A : Protocol → State → State → ℝ → Prop)
    (C : Set Protocol) (a b : State) (h : BddAbove (rateSet A C a b)) :
    0 ≤ rate A C a b :=
  le_csSup h (Or.inl rfl)

theorem rate_mono (A : Protocol → State → State → ℝ → Prop)
    {C D : Set Protocol} (h : C ⊆ D) (a b : State)
    (hb : BddAbove (rateSet A D a b)) : rate A C a b ≤ rate A D a b :=
  csSup_le (rateSet_nonempty A C a b) fun _ hr => le_csSup hb (rateSet_mono A h a b hr)

/-- An upper bound on positive achievable rates and achievability strictly
below that bound determine the supremum, without requiring endpoint attainment. -/
theorem rate_eq_of_cut (A : Protocol → State → State → ℝ → Prop)
    (C : Set Protocol) (a b : State) {q : ℝ} (hq : 0 < q)
    (upper : ∀ r, 0 < r → (∃ p ∈ C, A p a b r) → r ≤ q)
    (lower : ∀ r, 0 < r → r < q → ∃ p ∈ C, A p a b r) :
    rate A C a b = q := by
  have hbound : ∀ r ∈ rateSet A C a b, r ≤ q := by
    intro r hr
    rcases hr with hz | ⟨hp, ha⟩
    · rw [hz]
      exact hq.le
    · exact upper r hp ha
  have hb : BddAbove (rateSet A C a b) := ⟨q, hbound⟩
  apply le_antisymm (csSup_le (rateSet_nonempty A C a b) hbound)
  by_contra! hn
  change rate A C a b < q at hn
  let r : ℝ := (rate A C a b + q) / 2
  have hn0 := rate_nonneg A C a b hb
  have hpos : 0 < r := by dsimp [r]; linarith
  have hrq : r < q := by dsimp [r]; linarith
  have hrr : r ≤ rate A C a b := le_csSup hb (Or.inr ⟨hpos, lower r hpos hrq⟩)
  dsimp [r] at hrr
  linarith

/-- Only well-defined, finite rate suprema count in the reversible class. -/
def Reversible (A : Protocol → State → State → ℝ → Prop) (C : Set Protocol) : Prop :=
  (∀ a b, BddAbove (rateSet A C a b)) ∧
  (∀ a b, rate A C a b * rate A C b a = 1)

def IsLeastReversible (A : Protocol → State → State → ℝ → Prop)
    (Eligible : Set Protocol → Prop) (C : Set Protocol) : Prop :=
  Eligible C ∧ Reversible A C ∧ ∀ D, Eligible D → Reversible A D → C ⊆ D

/-- A strictly positive currency fixes all rates if every positive rate below
its ratio is achievable and no larger rate is achievable. -/
structure RateCut (A : Protocol → State → State → ℝ → Prop)
    (C : Set Protocol) (E : State → ℝ) : Prop where
  pos : ∀ a, 0 < E a
  upper : ∀ a b r, 0 < r → (∃ p ∈ C, A p a b r) → r ≤ E a / E b
  lower : ∀ a b r, 0 < r → r < E a / E b → ∃ p ∈ C, A p a b r

theorem RateCut.eq {A : Protocol → State → State → ℝ → Prop}
    {C : Set Protocol} {E : State → ℝ} (h : RateCut A C E) (a b : State) :
    rate A C a b = E a / E b :=
  rate_eq_of_cut A C a b (div_pos (h.pos _) (h.pos _)) (h.upper a b) (h.lower a b)

theorem RateCut.reversible {A : Protocol → State → State → ℝ → Prop}
    {C : Set Protocol} {E : State → ℝ} (h : RateCut A C E) : Reversible A C := by
  constructor
  · intro a b
    refine ⟨E a / E b, ?_⟩
    intro r hr
    rcases hr with h0 | ⟨hp, ha⟩
    · rw [h0]
      exact (div_pos (h.pos _) (h.pos _)).le
    · exact h.upper a b r hp ha
  · intro a b
    rw [h.eq a b, h.eq b a]
    field_simp [ne_of_gt (h.pos a), ne_of_gt (h.pos b)]

/-- This uses both inclusions, taking the better upper bound in opposite directions. -/
theorem roundtrip_le_of_subsets
    {A : Protocol → State → State → ℝ → Prop}
    {C C₀ C₁ : Set Protocol} (h₀ : C ⊆ C₀) (h₁ : C ⊆ C₁)
    (r₀ : Reversible A C₀) (r₁ : Reversible A C₁) (a b : State) :
    rate A C a b * rate A C b a ≤ rate A C₁ a b * rate A C₀ b a := by
  have hback : BddAbove (rateSet A C b a) := by
    obtain ⟨x, hx⟩ := r₀.1 b a
    exact ⟨x, fun _ hr => hx (rateSet_mono A h₀ b a hr)⟩
  exact mul_le_mul (rate_mono A h₁ a b (r₁.1 a b))
    (rate_mono A h₀ b a (r₀.1 b a)) (rate_nonneg A C b a hback)
    (rate_nonneg A C₁ a b (r₁.1 a b))

/-- The worksheet's obstruction, conditional on the two currency rate cuts:
the shared class's optimal round-trip rate is at most 1/2. Here a is the PPT
entangled state and b is a Bell pair; E₀ and E₁ are the two currencies. -/
theorem no_least_of_half_rate_cut
    {A : Protocol → State → State → ℝ → Prop} {Eligible : Set Protocol → Prop}
    {C₀ C₁ : Set Protocol} {E₀ E₁ : State → ℝ}
    (h₀ : RateCut A C₀ E₀) (h₁ : RateCut A C₁ E₁)
    (e₀ : Eligible C₀) (e₁ : Eligible C₁)
    (a b : State) (hb₀ : E₀ b = 1) (hb₁ : E₁ b = 1)
    (ha : E₁ a = E₀ a / 2) :
    (∀ C, C ⊆ C₀ → C ⊆ C₁ → rate A C a b * rate A C b a ≤ 1 / 2) ∧
    ¬ ∃ C, IsLeastReversible A Eligible C := by
  have hhalf : ∀ C, C ⊆ C₀ → C ⊆ C₁ →
      rate A C a b * rate A C b a ≤ 1 / 2 := by
    intro C hc₀ hc₁
    have hh := roundtrip_le_of_subsets hc₀ hc₁ h₀.reversible h₁.reversible a b
    rw [h₁.eq a b, h₀.eq b a, hb₁, hb₀, ha] at hh
    have hp : E₀ a ≠ 0 := ne_of_gt (h₀.pos a)
    have hcancel : (E₀ a / 2 / 1) * (1 / E₀ a) = 1 / 2 := by
      field_simp [hp]
    rwa [hcancel] at hh
  refine ⟨hhalf, ?_⟩
  rintro ⟨C, _, hrev, hmin⟩
  have h := hhalf C (hmin C₀ e₀ h₀.reversible) (hmin C₁ e₁ h₁.reversible)
  rw [hrev.2 a b] at h
  norm_num at h

/-- Specialization to the manuscript's two measures: the regularized Rains
relative entropy vanishes on the PPT witness, while both currencies give one
unit to the Bell pair. The physical RateCut hypotheses remain explicit. -/
theorem no_least_vienna20_rate_layer
    {A : Protocol → State → State → ℝ → Prop} {Eligible : Set Protocol → Prop}
    {C₀ C₁ : Set Protocol} {squashed rains : State → ℝ}
    (h₀ : RateCut A C₀ squashed)
    (h₁ : RateCut A C₁ (fun a => (squashed a + rains a) / 2))
    (e₀ : Eligible C₀) (e₁ : Eligible C₁)
    (ppt bell : State) (hppt : rains ppt = 0)
    (hbellSq : squashed bell = 1) (hbellR : rains bell = 1) :
    (∀ C, C ⊆ C₀ → C ⊆ C₁ → rate A C ppt bell * rate A C bell ppt ≤ 1 / 2) ∧
    ¬ ∃ C, IsLeastReversible A Eligible C := by
  apply no_least_of_half_rate_cut h₀ h₁ e₀ e₁ ppt bell hbellSq
  · rw [hbellSq, hbellR]
    norm_num
  · simp [hppt]

end Vienna20
