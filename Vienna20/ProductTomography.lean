module

public import Vienna20.LocalTomography

@[expose] public section


namespace Vienna20.Quantum
open scoped BigOperators Matrix Kronecker
open Matrix Finset
variable {I : Type*}

/-- The effects of a rank-one POVM distinguish arbitrary matrices for the
bilinear trace pairing (so in particular distinguish density operators). -/
def Separates [Fintype I] {O : Type*} (M : O → Matrix I Unit ℂ) : Prop :=
  ∀ X Y : Matrix I I ℂ, (∀ o, trace (M o * (M o)ᴴ * X) = trace (M o * (M o)ᴴ * Y)) → X = Y

theorem conditionalTerm_entries [Fintype I] {J : Type*} [Fintype J] [DecidableEq J]
    (m : Matrix I Unit ℂ) (X : Matrix (I × J) (I × J) ℂ) (a b : J) :
    conditionalTerm m X a b = ∑ j : I, (∑ i : I, star (m i ()) * X (i,a) (j,b)) * m j () := by
  unfold conditionalTerm ununit amp
  simp only [Matrix.mul_apply, sum_prod_type_explicit, Matrix.conjTranspose_apply,
    kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp [eq_comm]

/-- Local informational completeness is retained on the tensor product. -/
theorem tensor_separates [Fintype I] {J O P : Type*} [Fintype J] [DecidableEq J]
    (M : O → Matrix I Unit ℂ) (N : P → Matrix J Unit ℂ)
    (hM : Separates M) (hN : Separates N) : Separates (fun o : O × P => tensorColumn (M o.1) (N o.2)) := by
  intro X Y h
  have hcond (o : O) : conditionalTerm (M o) X = conditionalTerm (M o) Y := by
    apply hN
    intro p
    simpa only [tensorColumn_outer, ← conditionalTerm_born] using h (o,p)
  ext ⟨i,a⟩ ⟨j,b⟩
  let Xab : Matrix I I ℂ := fun i j => X (i,a) (j,b)
  let Yab : Matrix I I ℂ := fun i j => Y (i,a) (j,b)
  have hs : Xab = Yab := by
    apply hM
    intro o
    rw [← Matrix.trace_mul_cycle (M o)ᴴ Xab (M o), ← Matrix.trace_mul_cycle (M o)ᴴ Yab (M o)]
    have h' := congrArg (fun Q : Matrix J J ℂ => Q a b) (hcond o)
    simpa only [conditionalTerm_entries, Matrix.trace, Matrix.diag, Fintype.sum_unique,
      Unique.default_eq, Matrix.mul_apply, Matrix.conjTranspose_apply, Xab, Yab] using! h'
  exact congrArg (fun Q : Matrix I I ℂ => Q i j) hs

variable {J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Nonempty I] [Nonempty J]

abbrev TomographyOutcome (K : Type*) := K × (K × Fin 4)

/-- Explicit locally implementable single-pair measurement. -/
noncomputable def pairTomography (o : TomographyOutcome I × TomographyOutcome J) : Matrix (I × J) Unit ℂ :=
  tensorColumn (localTomography o.1) (localTomography o.2)

theorem pairTomography_complete :
    (∑ o : TomographyOutcome I × TomographyOutcome J, pairTomography o * (pairTomography o)ᴴ) =
      (1 : Matrix (I × J) (I × J) ℂ) := by
  simp only [pairTomography, tensorColumn_outer]
  exact product_effects_complete _ _ localTomography_complete localTomography_complete

theorem pairTomography_separates :
    Separates (pairTomography : TomographyOutcome I × TomographyOutcome J → Matrix (I × J) Unit ℂ) :=
  tensor_separates _ _ (fun _ _ => localTomography_injective) (fun _ _ => localTomography_injective)

end Vienna20.Quantum
