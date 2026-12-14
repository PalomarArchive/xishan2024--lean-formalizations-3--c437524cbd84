module

public import Vienna20.Tiles

@[expose] public section


/-! Exact integer density-matrix identities for the Tiles PPT witness,
with trace-normalized density matrix Q / 72. -/
namespace Vienna20.Tiles

abbrev Ix := Fin 3 × Fin 3

def w (i : Fin 5) (k : Ix) : ℤ := V i k.1 * V (perm i) k.2

def sum9 (f : Ix → ℤ) : ℤ :=
  f (0,0) + f (0,1) + f (0,2) + f (1,0) + f (1,1) + f (1,2) +
    f (2,0) + f (2,1) + f (2,2)

def scale (i : Fin 5) : ℤ := ![9, 9, 9, 9, 2] i

/-- Multiplying each normalized product projector by 18 clears denominators. -/
theorem scale_correct : ∀ i, scale i * sum9 (fun a => w i a * w i a) = 18 := by decide

def Q (a b : Ix) : ℤ :=
  (if a = b then 18 else 0) -
    (scale 0 * w 0 a * w 0 b + scale 1 * w 1 a * w 1 b +
      scale 2 * w 2 a * w 2 b + scale 3 * w 3 a * w 3 b + scale 4 * w 4 a * w 4 b)

theorem Q_symmetric : ∀ a b, Q a b = Q b a := by decide

/-- Q/72 = (Q/36)ᵀ · (Q/36), giving the exact Gram certificate for positivity. -/
theorem Q_gram : ∀ a b, sum9 (fun k => Q k a * Q k b) = 18 * Q a b := by decide

theorem Q_trace : sum9 (fun a => Q a a) = 72 := by decide

/-- The partial transpose on Bob is fixed. -/
theorem Q_partial_transpose : ∀ a b : Ix, Q (a.1, b.2) (b.1, a.2) = Q a b := by decide

/-- The (scaled) state annihilates each of the five product directions. -/
theorem Q_kills_tiles : ∀ a i, sum9 (fun b => Q a b * w i b) = 0 := by decide

end Vienna20.Tiles
