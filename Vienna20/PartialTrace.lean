module

public import Vienna20.OperationalGain
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace Vienna20.Operational
open scoped BigOperators Matrix
open Matrix Finset
variable {I J S : Type*}
noncomputable def traceOutRight [Fintype S] (X : Matrix (I × S) (I × S) ℂ) : Matrix I I ℂ :=
  fun i j => ∑ s, X (i,s) (j,s)
noncomputable def traceOutLeft [Fintype S] (X : Matrix (S × I) (S × I) ℂ) : Matrix I I ℂ :=
  fun i j => ∑ s, X (s,i) (s,j)
theorem traceOutRight_gram [Fintype S] {X : Matrix (I × S) (I × S) ℂ}
    (h : Quantum.GramPositive X) : Quantum.GramPositive (traceOutRight X) := by
  obtain ⟨r,V,rfl⟩ := h
  let e := Fintype.equivFin (S × Fin r)
  let M : Matrix I (Fin (Fintype.card (S × Fin r))) ℂ :=
    fun i j => V (i,(e.symm j).1) (e.symm j).2
  refine ⟨_,M,?_⟩
  ext i j
  simp only [traceOutRight, Matrix.mul_apply, Matrix.conjTranspose_apply, M]
  rw [← Fintype.sum_prod_type (f := fun a : S × Fin r => V (i,a.1) a.2 * star (V (j,a.1) a.2))]
  exact (e.symm.sum_comp fun a => V (i,a.1) a.2 * star (V (j,a.1) a.2)).symm
theorem traceOutLeft_gram [Fintype S] {X : Matrix (S × I) (S × I) ℂ}
    (h : Quantum.GramPositive X) : Quantum.GramPositive (traceOutLeft X) :=
  traceOutRight_gram (reindex_gramPositive (Equiv.prodComm I S) h)
theorem trace_traceOutRight [Fintype I] [Fintype S] (X : Matrix (I × S) (I × S) ℂ) :
    trace (traceOutRight X) = trace X := by
  simp only [trace, Matrix.diag, traceOutRight, Fintype.sum_prod_type]
theorem trace_traceOutLeft [Fintype I] [Fintype S] (X : Matrix (S × I) (S × I) ℂ) :
    trace (traceOutLeft X) = trace X := by
  simp only [trace, Matrix.diag, traceOutLeft, Fintype.sum_prod_type]
  exact sum_comm
structure DensityOn (I : Type*) [Fintype I] where
  mat : Matrix I I ℂ
  positive : Quantum.GramPositive mat
  normed : trace mat = 1
def Density.toOn {d : Dim} (X : Density d) : DensityOn (Wire d) := ⟨X.mat,X.positive,X.normed⟩
def DensityOn.reindex [Fintype I] [Fintype J] (X : DensityOn I) (e : J ≃ I) : DensityOn J where
  mat := fun i j => X.mat (e i) (e j)
  positive := reindex_gramPositive e X.positive
  normed := (reindex_trace e X.mat).trans X.normed
noncomputable def DensityOn.discardRight [Fintype I] [Fintype S] (X : DensityOn (I × S)) : DensityOn I where
  mat := traceOutRight X.mat
  positive := traceOutRight_gram X.positive
  normed := (trace_traceOutRight X.mat).trans X.normed
noncomputable def DensityOn.discardLeft [Fintype I] [Fintype S] (X : DensityOn (S × I)) : DensityOn I where
  mat := traceOutLeft X.mat
  positive := traceOutLeft_gram X.positive
  normed := (trace_traceOutLeft X.mat).trans X.normed
end Vienna20.Operational
