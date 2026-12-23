module

public import HodgeLean.Foundations.Library.BaseChange.InitialColumnQuasiIso
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- Extending the horizontal direction by zero preserves columnwise
quasi-isomorphisms, including in the newly added negative columns.
Source: Hartshorne, Algebraic Geometry, III.4.5, first-quadrant extension. -/
theorem extend_columns_quasiIso
    {R : Type u} [CommRing R]
    (B D : CochainComplex (CochainComplex (ModuleCat.{u} R) ℤ) ℕ)
    (φ : B ⟶ D) (hφ : ∀ a, QuasiIso (φ.f a)) (a : ℤ) :
    QuasiIso ((HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat).f a) := by
  by_cases ha : 0 ≤ a
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    have : QuasiIso (φ.f n) := hφ n
    rw [HomologicalComplex.extendMap_f φ ComplexShape.embeddingUpNat
      (i := n) (i' := (n : ℤ)) rfl]
    infer_instance
  · have hB : Limits.IsZero ((B.extend ComplexShape.embeddingUpNat).X a) := by
      apply HomologicalComplex.isZero_extend_X
      intro n
      change (n : ℤ) ≠ a
      omega
    have hD : Limits.IsZero ((D.extend ComplexShape.embeddingUpNat).X a) := by
      apply HomologicalComplex.isZero_extend_X
      intro n
      change (n : ℤ) ≠ a
      omega
    have := hB.isIso hD ((HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat).f a)
    infer_instance

#print axioms extend_columns_quasiIso
end HodgeLean.Foundations.Library.BaseChange
