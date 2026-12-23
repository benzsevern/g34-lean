module

public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

@[expose] public section

/-! # Finite free generators and relations lifted to actual cocycles -/
noncomputable section
universe u
namespace HodgeLean.Foundations.Library.BaseChange

/-- A finite quotient has finite free generators lifted to the original
module, with finite free relations lifted to its original submodule.
The ambient module itself need not be finite or projective.
Source: Hartshorne, Algebraic Geometry, III.12.1, finite approximation of cocycles. -/
theorem finite_quotient_free_presentation
    {R Z : Type u} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup Z] [Module R Z] (B : Submodule R Z)
    [Module.Finite R (Z ⧸ B)] :
    ∃ (n m : ℕ) (l : (Fin n → R) →ₗ[R] Z)
      (d : (Fin m → R) →ₗ[R] (Fin n → R))
      (t : (Fin m → R) →ₗ[R] B),
      Function.Surjective (B.mkQ.comp l) ∧
      l.comp d = B.subtype.comp t ∧
      LinearMap.range d = LinearMap.ker (B.mkQ.comp l) := by
  obtain ⟨n, e, he⟩ := Module.Finite.exists_fin' R (Z ⧸ B)
  obtain ⟨l, hl⟩ := Module.projective_lifting_property B.mkQ e B.mkQ_surjective
  obtain ⟨m, r, hr⟩ := Module.Finite.exists_fin' R (LinearMap.ker e)
  let d := (LinearMap.ker e).subtype.comp r
  have hd (x : Fin m → R) : l (d x) ∈ B := by
    apply (Submodule.Quotient.mk_eq_zero B).mp
    change (B.mkQ.comp l) (d x) = 0
    rw [hl]
    exact (r x).property
  let t : (Fin m → R) →ₗ[R] B := (l.comp d).codRestrict B hd
  refine ⟨n, m, l, d, t, hl ▸ he, ?_, ?_⟩
  · rfl
  · rw [hl]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hr) |>.trans
      (Submodule.range_subtype _)

#print axioms finite_quotient_free_presentation
end HodgeLean.Foundations.Library.BaseChange
