module

public import HodgeLean.Foundations.Library.BaseChange.GeometricSectionMap
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

@[expose] public section

/-! # The specified section-ring pushout on an affine base-change chart -/
noncomputable section
universe u
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace HodgeLean.Foundations.Library.BaseChange

/-- The original coefficient maps, rather than chosen ring equivalences,
form the pushout on every affine chart of a base-change square. -/
theorem affineOpen_sectionRing_isPushout
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of A))
    (p : Y ⟶ X)
    (h : IsPullback p g f (Scheme.TwoAffineOpenCover.specMap R A))
    (U : X.Opens) (hU : IsAffineOpen U) :
    IsPushout (f.constToPresheaf.app (op U))
      (CommRingCat.ofHom (algebraMap R A)) (p.app U)
      (g.constToPresheaf.app (op (p ⁻¹ᵁ U))) := by
  have hh : IsPushout (f.appLE ⊤ U le_top)
      ((Scheme.TwoAffineOpenCover.specMap R A).appTop) (p.app U)
      (g.appLE ⊤ (p ⁻¹ᵁ U) le_top) := by
    have hh := (isIso_pushoutSection_iff h
      (show (⊤ : (Spec (.of A)).Opens) ≤
        Scheme.TwoAffineOpenCover.specMap R A ⁻¹ᵁ ⊤ from le_top)
      (show U ≤ f ⁻¹ᵁ ⊤ from le_top)
      (show p ⁻¹ᵁ U = p ⁻¹ᵁ U ⊓ g ⁻¹ᵁ ⊤ by simp)).mp
      (isIso_pushoutSection_of_isAffineOpen h _ _ _
        (isAffineOpen_top _) (isAffineOpen_top _) hU)
    have he : (Scheme.TwoAffineOpenCover.specMap R A).appLE ⊤ ⊤ le_top =
        (Scheme.TwoAffineOpenCover.specMap R A).appTop := by
      simp only [Scheme.Hom.appLE, homOfLE_refl, op_id, Functor.map_id, Category.comp_id]
      rfl
    rw [he] at hh
    simpa only [Scheme.Hom.appLE_eq_app] using hh
  apply hh.of_iso (Scheme.ΓSpecIso (.of R)) (Iso.refl _)
    (Scheme.ΓSpecIso (.of A)) (Iso.refl _)
  · simp only [Scheme.Hom.constToPresheaf, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.refl_hom, Category.comp_id]
  · exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R A))
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · simp only [Scheme.Hom.constToPresheaf, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.refl_hom, Category.comp_id]

#print axioms affineOpen_sectionRing_isPushout
end HodgeLean.Foundations.Library.BaseChange
