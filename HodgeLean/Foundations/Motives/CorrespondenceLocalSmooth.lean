module

public import HodgeLean.Foundations.Motives.CorrespondenceGraphLocal

@[expose] public section

/-! # Regular stalks on the smooth locus
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- A point of the smooth locus of an integral complex variety has a regular local ring.
Source: Hartshorne, Algebraic Geometry, II.8; EGA IV, 17.5.1. -/
theorem regular_stalk_of_mem_smoothLocus (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [LocallyOfFiniteType X.hom]
    (x : X.left) (hx : x ∈ X.hom.smoothLocus) :
    IsRegularLocalRing (X.left.presheaf.stalk x) := by
  let U := X.hom.smoothLocus
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  letI : IsIntegral U.toScheme := inferInstance
  let Z : Over (Spec ↧ℂ) := Over.mk (U.ι ≫ X.hom)
  letI : IsIntegral Z.left := inferInstanceAs (IsIntegral U.toScheme)
  letI : Smooth Z.hom := by
    change Smooth (U.ι ≫ X.hom)
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq U.ι X.hom]
    ext u
    exact iff_true_intro u.2
  let u : U := ⟨x, hx⟩
  letI : IsRegularLocalRing (U.toScheme.presheaf.stalk u) :=
    a3c_isRegularLocalRing_stalk Z u
  exact IsRegularLocalRing.of_ringEquiv
    (asIso (U.ι.stalkMap u)).commRingCatIsoToRingEquiv.symm

/-- A smooth morphism to an integral complex variety has regular source stalks above
its generic point.
Source: EGA IV, 17.5.1; Hartshorne, Algebraic Geometry, II.8. -/
theorem regular_stalk_smooth_over_generic {A B : Scheme}
    [IsIntegral A] [IsIntegral B]
    (sB : B ⟶ Spec ↧ℂ) [LocallyOfFiniteType sB]
    (g : A ⟶ B) [Smooth g] (a : A) (ha : g a = genericPoint B) :
    IsRegularLocalRing (A.presheaf.stalk a) := by
  let T : Over (Spec ↧ℂ) := Over.mk (g ≫ sB)
  letI : IsIntegral T.left := inferInstanceAs (IsIntegral A)
  letI : LocallyOfFiniteType T.hom := inferInstanceAs (LocallyOfFiniteType (g ≫ sB))
  have hb : g a ∈ sB.smoothLocus := by
    rw [ha]
    exact sB.genericPoint_mem_smoothLocus_of_perfectField
  apply regular_stalk_of_mem_smoothLocus T a
  change ((g ≫ sB).stalkMap a).hom.FormallySmooth
  rw [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp]
  apply RingHom.FormallySmooth.comp
  · exact Scheme.Hom.mem_smoothLocus.mp hb
  · apply Scheme.Hom.mem_smoothLocus.mp
    rw [g.smoothLocus_eq_top]
    trivial

end HodgeLean.Foundations.Motives
