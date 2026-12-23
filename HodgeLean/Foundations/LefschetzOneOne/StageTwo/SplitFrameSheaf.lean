module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrameExactness
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrameSurjectivity
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FrameExtension

@[expose] public section

/-! # Sheafification of the frame coordinate sequence -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

abbrev site (X : Over (Spec ↧ℂ)) :=
  Opens.grothendieckTopology (TopCat.of (ComplexPoint X))

abbrev sheafifyFunctor (X : Over (Spec ↧ℂ)) := presheafToSheaf (site X) AddCommGrpCat

/-- The middle sheaf obtained from the actual compatible frame coordinates. -/
def middleSheaf (L : AnalyticLine X) : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X)) :=
  (sheafifyFunctor X).obj (presheaf L)

/-- The fixed unit sheaf maps to the sheafified coordinate presheaf. -/
def sheafInclusion (L : AnalyticLine X) : kernelSheaf X ⟶ middleSheaf L :=
  (sheafificationIso (kernelSheaf X)).hom ≫ (sheafifyFunctor X).map (inclusion L)

/-- The integer projection after sheafification. -/
def sheafProjection (L : AnalyticLine X) :
    middleSheaf L ⟶ (TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
      (AddCommGrpCat.of (ULift ℤ)) :=
  (sheafifyFunctor X).map (projection L)

/-- Naturality of sheafification identifies the actual kernel inclusion on sections. -/
theorem sheafInclusion_hom (L : AnalyticLine X) :
    (sheafInclusion L).hom = inclusion L ≫ toSheafify (site X) (presheaf L) := by
  exact ((sheafificationAdjunction (site X) AddCommGrpCat).unit.naturality
    (inclusion L)).symm

/-- The sheafified projection retains the presheaf integer-coordinate equation. -/
theorem sheafProjection_hom_fac (L : AnalyticLine X) :
    toSheafify (site X) (presheaf L) ≫ (sheafProjection L).hom =
      projection L ≫ toSheafify (site X) (constantIntegers X) := by
  exact ((sheafificationAdjunction (site X) AddCommGrpCat).unit.naturality
    (projection L)).symm

/-- Local integer-coordinate lifts make the sheafified projection an epimorphism. -/
theorem sheafProjection_epi (L : AnalyticLine X) : Epi (sheafProjection L) := by
  haveI : CategoryTheory.Presheaf.IsLocallySurjective (site X) (projection L) :=
    projection_locallySurjective L
  haveI : CategoryTheory.Presheaf.IsLocallySurjective (site X)
      (toSheafify (site X) (constantIntegers X)) := by infer_instance
  haveI : CategoryTheory.Presheaf.IsLocallySurjective (site X)
      (projection L ≫ toSheafify (site X) (constantIntegers X)) :=
    CategoryTheory.Presheaf.isLocallySurjective_comp (site X) _ _
  have h : CategoryTheory.Presheaf.IsLocallySurjective (site X) (sheafProjection L).hom :=
    CategoryTheory.Presheaf.isLocallySurjective_of_isLocallySurjective_fac (site X)
      (sheafProjection_hom_fac L)
  exact (TopCat.Sheaf.isLocallySurjective_iff_epi (sheafProjection L)).mp h

/-- Sheafification retains monicity of the unit-sheaf inclusion. -/
theorem sheafInclusion_mono (L : AnalyticLine X) : Mono (sheafInclusion L) := by
  haveI : Mono (inclusion L) := inclusion_mono L
  haveI : Limits.PreservesFiniteLimits (sheafifyFunctor X) := by infer_instance
  haveI : Mono ((sheafifyFunctor X).map (inclusion L)) := by infer_instance
  dsimp only [sheafInclusion]
  infer_instance

/-- The actual sheaf maps have zero composite. -/
theorem sheafInclusion_projection (L : AnalyticLine X) :
    sheafInclusion L ≫ sheafProjection L = 0 := by
  haveI : (sheafifyFunctor X).Additive := by infer_instance
  dsimp only [sheafInclusion, sheafProjection]
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, inclusion_projection,
    CategoryTheory.Functor.map_zero, Limits.comp_zero]

/-- The sheafified sequence with its kernel identified with the fixed unit sheaf. -/
def sheafComplex (L : AnalyticLine X) :
    ShortComplex (TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X))) :=
  ShortComplex.mk (sheafInclusion L) (sheafProjection L) (sheafInclusion_projection L)

/-- Exactness of the coordinate presheaf sequence passes to the actual sheaf maps. -/
theorem sheafComplex_exact (L : AnalyticLine X) : (sheafComplex L).Exact := by
  haveI : (sheafifyFunctor X).Additive := by infer_instance
  haveI : Limits.PreservesFiniteLimits (sheafifyFunctor X) := by infer_instance
  haveI : Limits.PreservesFiniteColimits (sheafifyFunctor X) := by infer_instance
  let e : sheafComplex L ≅ (coordinateComplex L).map (sheafifyFunctor X) :=
    ShortComplex.isoMk (sheafificationIso (kernelSheaf X)) (Iso.refl _) (Iso.refl _)
      (by
        change (sheafificationIso (kernelSheaf X)).hom ≫ (sheafifyFunctor X).map (inclusion L) =
          ((sheafificationIso (kernelSheaf X)).hom ≫ (sheafifyFunctor X).map (inclusion L)) ≫ 𝟙 _
        rw [Category.comp_id])
      (by
        change 𝟙 _ ≫ (sheafifyFunctor X).map (projection L) =
          (sheafifyFunctor X).map (projection L) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id])
  exact ShortComplex.exact_of_iso e.symm ((coordinateComplex_exact L).map (sheafifyFunctor X))

/-- The actual sheafified frame coordinate sequence is short exact. -/
theorem sheafComplex_shortExact (L : AnalyticLine X) : (sheafComplex L).ShortExact :=
  ShortComplex.ShortExact.mk' (sheafComplex_exact L)
    (sheafInclusion_mono L) (sheafProjection_epi L)

#print axioms sheafComplex_shortExact
#print axioms sheafComplex_exact
#print axioms sheafInclusion_projection
#print axioms sheafInclusion_mono
#print axioms sheafProjection_epi
#print axioms sheafProjection_hom_fac
#print axioms sheafInclusion_hom
#print axioms middleSheaf
#print axioms sheafInclusion
#print axioms sheafProjection
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
