module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FrameAtlas
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

@[expose] public section

/-! # Sheaf extensions specified by local analytic frames

Local lifts of the integer generator have differences equal to the actual transition units.
This fixes the extension convention before any Chern comparison is stated.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

namespace FrameExtension
end FrameExtension
open FrameExtension

abbrev FrameExtension.integerSheaf (X : Over (Spec ↧ℂ)) :=
  (TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
    (AddCommGrpCat.of (ULift ℤ))

namespace FrameExtension
end FrameExtension
open FrameExtension

def FrameExtension.integerGenerator (X : Over (Spec ↧ℂ))
    (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) :
    (integerSheaf X).obj.obj (Opposite.op U) :=
  (toSheafify (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
    ((Functor.const _).obj (AddCommGrpCat.of (ULift ℤ)))).app (Opposite.op U) ⟨1⟩

/-- An extension with local integer lifts prescribed by the chosen line frames.
The first lift minus the second is the first-to-second coordinate transition unit.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel,
An Introduction to Homological Algebra, §3.4. -/
structure FrameExtension {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : AnalyticLine X) where
  middle : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X))
  inclusion : unitSheaf (f4_analytification X).atlas.holSheafRing ⟶ middle
  projection : middle ⟶ integerSheaf X
  zero : inclusion ≫ projection = 0
  exact : (ShortComplex.mk inclusion projection zero).ShortExact
  lift : ∀ x : ComplexPoint X, middle.obj.obj (Opposite.op (frameOpen L x))
  lift_generator : ∀ x, projection.hom.app _ (lift x) = integerGenerator X (frameOpen L x)
  overlap : ∀ (x y : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen L y),
    middle.obj.map (homOfLE hx).op (lift x) -
      middle.obj.map (homOfLE hy).op (lift y) =
      inclusion.hom.app (Opposite.op W) (Additive.ofMul (atlasTransition L x y W hx hy))

example {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {L : AnalyticLine X} (F : FrameExtension L) (x : ComplexPoint X) :
    F.projection.hom.app _ (F.lift x) = integerGenerator X (frameOpen L x) :=
  F.lift_generator x

/-- The lift-difference convention reconstructs the first-to-second extension coordinates.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
theorem FrameExtension.overlap_coordinates {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] {L : AnalyticLine X} (F : FrameExtension L)
    (x y : ComplexPoint X) (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen L y)
    (n : ℤ) (a : Additive ((analyticRing X).obj.obj (Opposite.op W))ˣ) :
    F.inclusion.hom.app (Opposite.op W) a + n • F.middle.obj.map (homOfLE hx).op (F.lift x) =
      F.inclusion.hom.app (Opposite.op W)
        (a + n • Additive.ofMul (atlasTransition L x y W hx hy)) +
        n • F.middle.obj.map (homOfLE hy).op (F.lift y) := by
  have h := sub_eq_iff_eq_add.mp (F.overlap x y W hx hy)
  rw [h, smul_add, map_add, map_zsmul]
  ac_rfl

example {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {L : AnalyticLine X} (F : FrameExtension L) (x y : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen L y) :
    F.middle.obj.map (homOfLE hx).op (F.lift x) =
      F.inclusion.hom.app (Opposite.op W) (Additive.ofMul (atlasTransition L x y W hx hy)) +
        F.middle.obj.map (homOfLE hy).op (F.lift y) :=
  sub_eq_iff_eq_add.mp (F.overlap x y W hx hy)

/-- Take the Ext¹ class of a sheaf extension with the prescribed frame coordinates.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5; Weibel, §3.4. -/
def FrameExtension.picardClass {X : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] {L : AnalyticLine X}
    (F : FrameExtension L) : analyticPicard X :=
  ShortComplex.ShortExact.extClass.{0} F.exact

example {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {L : AnalyticLine X} (F : FrameExtension L) : F.picardClass =
      ShortComplex.ShortExact.extClass.{0} F.exact := rfl

/-- A map of extensions inducing identities on the two fixed end sheaves preserves the class.
Source: Weibel, An Introduction to Homological Algebra, §3.4; Mathlib,
ShortComplex.ShortExact.extClass_naturality. -/
theorem FrameExtension.picardClass_eq_of_map {X : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {L M : AnalyticLine X} (F : FrameExtension L) (G : FrameExtension M)
    (m : F.middle ⟶ G.middle) (hi : F.inclusion ≫ m = G.inclusion)
    (hp : m ≫ G.projection = F.projection) : F.picardClass = G.picardClass := by
  let φ : ShortComplex.mk F.inclusion F.projection F.zero ⟶
      ShortComplex.mk G.inclusion G.projection G.zero :=
    { τ₁ := 𝟙 _
      τ₂ := m
      τ₃ := 𝟙 _
      comm₁₂ := by simpa only [Category.id_comp] using hi.symm
      comm₂₃ := by simpa only [Category.comp_id] using hp }
  have h := ShortComplex.ShortExact.extClass_naturality.{0} F.exact G.exact φ
  simpa only [FrameExtension.picardClass, φ, Abelian.Ext.comp_mk₀_id, Abelian.Ext.mk₀_id_comp] using h

example {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {L : AnalyticLine X} (F : FrameExtension L) :
    (𝟙 F.middle) ≫ F.projection = F.projection := Category.id_comp _

#print axioms FrameExtension.overlap_coordinates
#print axioms FrameExtension.picardClass_eq_of_map

end HodgeLean.Foundations.LefschetzOneOne.StageTwo
