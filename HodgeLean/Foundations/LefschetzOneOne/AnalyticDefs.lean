module

public import HodgeLean.Foundations.LefschetzOneOne.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

@[expose] public section

/-! # The two sheaves in the exponential sequence

Both are obtained from the existing algebraic analytification atlas.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 20000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.LefschetzOneOne

/-- The holomorphic structure sheaf as an additive sheaf.
Source: Serre, GAGA, §2; Voisin I, Theorem 11.30. -/
def holomorphicSheaf (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X)) :=
  (sheafCompose _ ((forget₂ CommRingCat RingCat) ⋙ (forget₂ RingCat AddCommGrpCat))).obj
    (f4_analytification X).atlas.holSheafRing

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (U : (TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))ᵒᵖ) :
    (holomorphicSheaf X).obj.obj U =
      AddCommGrpCat.of ((f4_analytification X).atlas.holSubring (U.unop : Set (ComplexPoint X))) := rfl

/-- Units of a ring sheaf, written additively for sheaf cohomology.
Source: Serre, GAGA, Théorème 3; Hartshorne, Algebraic Geometry, III.4.5. -/
def unitSheaf {T : TopCat} (O : TopCat.Sheaf CommRingCat T) :
    TopCat.Sheaf AddCommGrpCat T := by
  letI : CommMonCat.units.IsRightAdjoint := CommGrpCat.forget₂CommMonAdj.isRightAdjoint
  exact (sheafCompose _ commGroupAddCommGroupEquivalence.functor).obj
    ((sheafCompose _ CommMonCat.units).obj
      ((sheafCompose _ (forget₂ CommRingCat CommMonCat)).obj O))

example {T : TopCat} (O : TopCat.Sheaf CommRingCat T)
    (U : (TopologicalSpace.Opens T)ᵒᵖ) :
    (unitSheaf O).obj.obj U = AddCommGrpCat.of (Additive (O.obj.obj U)ˣ) := rfl

theorem analyticHasExt (X : Over (Spec ↧ℂ)) :
    HasExt.{0} (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of (ComplexPoint X))) :=
  inferInstance

attribute [local instance] analyticHasExt

/-- Analytic line-bundle classes are first cohomology of the actual holomorphic units.
Source: Voisin I, §11.2, exponential sequence; Serre, GAGA, Théorème 3. -/
abbrev analyticPicard (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : Type :=
  Sheaf.H.{0} (unitSheaf (f4_analytification X).atlas.holSheafRing) 1

/-- The additive group on analytic line-bundle classes comes from Ext.
Source: Mathlib, CategoryTheory.Abelian.Ext; Voisin I, §11.2. -/
noncomputable instance analyticPicardAddCommGroup (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    AddCommGroup (analyticPicard X) :=
  @Abelian.Ext.instAddCommGroup _ _ _ (analyticHasExt X)
    ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
      (AddCommGrpCat.of (ULift ℤ)))
    (unitSheaf (f4_analytification X).atlas.holSheafRing) 1

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : analyticPicard X := 0

/-- Exponentiation with integral period one on an open set of the analytification.
Source: Voisin I, Theorem 11.30, exponential sequence normalized as exp(2πiz). -/
def expSection (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (f : (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X))) :
    (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)) := by
  refine ⟨fun x ↦ Complex.exp ((2 * Real.pi * Complex.I) * f.1 x), ?_⟩
  intro x i hx
  obtain ⟨N, hN, hxN, G, hG, he⟩ := f.2 x i hx
  refine ⟨N, hN, hxN, fun z ↦ Complex.exp ((2 * Real.pi * Complex.I) * G z),
    (analyticAt_const.mul hG).cexp', ?_⟩
  intro y hy
  change Complex.exp (_ * f.1 y) = Complex.exp (_ * G _)
  rw [he y hy]

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (x : U) : (expSection X U 0).1 x = 1 := by
  simp [expSection]

/-- The nowhere-vanishing exponential section as a unit, with inverse exp(-2πif).
Source: Voisin I, Theorem 11.30. -/
def expUnit (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (f : (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X))) :
    ((f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)))ˣ where
  val := expSection X U f
  inv := expSection X U (-f)
  val_inv := by
    apply Subtype.ext
    funext x
    change Complex.exp _ * Complex.exp _ = (1 : ℂ)
    rw [← Complex.exp_add]
    simp
  inv_val := by
    apply Subtype.ext
    funext x
    change Complex.exp _ * Complex.exp _ = (1 : ℂ)
    rw [← Complex.exp_add]
    simp

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (f : (f4_analytification X).atlas.holSubring (U : Set (ComplexPoint X)))
    (x : U) : ((expUnit X U f).val.1 x) ≠ 0 := Complex.exp_ne_zero _

/-- The sheaf morphism exp(2πi·), with the multiplicative target written additively.
Source: Voisin I, Theorem 11.30. -/
def exponential (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] : holomorphicSheaf X ⟶
      unitSheaf (f4_analytification X).atlas.holSheafRing where
  hom :=
    { app := fun U ↦ AddCommGrpCat.ofHom
        { toFun := fun f ↦ Additive.ofMul (expUnit X U.unop f)
          map_zero' := by
            apply Units.ext
            apply Subtype.ext
            funext x
            change Complex.exp (_ * (0 : ℂ)) = 1
            simp only [mul_zero, Complex.exp_zero]
          map_add' := by
            intro f g
            apply Units.ext
            apply Subtype.ext
            funext x
            change Complex.exp (_ * (f.1 x + g.1 x)) =
              Complex.exp (_ * f.1 x) * Complex.exp (_ * g.1 x)
            rw [mul_add, Complex.exp_add] }
      naturality := by
        intro U V h
        ext f
        apply Units.ext
        rfl }

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (U : (TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))ᵒᵖ)
    (f : (holomorphicSheaf X).obj.obj U) (x : U.unop) :
    (((exponential X).hom.app U f).toMul.val.1 x) =
      Complex.exp ((2 * Real.pi * Complex.I) * f.1 x) := rfl

end HodgeLean.Foundations.LefschetzOneOne
