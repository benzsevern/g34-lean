module

public import HodgeLean.Foundations.LefschetzOneOne.AnalyticDefs
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.Defs

@[expose] public section

/-! # The ringed analytification map

Regular sections are evaluated on their actual analytic domains before module pullback.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.LefschetzOneOne

/-- The continuous map from analytic complex points to the Zariski space.
Source: Serre, GAGA, §2; Point.isOpen_overOpen. -/
def analyticToZariski (X : Over (Spec ↧ℂ)) :
    TopCat.of (ComplexPoint X) ⟶ TopCat.of X.left :=
  TopCat.ofHom ⟨Point.underlying, continuous_def.mpr
    (fun _ h ↦ Point.isOpen_overOpen ⟨_, h⟩)⟩

example (x : ComplexPoint HodgeLean.Foundations.Curves.E) :
    analyticToZariski _ x = x.underlying := rfl

/-- Regular functions as holomorphic functions on the inverse image of a Zariski open.
Source: Serre, GAGA, §2; f4_isHolFun_evaluate. -/
def regularToHolomorphic (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (U : X.left.Opens) :
    Γ(X.left, U) →+* (f4_analytification X).atlas.holSubring
      (Point.overOpen U : Set (ComplexPoint X)) where
  toFun s := ⟨fun x ↦ Point.evaluate U s x.1, f4_isHolFun_evaluate X U s⟩
  map_zero' := by
    apply Subtype.ext
    funext x
    change Point.evaluate U 0 x.1 = 0
    simp [Point.evaluate, show x.1.underlying ∈ U from x.2]
  map_one' := by
    apply Subtype.ext
    funext x
    change Point.evaluate U 1 x.1 = 1
    simp [Point.evaluate, show x.1.underlying ∈ U from x.2]
  map_add' s t := by
    apply Subtype.ext
    funext x
    change Point.evaluate U (s + t) x.1 = Point.evaluate U s x.1 + Point.evaluate U t x.1
    simp [Point.evaluate, show x.1.underlying ∈ U from x.2]
  map_mul' s t := by
    apply Subtype.ext
    funext x
    change Point.evaluate U (s * t) x.1 = Point.evaluate U s x.1 * Point.evaluate U t x.1
    simp [Point.evaluate, show x.1.underlying ∈ U from x.2]

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (U : X.left.Opens) (x : Point.OverOpen (X := X) U) :
    (regularToHolomorphic X U (2 : Γ(X.left, U))).1 x = (2 : ℂ) := by
  change Point.evaluate U (2 : Γ(X.left, U)) x.1 = 2
  rw [← Point.evaluationHom_apply]
  exact map_ofNat _ _

/-- The morphism of ring sheaves defining algebraic analytification.
Source: Serre, GAGA, §2, the homomorphism from regular to holomorphic functions. -/
def analytificationRingMap (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] :
    X.left.ringCatSheaf ⟶ (TopCat.Sheaf.pushforward RingCat (analyticToZariski X)).obj
      ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
        (f4_analytification X).atlas.holSheafRing) where
  hom :=
    { app := fun U ↦ RingCat.ofHom (regularToHolomorphic X U.unop)
      naturality := by
        intro U V h
        apply RingCat.hom_ext
        apply RingHom.ext
        intro s
        apply Subtype.ext
        funext x
        exact (Point.evaluate_res h.unop.le s x.1 x.2).symm }

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (U : X.left.Opens) (s : Γ(X.left, U))
    (x : Point.OverOpen (X := X) U) :
    ((analytificationRingMap X).hom.app (Opposite.op U) s).1 x =
      Point.evaluate U s x.1 := rfl

end HodgeLean.Foundations.LefschetzOneOne
