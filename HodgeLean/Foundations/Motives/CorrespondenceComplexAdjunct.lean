module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamFilteredPullback
public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonFunctorial

@[expose] public section

/-! # Inverse-image adjuncts of analytic complex maps
-/

noncomputable section
open CategoryTheory TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The sheaf inverse-image adjunction applied degreewise to a map of complexes. -/
def sheafComplexPullbackAdjunct {A B : TopCat.{0}} (q : A ⟶ B)
    {K : CochainComplex (TopCat.Sheaf AddCommGrpCat B) ℤ}
    {L : CochainComplex (TopCat.Sheaf AddCommGrpCat A) ℤ}
    (u : K ⟶ ((TopCat.Sheaf.pushforward AddCommGrpCat q).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj L) :
    ((TopCat.Sheaf.pullback AddCommGrpCat q).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K ⟶ L where
  f n := ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).homEquiv _ _).symm
    (u.f n)
  comm' i j _ := by
    apply ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).homEquiv _ _).injective
    change _ = (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).homEquiv _ _
      ((TopCat.Sheaf.pullback AddCommGrpCat q).map (K.d i j) ≫ _)
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    have hc := u.comm i j
    change u.f i ≫ (TopCat.Sheaf.pushforward AddCommGrpCat q).map (L.d i j) =
      K.d i j ≫ u.f j at hc
    simpa only [Equiv.apply_symm_apply] using hc

/-- Taking the inverse-image adjunct respects composition on the source complex. -/
theorem sheafComplexPullbackAdjunct_precomp {A B : TopCat.{0}} (q : A ⟶ B)
    {K K' : CochainComplex (TopCat.Sheaf AddCommGrpCat B) ℤ}
    {L : CochainComplex (TopCat.Sheaf AddCommGrpCat A) ℤ}
    (v : K' ⟶ K)
    (u : K ⟶ ((TopCat.Sheaf.pushforward AddCommGrpCat q).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj L) :
    sheafComplexPullbackAdjunct q (v ≫ u) =
      ((TopCat.Sheaf.pullback AddCommGrpCat q).mapHomologicalComplex
        (ComplexShape.up ℤ)).map v ≫ sheafComplexPullbackAdjunct q u := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).homEquiv _ _).injective
  change (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).homEquiv _ _
      (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).homEquiv _ _).symm
        (v.f n ≫ u.f n)) =
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).homEquiv _ _
      ((TopCat.Sheaf.pullback AddCommGrpCat q).map (v.f n) ≫
        ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).homEquiv _ _).symm (u.f n))
  rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Taking the inverse-image adjunct respects composition on the target complex. -/
theorem sheafComplexPullbackAdjunct_postcomp {A B : TopCat.{0}} (q : A ⟶ B)
    {K : CochainComplex (TopCat.Sheaf AddCommGrpCat B) ℤ}
    {L L' : CochainComplex (TopCat.Sheaf AddCommGrpCat A) ℤ}
    (u : K ⟶ ((TopCat.Sheaf.pushforward AddCommGrpCat q).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj L) (w : L ⟶ L') :
    sheafComplexPullbackAdjunct q
        (u ≫ ((TopCat.Sheaf.pushforward AddCommGrpCat q).mapHomologicalComplex
          (ComplexShape.up ℤ)).map w) =
      sheafComplexPullbackAdjunct q u ≫ w := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).homEquiv _ _).injective
  change (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).homEquiv _ _
      (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).homEquiv _ _).symm
        (u.f n ≫ (TopCat.Sheaf.pushforward AddCommGrpCat q).map (w.f n))) =
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).homEquiv _ _
      (((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat q).homEquiv _ _).symm (u.f n) ≫ w.f n)
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end HodgeLean.Foundations.Motives
