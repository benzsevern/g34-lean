module

public import HodgeLean.Foundations.Program.SchoenCycleNativeAnalyticStalk
public import HodgeLean.Foundations.LefschetzOneOne.GagaPullbackStalkMap
public import HodgeLean.Foundations.LefschetzOneOne.GagaScalarStalkComparison
public import HodgeLean.Foundations.LefschetzOneOne.GagaHolomorphicStalkMap

@[expose] public section

/-! # The actual analytification scalar map agrees with the native regular germ -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open HodgeLean.Foundations.Program
namespace HodgeLean.Foundations.LefschetzOneOne

/-- The two actual scalar routes from algebraic stalks to native analytic germs agree. -/
theorem analytificationScalarStalkMap_native (X : Over (Spec ↧ℂ)) (d : ℕ)
    [IsIntegral X.left] [Smooth X.hom] [SmoothOfRelativeDimension d X.hom]
    [IsProjective X.hom] (p : AlgebraicGeometry.ComplexPoint X) :
    (holomorphicStalk_nativeAnalyticGerm X d p).comp (analytificationScalarStalkMap X p) =
      (s2e_stalk_nativeAnalyticGerm X d p).comp
        (scalarStalkRingEquiv X.left.presheaf p.underlying).toRingHom := by
  apply RingHom.ext
  intro r
  obtain ⟨U, hp, s, rfl⟩ :=
    TopCat.Presheaf.exists_germ_eq (C := RingCat) (X := TopCat.of X.left)
      X.left.ringCatSheaf.obj r
  change (holomorphicStalk_nativeAnalyticGerm X d p)
    (analytificationScalarStalkMap X p
      (TopCat.Presheaf.germ X.left.ringCatSheaf.obj U p.underlying hp s)) =
    s2e_stalk_nativeAnalyticGerm X d p
      (scalarStalkRingEquiv X.left.presheaf p.underlying
        (TopCat.Presheaf.germ X.left.ringCatSheaf.obj U p.underlying hp s))
  have hs : scalarStalkRingEquiv X.left.presheaf p.underlying
      (TopCat.Presheaf.germ X.left.ringCatSheaf.obj U p.underlying hp s) =
        X.left.presheaf.germ U p.underlying hp s :=
    scalarStalkRingEquiv_germ X.left.presheaf p.underlying U hp s
  rw [analytificationScalarStalkMap_germ, hs]
  rw [holomorphicStalk_nativeAnalyticGerm_germ, s2e_stalk_nativeAnalyticGerm_germ]
  exact holomorphicSection_nativeAnalyticGerm_regular X d p U hp s

#print axioms analytificationScalarStalkMap_native
end HodgeLean.Foundations.LefschetzOneOne
