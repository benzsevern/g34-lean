module

public import HodgeLean.Foundations.LefschetzOneOne.GagaHolomorphicChartGerms

@[expose] public section

/-! # From the fixed holomorphic ring sheaf stalk to native chart germs -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open Filter Topology
namespace HodgeLean.Foundations.LefschetzOneOne

/-- Actual holomorphic section germs determine native centered-chart germs. -/
def holomorphicStalk_nativeAnalyticGerm (X : Over (Spec ↧ℂ)) (d : ℕ)
    [IsIntegral X.left] [Smooth X.hom] [SmoothOfRelativeDimension d X.hom] [IsProjective X.hom]
    (p : AlgebraicGeometry.ComplexPoint X) :
    ↑(TopCat.Presheaf.stalk (C := RingCat) (X := TopCat.of (AlgebraicGeometry.ComplexPoint X))
      (analyticRing X).obj p) →+* s2e_nativeAnalyticGermRing d := by
  refine (colimit.desc ((OpenNhds.inclusion p).op ⋙ (analyticRing X).obj)
    { pt := RingCat.of (s2e_nativeAnalyticGermRing d)
      ι := { app := fun U ↦ RingCat.ofHom
               (holomorphicSection_nativeAnalyticGerm X d p U.unop.1 U.unop.2)
             naturality := ?_ } }).hom
  intro U V f
  apply RingCat.hom_ext
  apply RingHom.ext
  intro s
  exact (holomorphicSection_nativeAnalyticGerm_restrict X d p
    U.unop.1 V.unop.1 f.unop.le V.unop.2 s)

/-- The stalk comparison agrees with the specified native germ of each actual section. -/
theorem holomorphicStalk_nativeAnalyticGerm_germ (X : Over (Spec ↧ℂ)) (d : ℕ)
    [IsIntegral X.left] [Smooth X.hom] [SmoothOfRelativeDimension d X.hom] [IsProjective X.hom]
    (p : AlgebraicGeometry.ComplexPoint X)
    (U : Opens (TopCat.of (AlgebraicGeometry.ComplexPoint X))) (hp : p ∈ U)
    (s : (f4_analytification X).atlas.holSubring (U : Set (AlgebraicGeometry.ComplexPoint X))) :
    holomorphicStalk_nativeAnalyticGerm X d p
      (TopCat.Presheaf.germ (analyticRing X).obj U p hp s) =
      holomorphicSection_nativeAnalyticGerm X d p U hp s := by
  change (TopCat.Presheaf.germ (analyticRing X).obj U p hp ≫
    RingCat.ofHom (holomorphicStalk_nativeAnalyticGerm X d p)) s = _
  simp only [TopCat.Presheaf.germ, holomorphicStalk_nativeAnalyticGerm,
    RingCat.ofHom_hom, colimit.ι_desc]
  rfl

/-- Regular sections have the same native germ through the actual holomorphic ring map. -/
theorem holomorphicSection_nativeAnalyticGerm_regular (X : Over (Spec ↧ℂ)) (d : ℕ)
    [IsIntegral X.left] [Smooth X.hom] [SmoothOfRelativeDimension d X.hom] [IsProjective X.hom]
    (p : AlgebraicGeometry.ComplexPoint X) (U : X.left.Opens) (hp : p.underlying ∈ U)
    (s : Γ(X.left, U)) :
    holomorphicSection_nativeAnalyticGerm X d p
      ((Opens.map (analyticToZariski X)).obj U) hp (regularToHolomorphic X U s) =
      s2e_regularSection_nativeAnalyticGerm X d p U hp s := by
  classical
  let q := fun z : Fin d → ℂ ↦ (AlgebraicGeometry.ComplexPoint.localChart X d p).symm
    (AlgebraicGeometry.ComplexPoint.localChart X d p p + z)
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  have hU : ∀ᶠ z in nhds 0, (q z).underlying ∈ U :=
    s2e_centered_localChart_tendsto X d p ((AlgebraicGeometry.Point.isOpen_overOpen U).mem_nhds hp)
  filter_upwards [hU] with z hz
  change (if h : (q z).underlying ∈ U then
      AlgebraicGeometry.Point.evaluate U s (q z) else 0) =
    AlgebraicGeometry.Point.evaluate U s (q z)
  exact dite_eq_left hz

#print axioms holomorphicStalk_nativeAnalyticGerm
#print axioms holomorphicStalk_nativeAnalyticGerm_germ
#print axioms holomorphicSection_nativeAnalyticGerm_regular
end HodgeLean.Foundations.LefschetzOneOne
