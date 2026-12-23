module

public import HodgeLean.Foundations.Program.G34Native.SupplierSchoenRouteDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierCyclicChartTowerInstances
public import HodgeLean.Foundations.Library.QuotientDuality.LocalTraceDefs
public import HodgeLean.Foundations.Library.QuotientDuality.OrientationDefs
public import HodgeLean.RealDefs.Port.AlgebraicTopology.LocalHomology.ChartFundamentalClass
public import HodgeLean.Foundations.Library.Analytic.Analytification
public import HodgeLean.Foundations.Program.SchoenCycleTowerHelpers

/-!
# The L4b holder: the oriented-trace record at a supplier tower (definitions)

`SupplierTowerOrientedTrace S R k W eFinal f`: the traces on the final stage `W` and on `W₀` with
perfect middle pairings, normalized point classes and the pairing adjoint `G` of the total map
`f`, with the orientation classes defining the traces. Generic retype, over
`S : SupplierChartData G`, of `G32SchoenRoute.G32TowerOrientedTrace`,
which is stated over `S.toChart` for `S : g32p_Supplier`; the fields are the original's with the
supplier retyped. The original is a template only and is not imported.

Definitions only. Statements: `HodgeLean.Foundations.Program.SupplierTower.SchoenPositiveExportsOfTower`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.QuotientDuality
open scoped BigOperators Manifold ContDiff TensorProduct

namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

attribute [local instance] SupplierCyclicChartTower.integralW SupplierCyclicChartTower.projectiveW

/-- The final normalization `W_r` of a supplier tower (the last stage of its paired normalization
tower). Generic retype of `G32SchoenRoute.g32SchoenRoute_finalW`. Source: Schoen, Compositio Math.
65 (1988), §2, Lemmas 2.4-2.5 (citation not checked against the text); G32 v1.0.1 step 14. -/
abbrev supplierTowerFinalW {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h) :
    Over (Spec ↧ℂ) :=
  s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r))

/-- The total map from every stage of a supplier tower to `W₀` (the composite of the stage maps
`w i` with `eW`). Generic retype of `G32SchoenRoute.g32SchoenRoute_totalMap`. Source: Schoen,
Compositio Math. 65 (1988), §2, Lemma 2.5 (citation not checked against the text); G32 v1.0.1 step
14. -/
abbrev supplierTowerTotalMap {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h) :
    ∀ i, s2b_normalizationOver (R.tower.B i) (R.tower.η i) ⟶ R.W₀ :=
  s2e_towerTotalMap (fun i => s2b_normalizationOver (R.tower.B i) (R.tower.η i))
    R.tower.eW.hom R.tower.w

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- **Oriented traces at a supplier tower.** The traces on the final stage `W` and on `W₀` with
perfect middle pairings (`h_T15_*`), normalized point classes (`h_T16_*`) and the pairing adjoint
`G` of the total map `f` (`h_T18_*`), together with the orientation classes defining the traces.
Generic retype of `G32TowerOrientedTrace` (G32's `G32JointOrientedTrace` with
`G32JointTracePackage`, `P.k` replaced by `k`).
Source: G32 v1.0.1 step 15 (`g32n_selected_joint_traces`); Schoen, Compositio Math. 65 (1988),
pp. 15-18 (citation not checked against the text). -/
structure SupplierTowerOrientedTrace {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    {n h : ℕ} {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (W : Over (Spec ↧ℂ)) [IsIntegral W.left] [IsProjective W.hom]
    (eFinal : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W)
    (f : ∀ i, s2b_normalizationOver (R.tower.B i) (R.tower.η i) ⟶ R.W₀) where
  trr : Cohomology ℚ (TopCat.of (ComplexPoint W)) (2 * (2 * k)) →ₗ[ℚ] ℚ
  tr₀ : Cohomology ℚ (TopCat.of (ComplexPoint R.W₀)) (2 * (2 * k)) →ₗ[ℚ] ℚ
  h_T15_final : Function.Bijective (s2e_middlePairing (TopCat.of (ComplexPoint W)) k trr)
  h_T15_initial : Function.Bijective (s2e_middlePairing (TopCat.of (ComplexPoint R.W₀)) k tr₀)
  h_T16_final_point : ∃ (U : W.left.Opens) (x : ComplexPoint W),
    Point.underlying x ∈ U ∧ Smooth (U.ι ≫ W.hom) ∧
    ∃ c, a3b4_IsCycleClass W.hom (s2e_componentCycle x ℚ) (2 * k) c ∧
      trr (s2e_classToAbsolute W (s2e_componentCycle x ℚ) (2 * k) c) = 1
  h_T16_initial_point : ∃ (U : R.W₀.left.Opens) (x : ComplexPoint R.W₀),
    Point.underlying x ∈ U ∧ Smooth (U.ι ≫ R.W₀.hom) ∧
    ∃ c, a3b4_IsCycleClass R.W₀.hom (s2e_componentCycle x ℚ) (2 * k) c ∧
      tr₀ (s2e_classToAbsolute R.W₀ (s2e_componentCycle x ℚ) (2 * k) c) = 1
  G : Cohomology ℚ (TopCat.of (ComplexPoint W)) (2 * k) →ₗ[ℚ]
    Cohomology ℚ (TopCat.of (ComplexPoint R.W₀)) (2 * k)
  h_T18_adjoint : ∀ u v, s2e_middlePairing (TopCat.of (ComplexPoint R.W₀)) k tr₀ (G u) v =
    s2e_middlePairing (TopCat.of (ComplexPoint W)) k trr u
      (s2e_pullback ℚ (eFinal.inv ≫ f (Fin.last R.r)) (2 * k) v)
  h_T18_retraction : ∀ v, G (s2e_pullback ℚ (eFinal.inv ≫ f (Fin.last R.r)) (2 * k) v) = v
  h_T18_deck : ∀ v, G (s2e_pullback ℚ (eFinal.inv ≫ R.tower.d (Fin.last R.r) ≫ eFinal.hom)
    (2 * k) v) = s2e_pullback ℚ R.d₀.hom (2 * k) (G v)
  o : LocalRationalOrientation (a3b4_an W.hom) (2 * (2 * k))
  o₀ : LocalRationalOrientation (a3b4_an R.W₀.hom) (2 * (2 * k))
  cW : Homology ℚ (a3b4_an W.hom) (2 * (2 * k))
  c₀ : Homology ℚ (a3b4_an R.W₀.hom) (2 * (2 * k))
  ho : ∀ x, localOrientation (a3b4_an W.hom) (2 * (2 * k)) cW x = o.generator x
  ho₀ : ∀ x, localOrientation (a3b4_an R.W₀.hom) (2 * (2 * k)) c₀ x = o₀.generator x
  hchart : ∀ (E : OpenPartialHomeomorph (ComplexPoint W) (Fin (2 * k) → ℂ)),
    (∀ j, (HodgeLean.Foundations.Analytic.f4_analytification W).IsHolFun
      (fun u : E.source => E u j)) →
    ∀ x (hx : x ∈ E.source), localOrientation (a3b4_an W.hom) (2 * (2 * k)) cW x =
      localClassOfChart (2 * k) E x hx
  hchart₀ : ∀ (E : OpenPartialHomeomorph (ComplexPoint R.W₀) (Fin (2 * k) → ℂ)),
    (∀ j, (HodgeLean.Foundations.Analytic.f4_analytification R.W₀).IsHolFun
      (fun u : E.source => E u j)) →
    ∀ x (hx : x ∈ E.source), localOrientation (a3b4_an R.W₀.hom) (2 * (2 * k)) c₀ x =
      localClassOfChart (2 * k) E x hx
  trace_final : trr = orientationIntegral (a3b4_an W.hom) (2 * (2 * k)) cW
  trace_initial : tr₀ = orientationIntegral (a3b4_an R.W₀.hom) (2 * (2 * k)) c₀

end HodgeLean.Foundations.Program.SupplierTower
