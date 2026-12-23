module

public import HodgeLean.Foundations.Program.G34Native.SupplierSchoenRouteDefs
public import HodgeLean.Foundations.Library.Curves.JacobianMarkedModelMap
public import HodgeLean.Foundations.Library.Curves.JacobianDeckBetti
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryResidualPullback
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryAlgebraicGalois
public import HodgeLean.Foundations.Program.SchoenSelectedGeometryModelHolomorphic
public import HodgeLean.Foundations.Program.RiemannSurfaceQuotient

/-!
# The Schoen route, unit G5: Abel square and deck compatibility at an arbitrary tower

Units G5.1 and G5.2, stated generically: for every `SupplierCyclicChartTower` over a
`GaloisCurveCover`, with whatever algebraic models `C₀`, `Y` the tower carries. The Schoen bridge
reads G5 at `markedSchoenTowers hT = Classical.choice hT`, so it needs exactly this generality.

* `supplierMarkedAbelSquare_curveJacobian` (G5.1): an Abel square
  `SupplierMarkedAbelSquare R (curveJacobian D.C).X` together with an Abel-Jacobi map `aj` of the
  cover and the point comparison of the square's `jC` with `θ ∘ aj`. The tower's own fields give two
  `ProjectiveCurveModel`s, and `curveJacobian_model_map_marked` does the rest. Template: G32's
  `s0_supplier_model_maps`.
* `supplierMarkedDeck_curveJacobian` (G5.2): at any `jC` with that point comparison and injective
  `H¹` pullback, the inverse-deck representation `curveJacobianRepresentation D.C
  D.holomorphic_action` satisfies the fields `hInvariant` and `hDeck` of
  `SupplierMarkedPrimitiveRange`, with the residual deck of `hDeck` read at `(mk u)⁻¹` (sign
  `ε = +1`). Template: G32's `s0_supplier_primitive_comparison`, steps `hjB`, `hT`, `hi`.
* `supplierMarkedAbelSquare_deck_curveJacobian`: the two together, the tower-generic part of the
  bridge's G5 (`Prop46.MarkedComplementAbelRange`).
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 4000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open scoped Manifold ContDiff CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

namespace SupplierSchoenRouteAbelSquare

attribute [local irreducible] b5_model b2_abelianF b5_periodEquiv
attribute [local instance] SupplierCyclicChartTower.integralC SupplierCyclicChartTower.smoothC
  SupplierCyclicChartTower.projectiveC SupplierCyclicChartTower.integralY
  SupplierCyclicChartTower.smoothY SupplierCyclicChartTower.projectiveY

local instance (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C] :
    Module.Finite ℤ (b3_periodLattice ℂ C) := b3_periodLattice_finite (by simp)
local instance (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C] [CompactSpace C] [ConnectedSpace C] :
    Module.Free ℤ (b3_periodLattice ℂ C) := b3_periodLattice_free

set_option maxHeartbeats 400000 in
/-- **G5.1 (Abel square at an arbitrary tower).** Every tower over a Galois cover carries an Abel
square into the cover's own Jacobian, chosen together with an Abel-Jacobi map of the cover at any
base point whose `θ`-image is the point map of `jC` along the tower's comparison `eC`. Source:
Birkenhake-Lange, Complex Abelian Varieties, 2nd ed. (2004), §11.4 (Abel-Jacobi map and
functoriality of Jacobians, citation not checked against the text); Serre, GAGA, Ann. Inst. Fourier
6 (1956), Proposition 13 (citation not checked against the text); `curveJacobian_model_map_marked`;
template G32 v1.0.1 `s0_supplier_model_maps`. -/
theorem supplierMarkedAbelSquare_curveJacobian
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) (p : D.C) :
    ∃ Sq : SupplierSchoenRoute.SupplierMarkedAbelSquare R (curveJacobian D.C).X,
      ∃ aj : D.C → b3_Jacobian ℂ D.C, b3_IsAbelJacobi ℂ D.C p aj ∧
        ∀ x, Point.map Sq.jC (R.eC x) =
          b5_thetaEquiv (b3_periodLattice ℂ D.C) (b3_periodF ℂ D.C)
            (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection D.C)
            (curveIntersection_riemann D.C) (aj x) := by
  letI := R.chartY
  letI := R.manifoldY
  have hK : ∀ k : S.χ.ker, Continuous (fun x : D.C => k • x) :=
    fun k => (D.holomorphic_action ((k : S.H) : G)).continuous
  letI := rsq_t2Space (Module.finrank_self ℂ) hK
  let M : ProjectiveCurveModel D.C :=
    ⟨R.C₀, R.integralC, R.smoothC, R.projectiveC, R.dimC, R.eC, R.eC_holomorphic,
      R.eC_inv_holomorphic⟩
  let N : ProjectiveCurveModel (rsq_Quot S.χ.ker D.C) :=
    ⟨R.Y, R.integralY, R.smoothY, R.projectiveY, R.dimY, R.eY, R.eY_holomorphic,
      R.eY_inv_holomorphic⟩
  have hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_proj S.χ.ker D.C) :=
    s0_model_square_holomorphic R.C₀ R.Y R.eC R.eY R.eC_holomorphic R.eY_inv_holomorphic
      R.qC _ R.q_square
  have hnc := rsq_proj_nonconstant (H := S.χ.ker) (X := D.C) (Module.finrank_self ℂ)
  obtain ⟨u, hu, jC, jY, hjC, hjY, hsq, -, ⟨aj, haj, hpoint⟩, -⟩ :=
    curveJacobian_model_map_marked M N (rsq_proj S.χ.ker D.C) hf hnc R.qC R.q_square p
  have hqi := s0_algebraic_curve_pullback_injective (rsq_proj S.χ.ker D.C) hf hnc
    R.C₀ R.Y R.eC R.eY R.qC R.q_square
  let Sq : SupplierSchoenRoute.SupplierMarkedAbelSquare R (curveJacobian D.C).X :=
    { jC := jC
      JY := (curveJacobian (rsq_Quot S.χ.ker D.C)).X
      jY := jY
      qJ := u
      monHom := hu
      square := hsq
      bijective_jC := hjC
      bijective_jY := hjY
      injective_qC := hqi }
  exact ⟨Sq, aj, haj, hpoint⟩

set_option maxHeartbeats 400000 in
/-- **G5.2 (deck compatibility at an arbitrary tower).** At any `jC : C₀ → J(C)` with injective `H¹`
pullback whose point map is `θ ∘ aj` for an Abel-Jacobi map `aj`, the inverse-deck representation
`curveJacobianRepresentation D.C D.holomorphic_action` satisfies the two deck fields of
`SupplierMarkedPrimitiveRange`: `jC^* x` lies in the range of `qC^*` iff `x` is `ker χ`-fixed
(`hInvariant`), and `qC^* ∘ a((mk u)⁻¹)^*` matches `jC^* ∘ deck u` (`hDeck`, sign `ε = +1`: both
sides pull back along `u⁻¹` on the cover). Source: Birkenhake-Lange, Complex Abelian Varieties, 2nd
ed. (2004), §11.4 (citation not checked against the text); `curveJacobian_abel_deck_betti`,
`s0_residual_deck_pullback`, `s0_algebraic_galois_range`; template G32 v1.0.1
`s0_supplier_primitive_comparison` (steps `hjB`, `hT`, `hi`). -/
theorem supplierMarkedDeck_curveJacobian
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) (p : D.C) (aj : D.C → b3_Jacobian ℂ D.C)
    (haj : b3_IsAbelJacobi ℂ D.C p aj) (jC : R.C₀ ⟶ (curveJacobian D.C).X)
    (hjC : Function.Injective (homPullback jC 1))
    (hpoint : ∀ x, Point.map jC (R.eC x) =
      b5_thetaEquiv (b3_periodLattice ℂ D.C) (b3_periodF ℂ D.C)
        (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection D.C)
        (curveIntersection_riemann D.C) (aj x)) :
    (∀ x : HQ (curveJacobian D.C).X 1,
      homPullback jC 1 x ∈ LinearMap.range (homPullback R.qC 1) ↔
        ∀ u : S.H, S.χ u = 1 →
          curveJacobianRepresentation D.C D.holomorphic_action (u : G) x = x) ∧
    ∀ (u : S.H) y (x : HQ (curveJacobian D.C).X 1),
      homPullback R.qC 1 y = homPullback jC 1 x →
      homPullback R.qC 1 (homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 y) =
        homPullback jC 1 (curveJacobianRepresentation D.C D.holomorphic_action (u : G) x) := by
  letI := R.chartY
  letI := R.manifoldY
  have hK : ∀ k : S.χ.ker, Continuous (fun x : D.C => k • x) :=
    fun k => (D.holomorphic_action ((k : S.H) : G)).continuous
  letI := rsq_t2Space (Module.finrank_self ℂ) hK
  letI := b2_latticeMap_discrete (b3_periodF ℂ D.C) (b3_isWeightOne (Module.finrank_self ℂ))
  have hc : Continuous aj :=
    (b3_abelJacobi_holomorphic (E := ℂ) (Module.finrank_self ℂ) p aj haj).continuous
  let θ : b3_Jacobian ℂ D.C ≃ₜ ComplexPoint (curveJacobian D.C).X :=
    b5_thetaEquiv (b3_periodLattice ℂ D.C) (b3_periodF ℂ D.C)
      (b3_isWeightOne (Module.finrank_self ℂ)) (curveIntersection D.C)
      (curveIntersection_riemann D.C)
  let B : HQ R.C₀ 1 →ₗ[ℚ] _ := (cohomologyMap ℚ 1 (TopCat.ofHom ⟨R.eC, R.eC.continuous⟩)).comp
    (cupComparison R.C₀ 1).toLinearMap
  have hB : Function.Injective B :=
    (HodgeLean.Foundations.Singular.cohomologyHomeomorphEquiv R.eC 1).symm.injective.comp
      (cupComparison R.C₀ 1).injective
  -- the Abel side: `jC^* ∘ deck g` is inverse deck pullback on the cover
  have hjd : ∀ (g : G) (x : HQ (curveJacobian D.C).X 1),
      B (homPullback jC 1 (curveJacobianRepresentation D.C D.holomorphic_action g x)) =
        cohomologyMap ℚ 1 (TopCat.ofHom ⟨fun z : D.C => g⁻¹ • z,
          (D.holomorphic_action g⁻¹).continuous⟩) (B (homPullback jC 1 x)) := by
    intro g x
    have hs := s0_algebraic_pullback_square (X := R.C₀) (Y := (curveJacobian D.C).X)
      ⟨R.eC, R.eC.continuous⟩ ⟨θ, θ.continuous⟩ ⟨aj, hc⟩ jC hpoint 1
    have h₁ := hs (curveJacobianRepresentation D.C D.holomorphic_action g x)
    have h₂ := hs x
    have h₃ := curveJacobian_abel_deck_betti D.C D.holomorphic_action p aj haj hc g x
    have h₄ := congrArg (cohomologyMap ℚ 1 (TopCat.ofHom ⟨fun z : D.C => g⁻¹ • z,
      (D.holomorphic_action g⁻¹).continuous⟩)) h₂.symm
    exact h₁.trans (h₃.trans h₄)
  -- the quotient side: residual deck pullback is inverse deck pullback on the cover
  have hres : ∀ (u : S.H) (y : HQ R.Y 1),
      B (homPullback R.qC 1 (homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 y)) =
        cohomologyMap ℚ 1 (TopCat.ofHom ⟨fun z : D.C => u⁻¹ • z,
          (D.holomorphic_action ((u : G)⁻¹)).continuous⟩) (B (homPullback R.qC 1 y)) :=
    fun u y => s0_residual_deck_pullback S.χ.ker
      (fun u : S.H => (D.holomorphic_action (u : G)).continuous)
      R.C₀ R.Y R.eC R.eY R.qC R.a R.q_square R.point_action u 1 y
  refine ⟨fun x => ?_, fun u y x hyx => ?_⟩
  · have hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_proj S.χ.ker D.C) :=
      s0_model_square_holomorphic R.C₀ R.Y R.eC R.eY R.eC_holomorphic R.eY_inv_holomorphic
        R.qC _ R.q_square
    have hgal := s0_algebraic_galois_range (G := S.χ.ker)
      (fun k => D.holomorphic_action ((k : S.H) : G)) (rsq_proj S.χ.ker D.C) hf
      (rsq_proj_isGaloisCover S.χ.ker D.C) R.C₀ R.Y R.eC R.eY R.qC R.q_square
      (homPullback jC 1 x)
    refine hgal.trans ⟨fun hinv u hu => ?_, fun hrep k => ?_⟩
    · apply hjC
      apply hB
      refine (hjd (u : G) x).trans ?_
      exact hinv ⟨u⁻¹, by rw [MonoidHom.mem_ker, map_inv, hu, inv_one]⟩
    · obtain ⟨k', rfl⟩ := inv_surjective k
      have hk' : S.χ (k' : S.H) = 1 := k'.property
      have h := hjd ((k' : S.H) : G) x
      rw [hrep (k' : S.H) hk'] at h
      exact h.symm
  · apply hB
    refine (hres u y).trans ?_
    rw [hyx]
    exact (hjd (u : G) x).symm

/-- **G5.1 + G5.2.** Every tower over a Galois cover carries an Abel square into the cover's
Jacobian whose `jC` satisfies the deck fields `hInvariant` and `hDeck` of
`SupplierMarkedPrimitiveRange` for the inverse-deck representation
`curveJacobianRepresentation D.C D.holomorphic_action` (sign `ε = +1`). This is the part of the
bridge's G5 (`Prop46.MarkedComplementAbelRange`) that holds at every tower; `hPrimitive` and
`hScalar` remain. Source: `supplierMarkedAbelSquare_curveJacobian`,
`supplierMarkedDeck_curveJacobian`; Birkenhake-Lange, Complex Abelian Varieties, 2nd ed. (2004),
§11.4 (citation not checked against the text). -/
theorem supplierMarkedAbelSquare_deck_curveJacobian
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) :
    ∃ Sq : SupplierSchoenRoute.SupplierMarkedAbelSquare R (curveJacobian D.C).X,
      (∀ x : HQ (curveJacobian D.C).X 1,
        homPullback Sq.jC 1 x ∈ LinearMap.range (homPullback R.qC 1) ↔
          ∀ u : S.H, S.χ u = 1 →
            curveJacobianRepresentation D.C D.holomorphic_action (u : G) x = x) ∧
      ∀ (u : S.H) y (x : HQ (curveJacobian D.C).X 1),
        homPullback R.qC 1 y = homPullback Sq.jC 1 x →
        homPullback R.qC 1 (homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 y) =
          homPullback Sq.jC 1
            (curveJacobianRepresentation D.C D.holomorphic_action (u : G) x) := by
  obtain ⟨Sq, aj, haj, hpoint⟩ :=
    supplierMarkedAbelSquare_curveJacobian R (Classical.choice (inferInstance : Nonempty D.C))
  exact ⟨Sq, supplierMarkedDeck_curveJacobian R _ aj haj Sq.jC Sq.bijective_jC.injective hpoint⟩

#print axioms supplierMarkedAbelSquare_curveJacobian
#print axioms supplierMarkedDeck_curveJacobian
#print axioms supplierMarkedAbelSquare_deck_curveJacobian

end SupplierSchoenRouteAbelSquare

end HodgeLean.Foundations.Program.G34Native
