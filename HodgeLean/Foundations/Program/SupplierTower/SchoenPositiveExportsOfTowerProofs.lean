module

public import HodgeLean.Foundations.Program.SupplierTower.SchoenPositiveExportsOfTowerDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierTowerSlicedComponentDefs
public import HodgeLean.Foundations.Program.SupplierTower.S2ComparisonV3
public import HodgeLean.Foundations.Program.SupplierTower.SelectedCurveQuotientRows
public import HodgeLean.Foundations.Program.SupplierTower.SchoenPositiveP3aGeometry
public import HodgeLean.Foundations.Program.SupplierTower.PartFreeTowerOrbitBasis
public import HodgeLean.Foundations.Program.SupplierTower.PartFreeTowerP3aClasses
public import HodgeLean.Foundations.Program.G32Native.SupplierSelectedTowerSliceGeometry
public import HodgeLean.Foundations.Program.SupplierTower.S2P1bc
public import HodgeLean.Foundations.Program.G32Native.SelectedAdjoint
public import HodgeLean.Foundations.Program.G32Native.SelectedTowerAdjoint
import all HodgeLean.Foundations.Program.G32Native.SelectedTowerAdjoint
public import HodgeLean.Foundations.Program.G32Native.SelectedTowerPointClasses
public import HodgeLean.Foundations.Program.SchoenCycleDualityHelpers
public import HodgeLean.Foundations.Program.SchoenCycleFiniteQuotientCohomology
public import HodgeLean.Foundations.Program.SchoenCycleTowerHelpers
public import HodgeLean.Foundations.Library.Singular.Cup
public import HodgeLean.Foundations.Program.G32Native.ComponentInstances
public import HodgeLean.Foundations.Program.G32Native.NormalizedComponentClass
public import HodgeLean.Foundations.Program.SchoenCycleC2NeighbourhoodHelpers
public import HodgeLean.Foundations.Program.SchoenCycleC2ProjectiveCoheightHelpers

/-!
# Bodies for `HodgeLean.Foundations.Program.SupplierTower.SchoenPositiveExportsOfTower`

Four statements, each the generic form (over `S : SupplierChartData G`) of a G32 step, with
`S.toChart ↦ S`, `G32TowerSlicedComponent ↦ SupplierTowerSlicedComponent` and
`G32TowerOrientedTrace ↦ SupplierTowerOrientedTrace`. The G32 originals are templates only and are
not imported.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped BigOperators Manifold ContDiff TensorProduct

namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.SupplierSchoenRoute

attribute [local instance] SupplierCyclicChartTower.integralW SupplierCyclicChartTower.projectiveW
attribute [local instance] SupplierTowerSlicedComponent.hQ

namespace SchoenPositiveExportsOfTowerProofs

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
theorem supplierTower_exceptionalPrimitive_aux {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    (hexp : SupplierChartExponentBounds S) (hgenus : SupplierChartGenusCount R k) :
    letI := R.tower.inst20
    letI := R.tower.inst21
    letI := R.tower.inst22
    letI := R.tower.inst23
    letI := R.tower.inst24
    ∀ i : Fin R.r,
      let I := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
        R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
      let K := s2c_subscheme (R.tower.B i.castSucc) I
      let kι := s2c_subschemeι (R.tower.B i.castSucc) I
      let E := s2c_exceptional (R.tower.b i) I
      let j : E ⟶ R.tower.B i.succ := pullback.fst (R.tower.b i) kι
      let _p : E ⟶ K := pullback.snd (R.tower.b i) kι
      let β := s2b_normalizationMap (R.tower.B i.succ) (R.tower.η i.succ)
      ∀ (n : ℕ) (ζ : ℂ), IsPrimitiveRoot ζ S.m →
        ∀ v : AlgebraicTopology.Singular.Cohomology ℂ
          (TopCat.of (ComplexPoint (s2b_preimage β j))) n,
          s2b_preimageCohomologyDeck β j (R.tower.d i.succ) (R.tower.hd i.succ) n v = ζ • v →
            v = 0 := by
  classical
  letI := R.integralY
  letI := R.smoothY
  letI := R.projectiveY
  letI := R.integralZ
  letI := R.smoothZ
  letI := R.projectiveZ
  letI := R.integralB
  letI := R.smoothB
  letI := R.projectiveB
  letI := R.finiteQ
  letI := R.finiteGamma
  letI := R.finiteBeta
  letI := R.finiteP
  letI : ChartedSpace ℂ (rsq_Quot S.χ.ker D.C) := R.chartY
  letI : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker D.C) := R.manifoldY
  letI := R.tower.inst20
  letI := R.tower.inst21
  letI := R.tower.inst22
  letI := R.tower.inst23
  letI := R.tower.inst24
  let e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m) :=
    QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
  obtain ⟨_, hpsurj, hporbit⟩ := SupplierTower.selectedCurveQuotientRows S R.Y R.Z D.C R.a R.p₀
    R.a_over R.eY R.eZ R.p_square R.point_action
  intro i
  dsimp only
  intro n ζ hζ v hv
  exact SupplierTower.s2cv3_primitive S R.Y R.Z R.W₀ R.B₀ R.dimY R.dimZ
    R.a e R.a_one R.a_mul R.a_injective R.p₀ R.a_over hpsurj hporbit D.C R.eY R.point_action
    R.r R.σ R.y R.rot R.rotation R.branch_injective R.branch hexp R.pair_sum h
    (Nat.succ_pos h) R.q₀ R.q_surjective R.q_invariant R.q_universal R.«γ» R.gamma_surjective
    R.gamma_invariant R.gamma_universal R.β₀ R.beta_square R.d₀.hom R.deck_over R.generator
    R.tower.B R.tower.e₀ R.tower.b R.tower.D R.tower.hD₀ R.tower.htransform R.tower.hcartier
    R.tower.hblowup R.tower.η R.tower.hη₀ R.tower.hη R.tower.eW R.tower.heW R.tower.hgeneric
    R.tower.w R.tower.hw R.tower.d R.tower.hd R.tower.hdinit R.tower.hdw R.tower.horder
    i ζ hζ n v hv

section OrientedTrace

attribute [local instance] SupplierCyclicChartTower.integralY
  SupplierCyclicChartTower.smoothY SupplierCyclicChartTower.projectiveY
  SupplierCyclicChartTower.integralZ SupplierCyclicChartTower.smoothZ
  SupplierCyclicChartTower.projectiveZ SupplierCyclicChartTower.integralB
  SupplierCyclicChartTower.smoothB SupplierCyclicChartTower.projectiveB
  SupplierCyclicChartTower.integralC SupplierCyclicChartTower.smoothC
  SupplierCyclicChartTower.projectiveC
  SupplierCyclicChartTower.finiteQ SupplierCyclicChartTower.finiteGamma
  SupplierCyclicChartTower.finiteBeta SupplierCyclicChartTower.finiteP
attribute [local instance] SupplierPairedNormalization.inst20
  SupplierPairedNormalization.inst21 SupplierPairedNormalization.inst22
  SupplierPairedNormalization.inst23 SupplierPairedNormalization.inst24

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
theorem supplierTowerOrientedTrace_exists_aux {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    (hexp : SupplierChartExponentBounds S)
    (W : Over (Spec ↧ℂ)) [IsIntegral W.left] [IsProjective W.hom]
    (eFinal : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W)
    (f : ∀ i, s2b_normalizationOver (R.tower.B i) (R.tower.η i) ⟶ R.W₀)
    (hf : f 0 = R.tower.eW.hom ∧ ∀ i : Fin R.r, f i.succ = R.tower.w i ≫ f i.castSucc) :
    Nonempty (SupplierTowerOrientedTrace S R k W eFinal f) := by
  classical
  letI : ChartedSpace ℂ (rsq_Quot S.χ.ker D.C) := R.chartY
  letI : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker D.C) := R.manifoldY
  letI chartZ' : ChartedSpace ℂ (rsq_Quot S.H D.C) := R.chartZ
  letI manifoldZ' : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.H D.C) := R.manifoldZ
  let e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m) :=
    QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
  obtain ⟨_, hpsurj, hporbit⟩ := SupplierTower.selectedCurveQuotientRows S R.Y R.Z D.C R.a R.p₀
    R.a_over R.eY R.eZ R.p_square R.point_action
  have hfu := s2e_towerTotalMap_unique _ R.tower.eW.hom R.tower.w f hf.1 hf.2
  have hequiv := s2e_towerTotalMap_equivariant _ R.tower.eW.hom R.tower.w R.tower.d R.d₀.hom
    R.tower.hdinit R.tower.hdw (Fin.last R.r)
  have hsquare : (eFinal.inv ≫ R.tower.d (Fin.last R.r) ≫ eFinal.hom) ≫
      (eFinal.inv ≫ f (Fin.last R.r)) = (eFinal.inv ≫ f (Fin.last R.r)) ≫ R.d₀.hom := by
    simp only [Category.assoc, eFinal.hom_inv_id_assoc]
    rw [hfu, hequiv]
  have hjoint := SupplierTower.g32n_selected_joint_traces S R.Y R.Z R.W₀ R.B₀ R.dimY R.dimZ
    R.a e R.a_one R.a_mul R.a_injective R.p₀ R.a_over hpsurj hporbit D.C R.eY R.point_action
    R.r R.σ R.y R.rot R.rotation R.branch_injective R.branch hexp R.pair_sum h
    (Nat.succ_pos h) R.q₀ R.q_surjective R.q_invariant R.q_universal R.«γ» R.gamma_surjective
    R.gamma_invariant R.gamma_universal R.β₀ R.beta_square R.d₀.hom R.deck_over R.generator
    R.tower.B R.tower.e₀ R.tower.b R.tower.D R.tower.hD₀ R.tower.htransform R.tower.hcartier
    R.tower.hblowup R.tower.η R.tower.hη₀ R.tower.hη R.tower.eW R.tower.heW R.tower.hgeneric
    R.tower.w R.tower.hw R.tower.d R.tower.hd R.tower.hdinit R.tower.hdw R.tower.horder
    W eFinal (2 * k) hdegree
  obtain ⟨o, o₀, c, c₀, hc, hc₀, hchart, hchart₀, _hdeg, htrace, _ht, _ht₀, hp, hpair₀⟩ := hjoint
  have hk2 : 0 < 2 * k := by omega
  have hperf := g32n_projective_middle_perfect W k hk2 o c hc
  have hperf₀ := g32n_projective_middle_perfect R.W₀ k hk2 o₀ c₀ hc₀
  let trr := QuotientDuality.orientationIntegral (TopCat.of (ComplexPoint W)) (2 * (2 * k)) c
  let tr₀ := QuotientDuality.orientationIntegral (TopCat.of (ComplexPoint R.W₀)) (2 * (2 * k)) c₀
  let F := s2e_pullback ℚ (eFinal.inv ≫ f (Fin.last R.r)) (2 * k)
  let Br := s2e_middlePairing (TopCat.of (ComplexPoint W)) k trr
  let Bzero := s2e_middlePairing (TopCat.of (ComplexPoint R.W₀)) k tr₀
  obtain ⟨hpoint, hpoint₀⟩ := G32Native.selectedTower_native_point_classes W R.W₀ k
    o c o₀ c₀ hc hc₀ hchart hchart₀
  refine ⟨{
    o := o, o₀ := o₀, cW := c, c₀ := c₀, ho := hc, ho₀ := hc₀
    hchart := fun E hE x hx => hchart x E hx hE,
    hchart₀ := fun E hE x hx => hchart₀ x E hx hE, trace_final := rfl, trace_initial := rfl
    trr := trr, tr₀ := tr₀, h_T15_final := hperf, h_T15_initial := hperf₀
    h_T16_final_point := hpoint, h_T16_initial_point := hpoint₀
    G := s2e_pairingAdjoint Bzero hperf₀ Br F
    h_T18_adjoint := ?_, h_T18_retraction := ?_, h_T18_deck := ?_ }⟩
  · exact s2e_pairingAdjoint_pair Bzero hperf₀ Br F
  · apply s2e_pairingAdjoint_retraction
    intro u v
    change trr (HodgeLean.Foundations.Singular.cup _ _ (F u) (F v)) =
      tr₀ (HodgeLean.Foundations.Singular.cup _ _ u v)
    dsimp only [trr, tr₀, F, s2e_pullback]
    rw [← HodgeLean.Foundations.Singular.cohomologyMap_cup]
    rw [hfu]
    exact htrace _
  · intro u
    apply g32n_adjoint_deck Bzero hperf₀ Br F (s2e_pullback ℚ R.d₀.hom (2 * k))
      (s2e_pullback ℚ (eFinal.inv ≫ R.tower.d (Fin.last R.r) ≫ eFinal.hom) (2 * k))
    · intro v
      refine ⟨s2e_pullback ℚ R.d₀.inv (2 * k) v, ?_⟩
      have hmap := congrArg (fun L => L v)
        (s2e_quotient_pullback_comp R.d₀.hom R.d₀.inv (2 * k))
      rw [Iso.hom_inv_id, s2e_pullback_id] at hmap
      exact hmap.symm
    · exact hpair₀
    · exact hp
    · intro v
      have hmap := congrArg (fun g => s2e_pullback ℚ g (2 * k) v) hsquare
      simpa only [F, s2e_quotient_pullback_comp, LinearMap.comp_apply] using hmap

end OrientedTrace

set_option maxHeartbeats 400000 in
theorem supplierTowerComponentClass_exists_aux {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k)
    (hexp : SupplierChartExponentBounds S)
    (W : Over (Spec ↧ℂ)) [IsIntegral W.left] [IsProjective W.hom]
    (eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W)
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) :
    ∃! c : s2e_supportedClass W (s2e_componentCycle C.ι ℚ) k,
      a3b4_IsCycleClass W.hom (s2e_componentCycle C.ι ℚ) k c := by
  classical
  haveI := R.tower.inst20
  haveI := R.tower.inst21
  haveI := R.tower.inst22
  haveI := R.tower.inst23
  haveI := R.tower.inst24
  let : ChartedSpace ℂ (rsq_Quot S.χ.ker D.C) := R.chartY
  let : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker D.C) := R.manifoldY
  let chartZ' : ChartedSpace ℂ (rsq_Quot S.H D.C) := R.chartZ
  let manifoldZ' : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.H D.C) := R.manifoldZ
  let e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m) :=
    QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
  obtain ⟨_, hpsurj, hporbit⟩ := SupplierTower.selectedCurveQuotientRows S R.Y R.Z D.C R.a R.p₀
    R.a_over R.eY R.eZ R.p_square R.point_action
  let := C.slice_immersion
  let := C.component_immersion
  obtain ⟨_, hQs, _⟩ := g32n_componentInstances k C.Q C.eQ
  let := hQs
  obtain ⟨hfin, hft, hqc, hsep, hdim, U, hU, he⟩ :=
    G32Native.supplier_selected_tower_final_slice_neighbourhood S R.Y R.Z R.W₀ R.B₀ R.dimY R.dimZ
      R.a e R.a_one R.a_mul R.a_injective R.p₀ R.a_over hpsurj hporbit D.C R.eY R.point_action
      R.r R.σ R.y R.rot R.rotation R.branch_injective R.branch hexp R.pair_sum h
      (Nat.succ_pos h) R.q₀ R.q_surjective R.q_invariant R.q_universal R.«γ» R.gamma_surjective
      R.gamma_invariant R.gamma_universal R.β₀ R.beta_square R.d₀.hom R.deck_over R.generator
      R.tower.B R.tower.e₀ R.tower.b R.tower.D R.tower.hD₀ R.tower.htransform R.tower.hcartier
      R.tower.hblowup R.tower.η R.tower.hη₀ R.tower.hη R.tower.eW R.tower.heW R.tower.hgeneric
      R.tower.w R.tower.hw R.tower.d R.tower.hd R.tower.hdinit R.tower.hdw R.tower.horder W eWr
      k hdegree C.ℓ C.avoidance
  let := hfin
  let := hft
  let := hqc
  let := hsep
  let β := eWr.inv ≫ s2b_normalizationMap (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r))
  have hproj : C.ι ≫ β = C.eQ.hom ≫ C.ℓ := by
    simpa only [β, Category.assoc] using C.square
  have hrange : Set.range (C.ι ≫ β).left ⊆ U := by
    rw [hproj]
    rintro _ ⟨x, rfl⟩
    exact hU ⟨C.eQ.hom.left x, rfl⟩
  obtain ⟨V, hV, hsm⟩ := s2e_smooth_neighbourhood_of_etale C.ι β U hrange he
  have hcodim := s2e_projective_orbit_component_coheight k C.eQ C.ℓ
    C.ι (𝟙 W) β (Category.id_comp β) hproj U hU inferInstance he hdim 0
  have hcodim' : ∀ x ∈ (s2e_componentCycle C.ι ℚ).support,
      Order.coheight x = k := by
    simpa only [pow_zero, End.one_asHom, Category.comp_id] using hcodim
  exact g32w12_normalized_component_exists_unique C.ι k V hV hsm hcodim'

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
open HodgeLean.Foundations.QuotientDuality in
theorem supplierTower_positiveBasis_of_degree_aux {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m)) (f : R.Y ⟶ A)
    (hexp : SupplierChartExponentBounds S) (hgenus : SupplierChartGenusCount R k)
    (hf : SupplierAbelMapSpec R A coords f)
    (W : Over (Spec ↧ℂ)) [IsIntegral W.left] [IsProjective W.hom]
    (eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W)
    (tf : ∀ i, s2b_normalizationOver (R.tower.B i) (R.tower.η i) ⟶ R.W₀)
    (htf : tf 0 = R.tower.eW.hom ∧ ∀ i : Fin R.r, tf i.succ = R.tower.w i ≫ tf i.castSucc)
    (T : SupplierTowerOrientedTrace S R k W eWr tf)
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (c : s2e_supportedClass W (s2e_componentCycle C.ι ℚ) k)
    (hc : a3b4_IsCycleClass W.hom (s2e_componentCycle C.ι ℚ) k c)
    (degree : Cohomology ℚ (TopCat.of (ComplexPoint C.Q)) (2 * k) →ₗ[ℚ] ℚ)
    (hEuler : degree (s2e_normalEuler C.ι k c) ≠ 0) :
    let H₀ := Cohomology ℚ (TopCat.of (ComplexPoint R.W₀)) (2 * k)
    let δ := eWr.inv ≫ R.tower.d (Fin.last R.r) ≫ eWr.hom
    let φ := eWr.inv ≫ tf (Fin.last R.r)
    ∃ (a : Fin (Nat.totient S.m) → Fin S.m → ℚ)
      (v : Fin (Nat.totient S.m) → H₀),
      LinearIndependent ℚ v ∧
      Submodule.span ℚ (Set.range v) = LinearMap.ker
        (Polynomial.aeval (s2e_pullback ℚ R.d₀.hom (2 * k)) (Polynomial.cyclotomic S.m ℚ)) ∧
      (∀ j,
        let oc := s2e_rationalOrbitCycle C.ι δ S.m (a j)
        (∀ x ∈ oc.support, Order.coheight x = k) ∧
        (∀ x ∈ (a1p_pushforward φ.left oc).support, Order.coheight x = k) ∧
        ∃ cr, a3b4_IsCycleClass W.hom oc k cr ∧
        ∃ c₀, a3b4_IsCycleClass R.W₀.hom (a1p_pushforward φ.left oc) k c₀ ∧
          T.G (s2e_classToAbsolute W oc k cr) = v j ∧
          s2e_classToAbsolute R.W₀ (a1p_pushforward φ.left oc) k c₀ = v j) ∧
      ∀ ζ : ℂ, IsPrimitiveRoot ζ S.m →
        (∃ u : ℂ ⊗[ℚ] H₀, u ≠ 0 ∧
          (s2e_pullback ℚ R.d₀.hom (2 * k)).baseChange ℂ u = ζ • u) ∧
        (∀ u : ℂ ⊗[ℚ] H₀,
          (s2e_pullback ℚ R.d₀.hom (2 * k)).baseChange ℂ u = ζ • u →
          ∃ b : Fin (Nat.totient S.m) → ℂ,
            u = ∑ j, b j • TensorProduct.tmul ℚ (1 : ℂ) (v j)) := by
  intro H₀ δ φ
  obtain ⟨hdim, hdim₀, ⟨U, hU, hsm⟩, hcodim, hposdeg⟩ :=
    SupplierTower.supplierTowerP3aGeometry S R k hdegree hexp W eWr tf htf C
  classical
  letI := R.integralY
  letI := R.smoothY
  letI := R.projectiveY
  letI := R.integralZ
  letI := R.smoothZ
  letI := R.projectiveZ
  letI := R.integralB
  letI := R.smoothB
  letI := R.projectiveB
  letI := R.integralC
  letI := R.smoothC
  letI := R.projectiveC
  letI := R.finiteQ
  letI := R.finiteGamma
  letI := R.finiteBeta
  letI := R.finiteP
  letI := R.tower.inst20
  letI := R.tower.inst21
  letI := R.tower.inst22
  letI := R.tower.inst23
  letI := R.tower.inst24
  let : ChartedSpace ℂ (rsq_Quot S.χ.ker D.C) := R.chartY
  let : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker D.C) := R.manifoldY
  let chartZ' : ChartedSpace ℂ (rsq_Quot S.H D.C) := R.chartZ
  let manifoldZ' : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.H D.C) := R.manifoldZ
  let e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m) :=
    QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
  obtain ⟨_, hpsurj, hporbit⟩ := SupplierTower.selectedCurveQuotientRows S R.Y R.Z D.C R.a R.p₀
    R.a_over R.eY R.eZ R.p_square R.point_action
  let := C.slice_immersion
  let := C.component_immersion
  obtain ⟨_, hft, hqc, hsep, _⟩ :=
    G32Native.supplier_selected_tower_final_slice_neighbourhood S R.Y R.Z R.W₀ R.B₀ R.dimY R.dimZ
      R.a e R.a_one R.a_mul R.a_injective R.p₀ R.a_over hpsurj hporbit D.C R.eY R.point_action
      R.r R.σ R.y R.rot R.rotation R.branch_injective R.branch hexp R.pair_sum h
      (Nat.succ_pos h) R.q₀ R.q_surjective R.q_invariant R.q_universal R.«γ» R.gamma_surjective
      R.gamma_invariant R.gamma_universal R.β₀ R.beta_square R.d₀.hom R.deck_over R.generator
      R.tower.B R.tower.e₀ R.tower.b R.tower.D R.tower.hD₀ R.tower.htransform R.tower.hcartier
      R.tower.hblowup R.tower.η R.tower.hη₀ R.tower.hη R.tower.eW R.tower.heW R.tower.hgeneric
      R.tower.w R.tower.hw R.tower.d R.tower.hd R.tower.hdinit R.tower.hdw R.tower.horder W eWr
      k hdegree C.ℓ C.avoidance
  let := hft
  let := hqc
  let := hsep
  have hExc := supplierTower_exceptionalPrimitive_aux S R k hk hdegree hexp hgenus
  obtain ⟨a, v, hi, hs, hinverse, hprimitive⟩ :=
    SupplierTower.pf_selected_tower_numerical_orbit_basis S R.Y R.Z R.W₀ R.B₀ R.dimY R.dimZ
      R.a e R.a_one R.a_mul R.a_injective R.p₀ R.a_over hpsurj hporbit D.C R.eY R.point_action
      R.r R.σ R.y R.rot R.rotation R.branch_injective R.branch hexp R.pair_sum h
      (Nat.succ_pos h) R.q₀ R.q_surjective R.q_invariant R.q_universal R.«γ» R.gamma_surjective
      R.gamma_invariant R.gamma_universal R.β₀ R.beta_square R.d₀.hom R.deck_over R.generator
      R.tower.B R.tower.e₀ R.tower.b R.tower.D R.tower.hD₀ R.tower.htransform R.tower.hcartier
      R.tower.hblowup R.tower.η R.tower.hη₀ R.tower.hη R.tower.eW R.tower.heW R.tower.hgeneric
      R.tower.w R.tower.hw R.tower.d R.tower.hd R.tower.hdinit R.tower.hdw R.tower.horder
      R.C₀ k hk R.qC R.eC R.eZ R.q_square R.p_square (fun _ => rfl)
      coords (homPullback f 1) hf.1 hf.2.1 hf.2.2 hdegree hgenus hExc W eWr tf htf.1 htf.2
      C.Q C.eQ C.ι c hc C.orbitDisjoint degree hEuler T.G T.h_T18_retraction T.h_T18_deck
  let : IsProper ((eWr.inv ≫ tf (Fin.last R.r)).left ≫ R.W₀.hom) := by
    rw [Over.w]
    infer_instance
  let : IsProper (eWr.inv ≫ tf (Fin.last R.r)).left :=
    IsProper.of_comp _ R.W₀.hom
  have hp : Function.Bijective (properCyclePairing (a3b4_an W.hom) k T.cW) := by
    change Function.Bijective (s2e_middlePairing _ k
      (orientationIntegral _ (2*(2*k)) T.cW))
    rw [← T.trace_final]
    exact T.h_T15_final
  have hp₀ : Function.Bijective (properCyclePairing (a3b4_an R.W₀.hom) k T.c₀) := by
    change Function.Bijective (s2e_middlePairing _ k
      (orientationIntegral _ (2*(2*k)) T.c₀))
    rw [← T.trace_initial]
    exact T.h_T15_initial
  have hadjoint : ∀ x u, properCyclePairing (a3b4_an R.W₀.hom) k T.c₀ (T.G x) u =
      properCyclePairing (a3b4_an W.hom) k T.cW x
        (s2e_pullback ℚ (eWr.inv ≫ tf (Fin.last R.r)) (2*k) u) := by
    intro x u
    change s2e_middlePairing _ k (orientationIntegral _ _ T.c₀) (T.G x) u =
      s2e_middlePairing _ k (orientationIntegral _ _ T.cW) x _
    rw [← T.trace_initial, ← T.trace_final]
    exact T.h_T18_adjoint x u
  have hclasses := SupplierTower.pf_selected_tower_p3a_classes S k eWr
    (R.tower.d (Fin.last R.r)) (tf (Fin.last R.r)) (R.tower.horder (Fin.last R.r))
    C.ι U hU hsm hcodim hposdeg hdim hdim₀
    T.o T.cW T.ho T.hchart hp.1 T.o₀ T.c₀ T.ho₀ T.hchart₀ hp₀ T.G hadjoint c hc a v hinverse
  exact ⟨a, v, hi, hs, hclasses, hprimitive⟩

end SchoenPositiveExportsOfTowerProofs

end HodgeLean.Foundations.Program.SupplierTower
