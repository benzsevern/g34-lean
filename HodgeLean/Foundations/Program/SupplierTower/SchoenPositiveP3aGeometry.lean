module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.G34Native.SupplierTowerSlicedComponentDefs
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.G32Native.SupplierSelectedTowerSliceGeometry
public import HodgeLean.Foundations.Program.G32Native.ComponentInstances
public import HodgeLean.Foundations.Program.SupplierTower.SelectedCurveQuotientRows
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTowerN2bProofs
public import HodgeLean.Foundations.Program.SupplierTower.SelectedInitialPairedEtale
public import HodgeLean.Foundations.Program.SupplierTower.SelectedResidualDeckNative
public import HodgeLean.Foundations.Program.SchoenTransferR2AssemblyHelpers
public import HodgeLean.Foundations.Program.SchoenCycleC2NeighbourhoodHelpers
public import HodgeLean.Foundations.Program.SchoenCycleC2ProjectiveCoheightHelpers
public import HodgeLean.Foundations.Program.SchoenCycleC2PowerDimensionHelpers
public import HodgeLean.Foundations.Program.SchoenCycleC2FiniteDimensionHelpers
public import HodgeLean.Foundations.Program.SchoenCycleC2DimensionHelpers
public import HodgeLean.Foundations.Program.SchoenCycleC2CoheightHelpers
public import HodgeLean.Foundations.Program.SchoenCycleC2SupportHelpers
public import HodgeLean.Foundations.Program.SchoenCycleTowerHelpers
public import HodgeLean.Adapters.IntersectionProductScafPart01
public import HodgeLean.Adapters.CyclePushforwardDimension
public import HodgeLean.Foundations.Library.QuotientDuality.RetainedCycleDimension

/-!
# Supplier-chart retype of the P3a geometry at a tower

Group-generic copy, over `S : SupplierChartData G`, of `G32SchoenRoute.g32TowerP3aGeometry`
(`G32SchoenRouteOrbitBasis.lean:132`). The proof is the original with the supplier retyped:
`S.toChart ↦ S`, `G32TowerSlicedComponent ↦ SupplierTowerSlicedComponent`,
`g32p_exponents S ↦ supplier_chart_exponents S`, `s2_delta ↦ supplierChart_s2_delta`, and the
G32-typed suppliers `selectedCurveQuotientRows`, `selected_tower_final_slice_neighbourhood`,
`s2v_n2b_dominant_aux`, `g32w_translation_order` and `selected_initial_paired_etale_open` ↦ their
supplier copies. The original is unchanged and is not imported.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.QuotientDuality
open scoped BigOperators Manifold ContDiff TensorProduct

namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.SupplierSchoenRoute

attribute [local instance] SupplierCyclicChartTower.integralY
  SupplierCyclicChartTower.smoothY SupplierCyclicChartTower.projectiveY
  SupplierCyclicChartTower.integralZ SupplierCyclicChartTower.smoothZ
  SupplierCyclicChartTower.projectiveZ SupplierCyclicChartTower.integralW
  SupplierCyclicChartTower.projectiveW SupplierCyclicChartTower.integralB
  SupplierCyclicChartTower.smoothB SupplierCyclicChartTower.projectiveB
  SupplierCyclicChartTower.integralC SupplierCyclicChartTower.smoothC
  SupplierCyclicChartTower.projectiveC
  SupplierCyclicChartTower.finiteQ SupplierCyclicChartTower.finiteGamma
  SupplierCyclicChartTower.finiteBeta SupplierCyclicChartTower.finiteP
attribute [local instance] SupplierPairedNormalization.inst20
  SupplierPairedNormalization.inst21 SupplierPairedNormalization.inst22
  SupplierPairedNormalization.inst23 SupplierPairedNormalization.inst24
attribute [local instance] SupplierTowerSlicedComponent.hQ

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
/-- **P3a geometry at a supplier tower.** On the sliced final component: the dimensions of the
final stage and of `W₀`, a smooth open neighbourhood of the component, the coheights of its deck
orbit and the positive generic degrees of the orbit under the total map.
Generic retype of `HodgeLean.Foundations.Program.G32SchoenRoute.g32TowerP3aGeometry` over a
supplier chart `S : SupplierChartData G` of any finite group (L4b retype unit P3).
Source: Schoen, Compositio Math. 65 (1988), Lemmas 2.3-2.6, pp. 13-16; G32 v1.0.1 step 17. -/
theorem supplierTowerP3aGeometry {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k)
    (hexp : SupplierChartExponentBounds S)
    (W : Over (Spec ↧ℂ)) [IsIntegral W.left] [IsProjective W.hom]
    (eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W)
    (tf : ∀ i, s2b_normalizationOver (R.tower.B i) (R.tower.η i) ⟶ R.W₀)
    (htf : tf 0 = R.tower.eW.hom ∧ ∀ i : Fin R.r, tf i.succ = R.tower.w i ≫ tf i.castSucc)
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) :
    TopologicalSpace.dim W.left = 2*k ∧
    TopologicalSpace.dim R.W₀.left = 2*k ∧
    (∃ V : W.left.Opens, Set.range C.ι.left ⊆ V ∧ Smooth (V.ι ≫ W.hom)) ∧
    (∀ t : Fin S.m, ∀ x ∈ (s2e_componentCycle
      (C.ι ≫ (End.of (eWr.inv ≫ R.tower.d (Fin.last R.r) ≫ eWr.hom) ^ t.val).asHom) ℚ).support,
      Order.coheight x = k) ∧
    (∀ t : Fin S.m, 0 < a1p_degree (eWr.inv ≫ tf (Fin.last R.r)).left
      ((C.ι ≫ (End.of (eWr.inv ≫ R.tower.d (Fin.last R.r) ≫ eWr.hom) ^ t.val).asHom).left
        (genericPoint C.Q.left))) := by
  classical
  let : ChartedSpace ℂ (rsq_Quot S.χ.ker D.C) := R.chartY
  let : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker D.C) := R.manifoldY
  let chartZ' : ChartedSpace ℂ (rsq_Quot S.H D.C) := R.chartZ
  let manifoldZ' : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.H D.C) := R.manifoldZ
  let e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m) :=
    QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
  obtain ⟨_, hpsurj, hporbit⟩ := SupplierTower.selectedCurveQuotientRows S R.Y R.Z D.C R.a R.p₀ R.a_over
    R.eY R.eZ R.p_square R.point_action
  let := C.slice_immersion
  let : IsIntegral C.Q.left := C.hQ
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
  let δ := eWr.inv ≫ R.tower.d (Fin.last R.r) ≫ eWr.hom
  let φ := eWr.inv ≫ tf (Fin.last R.r)
  have hd : δ ≫ β = β := by
    simp only [δ, β, Category.assoc, eWr.hom_inv_id_assoc, R.tower.hd]
  have hcodim : ∀ t : Fin S.m, ∀ x ∈
      (s2e_componentCycle (C.ι ≫ (End.of δ ^ t.val).asHom) ℚ).support,
      Order.coheight x = k := by
    intro t
    exact s2e_projective_orbit_component_coheight k C.eQ C.ℓ C.ι δ β hd hproj
      U hU inferInstance he hdim t.val
  have hdim₀ : TopologicalSpace.dim R.W₀.left = 2*k := by
    rw [← hdegree]
    exact s2e_finite_curve_power_target_dimension R.Y R.W₀ R.dimY (h+1) R.q₀ R.q_surjective
  have hdomη := SupplierTower.s2v_n2b_dominant S R.Y R.Z R.W₀ R.B₀ R.dimY R.dimZ
      R.a e R.a_one R.a_mul R.a_injective R.p₀ R.a_over hpsurj hporbit D.C R.eY R.point_action
      R.r R.σ R.y R.rot R.rotation R.branch_injective R.branch hexp R.pair_sum h
      (Nat.succ_pos h) R.q₀ R.q_surjective R.q_invariant R.q_universal R.«γ» R.gamma_surjective
      R.gamma_invariant R.gamma_universal R.β₀ R.beta_square R.d₀.hom R.deck_over R.generator
      R.tower.B R.tower.e₀ R.tower.b R.tower.D R.tower.hD₀ R.tower.htransform R.tower.hcartier
      R.tower.hblowup R.tower.η R.tower.hη₀ R.tower.hη R.tower.eW R.tower.heW R.tower.hgeneric
      R.tower.w R.tower.hw R.tower.d R.tower.hd R.tower.hdinit R.tower.hdw R.tower.horder (Fin.last R.r)
  let := hdomη
  have hdomNorm : IsDominant (R.tower.η (Fin.last R.r)).fromNormalization := by
    let : IsDominant ((R.tower.η (Fin.last R.r)).toNormalization ≫
        (R.tower.η (Fin.last R.r)).fromNormalization) := by
      rw [Scheme.Hom.toNormalization_fromNormalization]
      exact hdomη
    exact IsDominant.of_comp (R.tower.η (Fin.last R.r)).toNormalization
      (R.tower.η (Fin.last R.r)).fromNormalization
  let := hdomNorm
  let : IsDominant β.left := by
    change IsDominant (eWr.inv.left ≫ (R.tower.η (Fin.last R.r)).fromNormalization)
    infer_instance
  have hdimW : TopologicalSpace.dim W.left = 2*k := by
    have h := s2e_finite_surjective_krull_dimension β.left
    change ((topologicalKrullDim W.left).unbotD 0).toNat = _
    rw [h]
    exact hdim
  let ℓ₀ := C.slices 0 ≫ R.tower.e₀.hom
  let : IsClosedImmersion ℓ₀.left := by
    let := C.sliceImmersion 0
    change IsClosedImmersion ((C.slices 0).left ≫ R.tower.e₀.hom.left)
    infer_instance
  have hslice : ∀ i, C.slices i ≫ s2e_towerTotalMap R.tower.B R.tower.e₀.hom R.tower.b i = ℓ₀ := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [s2e_towerTotalMap_succ, ← Category.assoc, C.sliceComp, ih]
  have hproj₀ : C.ι ≫ φ ≫ R.β₀ = C.eQ.hom ≫ ℓ₀ := by
    have hh := s4_assembly_component_projection R.r R.tower.B R.tower.η R.tower.b R.tower.hη R.tower.w R.tower.hw
      R.W₀ R.B₀ W C.Q _ R.tower.e₀ R.tower.eW R.β₀ R.tower.heW eWr tf htf.1 htf.2
      C.eQ.hom C.ℓ C.ι C.square
    rw [← C.sliceLast, Category.assoc, hslice] at hh
    simpa only [φ, Category.assoc] using hh
  have hδ : δ ≫ φ = φ ≫ R.d₀.hom := by
    have hfu := s2e_towerTotalMap_unique _ R.tower.eW.hom R.tower.w tf htf.1 htf.2
    have hh := s2e_towerTotalMap_equivariant _ R.tower.eW.hom R.tower.w R.tower.d R.d₀.hom
      R.tower.hdinit R.tower.hdw (Fin.last R.r)
    simp only [δ, φ, Category.assoc, eWr.hom_inv_id_assoc]
    rw [hfu, hh]
  have hd₀ : δ ≫ (φ ≫ R.β₀) = φ ≫ R.β₀ := by
    rw [← Category.assoc, hδ, Category.assoc, R.deck_over]
  have hk : 0 < k := by have := (Nat.succ_pos h); have := hdegree; omega
  have horder₀ : End.of R.d₀.hom ^ S.m = 1 := by
    have hh := SupplierTower.g32w_translation_order S R.Y R.a e R.a_one R.a_mul
      (h+1) R.q₀ R.q_invariant R.q_universal (supplierChart_s2_delta S (h+1) (Nat.succ_pos h) 1) R.d₀.hom R.generator
    exact congrArg End.of hh
  let PP := Over.mk (ProjectiveSpace.toBase (Fin (k+1)) (Spec ↧ℂ))
  have hpair : ∀ i : Fin R.r,
      (s2c_branchIdeal R.Z R.B₀ h R.«γ» (Point.map R.p₀ (R.eY (R.y (R.σ ⟨2*i.val, by omega⟩))))).comap
        (𝟙 PP ≫ ℓ₀).left =
      (s2c_branchIdeal R.Z R.B₀ h R.«γ» (Point.map R.p₀ (R.eY (R.y (R.σ ⟨2*i.val+1, by omega⟩))))).comap
        (𝟙 PP ≫ ℓ₀).left := by
    intro i
    simpa only [Category.id_comp, ℓ₀, Over.comp_left, Scheme.IdealSheafData.comap_comp, ← R.tower.hD₀]
      using C.pairInitial i
  have hsingle : ∀ i : Fin R.r, Nonempty (s2c_subscheme PP
      ((s2c_branchIdeal R.Z R.B₀ h R.«γ» (Point.map R.p₀ (R.eY (R.y (R.σ ⟨2*i.val, by omega⟩))))).comap
        (𝟙 PP ≫ ℓ₀).left) ≅
      Over.mk (ProjectiveSpace.toBase (Fin (k-1+1)) (Spec ↧ℂ))) := by
    intro i
    simpa only [Category.id_comp, ℓ₀, Over.comp_left, Scheme.IdealSheafData.comap_comp, ← R.tower.hD₀]
      using C.singleInitial i
  let : IsIntegral PP.left := IntersectionProductScaf_projective_integral k
  obtain ⟨U₀, hgenPP, he₀, _⟩ := SupplierTower.selected_initial_paired_etale_open S R.Y R.Z R.W₀ R.B₀
    R.a e R.a_one R.a_mul R.a_injective R.p₀ R.a_over hpsurj hporbit
    (rsq_Quot S.χ.ker D.C) (Fin (supplier_chart_exponents S).length) R.eY.toEquiv R.point_action
    (fun i => Point.map R.p₀ (R.eY (R.y i))) R.branch
    h (Nat.succ_pos h) R.q₀ R.q_surjective R.q_invariant R.q_universal R.«γ» R.gamma_surjective R.gamma_invariant R.gamma_universal
    R.β₀ R.beta_square R.d₀.hom R.deck_over horder₀ R.generator PP k R.r hk (Iso.refl PP) ℓ₀ R.σ hpair hsingle
  have hgen : (C.eQ.hom ≫ ℓ₀).left (genericPoint C.Q.left) ∈ U₀ := by
    change ℓ₀.left (C.eQ.hom.left (genericPoint C.Q.left)) ∈ U₀
    rw [genericPoint_eq_of_isOpenImmersion C.eQ.hom.left]
    exact hgenPP
  have hdimB₀ : TopologicalSpace.dim R.B₀.left = 2*k := by
    rw [← hdegree]
    exact s2e_finite_curve_power_target_dimension R.Z R.B₀ R.dimZ (h+1) R.«γ» R.gamma_surjective
  let : IsClosedImmersion (C.eQ.hom ≫ ℓ₀).left := by
    change IsClosedImmersion (C.eQ.hom.left ≫ ℓ₀.left)
    infer_instance
  have hbase : Order.coheight ((C.eQ.hom ≫ ℓ₀).left (genericPoint C.Q.left)) = k := by
    exact s2e_immersion_generic_coheight_of_dimensions (C.eQ.hom ≫ ℓ₀) k k
      (s2e_projective_model_dimension C.Q k C.eQ) (by simpa only [two_mul] using hdimB₀)
  refine ⟨hdimW, hdim₀, ⟨V, hV, hsm⟩, hcodim, ?_⟩
  intro t
  let x := (C.ι ≫ (End.of δ ^ t.val).asHom).left (genericPoint C.Q.left)
  have hsquare : (C.ι ≫ (End.of δ ^ t.val).asHom ≫ φ) ≫ R.β₀ = C.eQ.hom ≫ ℓ₀ := by
    simpa only [Category.assoc, s2e_power_projection δ (φ ≫ R.β₀) hd₀ t.val] using hproj₀
  have hp : R.β₀.left (φ.left x) = (C.eQ.hom ≫ ℓ₀).left (genericPoint C.Q.left) :=
    congrArg (fun f : C.Q ⟶ R.B₀ => f.left (genericPoint C.Q.left)) hsquare
  have htarget : Order.coheight (φ.left x) = k :=
    (s2e_coheight_eq_of_finite_etale_near R.β₀ U₀ inferInstance he₀ (φ.left x)
      (hp ▸ hgen)).trans ((congrArg Order.coheight hp).trans hbase)
  have hsource : Order.coheight x = k := by
    apply hcodim t
    rw [s2e_componentCycle_support]
    exact Set.mem_singleton _
  apply (a1d_degree_pos_iff φ x).2
  have h₁ := HodgeLean.Foundations.QuotientDuality.retained_integral_dimension_formula W x
  have h₂ := HodgeLean.Foundations.QuotientDuality.retained_integral_dimension_formula R.W₀ (φ.left x)
  rw [hsource, hdimW] at h₁
  rw [htarget, hdim₀] at h₂
  exact ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top k) (h₂.trans h₁.symm)

#print axioms supplierTowerP3aGeometry

end HodgeLean.Foundations.Program.SupplierTower
