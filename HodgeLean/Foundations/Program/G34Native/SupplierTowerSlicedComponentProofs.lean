module

public import HodgeLean.Foundations.Program.G34Native.SupplierTowerSlicedComponentDefs
public import HodgeLean.Foundations.Program.SupplierTower.ProjectiveSliceResidue
public import HodgeLean.Foundations.Program.SupplierTower.SchoenCycleC1Proofs
public import HodgeLean.Foundations.Program.SupplierTower.SelectedCurveQuotientRows
public import HodgeLean.Adapters.IntersectionProductScafPart01

/-!
# Sliced final component at a supplier tower (proof)

The G32 argument of `G32SchoenRoute.g32TowerSlicedComponent_exists` over a supplier chart
`S : SupplierChartData G`, using the group-generic copies `SupplierTower.selectedCurveQuotientRows`,
`SupplierTower.pf_projective_slice_residue_spec` and `SupplierTower.s2e_chain_component_orbit`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped BigOperators Manifold ContDiff

namespace HodgeLean.Foundations.Program

open SupplierSchoenRoute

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

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
/-- Body of `supplierTowerSlicedComponent_exists`: the slice family and the initial residue data
from `SupplierTower.pf_projective_slice_residue_spec`, then the final component and its deck orbit
from `SupplierTower.s2e_chain_component_orbit` (the group-generic copies of the G32 leaves). Source:
Schoen, Compositio Math. 65 (1988), §2, Lemma 2.3 to Lemma 2.5 (citation not checked against the
text). -/
theorem supplierTowerSlicedComponent_exists_body {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k)
    (hexp : SupplierChartExponentBounds S) (hgenus : SupplierChartGenusCount R k)
    (hr : 0 < R.r) (W : Over (Spec ↧ℂ))
    (eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W) :
    Nonempty (SupplierTowerSlicedComponent S R k hdegree W eWr) := by
  classical
  let : ChartedSpace ℂ (rsq_Quot S.χ.ker D.C) := R.chartY
  let : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker D.C) := R.manifoldY
  let chartZ' : ChartedSpace ℂ (rsq_Quot S.H D.C) := R.chartZ
  let manifoldZ' : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.H D.C) := R.manifoldZ
  let e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m) :=
    QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
  obtain ⟨_, hpsurj, hporbit⟩ := SupplierTower.selectedCurveQuotientRows S R.Y R.Z D.C R.a R.p₀ R.a_over
    R.eY R.eZ R.p_square R.point_action
  obtain ⟨ℓ, himm, hfac, hstrict, hpairSlice, hintersections, havoidAll, residue, hresidue⟩ :=
    SupplierTower.pf_projective_slice_residue_spec S R.Y R.Z R.W₀ R.B₀ R.dimY R.dimZ
      R.a e R.a_one R.a_mul R.a_injective R.p₀ R.a_over hpsurj hporbit D.C R.eY R.point_action
      R.r R.σ R.y R.rot R.rotation R.branch_injective R.branch hexp R.pair_sum h
      (Nat.succ_pos h) R.q₀ R.q_surjective R.q_invariant R.q_universal R.«γ» R.gamma_surjective
      R.gamma_invariant R.gamma_universal R.β₀ R.beta_square R.d₀.hom R.deck_over R.generator
      R.tower.B R.tower.e₀ R.tower.b R.tower.D R.tower.hD₀ R.tower.htransform R.tower.hcartier
      R.tower.hblowup R.tower.η R.tower.hη₀ R.tower.hη R.tower.eW R.tower.heW R.tower.hgeneric
      R.tower.w R.tower.hw R.tower.d R.tower.hd R.tower.hdinit R.tower.hdw R.tower.horder
      R.C₀ k R.qC R.eC R.eZ R.q_square R.p_square (fun _ => rfl) hdegree hgenus hr
  let : IsClosedImmersion (ℓ (Fin.last R.r)).left := himm _
  have havoid : ∀ t, Disjoint (Set.range (ℓ (Fin.last R.r)).left)
      (R.tower.D (Fin.last R.r) t).support := by
    intro t
    exact havoidAll (Fin.last R.r) t (by simp)
  obtain ⟨Q, eQ, ι, hι, hsquare, horbitImm, hdisjoint, hexhaust⟩ :=
    SupplierTower.s2e_chain_component_orbit S R.Y R.Z R.W₀ R.B₀ R.dimY R.dimZ
      R.a e R.a_one R.a_mul R.a_injective R.p₀ R.a_over hpsurj hporbit D.C R.eY R.point_action
      R.r R.σ R.y R.rot R.rotation R.branch_injective R.branch hexp R.pair_sum h
      (Nat.succ_pos h) R.q₀ R.q_surjective R.q_invariant R.q_universal R.«γ» R.gamma_surjective
      R.gamma_invariant R.gamma_universal R.β₀ R.beta_square R.d₀.hom R.deck_over R.generator
      R.tower.B R.tower.e₀ R.tower.b R.tower.D R.tower.hD₀ R.tower.htransform R.tower.hcartier
      R.tower.hblowup R.tower.η R.tower.hη₀ R.tower.hη R.tower.eW R.tower.heW R.tower.hgeneric
      R.tower.w R.tower.hw R.tower.d R.tower.hd R.tower.hdinit R.tower.hdw R.tower.horder
      W eWr.symm k (ℓ (Fin.last R.r)) havoid
  let : IsIntegral (Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))).left :=
    IntersectionProductScaf_projective_integral k
  have : IsIntegral Q.left := IsIntegral.of_isIso eQ.inv.left
  refine ⟨{
    Q := Q, hQ := inferInstance, eQ := eQ, ℓ := ℓ (Fin.last R.r), ι := ι
    slice_immersion := himm _, component_immersion := hι
    square := ?_, avoidance := havoid
    orbitImmersion := horbitImm, orbitDisjoint := hdisjoint, orbitUnion := ?_
    slices := ℓ, sliceImmersion := himm, sliceComp := hfac, sliceLast := rfl
    sliceStrict := hstrict, sliceAvoidance := havoidAll, intersectionsInitial := hintersections
    pairInitial := hpairSlice, singleInitial := ?_
    residue := residue, residueIdeals := hresidue }⟩
  · simpa only [Iso.symm_hom, Category.assoc] using hsquare
  · ext x
    simpa only [Iso.symm_hom, Iso.symm_inv, Set.mem_preimage, Set.mem_iUnion] using hexhaust x
  · intro i
    have hk : 0 < k := by omega
    have hsingle := (hintersections {i}).1
      (by simpa only [Finset.card_singleton] using (Nat.succ_le_of_lt hk))
    rw [Finset.card_singleton, Finset.sup_singleton] at hsingle
    exact hsingle

end HodgeLean.Foundations.Program
