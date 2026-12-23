module

public import HodgeLean.Foundations.Program.SchoenC3.Tower.SupplierC3TowerDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierChartPairingOfSimple
public import HodgeLean.Foundations.Program.SupplierTower.SchoenCycleC1Proofs
public import HodgeLean.Foundations.Program.SupplierTower.SelectedCurveQuotientRows

/-!
# C3 tower numerical step, part E2: the final cover is of finite type

Step of `supplier_c3_numerical_of_normalized_residual_aux` split out: the finiteness properties of the final
normalized cover, from U3's `SupplierTower.s2e_chain_final_cover_finite_type` applied to the supplier tower's fields,
as in the body.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G32Native
open HodgeLean.Foundations.Program.ResidueSelected
open AlgebraicGeometry.RamifiedNormalization.StageFour
open scoped BigOperators Manifold ContDiff

namespace HodgeLean.Foundations.Program.SchoenC3Tower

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
attribute [local instance] SupplierTowerSlicedComponent.slice_immersion
  SupplierTowerSlicedComponent.sliceImmersion
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The final normalized cover of a supplier tower is locally of finite type, quasi-compact and separated over `ℂ`.
Source: Schoen, Compositio Mathematica 65 (1988), §2, Lemma 2.4 (citation not checked against the text). -/
theorem supplier_c3_normalized_residual_cover_finite_type
    {G : Type} [Group G] [Finite G] {S : SupplierChartData G} {n₀ h : ℕ}
    {D : G34Native.GaloisCurveCover G n₀} (R : SupplierCyclicChartTower D S h)
    {W : Over (Spec ↧ℂ)}
    (eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W) :
    LocallyOfFiniteType W.hom ∧ QuasiCompact W.hom ∧ IsSeparated W.hom := by
  classical
  let : ChartedSpace ℂ (rsq_Quot S.χ.ker D.C) := R.chartY
  let : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker D.C) := R.manifoldY
  let e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m) :=
    QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
  have hexp := supplierChartExponentBounds_holds S
  have hrows := SupplierTower.selectedCurveQuotientRows S R.Y R.Z D.C R.a R.p₀ R.a_over
    R.eY R.eZ R.p_square R.point_action
  obtain ⟨_, hpsurj, hporbit⟩ := hrows
  have hcover := SupplierTower.s2e_chain_final_cover_finite_type S R.Y R.Z R.W₀ R.B₀ R.dimY R.dimZ
      R.a e R.a_one R.a_mul R.a_injective R.p₀ R.a_over hpsurj hporbit D.C R.eY R.point_action
      R.r R.σ R.y R.rot R.rotation R.branch_injective R.branch hexp R.pair_sum h
      (Nat.succ_pos h) R.q₀ R.q_surjective R.q_invariant R.q_universal R.«γ» R.gamma_surjective
      R.gamma_invariant R.gamma_universal R.β₀ R.beta_square R.d₀.hom R.deck_over R.generator
      R.tower.B R.tower.e₀ R.tower.b R.tower.D R.tower.hD₀ R.tower.htransform R.tower.hcartier
      R.tower.hblowup R.tower.η R.tower.hη₀ R.tower.hη R.tower.eW R.tower.heW R.tower.hgeneric
      R.tower.w R.tower.hw R.tower.d R.tower.hd R.tower.hdinit R.tower.hdw R.tower.horder
      W eWr.symm
  obtain ⟨_, hft, hqc, hsep, _⟩ := hcover
  exact ⟨hft, hqc, hsep⟩

end HodgeLean.Foundations.Program.SchoenC3Tower
