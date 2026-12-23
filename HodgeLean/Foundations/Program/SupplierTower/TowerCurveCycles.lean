module

public import HodgeLean.Foundations.Program.G34Native.SupplierSchoenRouteDefs
public import HodgeLean.Foundations.Program.SupplierTower.SelectedCurveQuotientRows
public import HodgeLean.Foundations.Program.SupplierTower.PartFreeRamifiedSupportAssembly
public import HodgeLean.Foundations.Program.SupplierTower.SchoenQuotientBasisCyclesOfPower

/-! # Generic holder of the Schoen route unit L4c (unit U-L4c.2)
`supplierChartTowerCurveCycles_holds : SupplierChartTowerCurveCycles`, for every finite group `G` and
every `SupplierCyclicChartTower` over `S : SupplierChartData G`. The body is the template
`g32SchoenRoute_towerCurveCycles_aux` with the generic suppliers:
`SupplierTower.selectedCurveQuotientRows` (main), `SupplierTower.pf_ramified_support_assembly` and
`SupplierTower.supplierChart_quotient_basis_cycles_of_power` (U-L5c.1).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped BigOperators Manifold ContDiff TensorProduct CategoryTheory.MonObj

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

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
/-- **L4c (generic 6a) holds.** On every `SupplierCyclicChartTower` with `r > 0`, the T14
exports feed the Part-free ramified support assembly, whose orbit cycles have their pushforward
supports in the smooth locus of `W₀`; the 6b step on the power quotient then gives `U ⊆` cycle
span. The Abel-map frame is not used.
Source: Schoen, Compositio Math. 65 (1988), Theorem 2.0 and Lemma 2.6; G34 v1.5
(weil-qsqrt3-v1.5.tex), Lemma 4.4 and `lem:schoenR`; G32 v1.0.1 6a,
`s4_selected_tower_curve_cycles`, `s4_chain_ramified_support_assembly_aux`. -/
theorem supplierChartTowerCurveCycles_holds : SupplierChartTowerCurveCycles := by
  intro G _ _ n h D S R k hk hdegree _ _ _ A _ _ _ _ _ coords f hexp hgenus _ _ hT14
  classical
  letI : ChartedSpace ℂ (rsq_Quot S.χ.ker D.C) := R.chartY
  letI : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker D.C) := R.manifoldY
  letI chartZ' : ChartedSpace ℂ (rsq_Quot S.H D.C) := R.chartZ
  letI manifoldZ' : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.H D.C) := R.manifoldZ
  letI := R.tower.inst20
  letI := R.tower.inst21
  letI := R.tower.inst22
  letI := R.tower.inst23
  letI := R.tower.inst24
  let e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m) :=
    QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
  obtain ⟨_, hpsurj, hporbit⟩ := SupplierTower.selectedCurveQuotientRows S R.Y R.Z D.C R.a R.p₀
    R.a_over R.eY R.eZ R.p_square R.point_action
  obtain ⟨hExc, W, eWr, hS2⟩ := hT14
  have hsupp := SupplierTower.pf_ramified_support_assembly S R.Y R.Z R.W₀ R.B₀ R.dimY R.dimZ
    R.a e R.a_one R.a_mul R.a_injective R.p₀ R.a_over hpsurj hporbit D.C R.eY R.point_action
    R.r R.σ R.y R.rot R.rotation R.branch_injective R.branch hexp R.pair_sum h
    (Nat.succ_pos h) R.q₀ R.q_surjective R.q_invariant R.q_universal R.«γ» R.gamma_surjective
    R.gamma_invariant R.gamma_universal R.β₀ R.beta_square R.d₀.hom R.deck_over R.generator
    R.tower.B R.tower.e₀ R.tower.b R.tower.D R.tower.hD₀ R.tower.htransform R.tower.hcartier
    R.tower.hblowup R.tower.η R.tower.hη₀ R.tower.hη R.tower.eW R.tower.heW R.tower.hgeneric
    R.tower.w R.tower.hw R.tower.d R.tower.hd R.tower.hdinit R.tower.hdw R.tower.horder
    R.C₀ k hk R.qC R.eC R.eZ R.q_square R.p_square (fun _ => rfl) hdegree hgenus hExc W eWr hS2
  obtain ⟨_tf, _htf0, _htfs, hft, hqc, hsep, hφqc, _trr, _tr₀, _hpairr, _hpair₀,
    _hnormr, _hnorm₀, _transfer, _hadjoint, _hretract, _hequiv,
    _sliceQ, hSliceIntegral, _sliceIso, _lineMap, _sliceι, _hLine, _hSlice,
    _hComponent, _hAvoid, _coeff, basisv, _hli, hspan, hclasses, _heigen⟩ := hsupp
  letI := hft
  letI := hqc
  letI := hsep
  letI := hφqc
  letI := hSliceIntegral
  have hinv : ∀ (v : Fin (h + 1) → ZMod S.m) (σ : Equiv.Perm (Fin (h + 1))),
      ∑ i, v i = 0 → supplierChart_s2_action S R.Y R.a e (h + 1) v σ ≫ R.q₀ = R.q₀ :=
    R.q_invariant
  have huniv : ∀ (Z : Over (Spec ↧ℂ)) (f : g3_power R.Y (h + 1) ⟶ Z),
      (∀ (v : Fin (h + 1) → ZMod S.m) (σ : Equiv.Perm (Fin (h + 1))),
        ∑ i, v i = 0 → supplierChart_s2_action S R.Y R.a e (h + 1) v σ ≫ f = f) →
      ∃! g : R.W₀ ⟶ Z, R.q₀ ≫ g = f :=
    R.q_universal
  have hgen : R.q₀ ≫ R.d₀.hom =
      supplierChart_s2_action S R.Y R.a e (h + 1)
        (supplierChart_s2_delta S (h + 1) (Nat.succ_pos h) 1) 1 ≫ R.q₀ :=
    R.generator
  have hspan' : Submodule.span ℚ (Set.range basisv) = LinearMap.ker
      (Polynomial.aeval (s4_singularPullback R.d₀.hom (2 * k))
        (Polynomial.cyclotomic S.m ℚ)) :=
    hspan
  have hcycles : ∀ j, ∃ z : AlgebraicCycle R.W₀.left ℚ,
      (∀ x ∈ z.support, Order.coheight x = k ∧
        ∃ U : R.W₀.left.Opens, x ∈ U ∧ Smooth (U.ι ≫ R.W₀.hom)) ∧
      ∃ c, a3b4_IsCycleClass R.W₀.hom z k c ∧ s2e_classToAbsolute R.W₀ z k c = basisv j := by
    intro j
    obtain ⟨_, hpush, _cr, _hcr, c₀, hc₀, _hG, habs⟩ := hclasses j
    exact ⟨_, hpush, c₀, hc₀, habs⟩
  exact SupplierTower.supplierChart_quotient_basis_cycles_of_power S R.Y R.dimY (h + 1) k hk
    (Nat.succ_pos h) hdegree R.a e R.a_one R.a_mul R.W₀ R.q₀ R.q_surjective hinv huniv
    R.d₀.hom hgen basisv hspan' hcycles

#print axioms SupplierTower.supplierChartTowerCurveCycles_holds

end HodgeLean.Foundations.Program.SupplierTower
