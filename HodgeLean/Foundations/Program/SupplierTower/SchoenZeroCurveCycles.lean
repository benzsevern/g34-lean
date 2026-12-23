module

public import HodgeLean.Foundations.Program.G34Native.SupplierSchoenRouteDefs
public import HodgeLean.Foundations.Program.SupplierTower.SchoenQuotientBasisCyclesOfPower
public import HodgeLean.Foundations.Program.SchoenTransferSupport

/-! # The generic L5c holder (unit U-L5c.2)
`supplierChartZeroCurveCycles_holds : SupplierChartZeroCurveCycles`, for every group and chart: on a
tower with no blow-ups, the U17 exports give `U ⊆` cycle span. `β₀` étale over the smooth `B₀` makes
`W₀` smooth, so the orbit cycles of the exports satisfy the smooth-support premise of
`SupplierTower.supplierChart_quotient_basis_cycles_of_power` (unit U-L5c.1, from batch RT-6b).
Follows `g32SchoenRoute_zeroCurveCycles`, with `S.toChart ↦ S`; it is not imported.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped BigOperators
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

attribute [local instance] SupplierCyclicChartTower.integralY
  SupplierCyclicChartTower.smoothY SupplierCyclicChartTower.projectiveY
  SupplierCyclicChartTower.integralW SupplierCyclicChartTower.projectiveW
  SupplierCyclicChartTower.integralB SupplierCyclicChartTower.smoothB
  SupplierCyclicChartTower.projectiveB SupplierCyclicChartTower.finiteQ
  SupplierCyclicChartTower.finiteBeta

set_option maxRecDepth 8000 in
/-- **L5c (generic 6b), the holder.** On a tower without blow-ups, the U17 exports give `U ⊆` cycle
span: `β₀` étale over the smooth `B₀` makes `W₀` smooth, so the orbit cycles of the exports satisfy
the smooth-support premise of the 6b step
(`SupplierTower.supplierChart_quotient_basis_cycles_of_power`). The exponent bounds, the genus count
and the Abel map are not used. Source: Schoen, Compositio Math. 65 (1988), Theorem 2.0 (case without
blow-ups); `SupplierTower.supplierChart_quotient_basis_cycles_of_power`,
`s4_support_codimension_smooth_iff`. -/
theorem supplierChartZeroCurveCycles_holds : SupplierSchoenRoute.SupplierChartZeroCurveCycles := by
  intro G _ _ n h D S R k hk hdegree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hZero
  obtain ⟨het, _hZ, _ℓ, _hℓ, _hslice, _Q, _hQ, _hQs, _hQp, _eQ, _incl, _h1, _h2, _h3, _h4, _h5,
    _c, _h6, _hH, _cH, _h7, _h8, _h9, _h10, _aa, v, _hli, hspan, hcyc, _heig⟩ := hZero
  have := het
  have : Smooth R.W₀.hom := by
    rw [← Over.w R.β₀]
    infer_instance
  let e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m) :=
    QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
  have hspan' : Submodule.span ℚ (Set.range v) = LinearMap.ker
      (Polynomial.aeval (s4_singularPullback R.d₀.hom (2 * k))
        (Polynomial.cyclotomic S.m ℚ)) :=
    hspan
  have hcycles : ∀ j, ∃ z : AlgebraicCycle R.W₀.left ℚ,
      (∀ x ∈ z.support, Order.coheight x = k ∧
        ∃ U : R.W₀.left.Opens, x ∈ U ∧ Smooth (U.ι ≫ R.W₀.hom)) ∧
      ∃ c, a3b4_IsCycleClass R.W₀.hom z k c ∧ s2e_classToAbsolute R.W₀ z k c = v j := by
    intro j
    obtain ⟨hsupp, cj, hcj, hval⟩ := hcyc j
    exact ⟨_, (s4_support_codimension_smooth_iff R.W₀ _ k).mpr hsupp, cj, hcj, hval⟩
  exact SupplierTower.supplierChart_quotient_basis_cycles_of_power S R.Y R.dimY (h + 1) k hk
    (Nat.succ_pos h) hdegree R.a e R.a_one R.a_mul R.W₀ R.q₀ R.q_surjective R.q_invariant
    R.q_universal R.d₀.hom R.generator v hspan' hcycles

#print axioms SupplierTower.supplierChartZeroCurveCycles_holds

end HodgeLean.Foundations.Program.SupplierTower
