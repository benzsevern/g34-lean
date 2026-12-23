module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualReferenceDual
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualFlatComparisonPin

/-! # D3: the `hdual` binder at the chosen slit pin (DEFINITIONAL)

**DEFINITIONAL.** At the chosen slit pin `G34ActualPins.slitComparison`, the `hdual` binder of
`g34_actual_theoremA_of_premises` holds by construction of the chosen datum, and this file
supplies nothing. The datum `D = rootData slitComparison.data` is chosen from an existential
one of whose conjuncts is `D.variation = b2b_vhs periods ..` (`actual_variation_compare`), and the
local system of `b2b_vhs periods ..` is `b2b_dualLocalSystem periods` by definition
(`b2b_vhs_L`). So the monodromy of `D.variation` is transport on `b2b_dualLocalSystem periods`
read through that defining equality, and `hdual` reduces to the identity reading of the
reference dual (D2, `actual_reference_dual_of_heq`) together with the identity flat comparison
(D1, `actualFlatComparison_heq`, `actualFlatComparison_monodromy`). No monodromy is computed.

Every step is stated with `HEq`; no equation compares `(b2b_vhs ..).L` with
`b2b_dualLocalSystem` at the actual pin by `rfl` (known kernel hang). The one identification of
the two local systems is the generic `b2b_vhs_L`, instantiated.

Assembly instrument: assumes the listed premises; it is not evidence that they hold. The geometric
dual transport itself is not proved in this file. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native

open MarkedReferencePrymEndpoint (boundaryAnchor)

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual
local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual
local notation "PrymVHS" => b2b_vhs (Fin 17 → ℂ) (ActualPeriods)
  (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
  (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual) actual_t1_polarized_family
local notation "rootSlit" =>
  MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data

namespace G34ActualHdual

/-- The local system of `b2b_vhs` is the rational dual local system of the lattice, by
definition. Stated generically so that no actual-pin term is unfolded.
Source: the definitions of `b2b_vhs` and `b2b_mkVHS`. -/
theorem b2b_vhs_L {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Type*}
    [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b)) (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (h : b2_IsPolarizedTorusFamily E L F Q) :
    (b2b_vhs E L F Q h).L = b2b_dualLocalSystem L :=
  rfl

/-- Transport along equal local systems preserves heterogeneous equality.
Source: `d1_LocalSystem.transport` (substitution). -/
theorem transport_heq_of_eq {B : Type*} [TopologicalSpace B] {L L' : d1_LocalSystem B}
    (h : L = L') {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b)
    (y : L'.fiber b) (hxy : HEq x y) : HEq (L.transport γ x) (L'.transport γ y) := by
  subst h
  obtain rfl := eq_of_heq hxy
  rfl

/-- A linear equivalence between fibres of equal local systems that is heterogeneously the
identity sends each vector to a heterogeneously equal vector.
Source: `LinearEquiv.refl` (substitution). -/
theorem apply_heq_of_heq_refl {B : Type*} [TopologicalSpace B] {L L' : d1_LocalSystem B}
    (h : L = L') {b : B} (e : L.fiber b ≃ₗ[ℚ] L'.fiber b)
    (he : HEq e (LinearEquiv.refl ℚ (L'.fiber b))) (z : L.fiber b) : HEq (e z) z := by
  subst h
  obtain rfl := eq_of_heq he
  rfl

/-- Every vector of a local system equal to the dual of a lattice local system has a
heterogeneously equal functional on the lattice fibre.
Source: `b2b_dualLocalSystem` (its fibre is `b2b_dual` of the lattice fibre). -/
theorem exists_dual_heq {B : Type*} [TopologicalSpace B] {V : d1_LocalSystem B}
    {K : b2_LatticeLocalSystem B} (h : V = b2b_dualLocalSystem K) {b : B} (x : V.fiber b) :
    ∃ y : b2b_dual (K.fiber b), HEq x y := by
  subst h
  exact ⟨x, HEq.rfl⟩

set_option maxHeartbeats 400000 in
/-- The local system of the chosen slit datum is the Prym period VHS local system (DEFINITIONAL:
a conjunct of the existential the datum is chosen from).
Source: `G34ActualFlatComparison.actual_variation_compare`. -/
theorem actual_L_eq : (rootSlit).variation.L = (PrymVHS).L :=
  congrArg d1_PolarizedVHS.L G34ActualFlatComparison.actual_variation_compare.1

set_option maxHeartbeats 400000 in
/-- The local system of the chosen slit datum is the rational dual of the full-base Prym periods
(DEFINITIONAL: `actual_L_eq` followed by the definition of `b2b_vhs`).
Source: `actual_L_eq` and `b2b_vhs_L`. -/
theorem actual_L_eq_dual : (rootSlit).variation.L = b2b_dualLocalSystem (ActualPeriods) :=
  actual_L_eq.trans (b2b_vhs_L _ _ _ _)

end G34ActualHdual

open G34ActualHdual

set_option maxHeartbeats 400000 in
/-- D3 (DEFINITIONAL; holds by construction of the chosen datum and supplies nothing): at the chosen
slit pin, the `hdual` binder of `g34_actual_theoremA_of_premises`. The reference dual carries the
monodromy of `D.variation` around the `j`-th puncture to transport along the same loop on
`b2b_dualLocalSystem periods`. It is read from D1 (`actualFlatComparison_heq`,
`actualFlatComparison_monodromy`: the flat comparison is the identity) and D2
(`actual_reference_dual_of_heq`: the reference dual is the identity reading), through the defining
equality `D.variation = b2b_vhs periods ..`. Source: G34 v1.5, §3.2 Lemma 3.3 and §8 Lemma 8.2
(checked against source), with `G34ActualReferenceDual.actual_reference_dual_of_heq`,
`G34ActualFlatComparison.actualFlatComparison_heq` and
`G34ActualFlatComparison.actualFlatComparison_monodromy`. The geometric dual transport itself is not
proved in this file. -/
theorem g34_phi_actual_hdual :
    ∀ j x, (g34_phi_actual_reference_dual G34ActualPins.slitComparison)
        (boundary_monodromy (rootSlit).variation (fun _ ↦ (rootSlit).reference) j x) =
      (b2b_dualLocalSystem (ActualPeriods)).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop (fun _ ↦ (rootSlit).reference) j))))
        ((g34_phi_actual_reference_dual G34ActualPins.slitComparison) x) := by
  intro j x
  obtain ⟨y, hxy⟩ := exists_dual_heq actual_L_eq_dual x
  have hd : g34_phi_actual_reference_dual G34ActualPins.slitComparison x = y :=
    G34ActualReferenceDual.actual_reference_dual_of_heq x y hxy
  rw [hd]
  refine G34ActualReferenceDual.actual_reference_dual_of_heq _ _ ?_
  -- D1: the flat comparison is the identity, so it fixes `x` and `boundary_monodromy .. x`.
  have hfx := apply_heq_of_heq_refl actual_L_eq
    (G34ActualFlatComparison.actualFlatComparison (boundaryAnchor (rootSlit)))
    (G34ActualFlatComparison.actualFlatComparison_heq (boundaryAnchor (rootSlit))) x
  have hfm := apply_heq_of_heq_refl actual_L_eq
    (G34ActualFlatComparison.actualFlatComparison (boundaryAnchor (rootSlit)))
    (G34ActualFlatComparison.actualFlatComparison_heq (boundaryAnchor (rootSlit)))
    (boundary_monodromy (rootSlit).variation (fun _ ↦ (rootSlit).reference) j x)
  -- Monodromy of the Prym period VHS is transport on its dual local system.
  have ht := transport_heq_of_eq (b2b_vhs_L _ _ _ _)
    (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (rootSlit).reference) j))
    (G34ActualFlatComparison.actualFlatComparison (boundaryAnchor (rootSlit)) x) y
    (hfx.trans hxy)
  exact (hfm.symm.trans
    (heq_of_eq (G34ActualFlatComparison.actualFlatComparison_monodromy j x))).trans ht

#print axioms G34ActualHdual.b2b_vhs_L
#print axioms G34ActualHdual.transport_heq_of_eq
#print axioms G34ActualHdual.apply_heq_of_heq_refl
#print axioms G34ActualHdual.exists_dual_heq
#print axioms G34ActualHdual.actual_L_eq
#print axioms G34ActualHdual.actual_L_eq_dual
#print axioms g34_phi_actual_hdual

end HodgeLean.Foundations.Program.G34Native
