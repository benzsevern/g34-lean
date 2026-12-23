module
-- shake: keep-all
public import HodgeLean.Foundations.Program.WeilClassTransportProofs

/-! # Transport of rational Weil classes

Implication from commutation of the degree-one Weil action with transport
to preservation of the rational Weil subspace via the cup–wedge marking.
-/

@[expose] public section

noncomputable section
open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Singular

namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- A flat Weil action preserves the rational Weil subspace in the cup–wedge marking.
Source: `HodgeBlocks.WeilAction.weilClasses_eq_ker_derivationKernelOperatorQ`,
van Geemen, LNM 1594, §§5.2–5.3. -/
theorem wtr_weilClass_map_transport_of_commutes
    {B : Type*} [TopologicalSpace B] {n : ℕ} (P : B → wtr_Variety n)
    (hP : ∀ b, wtr_PolarizedWeil n (P b)) (V L : d1_LocalSystem B)
    (compare : ∀ b, V.fiber b ≃ₗ[ℚ] HQ (P b).X 1)
    (e : ∀ b, (⋀[ℚ]^(2 * n) (V.fiber b)) ≃ₗ[ℚ] L.fiber b)
    {b c : B} (γ : Path.Homotopic.Quotient b c)
    (he : (e b).trans (L.transport γ) =
      (exteriorPowerEquiv (V.transport γ) (2 * n)).trans (e c))
    (hJ : ∀ x : V.fiber b,
      V.transport γ ((compare b).symm ((P b).W.J (compare b x))) =
        (compare c).symm ((P c).W.J (compare c (V.transport γ x)))) :
    let mark := weilCupWedgeMarking P hP V L compare e
    (weilClassOf (finiteBetti_abelian (P b).X) (spec_bettiDeRhamIso_abelian (P b).X)
      (hodgeDecomposition_of_abelian (P b).X) (torusCohomology_cupProductOf (P b).X)
      (P b).W (hP b).isWeilType).map ((mark b).trans (L.transport γ)).toLinearMap =
    (weilClassOf (finiteBetti_abelian (P c).X) (spec_bettiDeRhamIso_abelian (P c).X)
      (hodgeDecomposition_of_abelian (P c).X) (torusCohomology_cupProductOf (P c).X)
      (P c).W (hP c).isWeilType).map (mark c).toLinearMap :=
  wtr_weilClass_map_transport_of_commutes_aux P hP V L compare e γ he hJ

set_option maxHeartbeats 400000 in
example
    {B : Type*} [TopologicalSpace B] {n : ℕ} (P : B → wtr_Variety n)
    (hP : ∀ b, wtr_PolarizedWeil n (P b)) (V L : d1_LocalSystem B)
    (compare : ∀ b, V.fiber b ≃ₗ[ℚ] HQ (P b).X 1)
    (e : ∀ b, (⋀[ℚ]^(2 * n) (V.fiber b)) ≃ₗ[ℚ] L.fiber b)
    {b c : B} (γ : Path.Homotopic.Quotient b c)
    (he : (e b).trans (L.transport γ) =
      (exteriorPowerEquiv (V.transport γ) (2 * n)).trans (e c))
    (hJ : ∀ x : V.fiber b,
      V.transport γ ((compare b).symm ((P b).W.J (compare b x))) =
        (compare c).symm ((P c).W.J (compare c (V.transport γ x)))) :
    let mark := weilCupWedgeMarking P hP V L compare e
    (weilClassOf (finiteBetti_abelian (P b).X) (spec_bettiDeRhamIso_abelian (P b).X)
      (hodgeDecomposition_of_abelian (P b).X) (torusCohomology_cupProductOf (P b).X)
      (P b).W (hP b).isWeilType).map ((mark b).trans (L.transport γ)).toLinearMap =
    (weilClassOf (finiteBetti_abelian (P c).X) (spec_bettiDeRhamIso_abelian (P c).X)
      (hodgeDecomposition_of_abelian (P c).X) (torusCohomology_cupProductOf (P c).X)
      (P c).W (hP c).isWeilType).map (mark c).toLinearMap :=
  wtr_weilClass_map_transport_of_commutes P hP V L compare e γ he hJ

set_option maxHeartbeats 400000 in
/-- Period evaluation in the retained integral marking identifies the same
quadratic action on the fixed dual lattice at every fibre.
Source: `weil_marked_cohomologyEquiv_action`, `weil_period_cohomologyEquiv`,
and `b63g4_periodEval`. -/
theorem weil_period_character_compare_action
    (m : ℕ) (q : ℚ) (hq : 0 < q) (P : wtr_Domain (m + 1) → wtr_Variety (m + 1))
    (hmodel : P = weil_period_fibre m q hq) (b : wtr_Domain (m + 1))
    (compare : b2b_dual (weil_period_Lattice (Fin (m + 1) ⊕ Fin (m + 1))) ≃ₗ[ℚ] HQ (P b).X 1)
    (heval : ∀ x l, b63g4_periodEval (P b).X
      (weilPeriodIntegralMarking m q hq P hmodel b l) (compare x) = x l)
    (x : b2b_dual (weil_period_Lattice (Fin (m + 1) ⊕ Fin (m + 1)))) :
    compare.symm ((P b).W.J (compare x)) =
      b60b_dualPrecomp weil_period_omega.toAddMonoidHom x :=
  weil_period_character_compare_action_aux m q hq P hmodel b compare heval x

set_option maxHeartbeats 400000 in
example
    (m : ℕ) (q : ℚ) (hq : 0 < q) (P : wtr_Domain (m + 1) → wtr_Variety (m + 1))
    (hmodel : P = weil_period_fibre m q hq) (b : wtr_Domain (m + 1))
    (compare : b2b_dual (weil_period_Lattice (Fin (m + 1) ⊕ Fin (m + 1))) ≃ₗ[ℚ] HQ (P b).X 1)
    (heval : ∀ x l, b63g4_periodEval (P b).X
      (weilPeriodIntegralMarking m q hq P hmodel b l) (compare x) = x l)
    (x : b2b_dual (weil_period_Lattice (Fin (m + 1) ⊕ Fin (m + 1)))) :
    compare.symm ((P b).W.J (compare x)) =
      b60b_dualPrecomp weil_period_omega.toAddMonoidHom x :=
  weil_period_character_compare_action m q hq P hmodel b compare heval x

end HodgeLean.Foundations.Program
