module

public import HodgeLean.Foundations.Motives.CorrespondenceShortCochainEvaluation
public import HodgeConjecture.Lemmas.Algebra.Homology.LinearDualNaturality

@[expose] public section

/-! # Original cochain evaluation on actual abstract cycle objects
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Original universal coefficients evaluate a represented cocycle on the
actual chain underlying a cycle in the original cycle object.
Source: Hatcher, Algebraic Topology, §3.1, universal coefficients. -/
theorem shortCochainEvaluation_cycleObject (S : ShortComplex (ModuleCat ℚ))
    (φ : LinearMap.ker S.f.hom.dualMap) (z : S.cycles) :
    S.linearDualHomologyEquiv (S.linearDual.moduleCatHomologyClass φ) (S.homologyπ.hom z) =
      φ.1 (S.iCycles.hom z) := by
  let v := S.moduleCatCyclesIso.hom.hom z
  have hcycle : S.moduleCatCyclesIso.inv.hom v = z :=
    ConcreteCategory.congr_hom S.moduleCatCyclesIso.hom_inv_id z
  have hclass : S.homologyπ.hom z = S.moduleCatHomologyClass v := by
    have h := ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_π v
    change S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom v) = S.moduleCatHomologyClass v at h
    rw [hcycle] at h
    exact h
  have hval : v.1 = S.iCycles.hom z :=
    ConcreteCategory.congr_hom S.moduleCatCyclesIso_hom_i z
  rw [hclass, ShortComplex.linearDualHomologyEquiv_class_apply_class, hval]

end HodgeLean.Foundations.Motives
