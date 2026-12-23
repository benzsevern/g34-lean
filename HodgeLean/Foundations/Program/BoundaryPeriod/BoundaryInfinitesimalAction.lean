module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

/-! # Infinitesimal action in a normalized graph frame -/
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program
variable {E P Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q]

/-- C1 in a split graph chart: normalizing the moving frame by any
identity-valued change of basis does not alter its quotient derivative.
Here `i` is the inclusion of the reference plane and `q` its quotient chart.
Source: Griffiths, Periods of integrals III, §1, period-domain tangent spaces. -/
theorem boundary_normalized_action_derivative
    (i : P →L[ℂ] E) (q : E →L[ℂ] Q) (hqi : q.comp i = 0)
    (g : ℂ → E →L[ℂ] E) (M : E →L[ℂ] E)
    (hg : HasDerivAt g M 0) (hg0 : g 0 = ContinuousLinearMap.id ℂ E)
    (b : ℂ → P →L[ℂ] P) (B : P →L[ℂ] P)
    (hb : HasDerivAt b B 0) (hb0 : b 0 = ContinuousLinearMap.id ℂ P) :
    HasDerivAt (fun t ↦ q.comp ((g t).comp (i.comp (b t))))
      (q.comp (M.comp i)) 0 := by
  have hi := (hasDerivAt_const (0 : ℂ) i).clm_comp hb
  have hgi := hg.clm_comp hi
  have h := (hasDerivAt_const (0 : ℂ) q).clm_comp hgi
  have hz : q.comp (i.comp B) = 0 := by
    rw [← ContinuousLinearMap.comp_assoc, hqi, ContinuousLinearMap.zero_comp]
  simpa only [hg0, hb0, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_assoc, hz, hqi, add_zero, zero_add] using h

/-- The quotient tangent ignores changes of a lifted vector inside the
reference plane. This identifies the expression with `mkQ ∘ M ∘ subtype`
when `q` is the quotient projection.
Source: Griffiths, Periods of integrals III, §1. -/
theorem boundary_quotient_tangent {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : Submodule ℂ V) (M : Module.End ℂ V) (v : F) (w : F) :
    F.mkQ (M v + w) = (F.mkQ ∘ₗ M ∘ₗ F.subtype) v := by
  simp only [map_add, show F.mkQ (w : V) = 0 from (Submodule.Quotient.mk_eq_zero F).mpr w.property, add_zero,
    LinearMap.comp_apply, Submodule.subtype_apply]

#print axioms boundary_normalized_action_derivative
#print axioms boundary_quotient_tangent
end HodgeLean.Foundations.Program
