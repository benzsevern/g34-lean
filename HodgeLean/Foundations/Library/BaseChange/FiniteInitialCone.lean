module

public import HodgeLean.Foundations.Library.BaseChange.CechFiniteExact

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- The initial comparison-cone cycle module is finite when the original
zeroth cycles and the finite comparison term are finite.
Source: Hartshorne, Algebraic Geometry, III.12.1, initial-term truncation. -/
theorem finite_initial_cone_cycles
    {R U V P Q : Type u} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup P] [AddCommGroup Q]
    [Module R U] [Module R V] [Module R P] [Module R Q]
    [Module.Finite R P]
    (a : U →ₗ[R] V) (v : P →ₗ[R] V) (d : P →ₗ[R] Q)
    [Module.Finite R (LinearMap.ker a)] :
    Module.Finite R ↥(LinearMap.ker (a.coprod (-v)) ⊓
      LinearMap.ker (d.comp (LinearMap.snd R U P))) := by
  let E := LinearMap.ker (a.coprod (-v)) ⊓
    LinearMap.ker (d.comp (LinearMap.snd R U P))
  let j : LinearMap.ker a →ₗ[R] E :=
    ((LinearMap.id.prod (0 : U →ₗ[R] P)).comp (LinearMap.ker a).subtype).codRestrict E (by
      intro z
      change a z.val + -v 0 = 0 ∧ d 0 = 0
      simp only [map_zero, neg_zero, add_zero]
      exact ⟨z.property, trivial⟩)
  let g : E →ₗ[R] P := (LinearMap.snd R U P).comp E.subtype
  apply AlgebraicGeometry.OModulePresheaf.finite_of_ker_le_range j g
  intro z hz
  have hp : z.val.2 = 0 := hz
  have ha : a z.val.1 = 0 := by
    have h := z.property.1
    change a z.val.1 + -v z.val.2 = 0 at h
    simpa only [hp, map_zero, neg_zero, add_zero] using h
  refine ⟨⟨z.val.1, ha⟩, ?_⟩
  exact Subtype.ext (Prod.ext rfl hp.symm)

#print axioms finite_initial_cone_cycles
end HodgeLean.Foundations.Library.BaseChange
