module

public import HodgeLean.Foundations.Library.BaseChange.CechFiniteExact

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- Finiteness of the obstruction module for extending a partial chain map.
Source: Hartshorne, Algebraic Geometry, III.12.1, finite approximation construction. -/
theorem finite_cone_obstruction_quotient
    {R T U V P Q : Type u} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup T] [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup P] [AddCommGroup Q]
    [Module R T] [Module R U] [Module R V]
    [Module R P] [Module R Q] [Module.Finite R P]
    (c : T →ₗ[R] U) (a : U →ₗ[R] V)
    (v : P →ₗ[R] V) (d : P →ₗ[R] Q)
    (hac : a.comp c = 0)
    [Module.Finite R
      (LinearMap.ker a ⧸
        (LinearMap.range c).comap (LinearMap.ker a).subtype)] :
    let E := LinearMap.ker (a.coprod (-v)) ⊓
      LinearMap.ker (d.comp (LinearMap.snd R U P))
    let B := ((LinearMap.range c).prod (⊥ : Submodule R P)).comap E.subtype
    Module.Finite R (E ⧸ B) := by
  dsimp only
  let E := LinearMap.ker (a.coprod (-v)) ⊓
    LinearMap.ker (d.comp (LinearMap.snd R U P))
  let B := ((LinearMap.range c).prod (⊥ : Submodule R P)).comap E.subtype
  let Z := LinearMap.ker a
  let I := (LinearMap.range c).comap Z.subtype
  let j : Z →ₗ[R] E :=
    (LinearMap.id.prod (0 : U →ₗ[R] P)).comp Z.subtype |>.codRestrict E (by
      intro z
      change a z.val + -v 0 = 0 ∧ d 0 = 0
      simpa only [map_zero, neg_zero, add_zero] using And.intro (show a z.val = 0 from z.property) (rfl : (0 : Q) = 0))
  let f : Z ⧸ I →ₗ[R] E ⧸ B := I.liftQ (B.mkQ.comp j) (by
    intro z hz
    change B.mkQ (j z) = 0
    apply (Submodule.Quotient.mk_eq_zero B).mpr
    exact ⟨hz, rfl⟩)
  let g : E ⧸ B →ₗ[R] P := B.liftQ
    ((LinearMap.snd R U P).comp E.subtype) (by
      intro z hz
      exact hz.2)
  apply AlgebraicGeometry.OModulePresheaf.finite_of_ker_le_range f g
  intro x hx
  obtain ⟨z, rfl⟩ := B.mkQ_surjective x
  have hz : z.val.2 = 0 := hx
  have ha : a z.val.1 = 0 := by
    have h := z.property.1
    change a z.val.1 + -v z.val.2 = 0 at h
    simpa only [hz, map_zero, neg_zero, add_zero] using h
  refine ⟨I.mkQ ⟨z.val.1, ha⟩, ?_⟩
  change B.mkQ (j ⟨z.val.1, ha⟩) = B.mkQ z
  congr 1
  apply Subtype.ext
  exact Prod.ext rfl hz.symm

#print axioms finite_cone_obstruction_quotient
end HodgeLean.Foundations.Library.BaseChange
