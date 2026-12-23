module

public import HodgeLean.Foundations.Library.BaseChange.FiniteConeObstruction
public import HodgeLean.Foundations.Library.BaseChange.FiniteCocyclePresentation

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- Finite free lifts extend a partial chain map by one degree, preserving
both differential identities and generating all compatible pairs modulo
original boundaries.
Source: Hartshorne, Algebraic Geometry, III.12.1, descending finite approximation. -/
theorem finite_cone_free_lift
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
    ∃ (n : ℕ) (l : (Fin n → R) →ₗ[R] U)
      (e : (Fin n → R) →ₗ[R] P),
      a.comp l = v.comp e ∧ d.comp e = 0 ∧
      ∀ (u : U) (p : P), a u = v p → d p = 0 →
        ∃ (x : Fin n → R) (t : T), u = l x + c t ∧ p = e x := by
  let E := LinearMap.ker (a.coprod (-v)) ⊓
    LinearMap.ker (d.comp (LinearMap.snd R U P))
  let B := ((LinearMap.range c).prod (⊥ : Submodule R P)).comap E.subtype
  letI : Module.Finite R (E ⧸ B) := finite_cone_obstruction_quotient c a v d hac
  obtain ⟨n, m, j, r, t, hj, _, _⟩ := finite_quotient_free_presentation B
  let l := (LinearMap.fst R U P).comp (E.subtype.comp j)
  let e := (LinearMap.snd R U P).comp (E.subtype.comp j)
  refine ⟨n, l, e, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    have h := (j x).property.1
    change a (l x) + -(v (e x)) = 0 at h
    change a (l x) = v (e x)
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)
  · apply LinearMap.ext
    intro x
    exact (j x).property.2
  · intro u p h hp
    let z : E := ⟨(u, p), by
      change a u + -(v p) = 0 ∧ d p = 0
      exact ⟨by simpa only [sub_eq_add_neg] using sub_eq_zero.mpr h, hp⟩⟩
    obtain ⟨x, hx⟩ := hj (B.mkQ z)
    have hz : z - j x ∈ B := by
      apply (Submodule.Quotient.mk_eq_zero B).mp
      change B.mkQ (z - j x) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr hx.symm
    obtain ⟨t, ht⟩ := hz.1
    refine ⟨x, t, ?_, ?_⟩
    · change c t = u - l x at ht
      exact (eq_sub_iff_add_eq.mp ht).symm.trans (add_comm _ _)
    · have he : p - e x = 0 := hz.2
      exact sub_eq_zero.mp he

#print axioms finite_cone_free_lift
end HodgeLean.Foundations.Library.BaseChange
