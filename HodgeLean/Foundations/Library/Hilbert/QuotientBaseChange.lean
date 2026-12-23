module

public import HodgeLean.Foundations.Library.Hilbert.HomogeneousBaseChange

@[expose] public section

/-! # Base change of a quotient by a submodule -/
noncomputable section
namespace HodgeLean.Foundations.Library.Hilbert

/-- Base change takes a quotient to the quotient by the span of the image.
Source: the universal properties of IsBaseChange and Submodule.liftQ. -/
theorem quotient_baseChange_comparison
    {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Module A N] [IsScalarTower R A N]
    (f : M →ₗ[R] N) (hf : IsBaseChange A f) (L : Submodule R M) :
    Nonempty (TensorProduct R A (M ⧸ L) ≃ₗ[A]
      N ⧸ Submodule.span A (f '' (L : Set M))) := by
  let W := Submodule.span A (f '' (L : Set M))
  let q : M ⧸ L →ₗ[R] N ⧸ W := L.liftQ ((W.mkQ.restrictScalars R).comp f) (by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨x, hx, rfl⟩))
  have hq : IsBaseChange A q := by
    apply IsBaseChange.of_lift_unique
    intro Q _ _ _ _ g
    letI : AddCommGroup Q := Module.addCommMonoidToAddCommGroup R
    let l := hf.lift (g.comp L.mkQ)
    have hl (x : M) : l (f x) = g (L.mkQ x) := hf.lift_eq _ x
    have hw : W ≤ LinearMap.ker l := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      change l (f x) = 0
      rw [hl]
      have hz : L.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
      rw [hz, map_zero]
    refine ⟨W.liftQ l hw, ?_, ?_⟩
    · apply LinearMap.ext
      intro x
      obtain ⟨x, rfl⟩ := L.mkQ_surjective x
      exact hl x
    · intro k hk
      have he : k.comp W.mkQ = l := by
        apply hf.algHom_ext
        intro x
        exact (LinearMap.congr_fun hk (L.mkQ x)).trans (hl x).symm
      apply LinearMap.ext
      intro y
      obtain ⟨y, rfl⟩ := W.mkQ_surjective y
      exact LinearMap.congr_fun he y
  exact ⟨hq.equiv⟩

#print axioms quotient_baseChange_comparison
end HodgeLean.Foundations.Library.Hilbert
