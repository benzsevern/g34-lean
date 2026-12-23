module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicRelativeLawProofs

/-! # G34 C1.3(b), B2 — relative law on the retained comparison

Implication from the pointed good chart inputs and the supplied A7 comparison
to a relative group law with that unit and its transported fibre laws.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap (orderedMark)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "test(" q ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom q))

/-- The law of the pointed good chart agrees with the laws transported
along the supplied A7 comparisons over `Spec ℂ`.
Source: G34 v1.5, §2.1 (subsec:moduli), TeX line 150, checked against source. -/
theorem retainedCubic_relativeLaw
    {S W : Type} [CommRing S] [Algebra ℂ S] [Algebra.FiniteType ℂ S]
    {Y : Scheme} (f : Y ⟶ Spec ↧S) (hf : AbelianSchemePropertyBundle S f)
    {N n : ℕ} (i : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S))
    (hi : IsClosedImmersion i) (hif : i ≫ ProjSpace.π S N = f)
    (zero : SchemeHomOver (𝟙 (Spec ↧S)) f)
    (hfib : ∀ (k : Type) [Field k] [IsAlgClosed k] (s : Spec ↧k ⟶ Spec ↧S),
      AbelianSchemePropertyBundle k (pullback.snd f s))
    (q : W → S →ₐ[ℂ] ℂ) (F : W → FramedPolarisedAbelianScheme 8 N n ℂ)
    (e : ∀ w, (F w).A ≅ pullback f (test(q w)))
    (e_over : ∀ w, (e w).hom ≫ pullback.snd f (test(q w)) = (F w).f)
    (hzero : ∀ w, orderedMark (F w) 0 ≫ (e w).hom ≫ pullback.fst f (test(q w)) =
      test(q w) ≫ zero.1) :
    ∃ L : RelativeGroupLaw S f, L.one (𝟙 _) = zero ∧ L.IsCommutative ∧
      ∀ w, L.baseChange (test(q w)) = transportFibreLaw (F w).L (e w) (e_over w) :=
  G34RetainedCubicRelativeLawProofs.retainedCubic_relativeLaw_aux f hf i hi hif zero hfib q F e e_over hzero

example {N n : ℕ} (F : FramedPolarisedAbelianScheme 8 N n ℂ) :
    orderedMark F 0 = (F.L.one (𝟙 _)).1 := rfl

#print axioms retainedCubic_relativeLaw

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
