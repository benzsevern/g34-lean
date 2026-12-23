module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicRelativeLawDefs
public import HodgeLean.Foundations.Library.Hilbert.CTrimJointMapDefs
public import HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedGroupLaw

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap (orderedMark)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "test(" q ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom q))

namespace G34RetainedCubicRelativeLawProofs

theorem retainedCubic_relativeLaw_aux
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
      ∀ w, L.baseChange (test(q w)) = transportFibreLaw (F w).L (e w) (e_over w) := by
  let lawAt (w : W) := transportFibreLaw (F w).L (e w) (e_over w)
  have hunit (w : W) :
      ((lawAt w).one (𝟙 _)).1 ≫ pullback.fst f (test(q w)) = test(q w) ≫ zero.1 := by
    change ((transportFibreLaw (F w).L (e w) (e_over w)).one (𝟙 _)).1 ≫
      pullback.fst f (test(q w)) = test(q w) ≫ zero.1
    rw [transportFibreLaw_one, Category.assoc]
    exact hzero w
  obtain ⟨L, hL, hcomm, _, heval⟩ :=
    HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.exists_relativeGroupLaw_matching_evaluations
      f hf.smooth hf.proper hf.connectedFibres N i hi hif zero hfib q lawAt hunit
  exact ⟨L, hL, hcomm, heval⟩

#print axioms retainedCubic_relativeLaw_aux

end G34RetainedCubicRelativeLawProofs

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
