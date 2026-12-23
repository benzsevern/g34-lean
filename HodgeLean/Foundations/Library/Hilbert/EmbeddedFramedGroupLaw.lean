module

public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_exists_relativeGroupLaw_one_eq_and_isCommutative_of_smooth_of_isClosedImmersion_proj_of_isNoetherianRing
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawBaseChange
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_eq_of_one_eq_of_abelianSchemePropertyBundle
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The unique relative law of a pointed embedded family -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "SpecR(" R ")" => Spec (CommRingCat.of R)
local notation "test(" q ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom q))

/-- The algebraic relative group law with the specified zero is unique.
Its base change to each evaluation is the given law with that zero.
Source: Mumford–Fogarty–Kirwan, *Geometric Invariant Theory*, 3rd ed. (1994), §6,
Theorem 6.14, via the FLT port at 6e837e75. -/
theorem exists_relativeGroupLaw_matching_evaluations
    {R W : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    {A : Scheme} (f : A ⟶ SpecR(R))
    (hs : Smooth f) (hp : IsProper f)
    (hc : ∀ s : SpecR(R), _root_.IsConnected (f.base ⁻¹' {s}))
    (N : ℕ) (i : A ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R))
    (hi : IsClosedImmersion i) (hif : i ≫ ProjSpace.π R N = f)
    (zero : SchemeHomOver (𝟙 (SpecR(R))) f)
    (hfib : ∀ (k : Type) [Field k] [IsAlgClosed k] (s : SpecR(k) ⟶ SpecR(R)),
      AbelianSchemePropertyBundle k (pullback.snd f s))
    (q : W → R →ₐ[ℂ] ℂ)
    (lawAt : ∀ w, RelativeGroupLaw ℂ (pullback.snd f (test(q w))))
    (hzero : ∀ w, ((lawAt w).one (𝟙 _)).1 ≫ pullback.fst f (test(q w)) =
      test(q w) ≫ zero.1) :
    ∃ L : RelativeGroupLaw R f, L.one (𝟙 _) = zero ∧ L.IsCommutative ∧
      (∀ L' : RelativeGroupLaw R f, L'.one (𝟙 _) = zero → L' = L) ∧
      ∀ w, L.baseChange (test(q w)) = lawAt w := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  obtain ⟨L, hL, hcomm, huniq⟩ :=
    exists_relativeGroupLaw_one_eq_and_isCommutative_of_smooth_of_isClosedImmersion_proj_of_isNoetherianRing
      f hs hp hc N i hi hif zero hfib
  refine ⟨L, hL, hcomm, huniq, fun w ↦ ?_⟩
  let t := test(q w)
  apply RelativeGroupLaw.eq_of_one_eq_of_abelianSchemePropertyBundle (hfib ℂ t)
  apply Subtype.ext
  apply pullback.hom_ext
  · change ((L.baseChange t).one (𝟙 _)).1 ≫ pullback.fst f t =
      ((lawAt w).one (𝟙 _)).1 ≫ pullback.fst f t
    have hnat := L.one_natural (𝟙 (SpecR(R))) (𝟙 (SpecR(ℂ)) ≫ t) t
      (by rw [Category.comp_id, Category.id_comp])
    have hu : t ≫ (L.one (𝟙 _)).1 = (L.one (𝟙 (SpecR(ℂ)) ≫ t)).1 :=
      congrArg Subtype.val hnat
    rw [RelativeGroupLaw.baseChange_one, RelativeGroupLaw.baseChangePointOfBase_coe,
      pullback.lift_fst, ← hu, hL, hzero w]
  · exact ((L.baseChange t).one (𝟙 _)).2.trans ((lawAt w).one (𝟙 _)).2.symm

#print axioms exists_relativeGroupLaw_matching_evaluations

end HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
