module

public import HodgeLean.Foundations.Library.Hilbert.CTrimJointMapDefs

import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceBaseChange
import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyTransitions
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_baseChange_of_isPullback
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_iso_forall_app_eq_of_toProj_eq
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_mul_comp_eq_mul_of_isPullback_of_one_comp_eq

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap.CTrimFramedComparisonProofs

local notation "spec(" a ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom a))
local notation "Retained(" q ", " s ")" => {w // q w s ≠ 0}

/-- Pull back the ordered sections and compare the two presentations of the same projective map.
Source: FLT at 6e837e75 (2026), Theorems `ProjPresentation.exists_baseChange_of_isPullback`
and `ProjPresentation.exists_iso_forall_app_eq_of_toProj_eq` (checked against source). -/
theorem sections_of_projectiveEquation {S T : Type} [CommRing S] [CommRing T] {N n : ℕ}
    (φ : S →+* T) {F_S : FramedPolarisedAbelianScheme 8 N n S}
    {F_T : FramedPolarisedAbelianScheme 8 N n T} {j : F_T.A ⟶ F_S.A}
    (hsq : IsPullback j F_T.f F_S.f (Spec.map (CommRingCat.ofHom φ)))
    (hemb : letI : Algebra S T := φ.toAlgebra
      F_T.frame.toProj ≫ ProjSpace.map S T N = j ≫ F_S.frame.toProj) :
    ∃ e : (Scheme.Modules.pullback j).obj F_S.pol ≅ F_T.pol,
      ∀ i, e.hom.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
        F_S.pol).app ⊤ (F_S.frame.σ i)) = F_T.frame.σ i := by
  let : Algebra S T := φ.toAlgebra
  obtain ⟨P, hσ, hP, _⟩ :=
    HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback
      (R := S) (A := T) hsq F_S.frame
  have hproj : P.toProj = F_T.frame.toProj :=
    (ProjSpace.coefficientExtension_isPullback S T N).hom_ext
      (hP.trans hemb.symm) (P.toProj_π.trans F_T.frame.toProj_π.symm)
  obtain ⟨e, he⟩ := P.exists_iso_forall_app_eq_of_toProj_eq F_T.frame hproj
  exact ⟨e, fun i ↦ by rw [← hσ i, he i]⟩

/-- Proofs for the framed comparison before order refinement. -/
theorem ctrim_framedComparisonAt_aux
    {R R₀ W₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀]
    {N n : ℕ}
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    {A3 : A3MarkedPivots N a₀ q q₀ w₀} {s : R₀}
    {q_s : Retained(q₀, s) → Localization.Away s →ₐ[ℂ] ℂ}
    {F_S : FramedPolarisedAbelianScheme 8 N n (Localization.Away s)}
    {F : Retained(q₀, s) → FramedPolarisedAbelianScheme 8 N n ℂ}
    (A7 : A7MarkedEmbeddedFibres A3 s q_s F_S F)
    (hmarks : ∀ j, orderedMark F_S j ≫ A7.model.hom ≫ A7.J.subschemeι = A7.η j)
    (w : Retained(q₀, s)) :
    FramedBaseChangeAlong (q_s w).toRingHom F_S (F w)
      ((A7.e w).hom ≫ pullback.fst F_S.f (spec(q_s w))) := by
  let j := (A7.e w).hom ≫ pullback.fst F_S.f (spec(q_s w))
  have hsq : IsPullback j (F w).f F_S.f (spec(q_s w)) := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ (A7.e w) rfl (A7.e_over w)
    dsimp only [j]
    rw [Category.assoc, pullback.condition, ← Category.assoc, A7.e_over]
  have hm (i : Fin 17) : orderedMark (F w) i ≫ j = spec(q_s w) ≫ orderedMark F_S i := by
    apply (cancel_mono (A7.model.hom ≫ A7.J.subschemeι)).mp
    simpa only [j, Category.assoc, hmarks i] using A7.e_marks w i
  have hemb := (A7.e_embedded w).symm
  have hs := sections_of_projectiveEquation (q_s w).toRingHom hsq hemb
  refine ⟨⟨hsq, (fun t x y ↦
    GoodReductionJacobian.RelativeGroupLaw.mul_comp_eq_mul_of_isPullback_of_one_comp_eq
      (q_s w).toRingHom j hsq F_S.L (F w).L (F w).bundle (hm 0) t x y),
    (fun i ↦ hm i.succ), ?_⟩, hm 0, hs, hemb⟩
  obtain ⟨e, _⟩ := hs
  exact locIsoOnBase_of_iso (F w).f e

#print axioms sections_of_projectiveEquation
#print axioms ctrim_framedComparisonAt_aux

end HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap.CTrimFramedComparisonProofs
