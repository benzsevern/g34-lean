module

public import HodgeLean.Foundations.Library.Hilbert.CTrimFramedComparisonProofs

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap

local notation "spec(" a ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom a))
local notation "Retained(" q ", " s ")" => {w // q w s ≠ 0}

/-! # The framed comparison before order refinement

Implication from A7's embedded fibre isomorphism and the ambient mark
equations to the framed comparison on that isomorphism.
-/

/-- The A7 fibre map carries the polarized law, the ordered marks and the frame.
Source: G34 v1.5, §2.1, TeX line 150 and §6, Theorem `thm:transfer`,
TeX line 371 (checked against source). -/
theorem ctrim_framedComparisonAt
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
      ((A7.e w).hom ≫ pullback.fst F_S.f (spec(q_s w))) :=
  CTrimFramedComparisonProofs.ctrim_framedComparisonAt_aux A7 hmarks w

example {S : Type} [CommRing S] {N n : ℕ} (F : FramedPolarisedAbelianScheme 8 N n S) :
    orderedMark F 0 = (F.L.one (𝟙 _)).1 := rfl

#print axioms ctrim_framedComparisonAt

end HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap
