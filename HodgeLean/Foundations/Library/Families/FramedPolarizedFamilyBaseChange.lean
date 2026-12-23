module
-- shake: keep-all

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_FramedPolarisedAbelianScheme
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_ProjSpace_isPullback_map
public import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPIDefs
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs

@[expose] public section

/-! # H-mod unit A2-1: the polarization block under base change, and its affine piece

Two steps of the polarization block of `AlgebraicModuliCarrier`
(`HodgeLean/Foundations/Program/G34Native/AlgebraicModuliCarrierDefs.lean`, fields
`polarization`, `polarizationOverBase`, `projectiveEmbedding`):

* `polarizationBlock_baseChange`: the block pulls back along any morphism over `ℂ`;
* `framedPolarization_isClosedImmersion`: over a `ℂ`-algebra `S`, the frame embedding of a framed
  polarised abelian scheme followed by `ℙᴺ_S ⟶ ℙᴺ_ℂ`, paired with the structure map, is a closed
  immersion into `Spec S ×_ℂ ℙᴺ_ℂ`. This is the affine piece of the glued block of
  `FramedPolarisedAbelianScheme.IsFineModuli.exists_polarizedUniversalFamily`.

Implication from a closed immersion into `M ×_ℂ ℙᴺ_ℂ` to one into `T ×_ℂ ℙᴺ_ℂ`, and from FLT's
framed closed immersion to the affine piece. Nothing here builds the universal family.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Families

/-- The square `T ×_ℂ ℙᴺ_ℂ ⟶ M ×_ℂ ℙᴺ_ℂ` over `g : T ⟶ M` is a pullback (pasting with the square
defining `M ×_ℂ ℙᴺ_ℂ`).
Source: Mathlib `IsPullback.of_bot` (pasting of pullback squares); Hartshorne, *Algebraic
Geometry* (1977), II.3.3 (citation not checked against the text). -/
theorem isPullback_fst_productProjectiveSpace {M T : Over (Spec ↧ℂ)} (N : ℕ) (g : T ⟶ M) :
    IsPullback (pullback.fst T.hom (degreeProjectiveSpace N).hom)
      (pullback.map T.hom (degreeProjectiveSpace N).hom M.hom (degreeProjectiveSpace N).hom
        g.left (𝟙 _) (𝟙 _) (by simp) (by simp))
      g.left (pullback.fst M.hom (degreeProjectiveSpace N).hom) := by
  refine IsPullback.of_bot ?_ (by simp)
    (IsPullback.of_hasPullback M.hom (degreeProjectiveSpace N).hom)
  simpa using IsPullback.of_hasPullback T.hom (degreeProjectiveSpace N).hom

/-- **The polarization block is stable under base change** along any morphism over `ℂ`: if the pair
(structure map, polarization) is a closed immersion into `M ×_ℂ ℙᴺ_ℂ`, then for `g : T ⟶ M` the pair
(structure map of the base change, projection followed by the polarization) is a closed immersion
into `T ×_ℂ ℙᴺ_ℂ`. Source: Mathlib `IsClosedImmersion.isStableUnderBaseChange`; Hartshorne,
*Algebraic Geometry* (1977), Ex. II.3.11(a) (closed immersions are stable under base change;
citation not checked against the text). -/
theorem polarizationBlock_baseChange {M T : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left) {N : ℕ}
    (pol : A.total.left ⟶ (degreeProjectiveSpace N).left)
    (hpol : A.total.hom ≫ M.hom = pol ≫ (degreeProjectiveSpace N).hom)
    (hcl : IsClosedImmersion (pullback.lift A.total.hom pol hpol)) (g : T ⟶ M) :
    ∃ hpol' : (b1_baseChange A g.left).total.hom ≫ T.hom =
        (pullback.fst A.total.hom g.left ≫ pol) ≫ (degreeProjectiveSpace N).hom,
      IsClosedImmersion (pullback.lift (b1_baseChange A g.left).total.hom
        (pullback.fst A.total.hom g.left ≫ pol) hpol') := by
  have hpol' : (b1_baseChange A g.left).total.hom ≫ T.hom =
      (pullback.fst A.total.hom g.left ≫ pol) ≫ (degreeProjectiveSpace N).hom := by
    change pullback.snd A.total.hom g.left ≫ T.hom = _
    rw [← Over.w g, ← Category.assoc, ← pullback.condition, Category.assoc, hpol,
      Category.assoc]
  refine ⟨hpol', ?_⟩
  have hpolS : pullback.snd A.total.hom g.left ≫ T.hom =
      (pullback.fst A.total.hom g.left ≫ pol) ≫ (degreeProjectiveSpace N).hom := hpol'
  have hsq : IsPullback
      (pullback.lift (pullback.snd A.total.hom g.left) (pullback.fst A.total.hom g.left ≫ pol) hpolS)
      (pullback.fst A.total.hom g.left)
      (pullback.map T.hom (degreeProjectiveSpace N).hom M.hom (degreeProjectiveSpace N).hom
        g.left (𝟙 _) (𝟙 _) (by simp) (by simp))
      (pullback.lift A.total.hom pol hpol) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst T.hom (degreeProjectiveSpace N).hom)
      (h₂₂ := pullback.fst M.hom (degreeProjectiveSpace N).hom) (v₁₃ := g.left) ?_ ?_
      (isPullback_fst_productProjectiveSpace N g)
    · rw [pullback.lift_fst, pullback.lift_fst]
      exact (IsPullback.of_hasPullback A.total.hom g.left).flip
    · apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
        exact pullback.condition.symm
      · simp
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq.flip hcl

/-- **The affine piece of the polarization block.** For a framed polarised abelian scheme `X` over a
`ℂ`-algebra `S`, the frame embedding followed by the base change `ℙᴺ_S ⟶ ℙᴺ_ℂ`, paired with the
structure map, is a closed immersion into `Spec S ×_ℂ ℙᴺ_ℂ`. Source: Hartshorne, *Algebraic
Geometry* (1977), §II.7, p. 103 (`ℙⁿ_Y = ℙⁿ_ℤ ×_ℤ Y`; citation not checked against the text); FLT
port of anthropics/fermats-last-theorem at 6e837e75,
`FramedPolarisedAbelianScheme.frame_isClosedImmersion` and `ProjSpace.isPullback_map` (statements
checked against source). -/
theorem framedPolarization_isClosedImmersion {g N n : ℕ} {S : Type} [CommRing S] [Algebra ℂ S]
    (X : FramedPolarisedAbelianScheme g N n S) :
    ∃ h : X.f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ S)) =
        (X.frame.toProj ≫ ProjSpace.map ℂ S N) ≫ (degreeProjectiveSpace N).hom,
      IsClosedImmersion (pullback.lift X.f (X.frame.toProj ≫ ProjSpace.map ℂ S N) h) := by
  have hpb := (ProjSpace.isPullback_map ℂ S N).flip
  have h : X.f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ S)) =
      (X.frame.toProj ≫ ProjSpace.map ℂ S N) ≫ (degreeProjectiveSpace N).hom := by
    calc X.f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ S))
        = (X.frame.toProj ≫ ProjSpace.π S N) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ S)) := by
          rw [X.frame.toProj_π]
      _ = (X.frame.toProj ≫ ProjSpace.map ℂ S N) ≫ (degreeProjectiveSpace N).hom := by
          rw [Category.assoc, hpb.w, ← Category.assoc]
          rfl
  refine ⟨h, ?_⟩
  have hlift : pullback.lift X.f (X.frame.toProj ≫ ProjSpace.map ℂ S N) h =
      X.frame.toProj ≫ hpb.isoPullback.hom := by
    apply pullback.hom_ext
    · simp [X.frame.toProj_π]
    · simp
  rw [hlift]
  have := X.frame_isClosedImmersion
  infer_instance

end HodgeLean.Foundations.Library.Families
