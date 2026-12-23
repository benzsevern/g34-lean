module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_FramedPolarisedAbelianScheme
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_nonempty_iso_of_toProj_eq
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationCharts

@[expose] public section

/-! # Framed base change moves along a framed isomorphism of the target (H-mod A2u-2F, item T1)

`AlgebraicGeometry.FramedPolarisedAbelianScheme.isPullback_of_isPullback_of_iso`: if `Y` is a framed base change of
`X` along `φ : S →+* S'` and `Y` is framed-isomorphic to `Y'`, then `Y'` is a framed base change of `X` along `φ`.
FLT states no such lemma.

Every clause of `FramedPolarisedAbelianScheme.IsPullback` moves along the isomorphism `e` of total spaces directly
(the new map is `e.inv ≫ gA`), except the global polarization clause: a framed `Iso` identifies the polarizations
only locally on the base. The frames supply the global identification: the pullback of `Y.pol` along `e.inv` and
`Y'.pol` carry projective presentations with the same morphism to projective space (`e.hom ≫ Y'.frame.toProj =
Y.frame.toProj`), so they are isomorphic by the ported `ProjPresentation.nonempty_iso_of_toProj_eq`. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.FramedIsPullbackTransport

universe u

/-- Module sheaves carrying projective presentations over equal structure morphisms, with equal morphisms to
projective space, are isomorphic.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`Scheme.Modules.ProjPresentation.nonempty_iso_of_toProj_eq` (statement checked against source). -/
theorem nonempty_iso_of_toProj_eq_of_eq {R : Type u} [CommRing R] {X : Scheme.{u}}
    {f f' : X ⟶ Spec (CommRingCat.of R)} (hf : f = f') {M M' : X.Modules} {N : ℕ}
    (P : M.ProjPresentation f N) (Q : M'.ProjPresentation f' N) (h : P.toProj = Q.toProj) :
    Nonempty (M ≅ M') := by
  subst hf
  exact Scheme.Modules.ProjPresentation.nonempty_iso_of_toProj_eq P Q h

/-- The product of a relative group law depends only on the underlying morphisms of its arguments.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Def. `RelativeGroupLaw` (checked against source). -/
theorem mul_val_congr {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    {x x' y y' : SchemeHomOver t f} (hx : x.1 = x'.1) (hy : y.1 = y'.1) :
    (L.mul t x y).1 = (L.mul t x' y').1 := by
  cases Subtype.ext hx
  cases Subtype.ext hy
  rfl

end HodgeLean.Foundations.Library.Families.FramedIsPullbackTransport

namespace AlgebraicGeometry

/-- **Framed base change moves along a framed isomorphism (H-mod A2u-2F, T1).** If `Y` is a framed base change of
`X` along `φ` and `Y` is framed-isomorphic to `Y'`, then `Y'` is a framed base change of `X` along `φ`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Def. `FramedPolarisedAbelianScheme.IsPullback`,
Def. `FramedPolarisedAbelianScheme.Iso` and Thm. `Scheme.Modules.ProjPresentation.nonempty_iso_of_toProj_eq`
(statements checked against source); Mathlib `IsPullback.paste_horiz`. -/
theorem FramedPolarisedAbelianScheme.isPullback_of_isPullback_of_iso
    {g N n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    {X : FramedPolarisedAbelianScheme g N n S} {Y Y' : FramedPolarisedAbelianScheme g N n S'}
    (h : FramedPolarisedAbelianScheme.IsPullback φ X Y) (e : FramedPolarisedAbelianScheme.Iso Y Y') :
    FramedPolarisedAbelianScheme.IsPullback φ X Y' := by
  obtain ⟨gA, hg, hmul, hP, ⟨ψ⟩, hfr⟩ := h
  obtain ⟨eA, he, hproj, hmulE, hPE, -⟩ := e
  have hf' : eA.inv ≫ Y.f = Y'.f := by rw [Iso.inv_comp_eq, he]
  have hproj' : eA.inv ≫ Y.frame.toProj = Y'.frame.toProj := by rw [Iso.inv_comp_eq, hproj]
  have hsq : CategoryTheory.IsPullback eA.inv Y'.f Y.f (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hf']⟩
  have hg' : CategoryTheory.IsPullback (eA.inv ≫ gA) Y'.f X.f (Spec.map (CommRingCat.ofHom φ)) := by
    simpa only [Category.id_comp] using hsq.paste_horiz hg
  refine ⟨eA.inv ≫ gA, hg', ?_, ?_, ?_, ?_⟩
  · intro T t' x y
    have hx : (x.1 ≫ eA.inv) ≫ Y.f = t' := by rw [Category.assoc, hf']; exact x.2
    have hy : (y.1 ≫ eA.inv) ≫ Y.f = t' := by rw [Category.assoc, hf']; exact y.2
    have h1 := hmulE t' ⟨x.1 ≫ eA.inv, hx⟩ ⟨y.1 ≫ eA.inv, hy⟩
    have h2 := hmul t' ⟨x.1 ≫ eA.inv, hx⟩ ⟨y.1 ≫ eA.inv, hy⟩
    have k1 : (Y'.L.mul t' x y).1 =
        (Y.L.mul t' ⟨x.1 ≫ eA.inv, hx⟩ ⟨y.1 ≫ eA.inv, hy⟩).1 ≫ eA.hom :=
      (HodgeLean.Foundations.Library.Families.FramedIsPullbackTransport.mul_val_congr Y'.L t'
        (by simp) (by simp)).trans h1.symm
    rw [k1, Category.assoc, Iso.hom_inv_id_assoc, h2]
    exact HodgeLean.Foundations.Library.Families.FramedIsPullbackTransport.mul_val_congr X.L _
      (by simp) (by simp)
  · intro i
    rw [← hPE i, Category.assoc, Iso.hom_inv_id_assoc, hP i]
  · obtain ⟨𝔓, -, h𝔓⟩ :=
      Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq eA.inv Y.frame
    obtain ⟨χ⟩ := HodgeLean.Foundations.Library.Families.FramedIsPullbackTransport.nonempty_iso_of_toProj_eq_of_eq
      hf' 𝔓 Y'.frame (h𝔓.trans hproj')
    exact ⟨((Scheme.Modules.pullbackComp eA.inv gA).app X.pol).symm ≪≫
      (Scheme.Modules.pullback eA.inv).mapIso ψ ≪≫ χ⟩
  · rw [← hproj', Category.assoc, hfr, Category.assoc]

end AlgebraicGeometry
