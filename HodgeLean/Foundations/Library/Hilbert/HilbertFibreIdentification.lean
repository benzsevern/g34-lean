module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs

/-! # Fibre identification for families over an affine base

Implication from a morphism to an affine scheme, a point of the base, a
cartesian square along an affine morphism, and a quasicoherent epimorphism
whose target has flat sections over the base ring, to the three
identifications that carry fibre data of a family over `Spec κ(y)` to the
fibre data over `Spec κ(𝔭)` used by the finite projective Čech model on the
base (`Scheme.Modules.projective_flat_finite_model_on_pullback_cover`).

Claimed: three general statements. The first identifies the fibre of
`g : X ⟶ S` over a point `y` of an affine scheme `S` with the fibre of
`g ≫ S.isoSpec.hom` over the residue field of the corresponding prime of
`Γ(S, ⊤)`, compatibly with both projections. The second identifies the
pullback of the restriction `i_* i^* M` along a cartesian square of an affine
morphism `i` with the restriction of the pulled-back sheaf, compatibly with
the two units. The third says that pulling back along the base change of
`X ⟶ Spec R` by a morphism `Y' ⟶ Spec R` from an affine scheme keeps the
kernel of a quasicoherent epimorphism whose target
has `R`-flat affine sections. The application to the twisted restriction
of a complex Hilbert family and its kernel is in
`HilbertFibreIdentificationChecks`.

Not claimed: any comparison of Čech cohomology across the identifications,
any cohomology vanishing, or anything about a target without flat sections;
the checks module records that the flatness hypothesis of the third
statement is a real restriction.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeLean.Foundations.Library.Hilbert

/-- The fibre of `g : X ⟶ S` over a point `y` of an affine scheme `S` is the
fibre of `g ≫ S.isoSpec.hom : X ⟶ Spec Γ(S, ⊤)` over the residue field of
the prime `𝔭` of `y`: there are a ring isomorphism `ε : κ(𝔭) ≃ κ(y)` and an
isomorphism of the two fibre products that is the identity on `X` and is
`Spec ε` on the residue-field factor. Every prime `𝔭` of `Γ(S, ⊤)` is
the prime of a point `y`, namely `S.isoSpec.inv 𝔭` (example below).
Source: Hartshorne, Algebraic Geometry (GTM 52, Springer 1977),
II.2.5(a) (the stalk of `Spec A` at
`𝔭` is `A_𝔭`, so its residue field is `κ(𝔭)`), II §3, the definition of the
fibre `X_y = X ×_Y Spec k(y)` after II.3.3, and the same fibre in the setup
of III §12; Stacks Project, Tag 01JO (fibre products of schemes). -/
theorem residueFibre_specResidueField_iso {S X : Scheme.{u}} [IsAffine S] (g : X ⟶ S)
    (y : S) (𝔭 : PrimeSpectrum Γ(S, ⊤)) (h𝔭 : S.isoSpec.hom y = 𝔭) :
    ∃ (ε : 𝔭.asIdeal.ResidueField ≃+* S.residueField y)
      (e : Limits.pullback g (S.fromSpecResidueField y) ≅
        Limits.pullback (g ≫ S.isoSpec.hom)
          (Scheme.TwoAffineOpenCover.specMap Γ(S, ⊤) 𝔭.asIdeal.ResidueField)),
      e.hom ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _ ∧
      e.hom ≫ Limits.pullback.snd _ _ =
        Limits.pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (ε : _ →+* S.residueField y)) :=
  residueFibre_specResidueField_iso_aux g y 𝔭 h𝔭

example {S : Scheme.{u}} [IsAffine S] (y : S) :
    ∃ 𝔭 : PrimeSpectrum Γ(S, ⊤), S.isoSpec.hom y = 𝔭 :=
  ⟨_, rfl⟩

example {S : Scheme.{u}} [IsAffine S] (𝔭 : PrimeSpectrum Γ(S, ⊤)) :
    ∃ y : S, S.isoSpec.hom y = 𝔭 :=
  ⟨S.isoSpec.inv 𝔭, by
    first
    | (change (S.isoSpec.inv ≫ S.isoSpec.hom) 𝔭 = 𝔭; rw [Iso.inv_hom_id]; rfl)
    | (simp only [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc, Iso.inv_hom_id]; rfl)
    | (simp; done)⟩

example {S : Scheme.{u}} [IsAffine S] (y : S) (𝔭 : PrimeSpectrum Γ(S, ⊤))
    (h𝔭 : S.isoSpec.hom y = 𝔭) :
    Nonempty (𝔭.asIdeal.ResidueField ≃+* S.residueField y) :=
  let ⟨ε, _⟩ := residueFibre_specResidueField_iso (𝟙 S) y 𝔭 h𝔭
  ⟨ε⟩

/-- For a cartesian square `i' ≫ a = c ≫ i` with `i` affine and a
quasicoherent `M` on `X`, the pullback along `a` of the restriction
`i_* i^* M` is the restriction `i'_* i'^* (a^* M)`, by an isomorphism that
carries the pulled-back unit of `i` to the unit of `i'`.
Source: Stacks Project, Tag 02KG (Cohomology of Schemes, Lemma 30.5.1:
base change along an affine morphism for a quasi-coherent module);
Hartshorne, Algebraic Geometry (GTM 52, Springer 1977),
II.5.8(a) (the inverse image `i^* M` is
quasi-coherent) and II.5.8(c) (the direct image along a quasi-compact
separated morphism, such as an affine one, is quasi-coherent). -/
theorem affineRestriction_pullback_iso {X X' Z Z' : Scheme.{0}} (i : Z ⟶ X) [IsAffineHom i]
    (i' : Z' ⟶ X') (c : Z' ⟶ Z) (a : X' ⟶ X) (h : IsPullback i' c a i) (M : X.Modules)
    [M.IsQuasicoherent] :
    ∃ e : (Scheme.Modules.pullback a).obj
        ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M)) ≅
        (Scheme.Modules.pushforward i').obj
          ((Scheme.Modules.pullback i').obj ((Scheme.Modules.pullback a).obj M)),
      (Scheme.Modules.pullback a).map
          ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) ≫ e.hom =
        (Scheme.Modules.pullbackPushforwardAdjunction i').unit.app
          ((Scheme.Modules.pullback a).obj M) :=
  affineRestriction_pullback_iso_aux i i' c a h M

example {X Z : Scheme.{0}} (i : Z ⟶ X) [IsAffineHom i] (M : X.Modules) [M.IsQuasicoherent] :
    ∃ e : (Scheme.Modules.pullback (𝟙 X)).obj
        ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M)) ≅
        (Scheme.Modules.pushforward i).obj
          ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback (𝟙 X)).obj M)),
      (Scheme.Modules.pullback (𝟙 X)).map
          ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) ≫ e.hom =
        (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
          ((Scheme.Modules.pullback (𝟙 X)).obj M) :=
  affineRestriction_pullback_iso i i (𝟙 Z) (𝟙 X) (IsPullback.of_vert_isIso ⟨by simp⟩) M

/-- Let `f : X ⟶ Spec R`, let `q : M ⟶ N` be an epimorphism of quasicoherent
sheaves on `X` such that `N` has `R`-flat sections on every affine open, and
let `X'` be the base change of `X` along `b : Y' ⟶ Spec R` with `Y'`
affine (so `Y' = Spec A` for an `R`-algebra `A`), with projection
`a : X' ⟶ X`. Then pulling back along `a` keeps the kernel of `q`:
the comparison `a^* (ker q) ⟶ ker (a^* q)` is an isomorphism.
Source: Hartshorne, Algebraic Geometry (GTM 52, Springer 1977),
III.9.1A (a flat module has
vanishing `Tor₁`, so tensoring the sequence `0 → ker q → M → N → 0` with
any `R`-algebra keeps it exact) and III §9, the definition of a sheaf flat
over the base (an affine-local condition), applied to the fibres `X_y` of
III §12 (III.12.2, III.12.11); Atiyah-Macdonald, Introduction to Commutative
Algebra, Proposition 2.19 and Exercise 2.25; Matsumura, Commutative Ring
Theory, §7. -/
theorem kernel_pullback_isIso_of_flatTarget {R : Type u} [CommRing R]
    {X X' Y' : Scheme.{u}} [IsAffine Y'] (f : X ⟶ Spec (.of R)) (f' : X' ⟶ Y') (a : X' ⟶ X)
    (b : Y' ⟶ Spec (.of R)) (h : IsPullback f' a b f) {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (q : M ⟶ N) [Epi q]
    (hN : ∀ U : X.Opens, IsAffineOpen U →
      Module.Flat R (Scheme.Modules.sectionModuleOverBase f N U)) :
    IsIso (kernelComparison q (Scheme.Modules.pullback a)) :=
  kernel_pullback_isIso_of_flatTarget_aux f f' a b h q hN

example {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (q : M ⟶ N) [Epi q]
    (hN : ∀ U : X.Opens, IsAffineOpen U →
      Module.Flat R (Scheme.Modules.sectionModuleOverBase f N U)) :
    IsIso (kernelComparison q (Scheme.Modules.pullback (𝟙 X))) :=
  kernel_pullback_isIso_of_flatTarget f f (𝟙 X) (𝟙 _) (IsPullback.of_vert_isIso ⟨by simp⟩) q hN

end HodgeLean.Foundations.Library.Hilbert
