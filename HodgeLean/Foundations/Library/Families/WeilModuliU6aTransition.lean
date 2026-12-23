/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: Theorems/Thm_CerednikDrinfeld_QM_exists_transition_isPullback_of_represents_qmStructure_affineOpens_satisfying.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliU6aTransitionProofs

/-! # U6a (W3a.1): the representing schemes over the affine charts of a fine moduli form a compatible system

PAPER: weil-qsqrt3-v1.5.tex §2.1 subsec:moduli l.148-150 (ℳ = Γ(ℓ)\ℋₙ, a fine moduli space of Weil-type polarized
abelian varieties with level structure); checked against source, not re-read here.

- `weilStructure_exists_transition_affineOpens`: let `M` be a fine moduli scheme of the objects satisfying `Q` (stable
  under base change), with chart objects `XU U` over the affine opens `U` of `M`, classified by `U ⟶ M`, and for each `U`
  a scheme `ζ U : Z U ⟶ Spec Γ(M, U)` representing Weil structures on base changes of `XU U`
  (`WeilStructure.Represents`). Then there are transition maps `ρ : Z U ⟶ Z V` for `U ≤ V`, with `ρ` of the identity the
  identity, `ρ` compatible with composition, each square over `U ⟶ V` cartesian, and `ρ` carrying the point of an
  isomorphism class of Weil structures over `U` to the point of the same class over `V`.

The consumer is U6b (`weilPair_exists_isFineModuli_of_finiteType`), which glues the `Z U` along `ρ` into the fine moduli
of Weil pairs.

Scope. Claimed: existence of the compatible system `ρ`. Not claimed: uniqueness (it holds, the body shows that a map
with the point property is unique, but U6b does not need it as a statement), and nothing about the existence of the
representing schemes `Z U`. The hypotheses `hn`, `hn'` and `hζ` are
not used by the body.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM

namespace HodgeLean.Foundations.Library.Families.WeilModuli

/-- U6a / W3a.1: the representing schemes over the affine charts of a fine moduli `M₀` form a compatible system
(FLT's `exists_transition_isPullback_of_represents_qmStructure_affineOpens_satisfying`, Weil pairs).
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
Thm. `CerednikDrinfeld.QM.exists_transition_isPullback_of_represents_qmStructure_affineOpens_satisfying`
(`Theorems/Thm_CerednikDrinfeld_QM_exists_transition_isPullback_of_represents_qmStructure_affineOpens_satisfying.lean` l.30;
statement checked against source), adapted from `QMStructure` to W1's `WeilStructure`, with the representability
hypotheses `hnat`, `hsurjZ`, `hinjZ` bundled as `WeilStructure.Represents` and without the quaternion data, through FLT's
Thm. `QMStructure.exists_iso_of_polarisedAbelianScheme_iso`, Thm. `QMStructure.ptZ_eq_of_iso_of_isPullback_of_isPullback`,
Thm. `QMStructure.Iso.refl_symm_trans` and Thm. `QMStructure.Iso.of_isPullback_of_isPullback` (adapted). -/
theorem weilStructure_exists_transition_affineOpens (O : Type) [CommRing O] (star : O → O) (sig : ℕ)
    {g d n : ℕ} (hn : 3 ≤ n) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪))
    (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop)
    (hQbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (X : PolarisedAbelianScheme g d n S) (X' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ X X' → Q S X → Q S' X')
    (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪))
    (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM)
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (XU : ∀ U : M.affineOpens, PolarisedAbelianScheme g d n Γ(M, U))
    (hQU : ∀ U : M.affineOpens, Q Γ(M, U) (XU U))
    (hXU : ∀ U : M.affineOpens, (pt Γ(M, U) (U.2.fromSpec ≫ πM) ⟨XU U, hQU U⟩).1 = U.2.fromSpec)
    (Z : M.affineOpens → Scheme.{0}) (ζ : ∀ U : M.affineOpens, Z U ⟶ Spec (CommRingCat.of Γ(M, U)))
    (ptZ : ∀ (U : M.affineOpens) (T : Type) [CommRing T] (φ : Γ(M, U) →+* T)
      (X' : PolarisedAbelianScheme g d n T), PolarisedAbelianScheme.IsPullback φ (XU U) X' →
        WeilStructure O star sig X' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ζ U))
    (hζ : ∀ U, IsFinite (ζ U) ∧ LocallyOfFinitePresentation (ζ U))
    (hrep : ∀ U, WeilStructure.Represents O star sig (XU U) (ζ U) (ptZ U)) :
    ∃ (ρ : ∀ {U V : M.affineOpens}, U ≤ V → (Z U ⟶ Z V)),
      (∀ U : M.affineOpens, ρ (le_refl U) = 𝟙 (Z U)) ∧
      (∀ {U V W : M.affineOpens} (h₁ : U ≤ V) (h₂ : V ≤ W), ρ h₁ ≫ ρ h₂ = ρ (h₁.trans h₂)) ∧
      (∀ {U V : M.affineOpens} (h : U ≤ V),
        IsPullback (ρ h) (ζ U ≫ U.2.isoSpec.inv) (ζ V ≫ V.2.isoSpec.inv) (M.homOfLE h)) ∧
      (∀ {U V : M.affineOpens} (h : U ≤ V) (T : Type) [CommRing T] (φ : Γ(M, U) →+* T)
        (X' X'' : PolarisedAbelianScheme g d n T)
        (hX' : PolarisedAbelianScheme.IsPullback φ (XU U) X')
        (hX'' : PolarisedAbelianScheme.IsPullback
          (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) (XU V) X'')
        (w' : WeilStructure O star sig X') (w'' : WeilStructure O star sig X''), WeilStructure.Iso w' w'' →
        (ptZ U T φ X' hX' w').1 ≫ ρ h =
          (ptZ V T (φ.comp (M.presheaf.map (homOfLE (show (U.1 : M.Opens) ≤ V.1 from h)).op).hom) X'' hX''
            w'').1) :=
  HodgeLean.Foundations.Library.Families.WeilModuliU6aTransitionProofs.weilStructure_exists_transition_affineOpens_aux
    O star sig hn 𝒪 hn' Q hQbc M πM pt hM XU hQU hXU Z ζ ptZ hζ hrep

end HodgeLean.Foundations.Library.Families.WeilModuli

end
