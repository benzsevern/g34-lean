/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_quasiCompact_comp_of_isClosedImmersion_iff_qmConditions.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: P2M/Sol/S_GoodReductionJacobian_BareDeformation_exists_pointDerivations_forall_map_hom_obstruction_cocycle_add_sub_eq_zero_of_separabilityElement_bare.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Definitions/Def_AlgebraicGeometry_PolarisationRosati.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_ptZ_of_isClosedImmersion_iff_qmConditions.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
File: Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_quasiCompact_comp_of_isClosedImmersion_iff_qmConditions.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliW2Defs
public import HodgeLean.Foundations.Library.Families.WeilModuliU2H0Steps
public import HodgeLean.Foundations.Library.Families.WeilModuliU2RRSteps
public import HodgeLean.Foundations.Library.Families.WeilModuliU6aTransitionProofs
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_eq_of_isPullback_of_isPullback_of_three_le_of_locally
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_isPullback
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_geomFibreH0Finrank_comp_eq
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_tensor_monoidalV2
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_LocIsoOnBase_equivalence

@[expose] public section

/-! # U3: the two steps after the closed Weil locus, built

Two general steps of the U3 representer
`WeilModuli.weilStructure_exists_represents_of_representsWeilActions` (`WeilModuliU3Representer.lean`), for any
commutative ring `O` with involution `star` and signature `sig`. Both start from a closed immersion `ι : Z ⟶ E` into
the scheme `E` representing `O`-actions on group pullbacks of `X`, through which an action factors exactly when it
satisfies the Weil conditions (trace of signature `(sig, sig)`, Rosati compatibility and symmetry of the pulled back
polarisation): the conclusion of U2 (A).

- `exists_ptZ_of_isClosedImmersion_iff_weilConditions`: `ι ≫ πE` represents Weil structures on base changes of `X`
  (`WeilStructure.Represents`). Naturality uses the rigidity of level-`n` structures for `n ≥ 3`
  (`PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally`, FLT port).
- `quasiCompact_comp_of_isClosedImmersion_iff_weilConditions`: `ι ≫ πE` is quasi-compact. Over a Weil structure the
  section counts `h⁰(𝓛 ⊗ act(β j)^*𝓛)` are bounded (main's `exists_forall_geomFibreH0Finrank_le_of_sq_eq` with the
  built Weil Riemann-Roch identity `WeilModuliU2RRSteps.geomFibreH0Finrank_sq_eq_of_isAlgClosed`), so `Z` lies in
  finitely many of U1's quasi-compact pieces.

Both adapt FLT's QM nodes (anthropics/fermats-last-theorem at 6e837e75, Apache License 2.0):
`QMStructure.exists_ptZ_of_isClosedImmersion_iff_qmConditions` and
`PolarisedAbelianScheme.quasiCompact_comp_of_isClosedImmersion_iff_qmConditions` (their `P2M/Sol` files), with the
Weil conditions in place of the QM conditions. A Weil structure has no level point, so the QM step that recovers it
from the basis is not needed; the Rosati and symmetry conditions move between `g^* pol` and the polarisation of the
base change through `WeilModuliU6aTransitionProofs.rosatiCompatible_of_locIsoOnBase` and `isSymmetric_of_locIsoOnBase`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Library.Families.WeilModuliU3RepresenterSteps

/-! ### Transport of the Weil conditions -/

/-- An isomorphism of modules is a local isomorphism over the base.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Def. `Polarisation.LocIsoOnBase`
(`Definitions/Def_AlgebraicGeometry_PolarisationRosati.lean`; checked against the port), with the cover `⊤`. -/
theorem locIsoOnBase_of_iso {S : Type} [CommRing S] {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of S))
    {M M' : Y.Modules} (e : M ≅ M') : Polarisation.LocIsoOnBase f M M' :=
  fun _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso e⟩⟩

/-- A Weil structure on a base change `X'` of `X`, read through a base-change morphism `gA` with
`gA^* pol ≅ pol'`, satisfies the Weil conditions for the pulled back polarisation `gA^* pol`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the lemma `KRep.qmCond_toLA` of the solution of
`AlgebraicGeometry.PolarisedAbelianScheme.QMStructure.exists_ptZ_of_isClosedImmersion_iff_qmConditions`
(`P2M/Sol`, Apache License 2.0; checked against source), with the Weil conditions in place of the QM conditions. -/
theorem weilConditions_of_weilStructure {O : Type} [CommRing O] {star : O → O} {sig : ℕ} {g d n : ℕ}
    {R T : Type} [CommRing R] [CommRing T] {X : PolarisedAbelianScheme g d n R}
    {X' : PolarisedAbelianScheme g d n T} (gA : X'.A ⟶ X.A)
    (hpol : Nonempty ((Scheme.Modules.pullback gA).obj X.pol ≅ X'.pol)) (ws : WeilStructure O star sig X') :
    (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : T →+* k)
        (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
        (τ : V → SchemeHomOver (tangentBase k sk) X'.f), Function.Injective τ →
        (∀ P : SchemeHomOver (tangentBase k sk) X'.f, P ∈ Set.range τ ↔ IsTangentVector X'.L k sk P) →
        (∀ v w : V, τ (v + w) = X'.L.mul (tangentBase k sk) (τ v) (τ w)) →
        (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
        ∀ (x : O) (Φ : V →ₗ[k] V),
          (∀ v : V, τ (Φ v) = pushPt ((WeilModuliU2H0Steps.toWeilAction ws).act x)
            ((WeilModuliU2H0Steps.toWeilAction ws).act_over x) (τ v)) →
        ∀ m : ℤ, x + star x = (m : O) → LinearMap.trace k V Φ = ((sig * m : ℤ) : k)) ∧
      Polarisation.RosatiCompatible X'.f X'.L ((Scheme.Modules.pullback gA).obj X.pol)
        (WeilModuliU2H0Steps.toWeilAction ws).act (WeilModuliU2H0Steps.toWeilAction ws).act_over star ∧
      Polarisation.IsSymmetric X'.f X'.L ((Scheme.Modules.pullback gA).obj X.pol) := by
  obtain ⟨e⟩ := hpol
  refine ⟨ws.act_trace, ?_, ?_⟩
  · exact WeilModuliU6aTransitionProofs.rosatiCompatible_of_locIsoOnBase X'.L ws.act ws.act_over star
      X'.pol_isInvertible (X.pol_isInvertible.pullback gA) (locIsoOnBase_of_iso X'.f e.symm) ws.rosati
  · exact WeilModuliU6aTransitionProofs.isSymmetric_of_locIsoOnBase X'.L (locIsoOnBase_of_iso X'.f e.symm)
      ws.symmetric

/-- An action on a base change `X'` of `X` satisfying the Weil conditions for `gA^* pol`, where `gA^* pol ≅ pol'`,
is the action of a Weil structure on `X'`.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the construction of `s'` in the solution of
`AlgebraicGeometry.PolarisedAbelianScheme.QMStructure.exists_ptZ_of_isClosedImmersion_iff_qmConditions` and the
lemmas `ofAction`, `toAction_ofAction` of the solution of
`AlgebraicGeometry.PolarisedAbelianScheme.quasiCompact_comp_of_isClosedImmersion_iff_qmConditions` (`P2M/Sol`,
Apache License 2.0; checked against source), with the Weil conditions in place of the QM conditions. -/
theorem exists_weilStructure_toWeilAction_eq {O : Type} [CommRing O] {star : O → O} {sig : ℕ} {g d n : ℕ}
    {R T : Type} [CommRing R] [CommRing T] {X : PolarisedAbelianScheme g d n R}
    {X' : PolarisedAbelianScheme g d n T} (gA : X'.A ⟶ X.A)
    (hpol : Nonempty ((Scheme.Modules.pullback gA).obj X.pol ≅ X'.pol)) (i' : WeilAction O X'.f X'.L)
    (htr : ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : T →+* k)
        (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
        (τ : V → SchemeHomOver (tangentBase k sk) X'.f), Function.Injective τ →
        (∀ P : SchemeHomOver (tangentBase k sk) X'.f, P ∈ Set.range τ ↔ IsTangentVector X'.L k sk P) →
        (∀ v w : V, τ (v + w) = X'.L.mul (tangentBase k sk) (τ v) (τ w)) →
        (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
        ∀ (x : O) (Φ : V →ₗ[k] V), (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
        ∀ m : ℤ, x + star x = (m : O) → LinearMap.trace k V Φ = ((sig * m : ℤ) : k))
    (hros : Polarisation.RosatiCompatible X'.f X'.L ((Scheme.Modules.pullback gA).obj X.pol) i'.act i'.act_over
      star)
    (hsym : Polarisation.IsSymmetric X'.f X'.L ((Scheme.Modules.pullback gA).obj X.pol)) :
    ∃ w : WeilStructure O star sig X', WeilModuliU2H0Steps.toWeilAction w = i' := by
  obtain ⟨e⟩ := hpol
  refine ⟨{ act := i'.act
            act_over := i'.act_over
            act_hom := i'.act_hom
            act_one := i'.act_one
            act_mul := i'.act_mul
            act_add := i'.act_add
            act_trace := htr
            rosati := WeilModuliU6aTransitionProofs.rosatiCompatible_of_locIsoOnBase X'.L i'.act i'.act_over star
              (X.pol_isInvertible.pullback gA) X'.pol_isInvertible (locIsoOnBase_of_iso X'.f e) hros
            symmetric := WeilModuliU6aTransitionProofs.isSymmetric_of_locIsoOnBase X'.L
              (locIsoOnBase_of_iso X'.f e) hsym }, ?_⟩
  cases i'
  rfl

/-- A Weil structure is determined by its action.
Source: W1 (`WeilModuliDefs.lean`): every field of `WeilStructure` other than `act` is a proposition. -/
theorem eq_of_toWeilAction_eq {O : Type} [CommRing O] {star : O → O} {sig : ℕ} {g d n : ℕ} {T : Type}
    [CommRing T] {X' : PolarisedAbelianScheme g d n T} (w w' : WeilStructure O star sig X')
    (h : WeilModuliU2H0Steps.toWeilAction w = WeilModuliU2H0Steps.toWeilAction w') : w = w' := by
  have hact : w.act = w'.act := congrArg WeilAction.act h
  cases w
  cases w'
  cases hact
  rfl

/-- The group law of a base change multiplies points that agree as morphisms.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the lemma `ActionBC.mul_val_congr` of the solution
of `AlgebraicGeometry.PolarisedAbelianScheme.QMStructure.exists_ptZ_of_isClosedImmersion_iff_qmConditions`
(`P2M/Sol`, Apache License 2.0; copied). -/
theorem mul_val_congr_of_eq {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    {L : RelativeGroupLaw S f} {T : Scheme.{0}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of S)} (e : t₁ = t₂)
    (P₁ Q₁ : SchemeHomOver t₁ f) (P₂ Q₂ : SchemeHomOver t₂ f) (hP : P₁.1 = P₂.1) (hQ : Q₁.1 = Q₂.1) :
    (L.mul t₁ P₁ Q₁).1 = (L.mul t₂ P₂ Q₂).1 := by
  subst e
  have h1 : P₁ = P₂ := Subtype.ext hP
  have h2 : Q₁ = Q₂ := Subtype.ext hQ
  subst h1 h2
  rfl

/-- `Spec` of a composite of ring maps.
Source: Mathlib `AlgebraicGeometry.Spec.map_comp`, `CommRingCat.ofHom_comp` (checked against Mathlib source). -/
theorem specMap_comp_ofHom {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S')
    (ψ : S' →+* S'') :
    Spec.map (CommRingCat.ofHom (ψ.comp φ)) =
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

/-! ### The point map -/

/-- From the closed Weil locus `ι : Z ⟶ E` (U2 (A)), `ι ≫ πE` with a point map `ptZ` represents Weil structures on
base changes of `X`, when `n ≥ 3` is a unit on the base.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`AlgebraicGeometry.PolarisedAbelianScheme.QMStructure.exists_ptZ_of_isClosedImmersion_iff_qmConditions`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_ptZ_of_isClosedImmersion_iff_qmConditions.lean`
and its `P2M/Sol` file, Apache License 2.0; statement and proof checked against source), adapted from QM structures
to Weil structures, with the rigidity theorem in its local-polarisation form
`PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally` (FLT port). -/
theorem exists_ptZ_of_isClosedImmersion_iff_weilConditions (O : Type) [CommRing O] (star : O → O) (sig : ℕ)
    {g d n : ℕ} (hn : 3 ≤ n) (R : Type) [CommRing R] (hn' : IsUnit ((n : ℕ) : R))
    (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0}) (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions O X.L E πE cl) (Z : Scheme.{0}) (ι : Z ⟶ E) (hι : IsClosedImmersion ι)
    (hZ : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction O f' L'),
        ((∃ y : Spec (CommRingCat.of R') ⟶ Z, y ≫ ι = (cl R' φ L' g' hg i').1) ↔
          ((∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
              (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
              (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
              (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
              (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
              (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
              ∀ (x : O) (Φ : V →ₗ[k] V),
                (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
              ∀ m : ℤ, x + star x = (m : O) →
                LinearMap.trace k V Φ = ((sig * m : ℤ) : k)) ∧
            Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star ∧
            Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol)))) :
    ∃ ptZ : ∀ (T : Type) [CommRing T] (φ : R →+* T) (X' : PolarisedAbelianScheme g d n T),
        PolarisedAbelianScheme.IsPullback φ X X' → WeilStructure O star sig X' →
          SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ι ≫ πE),
      WeilStructure.Represents O star sig X (ι ≫ πE) ptZ := by
  have := hι
  have hbc : ∀ (T : Type) [CommRing T] (φ : R →+* T) (X' : PolarisedAbelianScheme g d n T),
      PolarisedAbelianScheme.IsPullback φ X X' →
        ∃ gA : X'.A ⟶ X.A, IsGroupPullback φ X.L X'.L gA ∧
          (∀ i, (X'.P i).1 ≫ gA = Spec.map (CommRingCat.ofHom φ) ≫ (X.P i).1) ∧
          Nonempty ((Scheme.Modules.pullback gA).obj X.pol ≅ X'.pol) := by
    intro T _ φ X' hX'
    obtain ⟨gA, hg, hmul, hP, hpol⟩ := hX'
    exact ⟨gA, ⟨hg, fun t' P Q => hmul t' P Q⟩, hP, hpol⟩
  choose gA hgA hgP hgpol using hbc
  have hex : ∀ (T : Type) [CommRing T] (φ : R →+* T) (X' : PolarisedAbelianScheme g d n T)
      (hX' : PolarisedAbelianScheme.IsPullback φ X X') (w : WeilStructure O star sig X'),
      ∃ y : Spec (CommRingCat.of T) ⟶ Z,
        y ≫ ι = (cl T φ X'.L (gA T φ X' hX') (hgA T φ X' hX') (WeilModuliU2H0Steps.toWeilAction w)).1 :=
    fun T _ φ X' hX' w => (hZ T φ X'.L (gA T φ X' hX') (hgA T φ X' hX') _).2
      (weilConditions_of_weilStructure (gA T φ X' hX') (hgpol T φ X' hX') w)
  choose y hy using hex
  refine ⟨fun T _ φ X' hX' w => ⟨y T φ X' hX' w, by
    rw [← Category.assoc, hy]
    exact (cl T φ X'.L (gA T φ X' hX') (hgA T φ X' hX') (WeilModuliU2H0Steps.toWeilAction w)).2⟩, ?_, ?_, ?_⟩
  · intro T T' _ _ φ φ' ψ hψ X' X'' hX' hX'' w' w'' hww
    subst hψ
    obtain ⟨c, ⟨hcpb, hcmul, hcP, hcpol⟩, hact⟩ := hww
    change y T' (ψ.comp φ) X'' hX'' w'' = Spec.map (CommRingCat.ofHom ψ) ≫ y T φ X' hX' w'
    rw [← cancel_mono ι, Category.assoc, hy, hy]
    have hSpec := specMap_comp_ofHom φ ψ
    obtain ⟨h₁, h₁mul⟩ := hgA T' (ψ.comp φ) X'' hX''
    obtain ⟨h', h'mul⟩ := hgA T φ X' hX'
    have hcart : CategoryTheory.IsPullback (c ≫ gA T φ X' hX') X''.f X.f
        (Spec.map (CommRingCat.ofHom (ψ.comp φ))) := by
      rw [hSpec]
      exact IsPullback.paste_horiz hcpb h'
    have hmul2 : ∀ {T₀ : Scheme.{0}} (t' : T₀ ⟶ Spec (CommRingCat.of T')) (x z : SchemeHomOver t' X''.f),
        (X''.L.mul t' x z).1 ≫ (c ≫ gA T φ X' hX') =
          (X.L.mul (t' ≫ Spec.map (CommRingCat.ofHom (ψ.comp φ)))
            ⟨x.1 ≫ (c ≫ gA T φ X' hX'), by rw [Category.assoc, hcart.w, ← Category.assoc, x.2]⟩
            ⟨z.1 ≫ (c ≫ gA T φ X' hX'), by rw [Category.assoc, hcart.w, ← Category.assoc, z.2]⟩).1 := by
      intro T₀ t' x z
      rw [← Category.assoc, hcmul, h'mul]
      refine mul_val_congr_of_eq (by rw [hSpec, Category.assoc]) _ _ _ _ ?_ ?_
      · exact Category.assoc _ _ _
      · exact Category.assoc _ _ _
    have hgg : gA T' (ψ.comp φ) X'' hX'' = c ≫ gA T φ X' hX' := by
      obtain ⟨e₁⟩ := hgpol T' (ψ.comp φ) X'' hX''
      obtain ⟨e'⟩ := hgpol T φ X' hX'
      refine AlgebraicGeometry.PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally hn
        (ψ.comp φ) (by simpa using hn'.map (ψ.comp φ)) X X'' _ _ h₁ (fun t' x z => h₁mul t' x z)
        (hgP T' (ψ.comp φ) X'' hX'') (locIsoOnBase_of_iso X''.f e₁) hcart (fun t' x z => hmul2 t' x z) ?_ ?_
      · intro i
        rw [← Category.assoc, hcP, Category.assoc, hgP T φ X' hX', ← Category.assoc, ← hSpec]
      · exact (Polarisation.LocIsoOnBase.equivalence X''.f).trans
          (locIsoOnBase_of_iso X''.f (((Scheme.Modules.pullbackComp c (gA T φ X' hX')).app X.pol).symm ≪≫
            (Scheme.Modules.pullback c).mapIso e')) hcpol
    have key : ∀ (g'' : X''.A ⟶ X.A) (hg'' : IsGroupPullback (ψ.comp φ) X.L X''.L g''),
        g'' = c ≫ gA T φ X' hX' →
        (cl T' (ψ.comp φ) X''.L g'' hg'' (WeilModuliU2H0Steps.toWeilAction w'')).1 =
          Spec.map (CommRingCat.ofHom ψ) ≫
            (cl T φ X'.L (gA T φ X' hX') (hgA T φ X' hX') (WeilModuliU2H0Steps.toWeilAction w')).1 := by
      intro g'' hg'' e
      subst e
      exact hE.cl_comp T φ X'.L (gA T φ X' hX') (hgA T φ X' hX') (WeilModuliU2H0Steps.toWeilAction w') T' ψ X''.L
        (c ≫ gA T φ X' hX') hg'' (WeilModuliU2H0Steps.toWeilAction w'') c ⟨hcpb, fun t' x z => hcmul t' x z⟩ rfl hact
    exact key _ _ hgg
  · intro T _ φ X' hX' z
    let pt : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE :=
      ⟨z.1 ≫ ι, by rw [Category.assoc]; exact z.2⟩
    obtain ⟨i', hi'⟩ := hE.cl_surjective T φ X'.L (gA T φ X' hX') (hgA T φ X' hX') pt
    obtain ⟨htr, hros, hsym⟩ := (hZ T φ X'.L (gA T φ X' hX') (hgA T φ X' hX') i').1 ⟨z.1, by rw [hi']⟩
    obtain ⟨w', hw'⟩ := exists_weilStructure_toWeilAction_eq (gA T φ X' hX') (hgpol T φ X' hX') i' htr hros hsym
    refine ⟨w', Subtype.ext ?_⟩
    change y T φ X' hX' w' = z.1
    rw [← cancel_mono ι, hy, hw', hi']
  · intro T _ φ X' hX' w' w'' heq
    have e1 : y T φ X' hX' w' = y T φ X' hX' w'' := congrArg Subtype.val heq
    have e2 := hE.cl_injective T φ X'.L (gA T φ X' hX') (hgA T φ X' hX') (WeilModuliU2H0Steps.toWeilAction w')
      (WeilModuliU2H0Steps.toWeilAction w'') (Subtype.ext ((hy T φ X' hX' w').symm.trans
        ((congrArg (· ≫ ι) e1).trans (hy T φ X' hX' w''))))
    exact eq_of_toWeilAction_eq w' w'' e2

/-! ### Quasi-compactness -/

/-- An isomorphism of modules does not change the `k`-dimension of their global sections.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the lemma `P2mKcQmLocusQC.finrank_compHom_eq_of_iso`
of the solution of `AlgebraicGeometry.PolarisedAbelianScheme.quasiCompact_comp_of_isClosedImmersion_iff_qmConditions`
(`P2M/Sol`, Apache License 2.0; copied). -/
theorem finrank_compHom_eq_of_iso {Y : Scheme.{0}} {M M' : Y.Modules} (e : M ≅ M') (k : Type) [Field k]
    (φk : k →+* Γ(Y, ⊤)) :
    (letI : Module k Γ(M, ⊤) := Module.compHom _ φk; Module.finrank k Γ(M, ⊤)) =
      (letI : Module k Γ(M', ⊤) := Module.compHom _ φk; Module.finrank k Γ(M', ⊤)) := by
  let : Module k Γ(M, ⊤) := Module.compHom _ φk
  let : Module k Γ(M', ⊤) := Module.compHom _ φk
  let L : Γ(M, ⊤) ≃ₗ[k] Γ(M', ⊤) :=
    { toFun := fun x => e.hom.app ⊤ x
      invFun := fun y => e.inv.app ⊤ y
      map_add' := fun x y => map_add _ x y
      map_smul' := fun c x => e.hom.app_smul (φk c) x
      left_inv := fun x => by
        change (e.hom.app ⊤ ≫ e.inv.app ⊤) x = x
        rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]
        rfl
      right_inv := fun y => by
        change (e.inv.app ⊤ ≫ e.hom.app ⊤) y = y
        rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]
        rfl }
  exact L.finrank_eq

/-- The section count `h⁰` of a geometric fibre only depends on the module up to isomorphism.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the lemma `P2mKcQmLocusQC.geomFibreH0Finrank_congr`
of the solution of `AlgebraicGeometry.PolarisedAbelianScheme.quasiCompact_comp_of_isClosedImmersion_iff_qmConditions`
(`P2M/Sol`, Apache License 2.0; copied). -/
theorem geomFibreH0Finrank_congr {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    {M M' : A.Modules} (e : M ≅ M') (k : Type) [Field k] (sk : S →+* k) :
    Scheme.Modules.geomFibreH0Finrank f M k sk = Scheme.Modules.geomFibreH0Finrank f M' k sk := by
  unfold Scheme.Modules.geomFibreH0Finrank
  exact finrank_compHom_eq_of_iso ((Scheme.Modules.pullback _).mapIso e) k _

/-- A quasi-compact `ι` whose image lies in finitely many opens `U i`, each quasi-compact over the base, is
quasi-compact over the base.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, the lemma
`P2mKcQmLocusQC.quasiCompact_comp_of_range_subset_biUnion` of the solution of
`AlgebraicGeometry.PolarisedAbelianScheme.quasiCompact_comp_of_isClosedImmersion_iff_qmConditions` (`P2M/Sol`,
Apache License 2.0; copied). -/
theorem quasiCompact_comp_of_range_subset_biUnion {E Z B : Scheme.{0}} (ι : Z ⟶ E) [QuasiCompact ι]
    (πE : E ⟶ B) {I : Type} (S : Set I) (hS : S.Finite) (U : I → E.Opens)
    (hU : ∀ i ∈ S, QuasiCompact ((U i).ι ≫ πE)) (h : Set.range ι.base ⊆ ⋃ i ∈ S, (U i : Set E)) :
    QuasiCompact (ι ≫ πE) := by
  constructor
  intro W hWo hWc
  have hpiece : ∀ i ∈ S, IsCompact ((U i : Set E) ∩ πE.base ⁻¹' W) := by
    intro i hi
    have := hU i hi
    have h1 : IsCompact (((U i).ι ≫ πE).base ⁻¹' W) := QuasiCompact.isCompact_preimage W hWo hWc
    have h1' : IsCompact ((U i).ι.base ⁻¹' (πE.base ⁻¹' W)) := h1
    have h2 := h1'.image (U i).ι.base.hom.continuous
    rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι, Set.inter_comm] at h2
    exact h2
  have hcov : (ι ≫ πE).base ⁻¹' W = ⋃ i ∈ S, ι.base ⁻¹' ((U i : Set E) ∩ πE.base ⁻¹' W) := by
    ext z
    constructor
    · intro hz
      have hz' : πE.base (ι.base z) ∈ W := hz
      obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (h ⟨z, rfl⟩)
      exact Set.mem_iUnion₂.mpr ⟨i, hi, hzi, hz'⟩
    · intro hz
      obtain ⟨i, -, -, hz'⟩ := Set.mem_iUnion₂.mp hz
      exact hz'
  rw [hcov]
  exact hS.isCompact_biUnion fun i hi =>
    QuasiCompact.isCompact_preimage _ ((U i).isOpen.inter (hWo.preimage πE.base.hom.continuous)) (hpiece i hi)

/-- From the closed Weil locus `ι : Z ⟶ E` (U2 (A)) and U1's closed quasi-compact pieces, `ι ≫ πE` is quasi-compact:
over a Weil structure the section counts `h⁰(𝓛 ⊗ act(β j)^*𝓛)` are bounded, so `Z` lies in finitely many pieces.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`AlgebraicGeometry.PolarisedAbelianScheme.quasiCompact_comp_of_isClosedImmersion_iff_qmConditions`
(`Theorems/Thm_AlgebraicGeometry_PolarisedAbelianScheme_quasiCompact_comp_of_isClosedImmersion_iff_qmConditions.lean`
and its `P2M/Sol` file, Apache License 2.0; statement and proof checked against source), adapted from QM structures
to Weil structures, with the h⁰ bound `WeilModuliU2H0Steps.exists_forall_geomFibreH0Finrank_le_of_sq_eq` and the Weil
Riemann-Roch identity `WeilModuliU2RRSteps.geomFibreH0Finrank_sq_eq_of_isAlgClosed` in place of FLT's QM bound. -/
theorem quasiCompact_comp_of_isClosedImmersion_iff_weilConditions (O : Type) [CommRing O] (star : O → O)
    (sig : ℕ) {r : ℕ} (β : Fin r → O) (hβ : ∀ x : O, ∃! c : Fin r → ℤ, x = ∑ j, c j • β j) {g d n : ℕ}
    (hn : 3 ≤ n) (R : Type) [CommRing R] (X : PolarisedAbelianScheme g d n R) (E : Scheme.{0})
    (πE : E ⟶ Spec (CommRingCat.of R))
    (cl : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A), IsGroupPullback φ X.L L' g' →
        WeilAction O f' L' → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) πE)
    (hE : RepresentsWeilActions O X.L E πE cl)
    (hEpieces : ∀ e : Fin r → ℕ, ∃ U : E.Opens, IsClosed (U : Set E) ∧ QuasiCompact (U.ι ≫ πE) ∧
        ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
          (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
          (X' : WeilAction O f' L'),
          (Set.range (cl R' φ L' g' hg X').1.base ⊆ (U : Set E) ↔
            ∀ (j : Fin r) (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k),
              Scheme.Modules.geomFibreH0Finrank f'
                ((Scheme.Modules.pullback g').obj X.pol ⊗
                  (Scheme.Modules.pullback (X'.act (β j))).obj ((Scheme.Modules.pullback g').obj X.pol)) k sk =
                e j))
    (Z : Scheme.{0}) (ι : Z ⟶ E) (hι : IsClosedImmersion ι)
    (hZ : ∀ (R' : Type) [CommRing R'] (φ : R →+* R') {A' : Scheme.{0}} {f' : A' ⟶ Spec (CommRingCat.of R')}
        (L' : RelativeGroupLaw R' f') (g' : A' ⟶ X.A) (hg : IsGroupPullback φ X.L L' g')
        (i' : WeilAction O f' L'),
        ((∃ y : Spec (CommRingCat.of R') ⟶ Z, y ≫ ι = (cl R' φ L' g' hg i').1) ↔
          ((∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R' →+* k)
              (V : Type) [AddCommGroup V] [Module k V] [Module.Finite k V]
              (τ : V → SchemeHomOver (tangentBase k sk) f'), Function.Injective τ →
              (∀ P : SchemeHomOver (tangentBase k sk) f', P ∈ Set.range τ ↔ IsTangentVector L' k sk P) →
              (∀ v w : V, τ (v + w) = L'.mul (tangentBase k sk) (τ v) (τ w)) →
              (∀ (c : k) (v : V), (τ (c • v)).1 = tangentScale k c ≫ (τ v).1) →
              ∀ (x : O) (Φ : V →ₗ[k] V),
                (∀ v : V, τ (Φ v) = pushPt (i'.act x) (i'.act_over x) (τ v)) →
              ∀ m : ℤ, x + star x = (m : O) →
                LinearMap.trace k V Φ = ((sig * m : ℤ) : k)) ∧
            Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g').obj X.pol) i'.act i'.act_over star ∧
            Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g').obj X.pol)))) :
    QuasiCompact (ι ≫ πE) := by
  classical
  have := hι
  obtain ⟨Eb, hEb⟩ := WeilModuliU2H0Steps.exists_forall_geomFibreH0Finrank_le_of_sq_eq O star sig β hβ g d n hn
    (fun k _ _ X w b => WeilModuliU2RRSteps.geomFibreH0Finrank_sq_eq_of_isAlgClosed O star sig k X w b)
  choose U hUc hUqc hU using hEpieces
  let S : Set (Fin r → ℕ) := {e | ∀ j, e j ≤ Eb j}
  have hSfin : S.Finite := by
    have : S ⊆ Set.range (fun v : ∀ j : Fin r, Fin (Eb j + 1) => fun j => (v j : ℕ)) := by
      intro e he
      exact ⟨fun j => ⟨e j, Nat.lt_succ_of_le (he j)⟩, rfl⟩
    exact (Set.finite_range _).subset this
  refine quasiCompact_comp_of_range_subset_biUnion ι πE S hSfin U (fun e _ => hUqc e) ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨r', hr'⟩ := Spec.map_surjective (Z.fromSpecResidueField z ≫ ι ≫ πE)
  let φ : R →+* ↥(Z.residueField z) := r'.hom
  have hφ : Spec.map (CommRingCat.ofHom φ) = Z.fromSpecResidueField z ≫ ι ≫ πE := by rw [← hr']; rfl
  let κ : Type := ↥(Z.residueField z)
  let k0 : Type := AlgebraicClosure κ
  obtain ⟨Xκ, gA, hg, hmul, -, hpol⟩ := PolarisedAbelianScheme.exists_isPullback φ X
  have hgp : IsGroupPullback φ X.L Xκ.L gA := ⟨hg, fun t' P Q => hmul t' P Q⟩
  obtain ⟨i', hi'⟩ := hE.cl_surjective _ φ Xκ.L gA hgp
    ⟨Z.fromSpecResidueField z ≫ ι, by rw [hφ, Category.assoc]⟩
  have hi'1 : (cl _ φ Xκ.L gA hgp i').1 = Z.fromSpecResidueField z ≫ ι := congrArg Subtype.val hi'
  obtain ⟨htr, hros, hsym⟩ := (hZ _ φ Xκ.L gA hgp i').mp ⟨Z.fromSpecResidueField z, hi'1.symm⟩
  obtain ⟨w, hw⟩ := exists_weilStructure_toWeilAction_eq gA hpol i' htr hros hsym
  subst hw
  let Mj : Fin r → Xκ.A.Modules := fun j =>
    (Scheme.Modules.pullback gA).obj X.pol ⊗
      (Scheme.Modules.pullback (w.act (β j))).obj ((Scheme.Modules.pullback gA).obj X.pol)
  have hMjinv : ∀ j, Scheme.Modules.IsInvertible (Mj j) := fun j =>
    (X.pol_isInvertible.pullback gA).tensor_monoidalV2 ((X.pol_isInvertible.pullback gA).pullback _)
  let e : Fin r → ℕ := fun j => Scheme.Modules.geomFibreH0Finrank Xκ.f (Mj j) k0 (algebraMap κ k0)
  have heS : e ∈ S := by
    intro j
    change Scheme.Modules.geomFibreH0Finrank Xκ.f (Mj j) k0 (algebraMap κ k0) ≤ Eb j
    rw [geomFibreH0Finrank_congr Xκ.f
      (tensorIso hpol.some ((Scheme.Modules.pullback (w.act (β j))).mapIso hpol.some)) k0 (algebraMap κ k0)]
    exact hEb _ Xκ w j k0 (algebraMap κ k0)
  have : IsProper Xκ.f := Xκ.bundle.proper
  have hdeg : ∀ (j : Fin r) (k : Type) [Field k] [IsAlgClosed k] (sk : κ →+* k),
      Scheme.Modules.geomFibreH0Finrank Xκ.f (Mj j) k sk = e j := by
    intro j k _ _ sk
    let : Algebra κ k := sk.toAlgebra
    let ι0 : k0 →+* k := (IsAlgClosed.lift (R := κ) (S := k0) (M := k)).toRingHom
    have hι0 : ι0.comp (algebraMap κ k0) = sk := by
      ext x
      change (IsAlgClosed.lift (R := κ) (S := k0) (M := k)) (algebraMap κ k0 x) = sk x
      rw [AlgHom.commutes]
      rfl
    rw [← hι0]
    exact AlgebraicGeometry.Scheme.Modules.geomFibreH0Finrank_comp_eq Xκ.f (Mj j) (hMjinv j) k0 k
      (algebraMap κ k0) ι0
  have hrange := (hU e _ φ Xκ.L gA hgp (WeilModuliU2H0Steps.toWeilAction w)).mpr hdeg
  rw [hi'1] at hrange
  refine Set.mem_iUnion₂.mpr ⟨e, heS, hrange ⟨(default : ↥(Spec (Z.residueField z))), ?_⟩⟩
  change (Z.fromSpecResidueField z ≫ ι) default = ι z
  rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

#print axioms exists_ptZ_of_isClosedImmersion_iff_weilConditions
#print axioms quasiCompact_comp_of_isClosedImmersion_iff_weilConditions

end HodgeLean.Foundations.Library.Families.WeilModuliU3RepresenterSteps

end
