/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: P2M/Sol/S_AlgebraicGeometry_PolarisedAbelianScheme_QMStructure_exists_finite_represents_of_isUnit_two_of_finiteType.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RelativeOrderLocusDefs
public import HodgeLean.Foundations.Library.AlgebraicGeometry.NoetherianDVRCriterion
public import HodgeLean.Foundations.Library.Families.WeilModuliU1
public import HodgeLean.Foundations.Library.Families.WeilModuliU4
public import HodgeLean.Foundations.Library.Families.WeilModuliU5
public import HodgeLean.Foundations.Library.Families.WeilModuliU3RepresenterConj
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry NeronModelInfra
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Program.G34Native.G34RelativeOrderLocusInputsProofs

open G34PaperModuliA2W

local notation "O" => QuadraticAlgebra ℤ (-3) 0
local notation "spec(" f ")" => Spec.map (CommRingCat.ofHom f)

/-- The basis `1, √-3` of `ℤ[√-3]`: every element has unique integer coordinates.
Source: G34 v1.5, §2.1 (TeX line 150); Mathlib `QuadraticAlgebra` (elements
`⟨a, b⟩ = a + b √-3`; checked against Mathlib source). -/
theorem sqrtNegThree_basis (x : O) :
    ∃! c : Fin 2 → ℤ, x = ∑ j, c j • (![1, ⟨0, 1⟩] : Fin 2 → O) j := by
  refine ⟨![x.re, x.im], ?_, ?_⟩
  · ext <;> simp [Fin.sum_univ_two]
  · intro c hc
    funext j
    fin_cases j <;> simp [hc, Fin.sum_univ_two]

/-- A Weil representer transports along an isomorphism of representing schemes
over the base, with the point maps composed with the isomorphism.
Source: G34 v1.5, §2.1 (TeX line 150); FLT at 6e837e75 (2026),
Thm. `QMStructure.exists_finite_represents_of_isUnit_two_of_finiteType`
(the three representability clauses). -/
theorem represents_comp_iso {O' : Type} [CommRing O'] {star' : O' → O'} {sig g d n : ℕ}
    {R : Type} [CommRing R] {X : PolarisedAbelianScheme g d n R} {Z Z' : Scheme.{0}}
    {ζ : Z ⟶ Spec (CommRingCat.of R)} {ζ' : Z' ⟶ Spec (CommRingCat.of R)} (e : Z ≅ Z')
    (he : e.hom ≫ ζ' = ζ)
    {ptZ : ∀ (T : Type) [CommRing T] (φ : R →+* T) (X' : PolarisedAbelianScheme g d n T),
      PolarisedAbelianScheme.IsPullback φ X X' → WeilStructure O' star' sig X' →
        SchemeHomOver (spec(φ)) ζ}
    (hrep : WeilStructure.Represents O' star' sig X ζ ptZ) :
    WeilStructure.Represents O' star' sig X ζ' (fun T _ φ X' hX' w =>
      ⟨(ptZ T φ X' hX' w).1 ≫ e.hom, by rw [Category.assoc, he]; exact (ptZ T φ X' hX' w).2⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T T' _ _ φ φ' ψ hψ X' X'' hX' hX'' w' w'' hw
    change (ptZ T' φ' X'' hX'' w'').1 ≫ e.hom = spec(ψ) ≫ (ptZ T φ X' hX' w').1 ≫ e.hom
    rw [hrep.nat T T' φ φ' ψ hψ X' X'' hX' hX'' w' w'' hw, Category.assoc]
  · intro T _ φ X' hX' z
    obtain ⟨w, hw⟩ := hrep.surj T φ X' hX' ⟨z.1 ≫ e.inv, by
      rw [Category.assoc, ← he, e.inv_hom_id_assoc]
      exact z.2⟩
    refine ⟨w, Subtype.ext ?_⟩
    change (ptZ T φ X' hX' w).1 ≫ e.hom = z.1
    rw [hw]
    exact (Category.assoc _ _ _).trans ((congrArg (z.1 ≫ ·) e.inv_hom_id).trans (Category.comp_id _))
  · intro T _ φ X' hX' w' w'' h
    exact hrep.inj T φ X' hX' w' w'' (Subtype.ext ((cancel_mono e.hom).mp (congrArg Subtype.val h)))

/-- The finite affine Weil representer on a supplied G34 chart.
Source: G34 v1.5, §2.1 (TeX line 150); FLT at 6e837e75 (2026),
Thm. `QMStructure.exists_finite_represents_of_isUnit_two_of_finiteType`. -/
theorem exists_finite_affine_weil_representer_aux {S : Type} [CommRing S] [Algebra ℂ S]
    [Algebra.FiniteType ℂ S] {n : ℕ} (hn : 3 ≤ n)
    (X : PolarisedAbelianScheme 8 (g34N + 1) n S)
    (hTheta : PolarisedAbelianScheme.ThetaTypeLocally g34Delta S X) :
    ∃ (B₀ : Type) (_ : CommRing B₀) (_ : Algebra ℂ B₀) (a : S →ₐ[ℂ] B₀)
      (pt : ∀ (C : Type) [CommRing C] (r : S →+* C) (Y : PolarisedAbelianScheme 8 (g34N + 1) n C),
        PolarisedAbelianScheme.IsPullback r X Y → WeilStructure O star 4 Y →
          SchemeHomOver (spec(r)) (spec(a.toRingHom))),
      a.toRingHom.Finite ∧ WeilStructure.Represents O star 4 X (spec(a.toRingHom)) pt := by
  have hunit (m : ℕ) (hm : m ≠ 0) : IsUnit ((m : ℕ) : S) := by
    simpa only [map_natCast] using
      (IsUnit.mk0 ((m : ℕ) : ℂ) (Nat.cast_ne_zero.mpr hm)).map (algebraMap ℂ S)
  have hnS := hunit n (by omega)
  have h2S : IsUnit (2 : S) := by simpa only [Nat.cast_ofNat] using hunit 2 (by norm_num)
  have h3S : IsUnit (3 : S) := by simpa only [Nat.cast_ofNat] using hunit 3 (by norm_num)
  have hsig (p : ℕ) (hp : p.Prime) (_ : p ≤ 4) : IsUnit ((p : ℕ) : S) := hunit p hp.ne_zero
  -- Step 1 (U1): the scheme of `ℤ[√-3]`-actions on group pullbacks of `X`, with its pieces.
  obtain ⟨E, πE, cl, hE, hEsep, -, hElfp, hEpieces⟩ :=
    weilAction_exists_represents_pieces O ![1, ⟨0, 1⟩] sqrtNegThree_basis S X.f X.L X.comm X.bundle 8
      X.dim_fibre X.pol X.pol_isInvertible X.pol_veryAmple
  -- Step 2: the relative Weil-order locus inside it, a separated quasi-compact representer (at `star` the
  -- conjugation over the Noetherian chart: no positivity input and no finite Rosati test).
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℂ S
  obtain ⟨Z, ζ, ptZ, hsep, hqc, hlfp, hrep⟩ :=
    weilStructure_exists_represents_of_representsWeilActions_conj 4 ![1, ⟨0, 1⟩]
      sqrtNegThree_basis (by norm_num) hn S hnS h2S h3S hsig X E πE cl hE hEsep hElfp hEpieces
  have := hsep
  have := hqc
  have := hlfp
  -- Step 3: universally closed, by the DVR criterion and the U4 extension over a DVR.
  have huc : UniversallyClosed ζ := by
    refine HodgeLean.Foundations.Library.NoetherianDVRCriterion.universallyClosed_of_forall_isDiscreteValuationRing_hasLift
      ζ fun V _ => ?_
    let φ : S →+* V.R := (Spec.preimage V.i₂).hom
    have hφ : spec(φ) = V.i₂ := Spec.map_preimage V.i₂
    have hnO : IsUnit ((n : ℕ) : V.R) := by simpa only [map_natCast] using hnS.map φ
    obtain ⟨XO, hXO⟩ := PolarisedAbelianScheme.exists_isPullback φ X
    obtain ⟨XK, hXK⟩ := PolarisedAbelianScheme.exists_isPullback (algebraMap V.R V.K) XO
    have hXK' : PolarisedAbelianScheme.IsPullback ((algebraMap V.R V.K).comp φ) X XK :=
      HodgeLean.Foundations.Library.Families.WeilModuliU4Proofs.isPullback_comp hXO hXK
    let zK : SchemeHomOver (spec((algebraMap V.R V.K).comp φ)) ζ :=
      ⟨V.i₁, by
        rw [HodgeLean.Foundations.Library.Families.WeilModuliU4Proofs.spec_map_comp, hφ]
        exact V.commSq.w⟩
    obtain ⟨wK, hwK⟩ := hrep.surj V.K _ XK hXK' zK
    obtain ⟨wO, hwO⟩ := weilStructure_exists_isPullback_algebraMap_of_isDiscreteValuationRing
      O star 4 hn V.R V.K hnO XO XK hXK wK
    have hnat := hrep.nat V.R V.K φ _ (algebraMap V.R V.K) rfl XO XK hXO hXK' wO wK hwO
    rw [hwK] at hnat
    exact CommSq.HasLift.mk'
      { l := (ptZ V.R φ XO hXO wO).1
        fac_left := hnat.symm
        fac_right := by rw [(ptZ V.R φ XO hXO wO).2, hφ] }
  -- Step 4 (U5): formally unramified.
  have hfu : FormallyUnramified ζ :=
    weilStructure_formallyUnramified_of_represents O star 4 hn S hnS X Z ζ ptZ hrep
  -- Step 5: proper and locally quasi-finite, hence finite (Zariski's main theorem).
  have := huc
  have := hfu
  have hlft : LocallyOfFiniteType ζ := inferInstance
  have : IsProper ζ := {}
  have : LocallyQuasiFinite ζ := by
    rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
    intro U V e
    have h1 := (HasRingHomProperty.iff_appLE (P := @LocallyOfFiniteType)).mp hlft U V e
    have h2 := (HasRingHomProperty.iff_appLE (P := @FormallyUnramified)).mp hfu U V e
    algebraize [(ζ.appLE U V e).hom]
    rw [show (ζ.appLE (↑U) (↑V) e).hom = algebraMap _ _ from rfl, RingHom.quasiFinite_algebraMap]
    infer_instance
  have : IsFinite ζ := IsFinite.of_isProper_of_locallyQuasiFinite ζ
  -- Step 6: a finite scheme over the affine chart is affine; transport to `Spec Γ(Z, ⊤)`.
  have : IsAffine Z := isAffine_of_isAffineHom ζ
  obtain ⟨r, hr⟩ := Spec.map_surjective (Z.isoSpec.inv ≫ ζ)
  letI : Algebra ℂ Γ(Z, ⊤) := (r.hom.comp (algebraMap ℂ S)).toAlgebra
  let a : S →ₐ[ℂ] Γ(Z, ⊤) := { r.hom with commutes' := fun _ => rfl }
  have he : Z.isoSpec.hom ≫ spec(a.toRingHom) = ζ := by
    change Z.isoSpec.hom ≫ Spec.map r = ζ
    rw [hr, Iso.hom_inv_id_assoc]
  have hfin : a.toRingHom.Finite := by
    have : IsFinite (Spec.map r) := by
      rw [hr]
      infer_instance
    exact (IsFinite.SpecMap_iff r).mp this
  exact ⟨Γ(Z, ⊤), inferInstance, inferInstance, a, _, hfin, represents_comp_iso Z.isoSpec he hrep⟩

#print axioms exists_finite_affine_weil_representer_aux
end HodgeLean.Foundations.Program.G34Native.G34RelativeOrderLocusInputsProofs
