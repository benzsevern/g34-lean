module

public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothPolarisationArtinianDefs
public import HodgeLean.Foundations.Library.Families.FlatComplexArtinianLift
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_isPullback
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_relativeGroupLaw_pullbackSnd_specMap_and_closedImmersionBySections
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_cechFinrank_ofModules_pullback_eq_of_isIso
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_cechFinite_ofModules_of_locallyTrivial
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_nonempty_cechEquiv_ofModules_of_iso
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_exists_cochain_baseChange_equiv_of_locallyTrivial
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_flat_cochain_ofModules_of_locallyTrivial
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_d_comp_d

/-! # A2-W, S1-C4a bridge B2: vanishing over an Artinian local base from the closed fibres (body)

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150 (ℳ smooth), through S1-D2p.

- `subsingleton_HSucc_iff`: `Ȟ^{i+1}` vanishes iff every `(i+1)`-cocycle is a coboundary.
- `closedFibre_baseChange_subsingleton_HSucc`: the closed-fibre hypothesis of B2 gives the vanishing for the base
  change of `X` along `T → κ(T)` with the pulled-back polarization, on every cover (through one pullback `X₀` of FLT
  `exists_isPullback`, the comparison isomorphism `X₀.A ≅ X.A ×_T κ(T)`, and FLT's equality of Čech ranks along an
  isomorphism).
- `polarisation_HSucc_subsingleton_artinian_target_holds` (B2, body): the Čech complex of the polarization on a cover
  of `X` is a complex of flat `T`-modules (FLT `flat_cochain_ofModules_of_locallyTrivial`) whose base change to
  `κ(T)` is the Čech complex of the closed fibre on the base-changed cover (FLT
  `exists_cochain_baseChange_equiv_of_locallyTrivial`); the `𝔪`-adic filtration step
  (`FlatComplexArtinianLift.ker_le_range_of_residueField`) lifts the vanishing from `κ(T)` to `T`.
Claimed: the target itself, for all `g d n`, every Artinian local `T`, every cover and every degree `i + 1 ≥ 1`. Not
claimed: anything in degree 0, or bases that are not Artinian local.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmoothPolarisationArtinianBody

universe u

/-- The ordered-Čech group `Ȟ^{i+1}` vanishes iff every `(i+1)`-cocycle is a coboundary. Source: Hartshorne,
*Algebraic Geometry* (1977), §III.4 (Čech cohomology as the cohomology of the Čech complex, citation not checked
against the text). -/
theorem subsingleton_HSucc_iff {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
    (F : OModulePresheaf π) (K : V.OrderedAffineCover) (i : ℕ) :
    Subsingleton (F.HSucc K i) ↔ LinearMap.ker (F.d K (i + 1)) ≤ LinearMap.range (F.d K i) := by
  unfold OModulePresheaf.HSucc
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]

/-- The closed-fibre hypothesis of B2 gives the vanishing of `Ȟ^{j+1}` for the base change of `X` along
`T → κ(T)`, with the pulled-back polarization, on every ordered affine cover.
Source: FLT port at 6e837e75, `AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback` and
`AlgebraicGeometry.OModulePresheaf.cechFinrank_ofModules_pullback_eq_of_isIso`. -/
theorem closedFibre_baseChange_subsingleton_HSucc {g d n : ℕ} (T : Type) [CommRing T] [IsLocalRing T]
    (X : PolarisedAbelianScheme g d n T)
    (hfib : ∀ (X₀ : PolarisedAbelianScheme g d n (IsLocalRing.ResidueField T)),
      PolarisedAbelianScheme.IsPullback (IsLocalRing.residue T) X X₀ →
      ∀ (𝒰₀ : X₀.A.OrderedAffineCover) (i : ℕ),
        Subsingleton ((OModulePresheaf.ofModules X₀.f X₀.pol).HSucc 𝒰₀ i))
    (𝒲 : (Limits.pullback X.f
      (Scheme.TwoAffineOpenCover.specMap T (IsLocalRing.ResidueField T))).OrderedAffineCover) (j : ℕ) :
    Subsingleton ((OModulePresheaf.ofModules
      (Limits.pullback.snd X.f (Scheme.TwoAffineOpenCover.specMap T (IsLocalRing.ResidueField T)))
      ((Scheme.Modules.pullback (Limits.pullback.fst X.f
        (Scheme.TwoAffineOpenCover.specMap T (IsLocalRing.ResidueField T)))).obj X.pol)).HSucc 𝒲 j) := by
  obtain ⟨X₀, hX₀⟩ := PolarisedAbelianScheme.exists_isPullback (IsLocalRing.residue T) X
  obtain ⟨gA, hg, -, -, ⟨e₀⟩⟩ := id hX₀
  have hg' : CategoryTheory.IsPullback gA X₀.f X.f
      (Scheme.TwoAffineOpenCover.specMap T (IsLocalRing.ResidueField T)) := hg
  obtain ⟨LK, hAK, hinvK, -⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_relativeGroupLaw_pullbackSnd_specMap_and_closedImmersionBySections
      X.L X.bundle X.pol X.pol_isInvertible X.pol_veryAmple (IsLocalRing.ResidueField T)
  have : IsProper (Limits.pullback.snd X.f
      (Scheme.TwoAffineOpenCover.specMap T (IsLocalRing.ResidueField T))) := hAK.proper
  have hfin := OModulePresheaf.cechFinite_ofModules_of_locallyTrivial
    (Limits.pullback.snd X.f (Scheme.TwoAffineOpenCover.specMap T (IsLocalRing.ResidueField T)))
    _ hinvK.exists_trivialization 𝒲
  have := hfin.2 j
  have hrk := OModulePresheaf.cechFinrank_ofModules_pullback_eq_of_isIso
    (Limits.pullback.snd X.f (Scheme.TwoAffineOpenCover.specMap T (IsLocalRing.ResidueField T)))
    hg'.isoPullback.hom _ hinvK (𝒲.comap hg'.isoPullback.hom) 𝒲 (j + 1)
  rw [OModulePresheaf.cechFinrank_succ, OModulePresheaf.cechFinrank_succ] at hrk
  have e : (Scheme.Modules.pullback hg'.isoPullback.hom).obj ((Scheme.Modules.pullback (Limits.pullback.fst X.f
      (Scheme.TwoAffineOpenCover.specMap T (IsLocalRing.ResidueField T)))).obj X.pol) ≅ X₀.pol :=
    (Scheme.Modules.pullbackComp (f := hg'.isoPullback.hom) (g := Limits.pullback.fst X.f
      (Scheme.TwoAffineOpenCover.specMap T (IsLocalRing.ResidueField T)))).app X.pol ≪≫
      (Scheme.Modules.pullbackCongr hg'.isoPullback_hom_fst).app X.pol ≪≫ e₀
  obtain ⟨-, hS, -⟩ := OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso
    (hg'.isoPullback.hom ≫ Limits.pullback.snd X.f
      (Scheme.TwoAffineOpenCover.specMap T (IsLocalRing.ResidueField T))) e (𝒲.comap hg'.isoPullback.hom)
  obtain ⟨E⟩ := hS j
  have h0 : ∀ π : X₀.A ⟶ Spec (CommRingCat.of (IsLocalRing.ResidueField T)), π = X₀.f →
      Subsingleton ((OModulePresheaf.ofModules π X₀.pol).HSucc (𝒲.comap hg'.isoPullback.hom) j) := by
    rintro π rfl
    exact hfib X₀ hX₀ _ j
  have := h0 _ hg'.isoPullback_hom_snd
  have := E.toEquiv.subsingleton
  rw [Module.finrank_zero_of_subsingleton] at hrk
  exact Module.finrank_zero_iff.mp hrk.symm

end HodgeLean.Foundations.Library.Families.ThetaModuliSmoothPolarisationArtinianBody

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

/-- **S1-C4a bridge B2 (body).** Over an Artinian local ring, the higher Čech cohomology of the polarization vanishes
once it vanishes on every closed fibre.
Source: Hartshorne, *Algebraic Geometry* (1977), §III.12, Thm. 12.11 (cohomology and base change; the `𝔪`-adic
filtration step, citation not checked against the text); FLT port at 6e837e75,
`AlgebraicGeometry.OModulePresheaf.flat_cochain_ofModules_of_locallyTrivial`,
`AlgebraicGeometry.OModulePresheaf.exists_cochain_baseChange_equiv_of_locallyTrivial` and
`AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback`. -/
theorem polarisation_HSucc_subsingleton_artinian_target_holds : polarisation_HSucc_subsingleton_artinian_target := by
  intro g d n T _ _ _ X hfib 𝒰 i
  have : IsProper X.f := X.bundle.proper
  have : Smooth X.f := X.bundle.smooth
  have htriv := fun x => X.pol_isInvertible.exists_trivialization x
  obtain ⟨E, hE, -⟩ := OModulePresheaf.exists_cochain_baseChange_equiv_of_locallyTrivial X.f 𝒰 X.pol htriv
    (IsLocalRing.ResidueField T)
  have := OModulePresheaf.flat_cochain_ofModules_of_locallyTrivial X.f X.pol htriv 𝒰 (i + 1 + 1)
  have hcan := (ThetaModuliSmoothPolarisationArtinianBody.subsingleton_HSucc_iff _ _ i).mp
    (ThetaModuliSmoothPolarisationArtinianBody.closedFibre_baseChange_subsingleton_HSucc T X hfib
      (𝒰.baseChange X.f (IsLocalRing.ResidueField T)) i)
  refine (ThetaModuliSmoothPolarisationArtinianBody.subsingleton_HSucc_iff _ _ i).mpr
    (FlatComplexArtinianLift.ker_le_range_of_residueField _ _
      (HodgeLean.Ported.FLT.AlgebraicGeometry.OModulePresheaf.d_comp_d (OModulePresheaf.ofModules X.f X.pol) 𝒰 i)
      ?_)
  intro y hy
  rw [LinearMap.mem_ker] at hy
  have h1 := LinearMap.congr_fun (hE (i + 1)) y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hy, map_zero] at h1
  obtain ⟨z, hz⟩ := hcan (show E (i + 1) y ∈ LinearMap.ker _ from LinearMap.mem_ker.mpr (by rw [← h1]))
  refine ⟨(E i).symm z, (E (i + 1)).injective ?_⟩
  have h2 := LinearMap.congr_fun (hE i) ((E i).symm z)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h2
  rw [h2, hz]

end HodgeLean.Foundations.Library.Families.ThetaModuliSmooth
