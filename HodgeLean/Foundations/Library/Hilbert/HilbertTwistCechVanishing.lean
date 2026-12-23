module
-- shake: keep-all

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveFibreHSuccVanishing
public import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationChecks

/-! # Step 2 of the uniform Hilbert degree from unit 4

Implication from residue-fibre vanishing to total vanishing for the twisted Hilbert
sheaves: for a closed subscheme `J` of `ℙⁿ_T`, flat over an affine locally Noetherian test
base `T`, vanishing of positive Čech cohomology of the fibre kernel `kernel qy` and of the
fibre restriction `Fy` over `Spec κ(y)` at every point `y`, on every cover, implies vanishing
of positive Čech cohomology of `kernel q` and of `F = i_* i^* pr₁^* 𝒪(d)` on every cover of
`ℙⁿ_T`, over `Γ(T, ⊤)`.

`hilbertTwistCech_vanishing_from_fibres` has the statement of step 2 of
`uniformHilbertTwistKernelDegree`, copied binder for binder, under a new name.
Its body is assembled: unit 1 (`hilbertFamily_projective_noetherian`,
`hilbertTwistRestriction_flatSections`, `hilbertTwistKernel_flatSections`) supplies the
hypotheses of unit 4, unit 2 (`hilbertFibre_specResidueField_iso`,
`hilbertTwistRestriction_residue_iso`, `hilbertTwistKernel_residue_iso`) identifies the
consumer's fibres with the fibres over `Spec κ(𝔭)`, `cech_HSucc_subsingleton_of_pullback_iso`
moves the fibre vanishing across that identification, and
`projective_flat_HSucc_zero_of_fibres` concludes. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- Step 2 of the uniform degree, from unit 4: vanishing of positive Čech cohomology on the
total space of a flat family from its vanishing on every residue fibre.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. III Thm. 12.11 and
Prop. 8.5 (cohomology over an affine base); Mumford, Abelian Varieties, Tata Inst. Fund. Res.
Stud. Math. 5, Oxford Univ. Press, 2nd ed. 1974, §5, Corollary 3; Nitsure, Construction of
Hilbert and Quot Schemes, arXiv:math/0504590v1, §5, paragraph "Use of m-Regularity",
statement (*). -/
theorem hilbertTwistCech_vanishing_from_fibres (n d : ℕ)
    (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (hflat : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom))
    (hfib : ∀ y : T.left,
      let Ty := Over.mk (T.left.fromSpecResidueField y ≫ T.hom)
      let fy : Ty ⟶ T := Over.homMk (T.left.fromSpecResidueField y) rfl
      let Jy := J.comap (productMap (degreeProjectiveSpace n) fy)
      let py := pullback.snd (degreeProjectiveSpace n).hom Ty.hom
      let qy := hilbertTwistRestriction Jy (projectiveDegreeTwist n d)
      let Fy := (Scheme.Modules.pushforward Jy.subschemeι).obj
        ((Scheme.Modules.pullback Jy.subschemeι).obj
          ((Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom Ty.hom)).obj
            (projectiveDegreeTwist n d)))
      ∀ (K : (pullback (degreeProjectiveSpace n).hom Ty.hom).OrderedAffineCover) (i : ℕ),
        Subsingleton ((toOModulePresheaf (R := T.left.residueField y) py (kernel qy)).HSucc K i) ∧
        Subsingleton ((toOModulePresheaf (R := T.left.residueField y) py Fy).HSucc K i)) :
    let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
    let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
    ∀ (K : (pullback (degreeProjectiveSpace n).hom T.hom).OrderedAffineCover) (i : ℕ),
      Subsingleton ((toOModulePresheaf (p ≫ T.left.isoSpec.hom) (kernel q)).HSucc K i) ∧
      Subsingleton ((toOModulePresheaf (p ≫ T.left.isoSpec.hom)
        ((Scheme.Modules.pushforward J.subschemeι).obj
          ((Scheme.Modules.pullback J.subschemeι).obj
            ((Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
              (projectiveDegreeTwist n d))))).HSucc K i) := by
  intro p q K i
  obtain ⟨hR, hproj⟩ := hilbertFamily_projective_noetherian n T
  obtain ⟨-, ⟨hFq, hFf, hFflat⟩⟩ := hilbertTwistRestriction_flatSections n d T J hflat
  obtain ⟨hGq, hGf, hGflat⟩ := hilbertTwistKernel_flatSections n d T J hflat
  haveI := hR
  haveI := hproj
  have hpt : ∀ 𝔭 : PrimeSpectrum Γ(T.left, ⊤), T.left.isoSpec.hom (T.left.isoSpec.inv 𝔭) = 𝔭 := by
    intro 𝔭
    first
    | (change (T.left.isoSpec.inv ≫ T.left.isoSpec.hom) 𝔭 = 𝔭; rw [Iso.inv_hom_id]; rfl)
    | (simp only [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc, Iso.inv_hom_id]; rfl)
    | (simp; done)
  have hG : ∀ (𝔭 : PrimeSpectrum Γ(T.left, ⊤))
      (K' : (pullback (p ≫ T.left.isoSpec.hom)
        (Scheme.TwoAffineOpenCover.specMap Γ(T.left, ⊤) 𝔭.asIdeal.ResidueField)).OrderedAffineCover)
      (j : ℕ), Subsingleton ((toOModulePresheaf
        (pullback.snd (p ≫ T.left.isoSpec.hom)
          (Scheme.TwoAffineOpenCover.specMap Γ(T.left, ⊤) 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback (pullback.fst (p ≫ T.left.isoSpec.hom)
          (Scheme.TwoAffineOpenCover.specMap Γ(T.left, ⊤) 𝔭.asIdeal.ResidueField))).obj
            (kernel q))).HSucc K' j) := by
    intro 𝔭 K' j
    obtain ⟨-, e, h₁, -⟩ := hilbertFibre_specResidueField_iso n T (T.left.isoSpec.inv 𝔭) 𝔭 (hpt 𝔭)
    obtain ⟨ι⟩ := hilbertTwistKernel_residue_iso n d T J hflat (T.left.isoSpec.inv 𝔭)
    exact cech_HSucc_subsingleton_of_pullback_iso
      (B := T.left.residueField (T.left.isoSpec.inv 𝔭)) _ _ e _ _
      ((Scheme.Modules.pullbackComp e.hom (pullback.fst (p ≫ T.left.isoSpec.hom)
        (Scheme.TwoAffineOpenCover.specMap Γ(T.left, ⊤) 𝔭.asIdeal.ResidueField))).app (kernel q) ≪≫
        (Scheme.Modules.pullbackCongr h₁).app (kernel q) ≪≫ ι) K' j
      ((hfib (T.left.isoSpec.inv 𝔭) (K'.affinePullback e.hom) j).1)
  have hF : ∀ (𝔭 : PrimeSpectrum Γ(T.left, ⊤))
      (K' : (pullback (p ≫ T.left.isoSpec.hom)
        (Scheme.TwoAffineOpenCover.specMap Γ(T.left, ⊤) 𝔭.asIdeal.ResidueField)).OrderedAffineCover)
      (j : ℕ), Subsingleton ((toOModulePresheaf
        (pullback.snd (p ≫ T.left.isoSpec.hom)
          (Scheme.TwoAffineOpenCover.specMap Γ(T.left, ⊤) 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback (pullback.fst (p ≫ T.left.isoSpec.hom)
          (Scheme.TwoAffineOpenCover.specMap Γ(T.left, ⊤) 𝔭.asIdeal.ResidueField))).obj
            ((Scheme.Modules.pushforward J.subschemeι).obj
              ((Scheme.Modules.pullback J.subschemeι).obj
                ((Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
                  (projectiveDegreeTwist n d)))))).HSucc K' j) := by
    intro 𝔭 K' j
    obtain ⟨-, e, h₁, -⟩ := hilbertFibre_specResidueField_iso n T (T.left.isoSpec.inv 𝔭) 𝔭 (hpt 𝔭)
    obtain ⟨-, ι, -⟩ := hilbertTwistRestriction_residue_iso n d T J hflat (T.left.isoSpec.inv 𝔭)
    exact cech_HSucc_subsingleton_of_pullback_iso
      (B := T.left.residueField (T.left.isoSpec.inv 𝔭)) _ _ e _ _
      ((Scheme.Modules.pullbackComp e.hom (pullback.fst (p ≫ T.left.isoSpec.hom)
        (Scheme.TwoAffineOpenCover.specMap Γ(T.left, ⊤) 𝔭.asIdeal.ResidueField))).app _ ≪≫
        (Scheme.Modules.pullbackCongr h₁).app _ ≪≫ ι) K' j
      ((hfib (T.left.isoSpec.inv 𝔭) (K'.affinePullback e.hom) j).2)
  haveI := hGq
  haveI := hGf
  refine ⟨projective_flat_HSucc_zero_of_fibres (R := Γ(T.left, ⊤)) (p ≫ T.left.isoSpec.hom)
    (kernel q) hGflat hG K i, ?_⟩
  haveI := hFq
  haveI := hFf
  exact projective_flat_HSucc_zero_of_fibres (R := Γ(T.left, ⊤)) (p ≫ T.left.isoSpec.hom)
    _ hFflat hF K i

end HodgeLean.Foundations.Library.Hilbert
