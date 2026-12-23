module
-- shake: keep-all

public import HodgeLean.Foundations.Library.BaseChange.ResidueFibreGeneration
public import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationChecks

/-! # Step 4 of the uniform Hilbert degree from unit 6

Implication from residue-fibre data to relative generation of the twisted kernel: for a closed
subscheme `J` of `ℙⁿ_T`, flat over an affine locally Noetherian test base `T`, surjectivity of
the fibre counit `py^* py_* (kernel qy) → kernel qy` and vanishing of the positive Čech
cohomology of `kernel qy` over `Spec κ(y)` on every cover, at every point `y`, imply that the
counit `p^* p_* G → G` of the kernel `G = kernel q` is an epimorphism.

`hilbertTwistKernel_counit_epi_from_fibres` has the statement of step 4 of
`uniformHilbertTwistKernelDegree`, copied binder for binder, under a new name.
Its body is assembled: unit 1 (`hilbertFamily_projective_noetherian`,
`hilbertTwistKernel_flatSections`) supplies the hypotheses of unit 6, the consumer's own fibres
(`productMap_isPullback`) with unit 2c (`hilbertTwistKernel_residue_iso`) are the family of
fibres, `pushforwardBaseChangeMap_residue_isIso_of_fibre_H1` gives base change at every residue
point, the fibre counit is moved along unit 2c by naturality, and
`pullback_counit_epi_of_baseChange_epi` with `epi_of_residueFibre_pullback_epi` conclude; the
quasicoherence of `p^* p_* G` that the last one takes comes from unit 5
(`pushforward_isQuasicoherent_of_qcqs`) and `pullback_isQuasicoherent`. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap productMap_isPullback)

namespace HodgeLean.Foundations.Library.Hilbert

/-- Step 4 of the uniform degree, from unit 6: relative generation of the twisted kernel from its
generation and cohomology vanishing on every residue fibre.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1, §5, paragraph
"Use of m-Regularity", statement (*) (surjectivity of `π_T^* π_T* G(r) → G(r)` for the kernel
`G`), from §3, Theorem 3.7 and Nakayama's lemma; Hartshorne, Algebraic Geometry, GTM 52,
Springer 1977, Ch. III Thm. 12.11; Huybrechts-Lehn, The Geometry of Moduli Spaces of Sheaves,
Vieweg 1997, proof of Lemma 4.3.1 (checked against source). -/
theorem hilbertTwistKernel_counit_epi_from_fibres (n d : ℕ)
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
      Epi ((Scheme.Modules.pullbackPushforwardAdjunction py).counit.app (kernel qy)) ∧
      ∀ (K : (pullback (degreeProjectiveSpace n).hom Ty.hom).OrderedAffineCover) (i : ℕ),
        Subsingleton ((toOModulePresheaf (R := T.left.residueField y) py (kernel qy)).HSucc K i)) :
    let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
    let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)) := by
  intro p q
  obtain ⟨hR, hproj⟩ := hilbertFamily_projective_noetherian n T
  obtain ⟨hGq, hGf, hGflat⟩ := hilbertTwistKernel_flatSections n d T J hflat
  haveI := hR
  haveI := hproj
  haveI := hGq
  haveI := hGf
  -- the consumer's fibres: `Xf y = ℙⁿ ×_ℂ Spec κ(y)`, `gf y = py`, `af y = productMap fy`
  let fy : ∀ y : T.left, Over.mk (T.left.fromSpecResidueField y ≫ T.hom) ⟶ T :=
    fun y => Over.homMk (T.left.fromSpecResidueField y) rfl
  let Xf : T.left → Scheme.{0} := fun y =>
    pullback (degreeProjectiveSpace n).hom (Over.mk (T.left.fromSpecResidueField y ≫ T.hom)).hom
  let gf : ∀ y, Xf y ⟶ Spec (T.left.residueField y) := fun y =>
    pullback.snd (degreeProjectiveSpace n).hom (Over.mk (T.left.fromSpecResidueField y ≫ T.hom)).hom
  let af : ∀ y, Xf y ⟶ pullback (degreeProjectiveSpace n).hom T.hom := fun y =>
    productMap (degreeProjectiveSpace n) (fy y)
  have sq : ∀ y, IsPullback (af y) (gf y) p (T.left.fromSpecResidueField y) :=
    fun y => productMap_isPullback (degreeProjectiveSpace n) (fy y)
  let Mf : ∀ y, (Xf y).Modules := fun y =>
    kernel (hilbertTwistRestriction (J.comap (productMap (degreeProjectiveSpace n) (fy y)))
      (projectiveDegreeTwist n d))
  have φ : ∀ y, Nonempty ((Scheme.Modules.pullback (af y)).obj (kernel q) ≅ Mf y) :=
    fun y => hilbertTwistKernel_residue_iso n d T J hflat y
  have hβ := pushforwardBaseChangeMap_residue_isIso_of_fibre_H1 (S := T.left) p (kernel q)
    hGflat Xf gf af sq Mf φ (fun y K => (hfib y).2 K 0)
  have key : ∀ y, Epi ((Scheme.Modules.pullback (af y)).map
      ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q))) := by
    intro y
    obtain ⟨e⟩ := φ y
    -- move the fibre counit from `Mf y` to `(af y)^* G` along `e`
    have hε : Epi ((Scheme.Modules.pullbackPushforwardAdjunction (gf y)).counit.app
        ((Scheme.Modules.pullback (af y)).obj (kernel q))) := by
      haveI : Epi ((Scheme.Modules.pullbackPushforwardAdjunction (gf y)).counit.app (Mf y)) :=
        (hfib y).1
      have hn := (Scheme.Modules.pullbackPushforwardAdjunction (gf y)).counit.naturality e.inv
      simp only [Functor.id_map, Functor.comp_map] at hn
      haveI : Epi ((Scheme.Modules.pullbackPushforwardAdjunction (gf y)).counit.app (Mf y) ≫
          e.inv) := epi_comp _ _
      exact epi_of_epi_fac hn
    haveI := hβ y
    exact pullback_counit_epi_of_baseChange_epi p (gf y) (af y) (T.left.fromSpecResidueField y)
      (sq y).w.symm (kernel q) inferInstance hε
  -- `M = p^* p_* G` is quasicoherent: `p` is projective, hence qcqs (unit 5), and pullbacks of
  -- quasicoherent modules are quasicoherent
  haveI : IsProjective (degreeProjectiveSpace n).hom :=
    HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
  haveI : IsProjective p :=
    HodgeLean.Foundations.Library.BaseChange.projective_pullback_snd _ _
  haveI : IsProper p := IsProjective.isProper
  have hPq : ((Scheme.Modules.pushforward p).obj (kernel q)).IsQuasicoherent :=
    @pushforward_isQuasicoherent_of_qcqs _ _ p _ _ (kernel q) hGq
  have hMq : ((Scheme.Modules.pullback p).obj
      ((Scheme.Modules.pushforward p).obj (kernel q))).IsQuasicoherent :=
    @HilbertFibreIdentificationProofs.pullback_isQuasicoherent _ _ p _ hPq
  exact @epi_of_residueFibre_pullback_epi T.left _ p _ (kernel q) hMq hGq hGf
    ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)) Xf gf af sq key

#print axioms hilbertTwistKernel_counit_epi_from_fibres

end HodgeLean.Foundations.Library.Hilbert
