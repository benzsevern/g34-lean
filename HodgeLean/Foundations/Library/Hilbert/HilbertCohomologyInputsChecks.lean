module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputs
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs
public import HodgeLean.Foundations.Library.BaseChange.PullbackCoverFiniteModel
public import HodgeLean.Foundations.Library.BaseChange.ProjectivePullbackSnd
public import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective
import all HodgeLean.Foundations.Library.Hilbert.ProjectiveDegreeQuotientGenerationProofs

/-! # The Grothendieck-complex hypotheses for the twisted Hilbert sheaves

The three statements of `HilbertCohomologyInputs` applied to a complex Hilbert family: projective
space `ℙⁿ_T` over an affine locally Noetherian test base `T`, a closed subscheme `J` flat over `T`,
the twist `M = pr₁^* 𝒪(d)`, the restriction `F = i_* i^* M` and the kernel `G = ker (M ⟶ F)` of the
twisted restriction. These are the sheaves `F` and `G` of `uniformHilbertTwistKernelDegree` (steps
2-4). The final examples feed them to the finite projective Čech model on the base, which is the
input of the fibre identification, and record that the flatness hypothesis fails for a non-flat
closed subscheme.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Curves.Picard.Families (Product)

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] Scheme.TwoAffineOpenCover.isAffineHom_fst

namespace HilbertCohomologyInputsChecks

/-- The twisted restriction of a complex Hilbert family is an epimorphism.
Source: Hartshorne, Algebraic Geometry, II.5.9 and II.5.6 (the restriction
`M ⟶ i_* i^* M` to a closed subscheme is surjective). -/
theorem twistRestriction_epi {n d : ℕ} {T : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData) :
    Epi (hilbertTwistRestriction J (projectiveDegreeTwist n d)) :=
  twist_restriction_epi J

end HilbertCohomologyInputsChecks

/-- Unit 1a: the Hilbert family over an affine locally Noetherian test base is
projective over the spectrum of the Noetherian ring of global sections of the
base.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1,
§3, setup of Theorem 3.7 (`π` proper there; projective here, as main's finite
projective Čech model needs); Hartshorne, Algebraic Geometry, GTM 52 (1977), II.3.2,
II §4 and Exercise II.4.9; Stacks Project, Tag 01T6. -/
theorem hilbertFamily_projective_noetherian (n : ℕ) (T : Over (Spec ↧ℂ)) [IsAffine T.left]
    [IsLocallyNoetherian T.left] :
    IsNoetherianRing Γ(T.left, ⊤) ∧
      IsProjective (pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom) := by
  haveI : IsProjective (degreeProjectiveSpace n).hom :=
    HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
  haveI : IsProjective (pullback.snd (degreeProjectiveSpace n).hom T.hom) :=
    HodgeLean.Foundations.Library.BaseChange.projective_pullback_snd _ _
  exact affineNoetherianBase_projective _

/-- Unit 1b: the twist `M = pr₁^* 𝒪(d)` and the restriction `F = i_* i^* M`
to a subscheme flat over the test base are quasicoherent, of finite type, and
have flat sections over `Γ(T, ⊤)` on every affine open.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1,
§3, Theorem 3.7 (hypothesis: `F` coherent and flat over `S`); Hartshorne,
Algebraic Geometry, II.5.8(c) and II.6; main's
`Line.flat_affine_sections_over_base`; Stacks Project, Tag 01U2. -/
theorem hilbertTwistRestriction_flatSections (n d : ℕ) (T : Over (Spec ↧ℂ))
    [IsAffine T.left] (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (hflat : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom)) :
    let f := pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom
    let M := (Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
      (projectiveDegreeTwist n d)
    let F := (Scheme.Modules.pushforward J.subschemeι).obj
      ((Scheme.Modules.pullback J.subschemeι).obj M)
    (M.IsQuasicoherent ∧ M.IsFiniteType ∧
      ∀ U : (pullback (degreeProjectiveSpace n).hom T.hom).Opens, IsAffineOpen U →
        Module.Flat Γ(T.left, ⊤) (sectionModuleOverBase f M U)) ∧
    (F.IsQuasicoherent ∧ F.IsFiniteType ∧
      ∀ U : (pullback (degreeProjectiveSpace n).hom T.hom).Opens, IsAffineOpen U →
        Module.Flat Γ(T.left, ⊤) (sectionModuleOverBase f F U)) := by
  haveI : Flat (pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom) :=
    inferInstance
  have hi : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom ≫
      T.left.isoSpec.hom) := by
    rw [← Category.assoc]
    haveI := hflat
    infer_instance
  exact invertibleTwist_flatSections (R := Γ(T.left, ⊤))
    (pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom)
    (pullback.fst (degreeProjectiveSpace n).hom T.hom)
    (ProjSpace.isInvertible_twistingSheaf ℂ n) d J.subschemeι hi

/-- Unit 1c: the kernel `G` of the twisted restriction of a Hilbert family
flat over an affine locally Noetherian test base is quasicoherent, of finite
type, and has flat sections over `Γ(T, ⊤)` on every affine open.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1,
§5, paragraph "Use of m-Regularity" (`G` coherent and flat over `S`); Hartshorne,
Algebraic Geometry, II.5.7 and II.5.6; Atiyah-Macdonald, Introduction to
Commutative Algebra, Exercise 2.25. -/
theorem hilbertTwistKernel_flatSections (n d : ℕ) (T : Over (Spec ↧ℂ))
    [IsAffine T.left] [IsLocallyNoetherian T.left]
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (hflat : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom)) :
    let f := pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom
    let G := kernel (hilbertTwistRestriction J (projectiveDegreeTwist n d))
    G.IsQuasicoherent ∧ G.IsFiniteType ∧
      ∀ U : (pullback (degreeProjectiveSpace n).hom T.hom).Opens, IsAffineOpen U →
        Module.Flat Γ(T.left, ⊤) (sectionModuleOverBase f G U) := by
  obtain ⟨⟨hMq, hMf, hMflat⟩, ⟨hFq, -, hFflat⟩⟩ :=
    hilbertTwistRestriction_flatSections n d T J hflat
  haveI : IsProjective (degreeProjectiveSpace n).hom :=
    HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
  haveI : LocallyOfFiniteType (degreeProjectiveSpace n).hom := inferInstance
  haveI : IsLocallyNoetherian (pullback (degreeProjectiveSpace n).hom T.hom) := inferInstance
  exact @kernel_flatSections_of_epi Γ(T.left, ⊤) _ _ _
    (pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom) _ _ hMq hMf hFq
    (hilbertTwistRestriction J (projectiveDegreeTwist n d))
    (HilbertCohomologyInputsChecks.twistRestriction_epi (d := d) J) hMflat hFflat

/-- Plan item 1c, surjectivity part: the twisted restriction `q : M ⟶ F` of a
Hilbert family is surjective on the sections of every affine open.
Source: Hartshorne, Algebraic Geometry, II.5.6 (on an affine open, an
epimorphism of quasicoherent sheaves is surjective on sections); main's
`Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen`. -/
theorem hilbertTwistRestriction_app_surjective (n d : ℕ) (T : Over (Spec ↧ℂ))
    [IsAffine T.left] (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (hflat : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom))
    (U : (pullback (degreeProjectiveSpace n).hom T.hom).Opens) (hU : IsAffineOpen U) :
    Function.Surjective
      (Scheme.Modules.Hom.app (hilbertTwistRestriction J (projectiveDegreeTwist n d)) U) := by
  obtain ⟨⟨hMq, -, -⟩, ⟨hFq, -, -⟩⟩ := hilbertTwistRestriction_flatSections n d T J hflat
  exact @Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen _ _ _ hMq hFq
    (hilbertTwistRestriction J (projectiveDegreeTwist n d))
    (HilbertCohomologyInputsChecks.twistRestriction_epi (d := d) J) U hU

/-- Non-vacuity of the consumer's `hflat` binder on the actual family: the
closed subscheme `J = ⊥` (the whole of `ℙⁿ_T`, so `F = M` is nonzero) is flat
over every test base. -/
theorem hilbertFamily_bot_flat (n : ℕ) (T : Over (Spec ↧ℂ)) :
    Flat ((⊥ : (Product (degreeProjectiveSpace n) T).IdealSheafData).subschemeι ≫
      pullback.snd (degreeProjectiveSpace n).hom T.hom) := by
  haveI : Flat (pullback.snd (degreeProjectiveSpace n).hom T.hom) := inferInstance
  infer_instance

example (n : ℕ) (T : Over (Spec ↧ℂ)) :
    Flat ((⊥ : (Product (degreeProjectiveSpace n) T).IdealSheafData).subschemeι ≫
      pullback.snd (degreeProjectiveSpace n).hom T.hom) :=
  hilbertFamily_bot_flat n T

/-- Application toward unit 2: the kernel `G` of a Hilbert family flat over an
affine locally Noetherian test base has one finite projective complex over
`Γ(T, ⊤)` computing the Čech cohomology of every base change of `G`, on the
pulled-back cover; at the residue fields this is the fibre side of unit 2. -/
example (n d : ℕ) (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (hflat : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom)) :
    let f := pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom
    let G := kernel (hilbertTwistRestriction J (projectiveDegreeTwist n d))
    ∃ (K : (pullback (degreeProjectiveSpace n).hom T.hom).OrderedAffineCover)
      (P : ℕ → ModuleCat.{0} Γ(T.left, ⊤)) (e : ∀ i, P i →ₗ[Γ(T.left, ⊤)] P (i + 1)),
      (∀ i, (e (i + 1)).comp (e i) = 0) ∧
      (∀ i, Module.Finite Γ(T.left, ⊤) (P i) ∧ Module.Projective Γ(T.left, ⊤) (P i)) ∧
      (∃ N, ∀ i, N ≤ i → Subsingleton (P i)) ∧
      ∀ (A : Type) [CommRing A] [Algebra Γ(T.left, ⊤) A],
        let p := pullback.fst f (Scheme.TwoAffineOpenCover.specMap Γ(T.left, ⊤) A)
        let F := toOModulePresheaf
          (pullback.snd f (Scheme.TwoAffineOpenCover.specMap Γ(T.left, ⊤) A))
          ((Scheme.Modules.pullback p).obj G)
        Nonempty (LinearMap.ker ((e 0).baseChange A) ≃ₗ[A]
          F.H0 (K.affinePullback p)) ∧
        ∀ q, Nonempty
          ((LinearMap.ker ((e (q + 1)).baseChange A) ⧸
            (LinearMap.range ((e q).baseChange A)).comap
              (LinearMap.ker ((e (q + 1)).baseChange A)).subtype) ≃ₗ[A]
            F.HSucc (K.affinePullback p) q) := by
  obtain ⟨hR, hproj⟩ := hilbertFamily_projective_noetherian n T
  obtain ⟨hGq, hGf, hGflat⟩ := hilbertTwistKernel_flatSections n d T J hflat
  haveI := hR
  haveI := hproj
  haveI := hGq
  haveI := hGf
  exact Scheme.Modules.projective_flat_finite_model_on_pullback_cover (R := Γ(T.left, ⊤))
    (pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom)
    (kernel (hilbertTwistRestriction J (projectiveDegreeTwist n d))) hGflat

/-- The same application for the restriction `F`: its finite projective model
over `Γ(T, ⊤)` exists. -/
example (n d : ℕ) (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (hflat : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom)) :
    let f := pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom
    let F := (Scheme.Modules.pushforward J.subschemeι).obj
      ((Scheme.Modules.pullback J.subschemeι).obj
        ((Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
          (projectiveDegreeTwist n d)))
    ∃ (_ : (pullback (degreeProjectiveSpace n).hom T.hom).OrderedAffineCover)
      (P : ℕ → ModuleCat.{0} Γ(T.left, ⊤)) (e : ∀ i, P i →ₗ[Γ(T.left, ⊤)] P (i + 1)),
      (∀ i, (e (i + 1)).comp (e i) = 0) ∧
      (∀ i, Module.Finite Γ(T.left, ⊤) (P i) ∧ Module.Projective Γ(T.left, ⊤) (P i)) := by
  intro f F
  obtain ⟨hR, hproj⟩ := hilbertFamily_projective_noetherian n T
  obtain ⟨-, ⟨hFq, hFf, hFflat⟩⟩ := hilbertTwistRestriction_flatSections n d T J hflat
  haveI := hR
  haveI := hproj
  haveI := hFq
  haveI := hFf
  obtain ⟨K, P, e, he, hP, -⟩ :=
    Scheme.Modules.projective_flat_finite_model_on_pullback_cover (R := Γ(T.left, ⊤)) f F hFflat
  exact ⟨K, P, e, he, hP⟩

/-- Falsification check: the closed point `Spec 𝔽₂ ⟶ Spec ℤ` is not flat, so
for `X = Spec ℤ`, `f = 𝟙` and this closed immersion `i` the hypothesis
`Flat (i ≫ f)` of `invertibleTwist_flatSections` fails; the sheaf
`i_* 𝒪` has global sections `ℤ/2`, which is not flat over `ℤ`. -/
theorem closedPointTwo_not_flat :
    ¬ Flat (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))) := by
  have he : Int.castRingHom (ZMod 2) = algebraMap ℤ (ZMod 2) := Subsingleton.elim _ _
  rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, he, RingHom.flat_algebraMap_iff]
  intro h
  haveI := h
  have hreg : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero two_ne_zero)
  have h1 : (1 : ZMod 2) = 0 := hreg (show (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2) by decide)
  exact absurd h1 (by decide)

example : ¬ Flat (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2))) ≫
    𝟙 (Spec (.of ℤ))) := by
  rw [Category.comp_id]
  exact closedPointTwo_not_flat

/-- A `ℤ`-module with a nonzero element `x` such that `x + x = 0` is not flat. -/
theorem HilbertCohomologyInputsChecks.not_flat_int_of_add_self {P : Type*} [AddCommGroup P]
    [Module ℤ P] (x : P) (hx : x ≠ 0) (h2 : x + x = 0) : ¬ Module.Flat ℤ P := by
  intro h
  haveI := h
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := P)
    (mem_nonZeroDivisors_of_ne_zero (two_ne_zero : (2 : ℤ) ≠ 0))
  apply hx
  apply hreg
  beta_reduce
  rw [two_smul ℤ x, two_smul ℤ (0 : P), h2, add_zero]

/-- Non-vacuity of the conclusion of `invertibleTwist_flatSections` and
`kernel_flatSections_of_epi`: for the closed point `i : Spec 𝔽₂ ⟶ Spec ℤ`, the
sections of `i_* 𝒪` over `Spec ℤ` (computed through
`HilbertCohomologyInputsProofs.pushforwardSectionEquiv` as the ring
`Γ(Spec 𝔽₂, ⊤)`, where `1 ≠ 0` and `1 + 1 = 0`) are not flat over `ℤ`. So the
flat-sections predicate is not satisfied by every sheaf, and the hypothesis
`Flat (i ≫ f)` of statement 2 cannot be dropped (it fails here,
`closedPointTwo_not_flat`). -/
theorem closedPointTwo_sections_not_flat :
    ¬ Module.Flat ℤ (sectionModuleOverBase (𝟙 (Spec (.of ℤ)))
      ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2))))).obj
        (SheafOfModules.unit _)) ⊤) := by
  intro h
  haveI := h
  let i := Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))
  let Y := Spec (CommRingCat.of (ZMod 2))
  let e := HilbertCohomologyInputsProofs.pushforwardSectionEquiv (𝟙 (Spec (.of ℤ))) i
    (SheafOfModules.unit Y.ringCatSheaf) ⊤
  have hsrc := Module.Flat.of_linearEquiv e
  let V : Y.Opens := i ⁻¹ᵁ ⊤
  let ψ : CommRingCat.of (ZMod 2) ⟶ Γ(Y, V) :=
    (Scheme.ΓSpecIso (CommRingCat.of (ZMod 2))).inv ≫ Y.presheaf.map (homOfLE le_top).op
  let ρ : Γ(Y, V) ⟶ CommRingCat.of (ZMod 2) :=
    Y.presheaf.map (homOfLE (show (⊤ : Y.Opens) ≤ V by intro _ _; exact trivial)).op ≫
      (Scheme.ΓSpecIso (CommRingCat.of (ZMod 2))).hom
  have h10 : (1 : Γ(Y, V)) ≠ 0 := by
    intro h1
    have := congrArg ρ.hom h1
    rw [map_one, map_zero] at this
    exact absurd (show (1 : ZMod 2) = 0 from this) (by decide)
  have h11 : (1 : Γ(Y, V)) + 1 = 0 := by
    have h2 : ((1 : ZMod 2) + 1) = 0 := by decide
    have := congrArg ψ.hom h2
    rwa [map_add, map_one, map_zero] at this
  exact HilbertCohomologyInputsChecks.not_flat_int_of_add_self
    (P := sectionModuleOverBase (i ≫ 𝟙 (Spec (.of ℤ))) (SheafOfModules.unit Y.ringCatSheaf) V)
    (1 : Γ(Y, V)) h10 h11 hsrc

/-- Over the base `Spec ℂ` (a point with a field as ring), every closed
subscheme of `ℙⁿ` is flat over the base, so the consumer's `hflat` holds for
every `J`, not only for `J = ⊥`.
Source: Mathlib, `AlgebraicGeometry.Flat` (a morphism to an integral scheme
with one point is flat: every module over a field is flat); Stacks Project,
Tag 01U2. -/
theorem hilbertFamily_field_flat (n : ℕ)
    (J : (Product (degreeProjectiveSpace n) (Over.mk (𝟙 (Spec ↧ℂ)))).IdealSheafData) :
    Flat (J.subschemeι ≫
      pullback.snd (degreeProjectiveSpace n).hom (Over.mk (𝟙 (Spec ↧ℂ))).hom) := by
  haveI : Subsingleton (Over.mk (𝟙 (Spec ↧ℂ))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  haveI : IsIntegral (Over.mk (𝟙 (Spec ↧ℂ))).left := inferInstanceAs (IsIntegral (Spec ↧ℂ))
  infer_instance

section NonDegenerate

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "𝒜₁" => MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) ℂ

/-- A closed subscheme of the projective line over `Spec ℂ` that is neither the
whole space (`J ≠ ⊥`, so `J.subschemeι` is not an isomorphism) nor empty
(`J ≠ ⊤`): the reduced closure of the point `V(X₀)` of `Proj ℂ[X₀, X₁]`. It is
not the whole space because the generic point `(0)` does not specialize to it.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), II.2.5 (points of
`Proj`, closure of a point is `V(p)`) and II.3.2.6-II.3.2.7 (the reduced
induced closed subscheme structure on a closed subset). -/
theorem hilbertFamily_nondegenerate_ideal :
    ∃ J : (Product (degreeProjectiveSpace 1) (Over.mk (𝟙 (Spec ↧ℂ)))).IdealSheafData,
      J ≠ ⊥ ∧ J ≠ ⊤ ∧ ¬ IsIso J.subschemeι := by
  classical
  have hX : ∀ j : Fin (1 + 1),
      (MvPolynomial.X j : MvPolynomial (Fin (1 + 1)) ℂ) ∈ HomogeneousIdeal.irrelevant 𝒜₁ :=
    fun j => HomogeneousIdeal.mem_irrelevant_of_mem 𝒜₁ one_pos (ProjSpace.X_mem_one ℂ 1 j)
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin (1 + 1)) ℂ) ≠ 0 := MvPolynomial.X_ne_zero 0
  let η : ProjectiveSpectrum 𝒜₁ :=
    ⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; exact Ideal.isPrime_bot, fun h => by
      have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin (1 + 1)) ℂ) ∈
          (⊥ : HomogeneousIdeal 𝒜₁).toIdeal := h (hX 0)
      rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h0
      exact hX0 h0⟩
  let P : ProjectiveSpectrum 𝒜₁ :=
    ⟨⟨Ideal.span {MvPolynomial.X 0}, Ideal.homogeneous_span 𝒜₁ _ (by
        rintro x rfl
        exact ⟨1, ProjSpace.X_mem_one ℂ 1 0⟩)⟩,
      (Ideal.span_singleton_prime hX0).mpr MvPolynomial.prime_X, fun h => by
        have h1 : (MvPolynomial.X 1 : MvPolynomial (Fin (1 + 1)) ℂ) ∈
            Ideal.span {MvPolynomial.X 0} := h (hX 1)
        rw [Ideal.mem_span_singleton, MvPolynomial.X_dvd_X] at h1
        exact absurd h1 (by decide)⟩
  have hPη : η ∉ closure ({P} : Set (ProjectiveSpectrum 𝒜₁)) := by
    intro h
    have hle : P ≤ η := (ProjectiveSpectrum.le_iff_mem_closure (x := P) (y := η)).mpr h
    have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin (1 + 1)) ℂ) ∈
        (⊥ : HomogeneousIdeal 𝒜₁).toIdeal := hle (Ideal.mem_span_singleton_self _)
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h0
    exact hX0 h0
  haveI : IsIso (Over.mk (𝟙 (Spec ↧ℂ))).hom := inferInstanceAs (IsIso (𝟙 (Spec ↧ℂ)))
  let p := pullback.fst (degreeProjectiveSpace 1).hom (Over.mk (𝟙 (Spec ↧ℂ))).hom
  obtain ⟨a, ha⟩ := p.surjective (show ↥(degreeProjectiveSpace 1).left from η)
  obtain ⟨b, hb⟩ := p.surjective (show ↥(degreeProjectiveSpace 1).left from P)
  let J := Scheme.IdealSheafData.vanishingIdeal
    (⟨closure {b}, isClosed_closure⟩ :
      TopologicalSpace.Closeds (Product (degreeProjectiveSpace 1) (Over.mk (𝟙 (Spec ↧ℂ)))))
  have hs : (J.support : Set (Product (degreeProjectiveSpace 1) (Over.mk (𝟙 (Spec ↧ℂ))))) =
      closure {b} :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hbot : J ≠ ⊥ := by
    intro h
    have haJ : a ∈ (J.support : Set (Product (degreeProjectiveSpace 1)
        (Over.mk (𝟙 (Spec ↧ℂ))))) := by
      rw [h, Scheme.IdealSheafData.support_bot]
      trivial
    rw [hs] at haJ
    have hmap : p a ∈ closure {p b} :=
      map_mem_closure p.continuous haJ (Set.mapsTo_singleton.mpr (Set.mem_singleton _))
    rw [ha, hb] at hmap
    exact hPη hmap
  refine ⟨J, hbot, ?_, ?_⟩
  · intro h
    have hbJ : b ∈ (J.support : Set (Product (degreeProjectiveSpace 1)
        (Over.mk (𝟙 (Spec ↧ℂ))))) := by
      rw [hs]
      exact subset_closure (Set.mem_singleton b)
    rw [h, Scheme.IdealSheafData.support_top] at hbJ
    exact hbJ
  · rw [Scheme.isIso_subschemeι_iff_eq_bot]
    exact hbot

/-- The point base `Spec ℂ`, as an object over `Spec ℂ`, is affine.
Source: Hartshorne, Algebraic Geometry, II.2 (the spectrum of a ring is an
affine scheme). -/
theorem HilbertCohomologyInputsChecks.pointBase_isAffine :
    IsAffine (Over.mk (𝟙 (Spec ↧ℂ))).left :=
  inferInstanceAs (IsAffine (Spec ↧ℂ))

/-- The point base `Spec ℂ`, as an object over `Spec ℂ`, is locally Noetherian.
Source: Hartshorne, Algebraic Geometry, II.3.2 (an affine scheme is locally
Noetherian exactly when its ring is Noetherian; a field is Noetherian). -/
theorem HilbertCohomologyInputsChecks.pointBase_isLocallyNoetherian :
    IsLocallyNoetherian (Over.mk (𝟙 (Spec ↧ℂ))).left :=
  inferInstanceAs (IsLocallyNoetherian (Spec ↧ℂ))

attribute [local instance] HilbertCohomologyInputsChecks.pointBase_isAffine
  HilbertCohomologyInputsChecks.pointBase_isLocallyNoetherian

/-- Non-vacuity of statement 3 (`kernel_flatSections_of_epi`, through
`hilbertTwistKernel_flatSections`) at a non-degenerate family: over the
concrete base `T = Spec ℂ` (so the instance binders `[IsAffine T.left]` and
`[IsLocallyNoetherian T.left]` are elaborated), for the closed subscheme `J`
of `ℙ¹` of `hilbertFamily_nondegenerate_ideal` (neither `⊥` nor `⊤`), the
consumer's `hflat` holds (`hilbertFamily_field_flat`) and the kernel `G` of
the twisted restriction has the three properties. -/
example (d : ℕ) :
    ∃ J : (Product (degreeProjectiveSpace 1) (Over.mk (𝟙 (Spec ↧ℂ)))).IdealSheafData,
      J ≠ ⊥ ∧ J ≠ ⊤ ∧
      Flat (J.subschemeι ≫
        pullback.snd (degreeProjectiveSpace 1).hom (Over.mk (𝟙 (Spec ↧ℂ))).hom) ∧
      (kernel (hilbertTwistRestriction J (projectiveDegreeTwist 1 d))).IsQuasicoherent ∧
      (kernel (hilbertTwistRestriction J (projectiveDegreeTwist 1 d))).IsFiniteType ∧
      ∀ U : (pullback (degreeProjectiveSpace 1).hom (Over.mk (𝟙 (Spec ↧ℂ))).hom).Opens,
        IsAffineOpen U →
        Module.Flat Γ((Over.mk (𝟙 (Spec ↧ℂ))).left, ⊤)
          (sectionModuleOverBase (R := Γ((Over.mk (𝟙 (Spec ↧ℂ))).left, ⊤))
            (pullback.snd (degreeProjectiveSpace 1).hom (Over.mk (𝟙 (Spec ↧ℂ))).hom ≫
              (Over.mk (𝟙 (Spec ↧ℂ))).left.isoSpec.hom)
            (kernel (hilbertTwistRestriction J (projectiveDegreeTwist 1 d))) U) := by
  obtain ⟨J, hbot, htop, -⟩ := hilbertFamily_nondegenerate_ideal
  have hflat := hilbertFamily_field_flat 1 J
  exact ⟨J, hbot, htop, hflat, hilbertTwistKernel_flatSections 1 d _ J hflat⟩

end NonDegenerate

#print axioms hilbertFamily_projective_noetherian
#print axioms hilbertTwistRestriction_flatSections
#print axioms hilbertTwistKernel_flatSections
#print axioms closedPointTwo_not_flat
#print axioms closedPointTwo_sections_not_flat
#print axioms hilbertFamily_bot_flat
#print axioms hilbertTwistRestriction_app_surjective
#print axioms hilbertFamily_field_flat
#print axioms hilbertFamily_nondegenerate_ideal

end HodgeLean.Foundations.Library.Hilbert
