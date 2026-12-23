module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerDefs
import HodgeLean.Foundations.Library.BaseChange.FiniteEulerIdentities
import HodgeLean.Foundations.Library.BaseChange.PullbackCoverFiniteModel
import HodgeLean.Foundations.Library.BaseChange.OrderedAffineCoverComparison
import HodgeLean.Foundations.Library.BaseChange.OrderedGlobalSections
import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerField
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerValues
import HodgeLean.Foundations.Library.BaseChange.CechSchemeIsoTransport
import HodgeLean.Foundations.Library.BaseChange.PushforwardCochains
import HodgeLean.Foundations.Library.BaseChange.GradedCechFiniteness
import HodgeLean.Foundations.Curves.Picard.Families.PullbackHelpers

/-! # Fibre Euler values over an affine base

The bodies of the two statements under the affine-chart statement `projectiveFibreEuler_affineChart`.

* `projectiveFibreEuler_fieldPointsOnSpec_aux`: the finite projective model
  `projective_flat_finite_model_on_pullback_cover` computes the Čech cohomology after base change
  to every algebra; the witness is the alternating sum of the fibre dimensions of its terms
  (`FiniteEulerIdentities.finiteProjectiveEulerRankLocallyConstant`). After base change to a field
  the dimensions are the stalk ranks at the prime under the point
  (`finrank_field_baseChange_eq_fiber`, from `Module.rankAtStalk_baseChange`), and every ordered
  affine cover is reached by cover independence, as in `projectiveFibreEulerOnSpec_aux`.
* `projectiveFibreEuler_affineFibreTransport_aux`: `ideal_parameter_square` pasted with the square
  of `isoSpec` exhibits the fibre of the embedded family as the fibre of the family over the
  spectrum of global sections; the twist moves along the comparison isomorphism by `pullbackComp`
  and `pullbackCongr`, and Euler values move along isomorphisms of schemes
  (`hasOrderedCechEulerValue_of_schemeIso`, from `pushforwardHSuccEquiv`, the kernel comparison of
  `pushforwardCochainEquiv` and `isoPushforwardOfPullbackIso`).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules (sectionModuleOverBase)
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy (HasOrderedCechEulerValue)
open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf orderedH0CoverEquiv
  orderedAffineCover_positive_cohomology_equiv projective_flat_finite_model_on_pullback_cover
  pushforwardHSuccEquiv pushforwardCochainEquiv pushforwardCochainEquiv_d)
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerAffineProofs

universe u

attribute [local instance] Scheme.TwoAffineOpenCover.isAffineHom_fst

/-- After base change to a field, a finite projective module has the dimension of its fibre at
the prime under the field point.
Source: Stacks Project (2026), Lemma 10.78.2 (Tag 00NX), finite projective modules are locally
free of locally constant rank, citation not checked against the text. -/
theorem finrank_field_baseChange_eq_fiber {R : Type u} [CommRing R] (A : Type u) [Field A]
    [Algebra R A] (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] :
    Module.finrank
        (PrimeSpectrum.comap (algebraMap R A) (IsLocalRing.closedPoint A)).asIdeal.ResidueField
        ((PrimeSpectrum.comap (algebraMap R A) (IsLocalRing.closedPoint A)).asIdeal.ResidueField
          ⊗[R] P) =
      Module.finrank A (A ⊗[R] P) := by
  have : Module.Flat R P := Module.Flat.of_projective
  have h1 := (PrimeSpectrum.comap (algebraMap R A)
    (IsLocalRing.closedPoint A)).asIdeal.finrank_fiber_eq_rankAtStalk (M := P)
  have h2 := Module.rankAtStalk_baseChange (R := R) (M := P) (S := A) (IsLocalRing.closedPoint A)
  have h3 := congrFun (Module.rankAtStalk_eq_finrank_of_free (R := A) (M := A ⊗[R] P))
    (IsLocalRing.closedPoint A)
  exact h1.trans (h2.symm.trans h3)

theorem projectiveFibreEuler_fieldPointsOnSpec_aux {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProjective f] (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U)) :
    ∃ χ : PrimeSpectrum R → ℤ, IsLocallyConstant χ ∧
      ∀ (A : Type u) [Field A] [Algebra R A],
        ∀ K : (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R A)).OrderedAffineCover,
          HasOrderedCechEulerValue (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj M) K
            (χ (PrimeSpectrum.comap (algebraMap R A) (IsLocalRing.closedPoint A))) := by
  obtain ⟨K, P, e, he, hP, ⟨N, hN⟩, hmodel⟩ :=
    projective_flat_finite_model_on_pullback_cover f M hflat
  refine ⟨_, BaseChange.FiniteEulerIdentities.finiteProjectiveEulerRankLocallyConstant P N hP, ?_⟩
  intro A _ _ L
  let g := Scheme.TwoAffineOpenCover.specMap R A
  let π := pullback.fst f g
  let f' := pullback.snd f g
  let M' := (Scheme.Modules.pullback π).obj M
  let F := toOModulePresheaf f' M'
  obtain ⟨⟨e₀⟩, es⟩ := hmodel A
  have : M'.IsQuasicoherent :=
    HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs.pullback_isQuasicoherent
      π M
  have : IsSeparated f' := inferInstanceAs (IsSeparated (pullback.snd f g))
  let C : ℕ → ModuleCat.{u} A := fun i => ModuleCat.of A (A ⊗[R] P i)
  let δ (i : ℕ) : C i →ₗ[A] C (i + 1) := (e i).baseChange A
  let H (q : ℕ) := LinearMap.ker (δ (q + 1)) ⧸
    (LinearMap.range (δ q)).comap (LinearMap.ker (δ (q + 1))).subtype
  have hfin (i : ℕ) : Module.Finite A (C i) := by
    have := (hP i).1
    exact inferInstanceAs (Module.Finite A (A ⊗[R] P i))
  have htail (i : ℕ) (hi : N ≤ i) : Subsingleton (C i) := by
    have := hN i hi
    exact inferInstanceAs (Subsingleton (A ⊗[R] P i))
  have hd (i : ℕ) : (δ (i + 1)).comp (δ i) = 0 := by
    change ((e (i + 1)).baseChange A).comp ((e i).baseChange A) = 0
    rw [← LinearMap.baseChange_comp, he i, LinearMap.baseChange_zero]
  let E₀ : LinearMap.ker (δ 0) ≃ₗ[A] F.H0 L :=
    e₀.trans (orderedH0CoverEquiv f' M' (K.affinePullback π) L)
  have hs (q : ℕ) : Nonempty (H q ≃ₗ[A] F.HSucc L q) := by
    obtain ⟨eq⟩ := es q
    obtain ⟨ec⟩ := orderedAffineCover_positive_cohomology_equiv f' M'
      (K.affinePullback π) L q
    exact ⟨eq.trans ec⟩
  classical
  let E (q : ℕ) : H q ≃ₗ[A] F.HSucc L q := Classical.choice (hs q)
  refine ⟨Module.Finite.of_surjective E₀.toLinearMap E₀.surjective,
    fun q => Module.Finite.of_surjective (E q).toLinearMap (E q).surjective, N, ?_, ?_⟩
  · intro q hq
    have := htail (q + 1) (Nat.le_trans hq (Nat.le_succ q))
    have : Subsingleton (H q) := inferInstance
    exact (E q).symm.toEquiv.subsingleton
  · have hrank :
        (∑ i ∈ Finset.range N, (-1 : ℤ) ^ i *
          (Module.finrank
            (PrimeSpectrum.comap (algebraMap R A) (IsLocalRing.closedPoint A)).asIdeal.ResidueField
            ((PrimeSpectrum.comap (algebraMap R A)
              (IsLocalRing.closedPoint A)).asIdeal.ResidueField ⊗[R] P i) : ℤ)) =
          ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (Module.finrank A (C i) : ℤ) := by
      apply Finset.sum_congr rfl
      intro i _
      have := (hP i).1
      have := (hP i).2
      exact congrArg (fun r : ℕ => (-1 : ℤ) ^ i * (r : ℤ))
        (finrank_field_baseChange_eq_fiber A (P i))
    refine hrank.trans ?_
    change (∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (Module.finrank A (C i) : ℤ)) =
      (Module.finrank A (F.H0 L) : ℤ) +
      ∑ q ∈ Finset.range N, (-1 : ℤ) ^ (q + 1) * (Module.finrank A (F.HSucc L q) : ℤ)
    rw [← E₀.finrank_eq]
    have hsum :
        (∑ q ∈ Finset.range N, (-1 : ℤ) ^ (q + 1) * (Module.finrank A (F.HSucc L q) : ℤ)) =
        ∑ q ∈ Finset.range N, (-1 : ℤ) ^ (q + 1) * (Module.finrank A (H q) : ℤ) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [(E q).finrank_eq]
    rw [hsum]
    exact (BaseChange.FiniteEulerIdentities.boundedComplexEulerIdentity C δ N hd hfin htail).symm

/-- An Euler value of a module on the pulled-back cover along an isomorphism of schemes over a
field is an Euler value of the module it comes from, on the original cover.
Source: Hartshorne, Algebraic Geometry (1977), Chapter III, §4 (Čech cohomology of a cover and its
functoriality), citation not checked against the text. -/
theorem hasOrderedCechEulerValue_of_schemeIso {k : Type u} [Field k] {Y Y' : Scheme.{u}}
    (a : Y ⟶ Spec (.of k)) [IsSeparated a] (e : Y' ≅ Y) (N : Y.Modules) (N' : Y'.Modules)
    (φ : (Scheme.Modules.pullback e.hom).obj N ≅ N') (K : Y.OrderedAffineCover) (χ : ℤ)
    (h : HasOrderedCechEulerValue (e.hom ≫ a) N' (K.affinePullback e.hom) χ) :
    HasOrderedCechEulerValue a N K χ := by
  let F := toOModulePresheaf a ((Scheme.Modules.pushforward e.hom).obj N')
  let G := toOModulePresheaf (e.hom ≫ a) N'
  let EH (q : ℕ) : F.HSucc K q ≃ₗ[k] G.HSucc (K.affinePullback e.hom) q :=
    pushforwardHSuccEquiv e.hom a N' K q
  let E0 : F.H0 K ≃ₗ[k] G.H0 (K.affinePullback e.hom) :=
    AlgebraicGeometry.OModulePresheaf.kernelEquivOfCommuting (F.d K 0)
      (G.d (K.affinePullback e.hom) 0) (pushforwardCochainEquiv e.hom a N' K 0)
      (pushforwardCochainEquiv e.hom a N' K 1) (pushforwardCochainEquiv_d e.hom a N' K 0)
  obtain ⟨hH0, hHS, M₀, htail, hsum⟩ := h
  have hF : HasOrderedCechEulerValue a ((Scheme.Modules.pushforward e.hom).obj N') K χ := by
    refine ⟨Module.Finite.equiv E0.symm, fun q => ?_, M₀, fun q hq => ?_, ?_⟩
    · have := hHS q
      exact Module.Finite.equiv (EH q).symm
    · have := htail q hq
      exact (EH q).toEquiv.subsingleton
    · have hsum' :
          (∑ q ∈ Finset.range M₀, (-1 : ℤ) ^ (q + 1) *
            (Module.finrank k (G.HSucc (K.affinePullback e.hom) q) : ℤ)) =
          ∑ q ∈ Finset.range M₀, (-1 : ℤ) ^ (q + 1) * (Module.finrank k (F.HSucc K q) : ℤ) :=
        Finset.sum_congr rfl fun q _ => by rw [(EH q).finrank_eq]
      refine hsum.trans ?_
      rw [hsum', E0.finrank_eq]
  exact ProjectiveFibreEulerField.hasOrderedCechEulerValue_of_iso
    (AlgebraicGeometry.Scheme.Modules.CechSchemeIsoTransport.isoPushforwardOfPullbackIso
      e N φ).symm hF

theorem projectiveFibreEuler_affineFibreTransport_aux (n d : ℕ) (T : Over (Spec ↧ℂ))
    [IsAffine T.left] (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (K : Type) [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ} (t : Over.mk s ⟶ T) (χ : ℤ)
    (h : ∀ K' : (Limits.pullback
        (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom)
        (t.left ≫ T.left.isoSpec.hom)).OrderedAffineCover,
      HasOrderedCechEulerValue
        (Limits.pullback.snd
          (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom)
          (t.left ≫ T.left.isoSpec.hom))
        ((Scheme.Modules.pullback (Limits.pullback.fst
          (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom)
          (t.left ≫ T.left.isoSpec.hom))).obj
          ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
            (projectiveDegreeTwist n d))) K' χ) :
    projectiveFibreEulerValue n J K t d χ := by
  have sq := HodgeLean.Foundations.Curves.Picard.Families.ideal_parameter_square
    (degreeProjectiveSpace n) t J
  have sq2 : IsPullback (𝟙 J.subscheme)
      (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom)
      ((J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom) ≫ T.left.isoSpec.hom)
      T.left.isoSpec.hom :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]⟩
  have sq' : IsPullback
      ((J.comapIso (productMap (degreeProjectiveSpace n) t)).hom ≫ pullback.snd _ _)
      ((J.comap (productMap (degreeProjectiveSpace n) t)).subschemeι ≫
        pullback.snd (degreeProjectiveSpace n).hom s)
      (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom)
      (t.left ≫ T.left.isoSpec.hom) := by
    have h' := sq.paste_horiz sq2
    simp only [Category.comp_id, Category.assoc] at h'
    exact h'
  have hsnd := sq'.isoPullback_inv_snd
  have hfst := sq'.isoPullback_inv_fst
  have hb : ((J.comapIso (productMap (degreeProjectiveSpace n) t)).hom ≫ pullback.snd _ _) ≫
      J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom T.hom =
      (J.comap (productMap (degreeProjectiveSpace n) t)).subschemeι ≫
        pullback.fst (degreeProjectiveSpace n).hom s := by
    rw [Category.assoc, ← pullback.condition_assoc,
      Scheme.IdealSheafData.comapIso_hom_fst_assoc]
    simp [productMap]
  have hj : sq'.isoPullback.inv ≫ (J.comap (productMap (degreeProjectiveSpace n) t)).subschemeι ≫
        pullback.fst (degreeProjectiveSpace n).hom s =
      pullback.fst _ _ ≫ J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom T.hom := by
    refine (congrArg (sq'.isoPullback.inv ≫ ·) hb.symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ (J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom T.hom)) hfst
  let φiso := (Scheme.Modules.pullbackComp sq'.isoPullback.inv _).app (projectiveDegreeTwist n d) ≪≫
    (Scheme.Modules.pullbackCongr hj).app (projectiveDegreeTwist n d) ≪≫
    ((Scheme.Modules.pullbackComp (pullback.fst _ _)
      (J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom T.hom)).app
        (projectiveDegreeTwist n d)).symm
  have : IsProjective ((J.comap (productMap (degreeProjectiveSpace n) t)).subschemeι ≫
      pullback.snd (degreeProjectiveSpace n).hom s) :=
    ProjectiveFibreEulerValues.projectiveFibre_isProjective n J K t
  have : IsProper ((J.comap (productMap (degreeProjectiveSpace n) t)).subschemeι ≫
      pullback.snd (degreeProjectiveSpace n).hom s) := IsProjective.isProper
  dsimp only [projectiveFibreEulerValue]
  intro K₁
  have h1 := h (K₁.affinePullback sq'.isoPullback.symm.hom)
  rw [← hsnd] at h1
  exact hasOrderedCechEulerValue_of_schemeIso _ sq'.isoPullback.symm _ _ φiso K₁ χ h1

#print axioms finrank_field_baseChange_eq_fiber
#print axioms hasOrderedCechEulerValue_of_schemeIso
#print axioms projectiveFibreEuler_fieldPointsOnSpec_aux
#print axioms projectiveFibreEuler_affineFibreTransport_aux

end HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerAffineProofs
