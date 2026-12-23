module

public import HodgeLean.Foundations.Library.Hilbert.GeometricFibreDimension
public import HodgeLean.Foundations.Library.Hilbert.HilbertClosedEmbeddingProofs
public import HodgeLean.Foundations.Library.Hilbert.GeometricFibrePolynomialDefs
import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceBaseChange
import HodgeLean.Foundations.Library.Hilbert.ProjectiveTwistSections
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerField
import HodgeLean.Foundations.Library.Hilbert.GeometricFibrePointIndependence
import all HodgeLean.Foundations.Library.Hilbert.HomogeneousHilbertPolynomialProofs

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Scheme.Modules

namespace HodgeLean.Foundations.Library.Hilbert.GeometricFibreDimensionChecks

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Apply the component bound to the actual twists in a relative Hilbert family.
The residue point can be the generic point of any component of the parameter scheme.
Source: G34 v1.5, Lemma 6.1 (lem:locus), TeX line 357, checked against source. -/
theorem relativeHilbert_geometricResidue_component_check
    (S : Over (Spec ↧ℂ)) {X T : Scheme.{0}} (f : X ⟶ S.left) (t : T ⟶ S.left)
    (n : ℕ) (pol : X ⟶ (degreeProjectiveSpace n).left)
    (hover : f ≫ S.hom = pol ≫ (degreeProjectiveSpace n).hom)
    [IsClosedImmersion (pullback.lift f pol hover)]
    (P : Polynomial ℚ) (hne : P ≠ 0) (I : (pullback f t).IdealSheafData)
    (hP : Program.G34Native.IsRelativeHilbertFamily f t
      (fun d ↦ (Scheme.Modules.pullback pol).obj (projectiveDegreeTwist n d)) P I)
    (x : T) :
    let K := AlgebraicClosure (T.residueField x)
    let z : Spec (.of K) ⟶ T := residueGeometricPointMap (Over.mk (t ≫ S.hom)) x
    let J := I.comap (pullbackBaseComparison f t z)
    IsGreatest (Set.range fun C : irreducibleComponents J.subscheme ↦ topologicalKrullDim C.val)
      (P.natDegree : WithBot ℕ∞) := by
  intro K z J
  let g := pullback.fst S.hom (degreeProjectiveSpace n).hom
  let q := pullback.snd S.hom (degreeProjectiveSpace n).hom
  let u := pullback.lift f pol hover
  let b := z ≫ t
  letI : Algebra ℂ K := (Spec.preimage (b ≫ S.hom)).hom.toAlgebra
  have hs : Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) = b ≫ S.hom := Spec.map_preimage _
  have Hp : IsPullback (ProjSpace.map ℂ K n) (ProjSpace.π K n)
      (degreeProjectiveSpace n).hom (b ≫ S.hom) :=
    hs ▸ ProjSpace.coefficientExtension_isPullback ℂ K n
  let a := pullback.lift (ProjSpace.π K n ≫ b) (ProjSpace.map ℂ K n) (by
    rw [Category.assoc]; exact Hp.w.symm)
  have ha : a ≫ q = ProjSpace.map ℂ K n := pullback.lift_snd _ _ _
  have Ha : IsPullback a (ProjSpace.π K n) g b :=
    IsPullback.of_right (ha.symm ▸ Hp) (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback S.hom (degreeProjectiveSpace n).hom).flip
  let j := closedEmbeddingBaseChange f g u (pullback.lift_fst f pol hover) b
  letI : IsClosedImmersion j := HilbertClosedEmbeddingProofs.closedEmbeddingBaseChange_isClosedImmersion
    f g u (pullback.lift_fst f pol hover) b
  let E := Ha.isoPullback
  have hEsnd : E.hom ≫ pullback.snd g b = ProjSpace.π K n := Ha.isoPullback_hom_snd
  have hEfst : E.hom ≫ pullback.fst g b = a := Ha.isoPullback_hom_fst
  have hπ : E.inv ≫ ProjSpace.π K n = pullback.snd g b :=
    (congrArg (fun v ↦ E.inv ≫ v) hEsnd.symm).trans (E.inv_hom_id_assoc _)
  have ha' : E.inv ≫ a = pullback.fst g b :=
    (congrArg (fun v ↦ E.inv ≫ v) hEfst.symm).trans (E.inv_hom_id_assoc _)
  have hmap : E.inv ≫ ProjSpace.map ℂ K n = pullback.fst g b ≫ q :=
    (congrArg (fun v ↦ E.inv ≫ v) ha.symm).trans
      ((Category.assoc E.inv a q).symm.trans (congrArg (fun v ↦ v ≫ q) ha'))
  let ι := J.subschemeι ≫ j ≫ E.inv
  haveI : IsClosedImmersion ι := inferInstance
  have hp : ι ≫ ProjSpace.π K n = J.subschemeι ≫ pullback.snd f b := by
    dsimp only [ι]
    rw [Category.assoc, Category.assoc, hπ,
      HilbertClosedEmbeddingProofs.closedEmbeddingBaseChange_snd]
  have hj : ι ≫ ProjSpace.map ℂ K n = (J.subschemeι ≫ pullback.fst f b) ≫ pol := by
    dsimp only [ι]
    rw [Category.assoc, Category.assoc, hmap,
      HilbertClosedEmbeddingProofs.closedEmbeddingBaseChange_fst_assoc,
      show u ≫ q = pol from pullback.lift_snd _ _ _, Category.assoc]
  have hZ := hP.2.2.2.2 K z
  change ∃ N : ℕ, ∀ d ≥ N, _ at hZ
  obtain ⟨N, hN⟩ := hZ
  refine GeometricFibreDimension.componentDimension_eq_natDegree ι P hne ⟨N, fun d hd ↦ ?_⟩
  let p := J.subschemeι ≫ pullback.snd f b
  let w := J.subschemeι ≫ pullback.fst f b
  let τ := ((pullbackCongr hj).app (projectiveDegreeTwist n d)) ≪≫
    ((pullbackComp w pol).app (projectiveDegreeTwist n d)).symm
  have hsections := hN d hd
  rw [hp]
  exact ⟨(GeometricFibrePointIndependence.sectionsOverSpec_finite_iff p _).mpr
    ((ProjectiveFibreEulerField.sectionModuleOverBase_top_of_iso p τ).1.mpr
      ((GeometricFibrePointIndependence.sectionsOverSpec_finite_iff p _).mp hsections.1)),
    (congrArg (fun m : ℕ ↦ (m : ℚ))
      ((ProjectiveFibreEulerField.sectionsOverSpec_finrank_eq p _).trans
        ((ProjectiveFibreEulerField.sectionModuleOverBase_top_of_iso p τ).2.trans
          (ProjectiveFibreEulerField.sectionsOverSpec_finrank_eq p _).symm))).trans hsections.2⟩

/-- Independently compute the Hilbert function of a degree-`d` hypersurface in
projective `n`-space through the multiplication sequence in the polynomial ring. -/
theorem hypersurface_gradedQuotient_rank_check {K : Type} [Field K] (n d t : ℕ)
    (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d) (hF₀ : F ≠ 0) :
    Module.finrank K (projectiveGradedQuotient n (Ideal.span {F}) (t + d)) =
      (n + (t + d)).choose n - (n + t).choose n := by
  have hcolon : (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)).colon (Ideal.span {F}) = ⊥ := by
    ext a
    rw [Ideal.mem_colon_span_singleton, Ideal.mem_bot, Ideal.mem_bot]
    exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_right hF₀, fun h ↦ by
      rw [h, zero_mul]⟩
  have hb (r : ℕ) : Module.finrank K
      (projectiveGradedQuotient n (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)) r) =
      (n + r).choose n := by
    let V := homogeneousSubmodule (Fin (n + 1)) K r
    have he : ((⊥ : Ideal (MvPolynomial (Fin (n + 1)) K)).restrictScalars K).comap V.subtype =
        ⊥ := by
      ext p
      exact ⟨fun hp ↦ (Submodule.mem_bot K).mpr (Subtype.ext (Ideal.mem_bot.mp hp)),
        fun hp ↦ (Submodule.mem_bot K).mp hp ▸ Submodule.zero_mem _⟩
    change Module.finrank K (V ⧸ _) = _
    letI : Module.Finite K V := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin (n + 1)) K r)
    rw [he]
    have h := Submodule.finrank_quotient_add_finrank (⊥ : Submodule K V)
    rw [finrank_bot, Nat.add_zero] at h
    exact h.trans ((finrank_homogeneousSubmodule_eq_choose K n r).trans
      (Nat.choose_symm_add (a := n) (b := r)).symm)
  have h := finrank_degree_add_span_singleton
    (⊥ : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K)) F hF t
  dsimp only at h
  rw [HomogeneousIdeal.toIdeal_bot, sup_bot_eq, hcolon] at h
  change Module.finrank K (projectiveGradedQuotient n (Ideal.span {F}) (t + d)) +
    Module.finrank K (projectiveGradedQuotient n (⊥ : Ideal (_)) t) =
    Module.finrank K (projectiveGradedQuotient n (⊥ : Ideal (_)) (t + d)) at h
  rw [hb, hb] at h
  omega

/-- The unit ideal gives the zero polynomial. Its empty subscheme has no maximum
component dimension even though the natural degree of the zero polynomial is zero. -/
theorem zeroPolynomial_emptyProjectiveSubscheme_check (n : ℕ) :
    let Z := (⊤ : (degreeProjectiveSpace n).left.IdealSheafData).subscheme
    (∀ d, (Module.finrank ℂ (projectiveGradedQuotient n
      (⊤ : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) d) : ℚ) = (0 : Polynomial ℚ).eval (d : ℚ)) ∧
    ¬ IsGreatest (Set.range fun C : irreducibleComponents Z ↦ topologicalKrullDim C.val)
        ((0 : Polynomial ℚ).natDegree : WithBot ℕ∞) := by
  intro Z
  refine ⟨fun d ↦ ?_, fun ⟨⟨C, _⟩, _⟩ ↦ ?_⟩
  · haveI : Subsingleton (projectiveGradedQuotient n
        (⊤ : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) d) :=
      Submodule.Quotient.subsingleton_iff.mpr (top_unique (fun _ _ ↦ Submodule.mem_top))
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, Polynomial.eval_zero]
  · haveI : IsEmpty Z := inferInstanceAs (IsEmpty (⊤ : (degreeProjectiveSpace n).left.IdealSheafData).subscheme)
    obtain ⟨x, _⟩ := C.property.1.nonempty
    exact isEmptyElim x

/-- The saturated ideal step applies to every closed immersion of a geometric fibre. -/
theorem coordinateIdeal_saturated_check {K : Type} [Field K] {Z : Scheme.{0}} {n : ℕ}
    (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) K))
    (f : MvPolynomial (Fin (n + 1)) K)
    (h : ∃ k : ℕ, ∀ a : homogeneousSubmodule (Fin (n + 1)) K k,
      a.val * f ∈ ProjectiveCoordinateIdeal.presentationIdeal ι) :
    f ∈ ProjectiveCoordinateIdeal.presentationIdeal ι :=
  ProjectiveCoordinateIdeal.presentationIdeal_saturated ι f h

#print axioms relativeHilbert_geometricResidue_component_check
#print axioms hypersurface_gradedQuotient_rank_check
#print axioms zeroPolynomial_emptyProjectiveSubscheme_check
#print axioms coordinateIdeal_saturated_check

end HodgeLean.Foundations.Library.Hilbert.GeometricFibreDimensionChecks
