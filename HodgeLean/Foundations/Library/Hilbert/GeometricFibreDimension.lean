module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveCoordinateIdeal
public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningGradedDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowers
public import Mathlib.Topology.KrullDimension
import HodgeLean.Foundations.Library.Hilbert.AmpleFibreSections
import HodgeLean.Foundations.Library.Hilbert.GradedTwistSections
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerField
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFiniteCoefficients
import HodgeLean.Foundations.Library.Hilbert.HomogeneousHilbertPolynomial
import HodgeLean.Foundations.Library.Hilbert.HomogeneousHilbertSeries
import HodgeLean.Foundations.Library.Hilbert.PolynomialValues
import Mathlib.Data.ENat.Monoid
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! # The Hilbert polynomial of an embedded geometric fibre -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial Topology
open Scheme.Modules

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GeometricFibreDimension

/-- The section polynomial of an embedded fibre is its eventual graded-quotient polynomial. The
sections are those of the pullback of the original projective twist, with scalars over the global
sections of the field spectrum. Source: Hartshorne, Algebraic Geometry (1977), Exercise II.5.9(b)
and §III.9, citation not checked against the text. Use: G34 v1.5, Lemma 6.1 (lem:locus), TeX line
357, checked against source. -/
theorem eventualSectionPolynomial_eq_gradedQuotient
    {K : Type} [Field K] [Algebra ℂ K] {Z : Scheme.{0}} {n : ℕ}
    (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) K)) [IsClosedImmersion ι]
    (P : Polynomial ℚ)
    (hP : ∃ N : ℕ, ∀ d ≥ N,
      let M := (pushforward (ι ≫ ProjSpace.π K n)).obj
        ((pullback (ι ≫ ProjSpace.map ℂ K n)).obj (projectiveDegreeTwist n d))
      Module.Finite Γ(Spec (.of K), ⊤) Γ(M, ⊤) ∧
        (Module.finrank Γ(Spec (.of K), ⊤) Γ(M, ⊤) : ℚ) = P.eval (d : ℚ)) :
    ∃ b : ℕ, ∀ d > b,
      (Module.finrank K (projectiveGradedQuotient n
        (ProjectiveCoordinateIdeal.presentationIdeal ι) d) : ℚ) = P.eval (d : ℚ) := by
  obtain ⟨N, hN⟩ := hP
  obtain ⟨D, hD⟩ := gradedTwistQuotient_equiv_eventually K ι
  refine ⟨max N D, fun d hd ↦ ?_⟩
  obtain ⟨e, _⟩ := hD d ((le_max_right N D).trans hd.le)
  obtain ⟨twistIso⟩ := projectiveTwist_coefficientExtension ℂ K n d
  let τ := ((pullbackComp ι (ProjSpace.map ℂ K n)).app (projectiveDegreeTwist n d)).symm ≪≫
    (pullback ι).mapIso twistIso
  let p := ι ≫ ProjSpace.π K n
  have hsec := (ProjectiveFibreEulerField.sectionModuleOverBase_top_of_iso p τ).2
  have hcoeff := ProjectiveFibreEulerField.sectionsOverSpec_finrank_eq p
    ((pullback (ι ≫ ProjSpace.map ℂ K n)).obj (projectiveDegreeTwist n d))
  exact (congrArg (fun m : ℕ ↦ (m : ℚ)) (e.finrank_eq.trans
    (hcoeff.trans hsec).symm)).trans (hN d ((le_max_left N D).trans hd.le)).2

private theorem componentDimensions_of_coordinateRing
    {K : Type} [Field K] {Z : Scheme.{0}} {n e : ℕ}
    (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) K)) [IsClosedImmersion ι]
    (h : ringKrullDim (MvPolynomial (Fin (n + 1)) K ⧸
      ProjectiveCoordinateIdeal.presentationIdeal ι) = (e : WithBot ℕ∞) + 1) :
    IsGreatest (Set.range fun C : irreducibleComponents Z ↦ topologicalKrullDim C.val)
      (e : WithBot ℕ∞) := by
  let G := homogeneousSubmodule (Fin (n + 1)) K
  let I := ProjectiveCoordinateIdeal.presentationIdeal ι
  have hI : I.IsHomogeneous G := ProjectiveCoordinateIdeal.presentationIdeal_homogeneous ι
  have hproj := ProjectiveCoordinateIdeal.range_eq_zeroLocus ι
  have hclosure (x : Z) :
      ringKrullDim (MvPolynomial (Fin (n + 1)) K ⧸ (ι x).asHomogeneousIdeal.toIdeal) =
        topologicalKrullDim (closure ({x} : Set Z)) + 1 := by
    have hr := ι.isClosedEmbedding.closure_image_eq ({x} : Set Z)
    rw [Set.image_singleton] at hr
    let E := (ι.isClosedEmbedding.isEmbedding.homeomorphImage
      (closure ({x} : Set Z))).trans (Homeomorph.setCongr hr.symm)
    rw [projectivePoint_ringKrullDim_quotient_eq (ι x),
      ← E.isHomeomorph.topologicalKrullDim_eq E]
  have hupper (x : Z) : topologicalKrullDim (closure ({x} : Set Z)) ≤ (e : WithBot ℕ∞) := by
    have hx : I ≤ (ι x).asHomogeneousIdeal.toIdeal :=
      (ProjectiveSpectrum.mem_zeroLocus G (ι x) (I : Set _)).mp (hproj ▸ (show ι x ∈ Set.range ι from ⟨x, rfl⟩))
    apply (ENat.WithBot.add_le_add_one_right_iff (b := (e : WithBot ℕ∞))).mp
    rw [← hclosure x, ← h]
    exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hx)
  have hcomponents (C : irreducibleComponents Z) : topologicalKrullDim C.val ≤ (e : WithBot ℕ∞) := by
    have hc := C.property.1.closure_genericPoint
      (isClosed_of_mem_irreducibleComponents C.val C.property)
    rw [← hc]
    exact hupper C.property.1.genericPoint
  suffices hx : ∃ x : Z, (e : WithBot ℕ∞) ≤ topologicalKrullDim (closure ({x} : Set Z)) by
    obtain ⟨x, hx⟩ := hx
    obtain ⟨C, hC, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (closure ({x} : Set Z)) isIrreducible_singleton.closure
    let c : irreducibleComponents Z := ⟨C, hC⟩
    have hdim : (e : WithBot ℕ∞) ≤ topologicalKrullDim c.val :=
      hx.trans (IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le
    exact ⟨⟨c, le_antisymm (hcomponents c) hdim⟩, fun _ ⟨C', hC'⟩ ↦ hC' ▸ hcomponents C'⟩
  have hdim : ((e + 1 : ℕ) : WithBot ℕ∞) =
      Order.krullDim (PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (Fin (n + 1)) K))) := by
    rw [Nat.cast_add, Nat.cast_one, ← h, ringKrullDim_quotient]
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp hdim.le
  let q := l.head.val.asIdeal
  let Q := q.homogeneousCore G
  have hQ : Q.toIdeal.IsPrime := l.head.val.isPrime.homogeneousCore
  have hIQ : I ≤ Q.toIdeal := hI.toIdeal_homogeneousCore_eq_self.symm.trans_le
    (Ideal.homogeneousCore_mono G ((PrimeSpectrum.mem_zeroLocus _ _).mp l.head.property))
  have hQd : ((e : WithBot ℕ∞) + 1) ≤ ringKrullDim (MvPolynomial (Fin (n + 1)) K ⧸ Q.toIdeal) := by
    let m : LTSeries (PrimeSpectrum.zeroLocus (Q.toIdeal : Set _)) :=
      { length := l.length
        toFun := fun i ↦ ⟨(l i).val, (PrimeSpectrum.mem_zeroLocus _ _).mpr
          ((Ideal.toIdeal_homogeneousCore_le G q).trans (l.monotone (Fin.zero_le i)))⟩
        step := fun i ↦ l.step i }
    have hm := Order.LTSeries.length_le_krullDim m
    change (l.length : WithBot ℕ∞) ≤ _ at hm
    rw [hl, Nat.cast_add, Nat.cast_one, ← ringKrullDim_quotient] at hm
    exact hm
  have hrel : ¬ HomogeneousIdeal.irrelevant G ≤ Q := by
    intro hle
    let B := MvPolynomial (Fin (n + 1)) K ⧸ Q.toIdeal
    have hvars (i : Fin (n + 1)) : X i ∈ Q.toIdeal :=
      hle (HomogeneousIdeal.mem_irrelevant_of_mem G one_pos (ProjSpace.X_mem_one K n i))
    have hmk : Ideal.Quotient.mkₐ K Q.toIdeal = aeval (fun _ : Fin (n + 1) ↦ (0 : B)) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hvars i)
    have hsurj : Function.Surjective (algebraMap K B) := by
      intro a
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K Q.toIdeal a
      refine ⟨constantCoeff f, ?_⟩
      rw [hmk, aeval_zero']
    have hdim0 := (ringKrullDim_le_of_surjective _ hsurj).trans_eq (ringKrullDim_eq_zero_of_field K)
    have hpos : (0 : WithBot ℕ∞) < (e : WithBot ℕ∞) + 1 := by
      rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_zero]
      exact_mod_cast Nat.zero_lt_succ e
    exact (not_le_of_gt hpos) (hQd.trans hdim0)
  let y : Proj G := ⟨Q, hQ, hrel⟩
  obtain ⟨x, hx⟩ : y ∈ Set.range ι :=
    hproj.symm ▸ (ProjectiveSpectrum.mem_zeroLocus G y (I : Set _)).mpr hIQ
  refine ⟨x, (ENat.WithBot.add_le_add_one_right_iff (a := (e : WithBot ℕ∞))).mp ?_⟩
  rw [← hclosure x, hx]
  exact hQd

private theorem componentDimension_of_gradedPolynomial
    {K : Type} [Field K] {Z : Scheme.{0}} {n : ℕ}
    (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) K)) [IsClosedImmersion ι]
    (P : Polynomial ℚ) (hne : P ≠ 0)
    (hgr : ∃ b : ℕ, ∀ d > b,
      (Module.finrank K (projectiveGradedQuotient n
        (ProjectiveCoordinateIdeal.presentationIdeal ι) d) : ℚ) = P.eval (d : ℚ)) :
    IsGreatest (Set.range fun C : irreducibleComponents Z ↦ topologicalKrullDim C.val)
      (P.natDegree : WithBot ℕ∞) := by
  let I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K) :=
    ⟨ProjectiveCoordinateIdeal.presentationIdeal ι,
      ProjectiveCoordinateIdeal.presentationIdeal_homogeneous ι⟩
  have hI : I.toIdeal ≠ ⊤ := by
    intro htop
    obtain ⟨b, hb⟩ := hgr
    apply hne (polynomial_eq_of_eventual_nat_eval_eq P 0 (b + 1) fun d hd ↦ ?_)
    have hr := hb d (Nat.lt_of_succ_le hd)
    change (Module.finrank K (projectiveGradedQuotient n I.toIdeal d) : ℚ) = _ at hr
    haveI : Subsingleton (projectiveGradedQuotient n
        (⊤ : Ideal (MvPolynomial (Fin (n + 1)) K)) d) :=
      Submodule.Quotient.subsingleton_iff.mpr (top_unique (fun _ _ ↦ Submodule.mem_top))
    rw [htop, Module.finrank_zero_of_subsingleton, Nat.cast_zero] at hr
    simpa only [Polynomial.eval_zero] using hr.symm
  obtain ⟨d, hd⟩ := HomogeneousHilbertPolynomialProofs.quotient_dimension_exists_nat I.toIdeal hI
  have hdeg := homogeneousQuotient_hilbertPolynomial_degree I d hd P hgr
  cases d with
  | zero =>
    rw [if_pos rfl] at hdeg
    exact (hne (Polynomial.degree_eq_bot.mp hdeg)).elim
  | succ e =>
    rw [if_neg (Nat.succ_ne_zero e), Nat.succ_sub_one] at hdeg
    have he := Polynomial.natDegree_eq_of_degree_eq_some hdeg
    rw [he]
    exact componentDimensions_of_coordinateRing ι
      (hd.trans (Nat.cast_succ e : ((e + 1 : ℕ) : WithBot ℕ∞) = (e : WithBot ℕ∞) + 1))

/-- The largest dimension of an irreducible component of the embedded fibre is the degree of its
nonzero eventual section polynomial. Source: Hartshorne, Algebraic Geometry (1977), Theorem I.7.5
and §III.9, citation not checked against the text. Use: G34 v1.5, Lemma 6.1 (lem:locus), TeX line
357, checked against source. -/
theorem componentDimension_eq_natDegree
    {K : Type} [Field K] [Algebra ℂ K] {Z : Scheme.{0}} {n : ℕ}
    (ι : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) K)) [IsClosedImmersion ι]
    (P : Polynomial ℚ) (hne : P ≠ 0)
    (hP : ∃ N : ℕ, ∀ d ≥ N,
      let M := (pushforward (ι ≫ ProjSpace.π K n)).obj
        ((pullback (ι ≫ ProjSpace.map ℂ K n)).obj (projectiveDegreeTwist n d))
      Module.Finite Γ(Spec (.of K), ⊤) Γ(M, ⊤) ∧
        (Module.finrank Γ(Spec (.of K), ⊤) Γ(M, ⊤) : ℚ) = P.eval (d : ℚ)) :
    IsGreatest (Set.range fun C : irreducibleComponents Z ↦ topologicalKrullDim C.val)
      (P.natDegree : WithBot ℕ∞) := by
  exact componentDimension_of_gradedPolynomial ι P hne
    (eventualSectionPolynomial_eq_gradedQuotient ι P hP)

private theorem gradedRank_pos_of_nonempty {k : Type} [Field k] {Z : Scheme.{0}}
    [Nonempty Z] {n : ℕ} (j : Z ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k))
    [IsClosedImmersion j] (m : ℕ) :
    0 < Module.finrank k (projectiveGradedQuotient n (ProjectiveCoordinateIdeal.presentationIdeal j) m) := by
  classical
  let x : Z := Classical.choice inferInstance
  let y := j x
  have hy : y ∈ ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin (n + 1)) k)
      (ProjectiveCoordinateIdeal.presentationIdeal j : Set _) :=
    ProjectiveCoordinateIdeal.range_eq_zeroLocus j ▸ (show y ∈ Set.range j from ⟨x, rfl⟩)
  have hI : ProjectiveCoordinateIdeal.presentationIdeal j ≤ y.asHomogeneousIdeal.toIdeal :=
    (ProjectiveSpectrum.mem_zeroLocus _ _ _).mp hy
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), X i ∉ y.asHomogeneousIdeal.toIdeal := by
    by_contra! h
    exact y.not_irrelevant_le ((ProjSpace.irrelevant_le_span_X k n).trans
      (Ideal.span_le.mpr (Set.range_subset_iff.mpr h)))
  let V := homogeneousSubmodule (Fin (n + 1)) k m
  let I := ((ProjectiveCoordinateIdeal.presentationIdeal j).restrictScalars k).comap V.subtype
  let a : V := ⟨X i ^ m, (mem_homogeneousSubmodule _ _).mpr (by
    simpa only [Nat.one_mul] using (isHomogeneous_X k i).pow m)⟩
  letI : Module.Finite k V := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin (n + 1)) k m)
  change 0 < Module.finrank k (V ⧸ I)
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨Submodule.Quotient.mk a, fun h => hi (y.isPrime.mem_of_pow_mem m
      (hI ((Submodule.Quotient.mk_eq_zero I).mp h)))⟩

/-- The original polarization polynomial is nonzero with degree the fibre dimension. Source:
Hartshorne, Algebraic Geometry (1977), Chapter I, Theorem 7.5 (citation not checked against the
text), with the substitution by a nonzero multiple for the embedding powers. -/
theorem ampleFibreSections_natDegree {k : Type} [Field k] {Z : Scheme.{0}} {n : ℕ}
    (j : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion j]
    [IsIntegral Z] (L : Z.Modules) (a : ℕ) (ha : 0 < a)
    (hEmb : Nonempty (L.tensorPow a ≅
      (Scheme.Modules.pullback j).obj (ProjSpace.twistingSheaf k n)))
    (P : Polynomial ℚ)
    (hP : ∃ N : ℕ, ∀ m ≥ N,
      (Module.finrank k
        (Scheme.Modules.sectionModuleOverBase (j ≫ ProjSpace.π k n) (L.tensorPow m) ⊤) : ℚ) =
          P.eval (m : ℚ)) :
    P ≠ 0 ∧ topologicalKrullDim Z = (P.natDegree : WithBot ℕ∞) := by
  obtain ⟨e⟩ := hEmb
  obtain ⟨N, hN⟩ := hP
  obtain ⟨B, hB⟩ := gradedTwistQuotient_equiv_eventually k j
  let Q := P.comp (Polynomial.C (a : ℚ) * Polynomial.X)
  have hgr : ∃ b : ℕ, ∀ m > b,
      (Module.finrank k (projectiveGradedQuotient n
        (ProjectiveCoordinateIdeal.presentationIdeal j) m) : ℚ) = Q.eval (m : ℚ) := by
    refine ⟨max N B, fun m hm => ?_⟩
    obtain ⟨em, -⟩ := hB m ((le_max_right N B).trans hm.le)
    let τ := AmpleFibreSections.embeddingTwistIso j L a e m
    have hNm : N ≤ a * m := ((le_max_left N B).trans hm.le).trans
      (Nat.le_mul_of_pos_left m ha)
    calc
      _ = (Module.finrank k (sectionModuleOverBase (j ≫ ProjSpace.π k n)
          (L.tensorPow (a * m)) ⊤) : ℚ) :=
        congrArg (fun r : ℕ => (r : ℚ))
          (em.finrank_eq.trans (ProjectiveFibreEulerField.sectionModuleOverBase_top_of_iso
            (j ≫ ProjSpace.π k n) τ).2.symm)
      _ = P.eval ((a * m : ℕ) : ℚ) := hN _ hNm
      _ = Q.eval (m : ℚ) := by
        rw [show Q = P.comp (Polynomial.C (a : ℚ) * Polynomial.X) from rfl,
          Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Nat.cast_mul]
  have hQ : Q ≠ 0 := by
    intro hz
    obtain ⟨b, hb⟩ := hgr
    have he := hb (b + 1) (Nat.lt_succ_self b)
    rw [hz, Polynomial.eval_zero] at he
    have hr : 0 < (Module.finrank k (projectiveGradedQuotient n
        (ProjectiveCoordinateIdeal.presentationIdeal j) (b + 1)) : ℚ) :=
      Nat.cast_pos.mpr (gradedRank_pos_of_nonempty j (b + 1))
    exact hr.ne' he
  have hP₀ : P ≠ 0 := fun hz => hQ (by simpa only [Q, hz, Polynomial.zero_comp])
  have hdeg : Q.natDegree = P.natDegree := by
    rw [show Q = P.comp (Polynomial.C (a : ℚ) * Polynomial.X) from rfl,
      Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ (ne_of_gt (Nat.cast_pos.mpr ha)),
      Nat.mul_one]
  obtain ⟨C, hC⟩ := (componentDimension_of_gradedPolynomial j Q hQ hgr).1
  let Y : Set Z := C.val
  have hY : Y ∈ irreducibleComponents Z := C.property
  have htop : Y = Set.univ := by
    simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using hY
  change topologicalKrullDim Y = (Q.natDegree : WithBot ℕ∞) at hC
  have hdim : topologicalKrullDim Z = topologicalKrullDim Y := by
    rw [htop]
    exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Z).isHomeomorph).symm
  exact ⟨hP₀, hdim.trans (hC.trans (congrArg (fun m : ℕ => (m : WithBot ℕ∞)) hdeg))⟩

#print axioms eventualSectionPolynomial_eq_gradedQuotient
#print axioms componentDimension_eq_natDegree
#print axioms ampleFibreSections_natDegree

end GeometricFibreDimension

end HodgeLean.Foundations.Library.Hilbert
