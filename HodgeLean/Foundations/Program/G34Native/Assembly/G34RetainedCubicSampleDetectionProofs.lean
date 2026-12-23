module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSampleDefs
import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodGraphQuotient
import HodgeLean.Foundations.Program.SchoenCycleS3LinearPoints
import HodgeLean.Foundations.Program.SchoenPolynomialProjectivePermutations
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import HodgeLean.Foundations.Library.Hilbert.HilbertClosedEmbeddingProofs
import all HodgeLean.Foundations.Library.Hilbert.ProjectiveCoordinateIdeal
import all HodgeLean.Foundations.Library.Hilbert.ComplexProjKernelEvaluationProofs

/-! # Detection of the restricted twist by the retained cover lifts -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HodgeLean.Papers
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Program (s2_polynomialProjectiveSpaceIso s2_polynomialProjectiveSpaceIso_toBase
  s2_polynomialProjectiveSpaceIso_snd s2_polynomialIntegralCoordinates
  s2_polynomialIntegralCoordinates_X s2_polynomialIntegralCoordinates_irrelevant
  s2e_polynomialEvaluationPoint s2e_polynomialEvaluationPoint_mem)
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
  (testAt mem_J_homogeneous)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.G34RetainedCubicSampleDetection

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ

private theorem polynomial_comparison (n : ℕ) :
    (ProjSpace.projectiveSpaceIso ℂ n).hom =
      (s2_polynomialProjectiveSpaceIso ℂ (Fin (n + 1))).inv := by
  let e := s2_polynomialProjectiveSpaceIso ℂ (Fin (n + 1))
  have h : ProjSpace.projectiveSpaceComparison ℂ n = e.hom := by
    apply pullback.hom_ext
    · change ProjSpace.projectiveSpaceComparison ℂ n ≫ ProjectiveSpace.toBase _ _ =
        e.hom ≫ ProjectiveSpace.toBase _ _
      rw [ProjSpace.projectiveSpaceComparison_toBase, s2_polynomialProjectiveSpaceIso_toBase]
      rfl
    · let : Algebra (ULift ℤ) ℂ := ProjSpace.integerCoefficientAlgebra ℂ
      have hf : ProjSpace.mvMapGraded (ULift ℤ) ℂ n =
          s2_polynomialIntegralCoordinates ℂ (Fin (n + 1)) := by
        apply GradedRingHom.toRingHom_injective
        apply MvPolynomial.ringHom_ext
        · intro c
          change MvPolynomial.map (algebraMap (ULift ℤ) ℂ) (C c) =
            (s2_polynomialIntegralCoordinates ℂ (Fin (n + 1))) (C c)
          rw [map_C]
          change C (c.down : ℂ) = (eval₂Hom _ _) (C c)
          rw [eval₂Hom_C]
          exact (map_intCast (C : ℂ →+* MvPolynomial (Fin (n + 1)) ℂ) c.down)
        · intro i
          change MvPolynomial.map (algebraMap (ULift ℤ) ℂ) (X i) =
            (s2_polynomialIntegralCoordinates ℂ (Fin (n + 1))) (X i)
          rw [map_X, s2_polynomialIntegralCoordinates_X]
      calc
        _ = ProjSpace.map (ULift ℤ) ℂ n := ProjSpace.projectiveSpaceComparison_snd ℂ n
        _ = Proj.map (s2_polynomialIntegralCoordinates ℂ (Fin (n + 1)))
            (s2_polynomialIntegralCoordinates_irrelevant ℂ (Fin (n + 1))) := by
          rw [ProjSpace.map_eq]
          congr 1
        _ = _ := (s2_polynomialProjectiveSpaceIso_snd ℂ (Fin (n + 1))).symm
  apply (cancel_mono e.hom).mp
  rw [e.inv_hom_id, ← h]
  exact (ProjSpace.projectiveSpaceIso ℂ n).hom_inv_id

private theorem complexPoint_cover_surjective (w : wtr_Domain 4) :
    Function.Surjective (fun z : Cover ↦
      theta w (QuotientAddGroup.mk ((filtration w).mkQ (graphQuotientLift z)))) := by
  intro p
  obtain ⟨t, rfl⟩ := (theta w).surjective p
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨u, rfl⟩ := (filtration w).mkQ_surjective v
  refine ⟨graphQuotientCoordinates w u, ?_⟩
  have h : (filtration w).mkQ u =
      (filtration w).mkQ (graphQuotientLift (graphQuotientCoordinates w u)) :=
    (Submodule.Quotient.eq (filtration w)).mpr (graphQuotientCoordinates_remainder_mem w u)
  rw [h]

private theorem eval_zero_iff_prime {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain)
    (z : Cover) {d : ℕ} (a : homogeneousSubmodule (Fin ((graphCubeFrameAt b).n + 1)) ℂ d) :
    let p := theta w.val (QuotientAddGroup.mk ((filtration w.val).mkQ (graphQuotientLift z)))
    a.val ∈ (retainedCubicImmersion w p.underlying).asHomogeneousIdeal ↔
      retainedCubicSampleEval (id : Cover → Cover) w a z = 0 := by
  let C := graphCubeFrameAt b
  obtain ⟨hv, hz⟩ := ((C.chart.2.2 w).choose_spec.2.2 z)
  let p := theta w.val (QuotientAddGroup.mk ((filtration w.val).mkQ (graphQuotientLift z)))
  have h : retainedCubicImmersion w p.underlying = s2e_polynomialEvaluationPoint (C.values (w, z)) hv := by
    change ((p.left ≫ (C.chart.2.2 w).choose) ≫ (ProjSpace.projectiveSpaceIso ℂ C.n).hom)
      (IsLocalRing.closedPoint ℂ) = _
    rw [hz, polynomial_comparison]
    rfl
  dsimp only
  rw [h]
  change a.val ∈ (s2e_polynomialEvaluationPoint (C.values (w, z)) hv).asHomogeneousIdeal ↔
    aeval (C.values (w, z)) a.val = 0
  rw [aeval_eq_eval]
  exact s2e_polynomialEvaluationPoint_mem _ hv a.val a.property

set_option maxHeartbeats 400000 in
private theorem all_chartRatios_zero_iff_image_vanishes {n d : ℕ} {Z : Scheme}
    [IsReduced Z] (i : Z ⟶ (degreeProjectiveSpace n).left)
    (a : homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    (∀ r : Fin (n + 1), testAt i d r a = 0) ↔
      ∀ x : Z, a.val ∈ (i x).asHomogeneousIdeal := by
  classical
  let Y := (degreeProjectiveSpace n).left
  have hchart (r : Fin (n + 1)) (x : Z) :
      x ∈ Z.basicOpen (testAt i d r a) ↔
        X r ∉ (i x).asHomogeneousIdeal ∧ a.val ∉ (i x).asHomogeneousIdeal := by
    let t := ProjSpace.homogeneousRatioSection ℂ n d a r
    change x ∈ Z.basicOpen ((i.app _).hom t) ↔ _
    rw [← i.preimage_basicOpen, i.mem_preimage]
    by_cases hr : X r ∉ (i x).asHomogeneousIdeal
    · have hr' := ProjectiveCoordinateIdeal.notMem_basicOpen_ratio r (i x) hr a
      exact ⟨fun hx ↦ ⟨hr, fun ha ↦ (hr'.mpr ha) hx⟩,
        fun hx ↦ by_contra fun hn ↦ hx.2 (hr'.mp hn)⟩
    · refine iff_of_false (fun h ↦ hr ?_) (fun h ↦ hr h.1)
      exact Y.basicOpen_le t h
  constructor
  · intro hr x
    obtain ⟨r, hr'⟩ : ∃ r : Fin (n + 1), X r ∉ (i x).asHomogeneousIdeal := by
      by_contra! h
      exact (i x).not_irrelevant_le ((ProjSpace.irrelevant_le_span_X ℂ n).trans
        (Ideal.span_le.mpr (Set.range_subset_iff.mpr h)))
    by_contra h
    have hx := (hchart r x).mpr ⟨hr', h⟩
    rw [hr r, Scheme.basicOpen_zero] at hx
    exact hx
  · intro h r
    apply eq_zero_of_basicOpen_eq_bot
    apply bot_unique
    intro x hx
    exact False.elim (((hchart r x).mp hx).2 (h x))

set_option maxHeartbeats 400000 in
/-- Vanishing at all cover lifts detects the actual twisted restriction on the reduced
native fibre. Its scheme points are detected on the standard charts.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX lines 149–151,
checked against source. -/
theorem allCover_kernel {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain) (d : ℕ) :
    (retainedCubicSampleEval (d := d) (id : Cover → Cover) w).ker = (retainedCubicRestriction w d).ker := by
  let T := (boundary_g34_universalFamily.univ w.val).X
  let i := retainedCubicImmersion w
  have : IsClosedImmersion ((graphCubeFrameAt b).chart.2.2 w).choose :=
    ((graphCubeFrameAt b).chart.2.2 w).choose_spec.1
  have : IsClosedImmersion i := IsClosedImmersion.comp _ _
  let J := i.ker
  have : IsIso i.toImage := HilbertClosedEmbeddingProofs.isIso_toImage_of_isClosedImmersion i
  let e : T.left ≅ J.subscheme := asIso i.toImage
  have he : e.hom ≫ J.subschemeι = i := i.toImage_imageι
  have : IsIntegral T.left := (boundary_g34_universalFamily.univ w.val).integral
  have : LocallyOfFiniteType T.hom :=
    inferInstanceAs (LocallyOfFiniteType (boundary_g34_universalFamily.univ w.val).X.hom)
  have : IsReduced J.subscheme := isReduced_of_isOpenImmersion e.inv
  obtain ⟨I, hI⟩ := complexProj_exists_saturatedIdeal J
  ext a
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  have hrestriction : retainedCubicRestriction w d a = 0 ↔ a.val ∈ I.ideal := by
    change (((pullbackPushforwardAdjunction J.subschemeι).unit.app
        (projectiveDegreeTwist (graphCubeFrameAt b).n d)).app ⊤)
        (projectiveTwistSectionEquiv ℂ (graphCubeFrameAt b).n d a) = 0 ↔ _
    rw [projectiveTwistSectionEquiv_apply]
    exact ComplexProjKernelEvaluationProofs.polynomial_global_kernel hI a
  have hratios : a.val ∈ I.ideal ↔ ∀ r, testAt J.subschemeι d r a = 0 := by
    change a ∈ equationSpace _ I.ideal d ↔ _
    rw [equationSpace_eq_closedImmersionKernel hI d]
    exact mem_J_homogeneous J.subschemeι a.property
  have hrestrict := hrestriction.trans
    (hratios.trans (all_chartRatios_zero_iff_image_vanishes J.subschemeι a))
  refine Iff.trans ?_ hrestrict.symm
  constructor
  · intro ha x
    let U := i ⁻¹ᵁ Proj.basicOpen _ a.val
    have hx : a.val ∈ (i (e.inv x)).asHomogeneousIdeal := by
      by_contra hx
      have hnonempty : (U : Set T.left).Nonempty := ⟨e.inv x, hx⟩
      obtain ⟨p, hp⟩ : ∃ p : ComplexPoint T, p.underlying ∈ U := by
        let : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
        obtain ⟨y, hyU, hyClosed⟩ := nonempty_inter_closedPoints hnonempty U.2.isLocallyClosed
        let f := (pointEquivClosedPoint T.hom).symm ⟨y, hyClosed⟩
        let p : ComplexPoint T := Over.homMk f.1 f.2
        have hp : p.underlying = y := pointOfClosedPoint_apply T.hom y hyClosed _
        exact ⟨p, hp.symm ▸ hyU⟩
      obtain ⟨z, rfl⟩ := complexPoint_cover_surjective w.val p
      exact hp ((eval_zero_iff_prime w z a).mpr (congrFun ha z))
    have hinv : e.inv ≫ i = J.subschemeι := by rw [← he, Iso.inv_hom_id_assoc]
    exact congrArg (fun f : J.subscheme ⟶ _ ↦ f x) hinv ▸ hx
  · intro h
    funext z
    let p := theta w.val (QuotientAddGroup.mk ((filtration w.val).mkQ (graphQuotientLift z)))
    have hz := h (e.hom p.underlying)
    have hpoint : J.subschemeι (e.hom p.underlying) = i p.underlying :=
      congrArg (fun f : T.left ⟶ _ ↦ f p.underlying) he
    exact (eval_zero_iff_prime w z a).mp (hpoint ▸ hz)

#print axioms allCover_kernel

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.G34RetainedCubicSampleDetection
