module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34NativeWitnessUnitsDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimInterface
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimAffineClassifiersProofs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicDegree
import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicGrassmannian
import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicMarked
import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicNormalize
import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicPolynomial
import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSample
import HodgeLean.Foundations.Program.G34Native.BoundaryPeriodCubeCanonical
import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicEvaluatedIdeal
import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSpecialization
import HodgeLean.Foundations.Library.Hilbert.ProjectiveCoordinateIdeal
import HodgeLean.Foundations.Library.Hilbert.ProjectiveGradedSectionMapProofs
import HodgeLean.Foundations.Program.SchoenCycleS3LinearPoints
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_projPresentation_pullback_sigma_eq_toProj_eq

/-! # Proofs for the G34 native witness units -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeLean.Papers
open AlgebraicGeometry.Scheme.Modules MvPolynomial
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
open scoped ContDiff Manifold TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

open G34PaperHmwc G34PaperModuliA2W G34CTrimAffineClassifiersProofs

local notation "N[" b "]" => GraphCubeFrameData.n (graphCubeFrameAt b)
local notation "Model" => (Fin (4 ^ 2) → ℂ)
local notation "Cover" => ((Fin 4 ⊕ Fin 4) → ℂ)
local notation "centre[" b "]" =>
  Subtype.mk b (GraphCubeFrameData.center_mem (graphCubeFrameAt b))
local notation "chartF[" b ", " F "]" => g34_atChartRank (g34_graphCubeFrameAt_rank b) F

namespace G34NativeWitnessUnitsProofs

theorem markedFibres_retainedLine_aux
    {n : ℕ} (D : MarkedFibres n) {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain) :
    Nonempty (((Scheme.Modules.pullback ((D.objIso w.val).hom.left ≫ retainedCubicImmersion w)).obj
      (ProjSpace.twistingSheaf ℂ N[b])) ≅ (D.obj w.val).pol) := by
  let e := D.objIso w.val
  let j := retainedCubicImmersion w
  let M := ProjSpace.twistingSheaf ℂ N[b]
  let L := (D.obj w.val).pol
  obtain ⟨eCubic⟩ := D.cubic w.val
  obtain ⟨_, _, _, ⟨eOverlap⟩⟩ := graphCubeFrame_pullback_twistingSheaf_iso
    (graphCubeFrameAt w.val) (graphCubeFrameAt b) (graphCubeFrameAt w.val).center_mem w.property
  have hInv : e.hom.left ≫ e.inv.left = 𝟙 (D.obj w.val).A :=
    congrArg Over.Hom.left e.hom_inv_id
  exact ⟨(pullbackComp e.hom.left j).symm.app M ≪≫
    (Scheme.Modules.pullback e.hom.left).mapIso (eCubic ≪≫ eOverlap).symm ≪≫
    (pullbackComp e.hom.left e.inv.left).app L ≪≫
    (pullbackCongr hInv).app L ≪≫ (pullbackId _).app L⟩

theorem markedFibres_retainedDegreeData_aux
    {n : ℕ} (hn : 3 ≤ n) (D : MarkedFibres n) (b : wtr_Domain 4) :
    ∃ d k : ℕ, RetainedNativeDegree b d k := by
  let W : TopologicalSpace.Opens (graphCubeFrameAt b).domain := ⊤
  have hCentre : centre[b] ∈ W := Set.mem_univ _
  have hPoly := retainedCubic_hasGeometricHilbertPolynomial hn W hCentre
    (fun w ↦ D.obj w.val.val) (fun w ↦ D.adapted w.val.val)
    (fun w ↦ D.objIso w.val.val) (fun w ↦ markedFibres_retainedLine_aux D w.val)
  obtain ⟨d, k, hPos, hRank, hDegree⟩ := retainedCubic_exists_uniformDegree W hCentre hPoly
  exact ⟨d, k, {
    positive := hPos
    rank_eq := hRank
    surjective := fun w ↦ (hDegree ⟨w, Set.mem_univ w⟩).1
    nextSurjective := fun w ↦ (hDegree ⟨w, Set.mem_univ w⟩).2.1
    rank := fun w ↦ (hDegree ⟨w, Set.mem_univ w⟩).2.2.1
    nextRank := fun w ↦ (hDegree ⟨w, Set.mem_univ w⟩).2.2.2.1
    generates := fun w ↦ (hDegree ⟨w, Set.mem_univ w⟩).2.2.2.2
    polynomial := fun w ↦ hPoly ⟨w, Set.mem_univ w⟩ }⟩

theorem retainedCubicMarkValues_holomorphic_aux
    {b : wtr_Domain 4} (n : ℕ) {d k : ℕ}
    (sample : Fin k → Cover) (pivot : Fin k → RetainedCubicMonomial N[b] d) :
    (∀ j, ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Fin (N[b] + 1) → ℂ) ω
      (fun w : (graphCubeFrameAt b).domain ↦ retainedCubicMarkValues n w j)) ∧
    ∀ a l, ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) ω
      (fun w : (graphCubeFrameAt b).domain ↦ retainedCubicSampleMinor sample pivot w a l) := by
  let C := graphCubeFrameAt b
  have hshift (l : weil_period_Lattice (Fin 4 ⊕ Fin 4)) :
      ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Cover) ω
        (fun τ : wtr_Domain 4 ↦ graphPeriodShift τ l) := by
    have hperiod : ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Model) ω
        (fun τ : wtr_Domain 4 ↦ (τ : Model)) := contMDiff_subtype_val
    have hentry (i j : Fin 4) : ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) ω
        (fun τ : wtr_Domain 4 ↦ wtr_toMat 4 τ i j) :=
      contMDiff_pi_module_iff.mp hperiod _
    let spectral (s : ℂ) (i : Fin 4 ⊕ Fin 4) : ℂ :=
      (2 * (weil_period_normalization 3 1 i : ℂ))⁻¹ *
        weil_period_spectral s i (b2_incl (weil_period_Lattice (Fin 4 ⊕ Fin 4)) l)
    apply contMDiff_pi_module_iff.mpr
    rintro (j | j)
    · change ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) ω
        (fun τ : wtr_Domain 4 ↦ graphPeriodShift τ l (Sum.inl j))
      simp only [graphPeriodShift, graphQuotientCoordinates, LinearMap.pi_apply, Sum.elim_inl,
        LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact contMDiff_const.sub
        (ContMDiff.sum fun i _ ↦ (hentry i j).mul (contMDiff_const (c := spectral 1 _)))
    · change ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) ω
        (fun τ : wtr_Domain 4 ↦ graphPeriodShift τ l (Sum.inr j))
      simp only [graphPeriodShift, graphQuotientCoordinates, LinearMap.pi_apply, Sum.elim_inr,
        LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact contMDiff_const.sub
        (ContMDiff.sum fun i _ ↦ (hentry j i).mul (contMDiff_const (c := spectral (-1) _)))
  constructor
  · intro j
    have hlift : ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Cover) ω
        (fun w : C.domain ↦ retainedCubicMarkLift n w.val j) := by
      induction j using Fin.cases with
      | zero => exact contMDiff_const (c := (0 : Cover))
      | succ i =>
        let l := Pi.basisFun ℤ ((Fin 4 ⊕ Fin 4) × Fin 2)
          (Fintype.equivOfCardEq (by decide) i)
        let scale : Cover →L[ℂ] Cover := (n : ℂ)⁻¹ • ContinuousLinearMap.id ℂ Cover
        have hscale : ContMDiff 𝓘(ℂ, Cover) 𝓘(ℂ, Cover) ω scale :=
          scale.contDiff.contMDiff
        exact hscale.comp ((hshift l).comp contMDiff_subtype_val)
    exact C.holomorphic.comp (contMDiff_id.prodMk hlift)
  · intro a l
    have hpair : ContMDiff 𝓘(ℂ, Model) (𝓘(ℂ, Model).prod 𝓘(ℂ, Cover)) ω
        (fun w : C.domain ↦ (w, sample a)) := contMDiff_id.prodMk contMDiff_const
    have hvalues := C.holomorphic.comp hpair
    have hcoordinate := contMDiff_pi_module_iff.mp hvalues
    change ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) ω
      (fun w : C.domain ↦ aeval (C.values (w, sample a)) (monomial (pivot l).val (1 : ℂ)))
    simp only [aeval_monomial, map_one, one_mul, Finsupp.prod]
    exact contMDiff_finsetProd fun i _ ↦ (hcoordinate i).pow _

theorem retainedCubic_exists_detectingCoefficients_holomorphic_aux
    {b : wtr_Domain 4} (n : ℕ) {d k s : ℕ}
    (W : TopologicalSpace.Opens (graphCubeFrameAt b).domain) (hb : centre[b] ∈ W)
    (sample : Fin k → Cover) (pivot : Fin k → RetainedCubicMonomial N[b] d)
    (B : Fin s → Fin k → (graphCubeFrameAt b).domain → ℂ)
    (hB : ∀ j l, ContMDiffOn 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) ω (B j l) W)
    (c : Fin 17 → Fin (N[b] + 1))
    (hc : ∀ (w : W) j, retainedCubicMarkValues n w.val j (c j) ≠ 0)
    {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (q : W → R →ₐ[ℂ] ℂ)
    (hq : ∀ r, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : W ↦ q w r))
    (δ : R)
    (hδ : ∀ w : W, MvPolynomial.eval₂ (q w).toRingHom
      (retainedCubicJointEntries c (retainedCubicSampleMinor sample pivot w.val).det
        (fun j l ↦ B j l w.val) (retainedCubicMarkValues n w.val))
      (retainedCubicJointDenominator N[b] s k δ) ≠ 0) :
    ∃ (R₀ : Type) (ring : CommRing R₀), letI := ring
      ∃ (alg : Algebra ℂ R₀), letI := alg
        ∃ (a₀ : R →ₐ[ℂ] R₀) (q₀ : W → R₀ →ₐ[ℂ] ℂ)
          (A : A3MarkedPivots N[b] a₀ q q₀ ⟨centre[b], hb⟩)
          (rows : Fin s ≃ Fin A.degreeRows) (cols : Fin k ≃ Fin A.degreeColumns),
          Algebra.FiniteType ℂ R₀ ∧ A.c = c ∧
          A.v = (fun w ↦ retainedCubicMarkValues n w.val) ∧
          A.p = (fun w ↦ retainedCubicMarkImage n w.val) ∧
          (∀ w j l, A.BAt w (rows j) (cols l) = B j l w.val) ∧
          ∀ x, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : W ↦ q₀ w x) := by
  obtain ⟨R₀, ring, alg, a₀, q₀, A, rows, cols, hft, heq, hv, hp, hentries, hhol⟩ :=
    retainedCubic_exists_detectingCoefficients n W hb sample pivot B c hc q δ hδ
  exact ⟨R₀, ring, alg, a₀, q₀, A, rows, cols, hft, heq, hv, hp, hentries, hhol hB hq⟩

theorem retainedCubic_nativeCoefficientChart_aux
    {b : wtr_Domain 4} (n : ℕ) {d k : ℕ} (hDegree : RetainedNativeDegree b d k) :
    Nonempty (RetainedNativeCoefficientChart b n d k) := by
  obtain ⟨s, sample, order, W, hb, _, hdet, hker⟩ :=
    retainedCubic_exists_fixedSamples (b := b) (d := d) (k := k) ⊤
      (TopologicalSpace.Opens.mem_top centre[b])
      (fun w ↦ ⟨hDegree.surjective w.val, hDegree.rank w.val⟩)
  obtain ⟨B, hB, hnormalize⟩ :=
    retainedCubic_exists_normalizedMonomials W sample order hdet hker
  obtain ⟨W₀, hb₀, hle, c, hdet₀, hc, hδ₀⟩ :=
    retainedCubic_exists_markedPivots n W hb sample (order ∘ Sum.inl) B hdet
      (fun _ ↦ AlgHom.id ℂ ℂ) 1 continuous_const one_ne_zero
  obtain ⟨R₀, ring, alg, a₀, q₀, A, rows, cols, hft, _, _, hp, hentries, hhol⟩ :=
    retainedCubic_exists_detectingCoefficients_holomorphic_aux n W₀ hb₀ sample (order ∘ Sum.inl)
      B (fun j l ↦ (hB j l).mono hle) c hc (fun _ ↦ AlgHom.id ℂ ℂ)
      (fun _ ↦ mdifferentiable_const) 1 hδ₀
  let _ : CommRing R₀ := ring
  let _ : Algebra ℂ R₀ := alg
  obtain ⟨i, _, hquot⟩ :=
    retainedCubic_exists_degreeGrassmannian W₀ sample order q₀
      (fun j l ↦ A.B (rows j) (cols l)) hdet₀ (fun w ↦ hker ⟨w.val, hle w.property⟩) (by
        intro w a j
        simpa only [A.eval_B, hentries] using (hnormalize ⟨w.val, hle w.property⟩).1 a j)
  exact ⟨{
    W := W₀
    w₀ := ⟨centre[b], hb₀⟩
    centre := rfl
    R₀ := R₀
    ring := ring
    algebra := alg
    finiteType := hft
    a₀ := a₀
    q₀ := q₀
    pivots := A
    marks := fun w j ↦ congrFun (congrFun hp w) j
    holomorphic := hhol
    i := i
    s := s
    order := order
    rows := rows
    cols := cols
    quotient := hquot }⟩

theorem retainedCubic_nativeFlatChart_aux
    {b : wtr_Domain 4} {n d k : ℕ} (hDegree : RetainedNativeDegree b d k)
    (C : RetainedNativeCoefficientChart b n d k) :
    Nonempty (RetainedCubicFlatChart C.pivots C.i) := by
  obtain ⟨hIdeal, hPolynomial⟩ :=
    retainedCubic_evaluatedIdeal C.W C.q₀ C.i C.order
      (fun j l ↦ C.pivots.B (C.rows j) (C.cols l)) C.quotient
      (fun w ↦ hDegree.surjective w.val) (fun w ↦ hDegree.generates w.val)
      (fun w ↦ hDegree.polynomial w.val)
  exact retainedCubic_exists_flatChart hDegree.positive C.pivots C.i
    (fun r ↦ (C.holomorphic r).continuous) hIdeal hPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 400000 in
private theorem retainedPresentation
    {n : ℕ} (D : MarkedFibres n) {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain)
    (eL : (Scheme.Modules.pullback ((D.objIso w.val).hom.left ≫ retainedCubicImmersion w)).obj
      (ProjSpace.twistingSheaf ℂ N[b]) ≅ (D.obj w.val).pol) :
    let X := D.obj w.val
    let j := (D.objIso w.val).hom.left ≫ retainedCubicImmersion w
    ∃ P : X.pol.ProjPresentation X.f N[b],
      P.toProj = j ∧
      ∀ i, P.σ i = eL.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
          (ProjSpace.twistingSheaf ℂ N[b])).app ⊤ (ProjSpace.twistingCoordinateSection ℂ N[b] i)) := by
  classical
  intro X j
  let L := ProjSpace.twistingSheaf ℂ N[b]
  have hbase : j ≫ ProjSpace.π ℂ N[b] = X.f := by
    change ((D.objIso w.val).hom.left ≫
      ((graphCubeFrameAt b).chart.2.2 w).choose ≫ (ProjSpace.projectiveSpaceIso ℂ N[b]).hom) ≫
        ProjSpace.π ℂ N[b] = X.f
    simp only [Category.assoc, ProjSpace.projectiveSpaceIso_hom_π,
      ((graphCubeFrameAt b).chart.2.2 w).choose_spec.2.1]
    exact Over.w (D.objIso w.val).hom
  obtain ⟨P, hσ, hP⟩ :=
    HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq
      j (ProjSpace.twistingSheafPresentation ℂ N[b])
  have hrestr {V : X.A.Opens} (s : Γ((Scheme.Modules.pullback j).obj L, ⊤)) :
      X.pol.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (eL.hom.app ⊤ s) =
        eL.hom.app V (((Scheme.Modules.pullback j).obj L).presheaf.map
          (homOfLE (le_top : V ≤ ⊤)).op s) := by
    exact (ConcreteCategory.congr_hom
      (eL.hom.mapPresheaf.naturality (homOfLE (le_top : V ≤ ⊤)).op) s).symm
  refine ⟨{
    σ := fun i ↦ eL.hom.app ⊤ (P.σ i)
    toProj := P.toProj
    toProj_π := P.toProj_π.trans hbase
    frame := ?_
    app_ratio_smul := ?_ }, hP.trans (Category.comp_id j), fun i ↦ ?_⟩
  · intro i V hV
    have he : Function.Bijective (eL.hom.app V) :=
      ConcreteCategory.bijective_of_isIso (eL.hom.app V)
    have hframe :
        (fun g : Γ(X.A, V) ↦ g • X.pol.presheaf.map
          (homOfLE (le_top : V ≤ ⊤)).op (eL.hom.app ⊤ (P.σ i))) =
        (eL.hom.app V) ∘ (fun g : Γ(X.A, V) ↦ g • ((Scheme.Modules.pullback j).obj L).presheaf.map
          (homOfLE (le_top : V ≤ ⊤)).op (P.σ i)) := by
      funext g
      rw [Function.comp_apply, hrestr, Scheme.Modules.Hom.app_smul]
    rw [hframe]
    exact he.comp (P.frame i V hV)
  · intro i k
    rw [hrestr, hrestr, ← Scheme.Modules.Hom.app_smul, P.app_ratio_smul]
  · exact congrArg (eL.hom.app ⊤) (hσ i)

private def sectionCombination {m : ℕ} {Y : Scheme} (f : Y ⟶ Spec ↧ℂ) (M : Y.Modules)
    (V : Y.Opens) (σ : Fin m → Γ(M, V)) :
    (Fin m → ℂ) →ₗ[ℂ] sectionModuleOverBase f M V where
  toFun a := ∑ i, a i • (show sectionModuleOverBase f M V from σ i)
  map_add' a c := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ add_smul (a i) (c i) (show sectionModuleOverBase f M V from σ i)
  map_smul' r a := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_smul r (a i) (show sectionModuleOverBase f M V from σ i)

open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
  (mem_J_homogeneous)

set_option maxHeartbeats 400000 in
private theorem linearForm_mem_presentationIdeal {N : ℕ} {Y : Scheme} {M : Y.Modules}
    {f : Y ⟶ Spec ↧ℂ} (P : M.ProjPresentation f N) (a : Fin (N + 1) → ℂ)
    (hzero : sectionCombination f M ⊤ P.σ a = 0) :
    (∑ i, a i • (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ)) ∈
      ProjectiveCoordinateIdeal.presentationIdeal P.toProj := by
  classical
  let coordinate (i : Fin (N + 1)) : homogeneousSubmodule (Fin (N + 1)) ℂ 1 :=
    ⟨MvPolynomial.X i, ProjSpace.X_mem_one ℂ N i⟩
  let q := ∑ i, a i • coordinate i
  have hq : (q : MvPolynomial (Fin (N + 1)) ℂ) = ∑ i, a i • MvPolynomial.X i := by
    simp only [q, Submodule.coe_sum, Submodule.coe_smul, coordinate]
  rw [← hq]
  change q.val ∈ _
  apply (mem_J_homogeneous P.toProj q.property).mpr
  intro i
  let U := ProjSpace.standardOpen ℂ N i
  let V := P.toProj ⁻¹ᵁ U
  let frame := M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (P.σ i)
  let ratio : homogeneousSubmodule (Fin (N + 1)) ℂ 1 →+ Γ(Proj
      (homogeneousSubmodule (Fin (N + 1)) ℂ), U) :=
    { toFun := fun p ↦ ProjSpace.homogeneousRatioSection ℂ N 1 p i
      map_zero' := ProjSpace.homogeneousRatioSection_zero ℂ N 1 i
      map_add' := fun p q ↦ ProjSpace.homogeneousRatioSection_add ℂ N 1 p q i }
  change P.toProj.app U (ratio q) = 0
  let restriction := sectionRestrictionOverBase f M (le_top : V ≤ ⊤)
  have hrest : (∑ k, a k • restriction (P.σ k)) = 0 := by
    have h := congrArg restriction hzero
    change restriction (∑ k, a k • (show sectionModuleOverBase f M ⊤ from P.σ k)) =
      restriction 0 at h
    rw [map_sum, map_zero] at h
    exact (Finset.sum_congr rfl fun k _ ↦ restriction.map_smul (a k)
      (show sectionModuleOverBase f M ⊤ from P.σ k)).symm.trans h
  apply (P.frame i V le_rfl).injective
  change P.toProj.app U (ratio q) • frame = (0 : Γ(Y, V)) • frame
  rw [zero_smul, show ratio q = ∑ k, ratio (a k • coordinate k) from map_sum ratio ..,
    map_sum, Finset.sum_smul]
  refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) hrest
  change P.toProj.app U (ProjSpace.homogeneousRatioSection ℂ N 1 (a k • coordinate k) i) • frame =
    (f.appLE ⊤ V le_top ((Scheme.ΓSpecIso ↧ℂ).inv.hom (a k))) •
      M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (P.σ k)
  rw [ProjectiveGradedSectionMapProofs.homogeneousRatioSection_smul, map_mul, mul_smul]
  have hcoeff : P.toProj.app U ((ProjSpace.π ℂ N).appLE ⊤ U le_top
      ((Scheme.ΓSpecIso ↧ℂ).inv.hom (a k))) =
      f.appLE ⊤ V le_top ((Scheme.ΓSpecIso ↧ℂ).inv.hom (a k)) := by
    rw [Scheme.Hom.app_eq_appLE]
    change ((ProjSpace.π ℂ N).appLE ⊤ U le_top ≫ P.toProj.appLE U V le_rfl) _ = _
    have comp := Scheme.Hom.appLE_comp_appLE P.toProj (ProjSpace.π ℂ N) ⊤ U V le_top le_rfl
    have hstruct := ProjectiveGradedSectionMapProofs.appLE_eq_of_eq P.toProj_π ⊤ V le_top le_top
    exact ConcreteCategory.congr_hom (comp.trans hstruct) _
  rw [hcoeff]
  exact congrArg (_ • ·) (P.app_ratio_smul i k)

open HodgeLean.Foundations.Program in
private theorem projectiveComparison_on_vectors (N : ℕ) :
    (ProjSpace.projectiveSpaceIso ℂ N).hom =
      (s2_polynomialProjectiveSpaceIso ℂ (Fin (N + 1))).inv := by
  let e := s2_polynomialProjectiveSpaceIso ℂ (Fin (N + 1))
  have h : ProjSpace.projectiveSpaceComparison ℂ N = e.hom := by
    apply pullback.hom_ext
    · change ProjSpace.projectiveSpaceComparison ℂ N ≫ ProjectiveSpace.toBase _ _ =
        e.hom ≫ ProjectiveSpace.toBase _ _
      rw [ProjSpace.projectiveSpaceComparison_toBase, s2_polynomialProjectiveSpaceIso_toBase]
      rfl
    · letI := ProjSpace.integerCoefficientAlgebra ℂ
      have hf : ProjSpace.mvMapGraded (ULift ℤ) ℂ N =
          s2_polynomialIntegralCoordinates ℂ (Fin (N + 1)) := by
        apply GradedRingHom.toRingHom_injective
        apply MvPolynomial.ringHom_ext
        · intro c
          change MvPolynomial.map (algebraMap (ULift ℤ) ℂ) (MvPolynomial.C c) =
            MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c)
          rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
          exact map_intCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (N + 1)) ℂ) c.down
        · intro i
          change ProjSpace.mvMapGraded (ULift ℤ) ℂ N (MvPolynomial.X i) =
            s2_polynomialIntegralCoordinates ℂ (Fin (N + 1)) (MvPolynomial.X i)
          rw [ProjSpace.mvMapGraded_X, s2_polynomialIntegralCoordinates_X]
      calc
        _ = ProjSpace.map (ULift ℤ) ℂ N := ProjSpace.projectiveSpaceComparison_snd ℂ N
        _ = Proj.map (s2_polynomialIntegralCoordinates ℂ (Fin (N + 1)))
            (s2_polynomialIntegralCoordinates_irrelevant ℂ (Fin (N + 1))) := by
          rw [ProjSpace.map_eq]
          congr 1
        _ = _ := (s2_polynomialProjectiveSpaceIso_snd ℂ (Fin (N + 1))).symm
  apply (cancel_mono e.hom).mp
  rw [e.inv_hom_id, ← h]
  exact (ProjSpace.projectiveSpaceIso ℂ N).hom_inv_id

set_option maxHeartbeats 400000 in
theorem retainedCubic_coordinateCombination_vanishes_aux
    {n : ℕ} (D : MarkedFibres n) {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain)
    (eL : (Scheme.Modules.pullback ((D.objIso w.val).hom.left ≫ retainedCubicImmersion w)).obj
      (ProjSpace.twistingSheaf ℂ N[b]) ≅ (D.obj w.val).pol)
    (a : Fin (N[b] + 1) → ℂ)
    (hzero :
      let X := D.obj w.val
      let j := (D.objIso w.val).hom.left ≫ retainedCubicImmersion w
      let σ := fun i ↦ eL.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
          (ProjSpace.twistingSheaf ℂ N[b])).app ⊤ (ProjSpace.twistingCoordinateSection ℂ N[b] i))
      (∑ i, ((X.f.appLE ⊤ ⊤ le_rfl).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (a i))) •
        σ i) = 0)
    (z : Cover) :
    (∑ i, a i * (graphCubeFrameAt b).values (w, z) i) = 0 := by
  classical
  let c := graphCubeFrameAt b
  let j := (D.objIso w.val).hom.left ≫ retainedCubicImmersion w
  let immersion := (c.chart.2.2 w).choose
  haveI : IsClosedImmersion immersion := (c.chart.2.2 w).choose_spec.1
  haveI : IsIso (D.objIso w.val).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (D.objIso w.val).hom))
  haveI : IsClosedImmersion j := by
    change IsClosedImmersion ((D.objIso w.val).hom.left ≫
      immersion ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom)
    infer_instance
  obtain ⟨P, hP, hσ⟩ := retainedPresentation D w eL
  have hz : sectionCombination (D.obj w.val).f (D.obj w.val).pol ⊤ P.σ a = 0 := by
    change (∑ i, ((D.obj w.val).f.appLE ⊤ ⊤ le_rfl
      ((Scheme.ΓSpecIso ↧ℂ).inv.hom (a i))) • P.σ i) = 0
    simpa only [hσ] using hzero
  let q : MvPolynomial (Fin (c.n + 1)) ℂ := ∑ i, a i • MvPolynomial.X i
  have hq : q.IsHomogeneous 1 :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (ProjSpace.X_mem_one ℂ c.n i)
  have hqIdeal : q ∈ ProjectiveCoordinateIdeal.presentationIdeal j := by
    change P.toProj = j at hP
    rw [← hP]
    exact linearForm_mem_presentationIdeal P a hz
  obtain ⟨hv, hpoint⟩ := (c.chart.2.2 w).choose_spec.2.2 z
  let p := theta w.val (QuotientAddGroup.mk ((filtration w.val).mkQ (graphQuotientLift z)))
  let x := (p.left ≫ (D.objIso w.val).inv.left) (IsLocalRing.closedPoint ℂ)
  have hpoint' : j x =
      HodgeLean.Foundations.Program.s2e_polynomialEvaluationPoint (c.values (w, z)) hv := by
    change ((p.left ≫ (D.objIso w.val).inv.left) ≫ (D.objIso w.val).hom.left ≫
      immersion ≫ (ProjSpace.projectiveSpaceIso ℂ c.n).hom) (IsLocalRing.closedPoint ℂ) = _
    have he : (D.objIso w.val).inv.left ≫ (D.objIso w.val).hom.left = 𝟙 _ :=
      ((Over.forget _).mapIso (D.objIso w.val)).inv_hom_id
    rw [Category.assoc, ← Category.assoc (D.objIso w.val).inv.left, he, Category.id_comp,
      ← Category.assoc p.left, show p.left ≫ immersion = _ from hpoint,
      projectiveComparison_on_vectors]
    rfl
  have hx : j x ∈ ProjectiveSpectrum.zeroLocus
      (homogeneousSubmodule (Fin (c.n + 1)) ℂ) (ProjectiveCoordinateIdeal.presentationIdeal j : Set _) := by
    rw [← ProjectiveCoordinateIdeal.range_eq_zeroLocus j]
    exact ⟨x, rfl⟩
  rw [hpoint'] at hx
  have heval := (HodgeLean.Foundations.Program.s2e_polynomialEvaluationPoint_mem
    (c.values (w, z)) hv q hq).mp (hx hqIdeal)
  simpa only [q, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, eval_C, eval_X] using heval

private theorem sectionBasis_of_injective {m k : ℕ} {Y : Scheme}
    (f : Y ⟶ Spec ↧ℂ) (M : Y.Modules) (σ : Fin m → Γ(M, ⊤)) (reference : Fin k → Γ(M, ⊤))
    (hrank : m = k) (hreference : IsSectionBasis f M reference)
    (hinj : Function.Injective (sectionCombination f M ⊤ σ)) : IsSectionBasis f M σ := by
  subst k
  let referenceEquiv := LinearEquiv.ofBijective (sectionCombination f M ⊤ reference) hreference
  haveI : Module.Finite ℂ (sectionModuleOverBase f M ⊤) :=
    Module.Finite.of_surjective referenceEquiv.toLinearMap referenceEquiv.surjective
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := sectionCombination f M ⊤ σ) referenceEquiv.finrank_eq).mp hinj⟩

set_option maxHeartbeats 400000 in
theorem markedFibres_retainedSectionBasis_aux
    {n : ℕ} (D : MarkedFibres n) {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain)
    (eL : (Scheme.Modules.pullback ((D.objIso w.val).hom.left ≫ retainedCubicImmersion w)).obj
      (ProjSpace.twistingSheaf ℂ N[b]) ≅ (D.obj w.val).pol) :
    let X := D.obj w.val
    let j := (D.objIso w.val).hom.left ≫ retainedCubicImmersion w
    ∃ P : X.pol.ProjPresentation X.f N[b],
      P.toProj = j ∧
      (∀ i, P.σ i = eL.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
          (ProjSpace.twistingSheaf ℂ N[b])).app ⊤ (ProjSpace.twistingCoordinateSection ℂ N[b] i))) ∧
      Scheme.Modules.IsSectionBasis X.f X.pol P.σ := by
  classical
  intro X j
  obtain ⟨P, hP, hσ⟩ := retainedPresentation D w eL
  refine ⟨P, hP, hσ, ?_⟩
  let total := sectionCombination X.f X.pol ⊤ P.σ
  change Function.Bijective total
  have hinj : Function.Injective total := by
    apply (injective_iff_map_eq_zero total).mpr
    intro a ha
    let c := graphCubeFrameAt b
    have hvanish (z : Cover) : ∑ i, a i * c.values (w, z) i = 0 := by
      apply retainedCubic_coordinateCombination_vanishes_aux D w eL a _ z
      change (∑ i, ((X.f.appLE ⊤ ⊤ le_rfl).hom ((Scheme.ΓSpecIso ↧ℂ).inv.hom (a i))) • P.σ i) = 0 at ha
      simpa only [hσ] using ha
    have htheta : ∑ i, a i • c.basis w i = 0 := by
      apply Subtype.ext
      funext t
      let coordinate := b2_coord ((ℂ ⊗[ℤ] weil_period_Lattice (Fin 4 ⊕ Fin 4)) ⧸ filtration w.val)
      obtain ⟨v, hv⟩ := (filtration w.val).mkQ_surjective (coordinate.symm t)
      let z := graphQuotientCoordinates w.val v
      have he : (filtration w.val).mkQ v = (filtration w.val).mkQ (graphQuotientLift z) :=
        (Submodule.Quotient.eq (filtration w.val)).mpr (graphQuotientCoordinates_remainder_mem w.val v)
      have ht : graphThetaCoordinates w.val z = t :=
        (congrArg coordinate (he.symm.trans hv)).trans (coordinate.apply_symm_apply t)
      have hfactor : (∑ i, a i * c.values (w, z) i) =
          graphPolarizationGauge w.val z ^ 3 * ∑ i, a i * (c.basis w i).val t := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [c.evaluation, ht, mul_left_comm (a i)]
      have h := hfactor.symm.trans (hvanish z)
      have hGauge : graphPolarizationGauge w.val z ^ 3 ≠ 0 :=
        pow_ne_zero _ (Complex.exp_ne_zero _)
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using (mul_eq_zero.mp h).resolve_left hGauge
    funext i
    exact Fintype.linearIndependent_iff.mp (c.basis w).linearIndependent a htheta i
  exact sectionBasis_of_injective X.f X.pol P.σ X.frame.σ
    (congrArg Nat.succ (g34_graphCubeFrameAt_rank b)) X.frame_basis hinj

theorem markedFibres_reframeAtChart_aux
    {n : ℕ} (D : MarkedFibres n) {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain) :
    ∃ (F : FramedPolarisedAbelianScheme 8 g34N n ℂ)
      (_ : F.toPolarisedAbelianScheme = (D.obj w.val).toPolarisedAbelianScheme)
      (hbase : Over.mk (chartF[b, F]).f = Over.mk (D.obj w.val).f),
      (chartF[b, F]).frame.toProj =
        ((eqToIso hbase) ≪≫ D.objIso w.val).hom.left ≫ retainedCubicImmersion w := by
  let X := D.obj w.val
  obtain ⟨eL⟩ := markedFibres_retainedLine_aux D w
  obtain ⟨P, hP, _, hbasis⟩ := markedFibres_retainedSectionBasis_aux D w eL
  have : IsClosedImmersion (retainedCubicImmersion w) := by
    unfold retainedCubicImmersion
    have := ((graphCubeFrameAt b).chart.2.2 w).choose_spec.1
    infer_instance
  have : IsIso (D.objIso w.val).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (D.objIso w.val).hom))
  have hclosed : IsClosedImmersion P.toProj := by
    rw [hP]
    infer_instance
  have reframe (N : ℕ) (hrank : N = g34N) (Q : X.pol.ProjPresentation X.f N)
      (hclosed : IsClosedImmersion Q.toProj) (hbasis : IsSectionBasis X.f X.pol Q.σ) :
      ∃ (F : FramedPolarisedAbelianScheme 8 g34N n ℂ)
        (_ : F.toPolarisedAbelianScheme = X.toPolarisedAbelianScheme)
        (hbase : Over.mk (g34_atChartRank hrank F).f = Over.mk X.f),
        (g34_atChartRank hrank F).frame.toProj = (eqToIso hbase).hom.left ≫ Q.toProj := by
    subst N
    let F : FramedPolarisedAbelianScheme 8 g34N n ℂ :=
      { toPolarisedAbelianScheme := X.toPolarisedAbelianScheme
        frame := Q
        frame_isClosedImmersion := hclosed
        frame_basis := hbasis }
    refine ⟨F, rfl, rfl, ?_⟩
    change Q.toProj = 𝟙 _ ≫ Q.toProj
    exact (Category.id_comp _).symm
  obtain ⟨F, hF, hbase, hframe⟩ := reframe N[b] (g34_graphCubeFrameAt_rank b) P hclosed hbasis
  refine ⟨F, hF, hbase, ?_⟩
  simp only [hframe, hP, Iso.trans_hom, Over.comp_left, Category.assoc]

theorem markedFibres_retainedLabel_aux
    {n : ℕ} (D : MarkedFibres n) {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain)
    (F : FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hPolarised : F.toPolarisedAbelianScheme = (D.obj w.val).toPolarisedAbelianScheme)
    (hbase : Over.mk (chartF[b, F]).f = Over.mk (D.obj w.val).f) (j : Fin 17) :
    orderedMark (chartF[b, F]) j ≫
      ((eqToIso hbase) ≪≫ D.objIso w.val).hom.left ≫ retainedCubicImmersion w =
      retainedCubicMarkImage n w j := by
  have transportMark (N : ℕ) (hrank : N = g34N)
      (Y : PolarisedAbelianScheme 8 (g34N + 1) n ℂ)
      (hY : F.toPolarisedAbelianScheme = Y)
      (h : Over.mk (g34_atChartRank hrank F).f = Over.mk Y.f) :
      orderedMark (g34_atChartRank hrank F) j ≫ (eqToIso h).hom.left =
        Fin.cases (Y.L.one (𝟙 _)).1 (fun i ↦ (Y.P i).1) j := by
    subst N
    subst Y
    change orderedMark F j ≫ 𝟙 _ = orderedMark F j
    exact Category.comp_id _
  have hmark : orderedMark (chartF[b, F]) j ≫ (eqToIso hbase).hom.left =
      orderedMark (D.obj w.val) j :=
    transportMark N[b] (g34_graphCubeFrameAt_rank b) _ hPolarised hbase
  simp only [Iso.trans_hom, Over.comp_left, ← Category.assoc, hmark]
  refine Fin.cases (motive := fun i ↦
    (orderedMark (D.obj w.val) i ≫ (D.objIso w.val).hom.left) ≫ retainedCubicImmersion w =
      retainedCubicMarkImage n w i) ?_ ?_ j
  · exact congrArg (· ≫ retainedCubicImmersion w) (D.zero w.val)
  · intro i
    exact congrArg (· ≫ retainedCubicImmersion w) (D.level w.val i)

end G34NativeWitnessUnitsProofs

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
