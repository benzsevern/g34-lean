module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicMarkedDefs
import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceBaseChange
import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicMarkedComparison
import all HodgeLean.Foundations.Program.G34Native.BoundaryPeriodPolarizationProofs

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HodgeLean.Papers
open HodgeLean.Foundations.Curves.Picard.Families (Product)
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap (A3MarkedPivots)
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
  (GraphCubeFrameData graphCubeFrameAt graphPeriodShift
    graphQuotientLift filtration theta graphPeriodShift_contMDiff)
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus.BoundaryPeriodPolarizationProofs
  (complexPolynomialAwayPoint)
open scoped ContDiff Manifold

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "SpecR(" R ")" => Spec (CommRingCat.of R)
local notation "spec(" f ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))
local notation "grade(" R "," n ")" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "Chart(" R "," n "," i ")" => HomogeneousLocalization.Away (grade(R,n)) (X i)
local notation "away(" R "," n "," i ")" => Proj.awayι (grade(R,n)) (X i) (ProjSpace.X_mem_one R n i) one_pos

local notation "center(" b ")" =>
  Subtype.mk b (GraphCubeFrameData.center_mem (graphCubeFrameAt b))
local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

namespace G34RetainedCubicMarkedProofs

local notation "Model" => Fin (4 ^ 2) → ℂ
local notation "PeriodI" => 𝓘(ℂ, Model)

private theorem markValues_holomorphic {b : wtr_Domain 4} (n : ℕ) (j : Fin 17) :
    ContMDiff PeriodI 𝓘(ℂ, Fin ((graphCubeFrameAt b).n + 1) → ℂ) ω
      (fun w : (graphCubeFrameAt b).domain ↦ retainedCubicMarkValues n w j) := by
  have hlift : ContMDiff PeriodI 𝓘(ℂ, Cover) ω
      (fun τ : wtr_Domain 4 ↦ retainedCubicMarkLift n τ j) := by
    refine Fin.cases (motive := fun j ↦ ContMDiff PeriodI 𝓘(ℂ, Cover) ω
      (fun τ ↦ retainedCubicMarkLift n τ j)) ?_ ?_ j
    · exact contMDiff_const
    · intro i
      let l : weil_period_Lattice (Fin 4 ⊕ Fin 4) :=
        Pi.basisFun ℤ ((Fin 4 ⊕ Fin 4) × Fin 2) (Fintype.equivOfCardEq (by decide) i)
      change ContMDiff PeriodI 𝓘(ℂ, Cover) ω (fun τ ↦ (n : ℂ)⁻¹ • graphPeriodShift τ l)
      let scale : Cover →L[ℂ] Cover := (n : ℂ)⁻¹ • ContinuousLinearMap.id ℂ Cover
      have hscale : ContMDiff 𝓘(ℂ, Cover) 𝓘(ℂ, Cover) ω scale := scale.contDiff.contMDiff
      exact hscale.comp (graphPeriodShift_contMDiff l)
  exact (graphCubeFrameAt b).holomorphic.comp
    (contMDiff_id.prodMk (hlift.comp contMDiff_subtype_val))

private theorem polynomialEvaluation_holomorphic {b : wtr_Domain 4}
    {W : TopologicalSpace.Opens (graphCubeFrameAt b).domain} {ι R : Type} [CommRing R]
    (q : W → R →+* ℂ) (v : W → ι → ℂ)
    (hq : ∀ r, MDifferentiable PeriodI 𝓘(ℂ, ℂ) (fun w ↦ q w r))
    (hv : ∀ i, MDifferentiable PeriodI 𝓘(ℂ, ℂ) (fun w ↦ v w i))
    (f : MvPolynomial ι R) :
    MDifferentiable PeriodI 𝓘(ℂ, ℂ) (fun w ↦ eval₂Hom (q w) (v w) f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simpa only [eval₂Hom_C] using hq r
  | add p₁ p₂ hp₁ hp₂ =>
    rw [show (fun w ↦ eval₂Hom (q w) (v w) (p₁ + p₂)) =
      (fun w ↦ eval₂Hom (q w) (v w) p₁) + (fun w ↦ eval₂Hom (q w) (v w) p₂) from
        funext fun w ↦ map_add (eval₂Hom (q w) (v w)) p₁ p₂]
    exact hp₁.add hp₂
  | mul_X p i hp =>
    rw [show (fun w ↦ eval₂Hom (q w) (v w) (p * X i)) =
      (fun w ↦ eval₂Hom (q w) (v w) p) * (fun w ↦ v w i) from
        funext fun w ↦ by simp only [map_mul, eval₂Hom_X', Pi.mul_apply]]
    exact hp.mul (hv i)

private theorem sampleMinor_det_holomorphic {b : wtr_Domain 4}
    (W : TopologicalSpace.Opens (graphCubeFrameAt b).domain) {d k : ℕ}
    (sample : Fin k → Cover) (pivot : Fin k → RetainedCubicMonomial (graphCubeFrameAt b).n d) :
    MDifferentiable PeriodI 𝓘(ℂ, ℂ) (fun w : W ↦ (retainedCubicSampleMinor sample pivot w.val).det) := by
  classical
  have hentry (a l : Fin k) : MDifferentiable PeriodI 𝓘(ℂ, ℂ)
      (fun w : W ↦ retainedCubicSampleMinor sample pivot w.val a l) := by
    have hv : ContMDiff PeriodI 𝓘(ℂ, Fin ((graphCubeFrameAt b).n + 1) → ℂ) ω
        (fun w : W ↦ (graphCubeFrameAt b).values (w.val, sample a)) :=
      (graphCubeFrameAt b).holomorphic.comp (contMDiff_subtype_val.prodMk contMDiff_const)
    change MDifferentiable PeriodI 𝓘(ℂ, ℂ) (fun w : W ↦
      aeval ((graphCubeFrameAt b).values (w.val, sample a)) (retainedCubicMonomialForm (pivot l)).val)
    exact polynomialEvaluation_holomorphic (fun _ ↦ RingHom.id ℂ) _
      (fun _ ↦ mdifferentiable_const)
      (fun i ↦ ((contMDiff_pi_module_iff.mp hv) i).mdifferentiable (by simp)) _
  let factor (σ : Equiv.Perm (Fin k)) (i : Fin k) (w : W) :=
    retainedCubicSampleMinor sample pivot w.val (σ i) i
  let term (σ : Equiv.Perm (Fin k)) : W → ℂ :=
    (fun _ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ)) * ∏ i, factor σ i
  have hdet : (fun w : W ↦ (retainedCubicSampleMinor sample pivot w.val).det) = ∑ σ, term σ := by
    funext w
    simp only [Matrix.det_apply', Finset.sum_apply, term, Pi.mul_apply, Finset.prod_apply, factor]
  rw [hdet]
  exact MDifferentiable.sum fun σ _ ↦ mdifferentiable_const.mul
    (MDifferentiable.prod fun i _ ↦ hentry (σ i) i)

private theorem jointEntries_holomorphic {b : wtr_Domain 4} (n : ℕ) {d k s : ℕ}
    (W : TopologicalSpace.Opens (graphCubeFrameAt b).domain)
    (sample : Fin k → Cover) (pivot : Fin k → RetainedCubicMonomial (graphCubeFrameAt b).n d)
    (B : Fin s → Fin k → (graphCubeFrameAt b).domain → ℂ)
    (c : Fin 17 → Fin ((graphCubeFrameAt b).n + 1))
    (hc : ∀ (w : W) j, retainedCubicMarkValues n w.val j (c j) ≠ 0)
    (hB : ∀ j l, ContMDiffOn PeriodI 𝓘(ℂ, ℂ) ω (B j l) W)
    (i : RetainedCubicJointIndex (graphCubeFrameAt b).n s k) :
    MDifferentiable PeriodI 𝓘(ℂ, ℂ) (fun w : W ↦
      retainedCubicJointEntries c (retainedCubicSampleMinor sample pivot w.val).det
        (fun j l ↦ B j l w.val) (retainedCubicMarkValues n w.val) i) := by
  have hmark (j : Fin 17) (i : Fin ((graphCubeFrameAt b).n + 1)) :
      MDifferentiable PeriodI 𝓘(ℂ, ℂ) (fun w : W ↦ retainedCubicMarkValues n w.val j i) :=
    (((contMDiff_pi_module_iff.mp (markValues_holomorphic n j)) i).comp
      contMDiff_subtype_val).mdifferentiable (by simp)
  rcases i with (j | jl)
  · cases j with
    | none => exact sampleMinor_det_holomorphic W sample pivot
    | some j => exact hmark j (c j)
  rcases jl with (⟨j, l⟩ | ⟨j, i⟩)
  · exact ((hB j l).comp_contMDiff contMDiff_subtype_val
      (fun w : W ↦ w.property)).mdifferentiable (by simp)
  · exact (hmark j i).div (hmark j (c j)) (fun w ↦ hc w j)

private theorem awayEvaluation_holomorphic {b : wtr_Domain 4}
    {W : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {P : Type} [CommRing P] [Algebra ℂ P] (D : P) (e : W → P →ₐ[ℂ] ℂ)
    (hu : ∀ w, IsUnit (e w D))
    (he : ∀ f, MDifferentiable PeriodI 𝓘(ℂ, ℂ) (fun w ↦ e w f)) (z : Localization.Away D) :
    MDifferentiable PeriodI 𝓘(ℂ, ℂ) (fun w ↦ IsLocalization.Away.liftAlgHom D (hu w) z) := by
  let ew (w : W) : Localization.Away D →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom D (hu w)
  have hlift (w : W) (f : P) : ew w (algebraMap P (Localization.Away D) f) = e w f :=
    IsLocalization.Away.lift_eq D (hu w) f
  obtain ⟨⟨f, ⟨_, m, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers D) z
  have hne (w : W) : e w D ^ m ≠ 0 := pow_ne_zero _ (hu w).ne_zero
  have hfraction (w : W) : ew w z = e w f / e w D ^ m := by
    apply (eq_div_iff (hne w)).2
    have h := congrArg (ew w) hz
    change ew w (z * algebraMap P (Localization.Away D) (D ^ m)) =
      ew w (algebraMap P (Localization.Away D) f) at h
    rwa [map_mul, hlift, hlift, map_pow] at h
  change MDifferentiable PeriodI 𝓘(ℂ, ℂ) (fun w ↦ ew w z)
  rw [funext hfraction]
  exact (he f).div ((he D).pow m) hne

private theorem rangeEvaluation_holomorphic {b : wtr_Domain 4}
    {W : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {L : Type} [CommRing L] [Algebra ℂ L] (ew : W → L →ₐ[ℂ] ℂ)
    (he : ∀ z, MDifferentiable PeriodI 𝓘(ℂ, ℂ) (fun w ↦ ew w z))
    (r : (AlgHom.pi ew).range) :
    MDifferentiable PeriodI 𝓘(ℂ, ℂ) (fun w ↦ r.val w) := by
  obtain ⟨z, hz⟩ := r.property
  have h : (fun w ↦ ew w z) = r.val := hz
  exact h ▸ he z

theorem retainedCubic_exists_markedPivots_aux
    {b : wtr_Domain 4} (n : ℕ) {d k s : ℕ}
    (W : TopologicalSpace.Opens (graphCubeFrameAt b).domain) (hb : center(b) ∈ W)
    (sample : Fin k → Cover)
    (pivot : Fin k → RetainedCubicMonomial (graphCubeFrameAt b).n d)
    (B : Fin s → Fin k → (graphCubeFrameAt b).domain → ℂ)
    (hdet : ∀ w : W, (retainedCubicSampleMinor sample pivot w.val).det ≠ 0)
    {R : Type} [CommRing R] [Algebra ℂ R] (q : W → R →ₐ[ℂ] ℂ) (δ : R)
    (hδcont : Continuous (fun w : W ↦ q w δ)) (hδ : q ⟨center(b), hb⟩ δ ≠ 0) :
    ∃ (W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain)
      (_ : center(b) ∈ W₀) (hle : W₀ ≤ W) (c : Fin 17 → Fin ((graphCubeFrameAt b).n + 1)),
      (∀ w : W₀, (retainedCubicSampleMinor sample pivot w.val).det ≠ 0) ∧
      (∀ (w : W₀) j, retainedCubicMarkValues n w.val j (c j) ≠ 0) ∧
      ∀ w : W₀, MvPolynomial.eval₂ (q ⟨w.val, hle w.property⟩).toRingHom
        (retainedCubicJointEntries c (retainedCubicSampleMinor sample pivot w.val).det
          (fun j l ↦ B j l w.val) (retainedCubicMarkValues n w.val))
        (retainedCubicJointDenominator (graphCubeFrameAt b).n s k δ) ≠ 0 := by
  classical
  have hne (j : Fin 17) : ∃ i, retainedCubicMarkValues n (center(b)) j i ≠ 0 := by
    by_contra! h
    have hzero : retainedCubicMarkValues n (center(b)) j = 0 := funext h
    have hn := (((graphCubeFrameAt b).chart.2.2 (center(b))).choose_spec.2.2
      (retainedCubicMarkLift n b j)).choose
    exact hn hzero
  choose c hc using hne
  let U : Set W := {w | q w δ ≠ 0 ∧ ∀ j, retainedCubicMarkValues n w.val j (c j) ≠ 0}
  have hU : IsOpen U := by
    have hset : U = {w : W | q w δ ≠ 0} ∩
        ⋂ j : Fin 17, {w : W | retainedCubicMarkValues n w.val j (c j) ≠ 0} := by
      ext w
      simp only [U, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hset]
    refine (isOpen_ne.preimage hδcont).inter (isOpen_iInter_of_finite fun j ↦ ?_)
    exact isOpen_ne.preimage ((continuous_apply _).comp
      ((markValues_holomorphic n j).continuous.comp continuous_subtype_val))
  let W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain :=
    ⟨Subtype.val '' U, W.isOpen.isOpenMap_subtype_val U hU⟩
  have hle : W₀ ≤ W := fun _ ⟨w, _, hw⟩ ↦ hw ▸ w.property
  have hU₀ (w : W₀) : (⟨w.val, hle w.property⟩ : W) ∈ U := by
    obtain ⟨z, hz, heq⟩ := w.property
    have h : (⟨w.val, hle w.property⟩ : W) = z := Subtype.ext heq.symm
    rwa [h]
  refine ⟨W₀, ⟨⟨center(b), hb⟩, ⟨hδ, hc⟩, rfl⟩, hle, c,
    fun w ↦ hdet ⟨w.val, hle w.property⟩, fun w ↦ (hU₀ w).2, ?_⟩
  intro w
  change (MvPolynomial.eval₂Hom (q ⟨w.val, hle w.property⟩).toRingHom
    (retainedCubicJointEntries c (retainedCubicSampleMinor sample pivot w.val).det
      (fun j l ↦ B j l w.val) (retainedCubicMarkValues n w.val)))
    (retainedCubicJointDenominator (graphCubeFrameAt b).n s k δ) ≠ 0
  simp only [retainedCubicJointDenominator, map_mul, map_prod, eval₂Hom_C, eval₂Hom_X',
    retainedCubicJointEntries, AlgHom.toRingHom_eq_coe]
  exact mul_ne_zero (mul_ne_zero (hU₀ w).1 (hdet ⟨w.val, hle w.property⟩))
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hU₀ w).2 j)

private def tupleChart {S : Type} [CommRing S] {N : ℕ} (p : Fin (N + 1))
    (u : Fin (N + 1) → S) : Chart(S,N,p) →ₐ[S] S :=
  (MvPolynomial.aeval (fun i : {i : Fin (N + 1) // i ≠ p} ↦ u i.val)).comp
    (ProjSpace.chartPolynomialEquiv S N p).toAlgHom

private theorem tupleChart_ratio {S : Type} [CommRing S] {N : ℕ} (p : Fin (N + 1))
    (u : Fin (N + 1) → S) (hp : u p = 1) (i : Fin (N + 1)) :
    tupleChart p u (ProjSpace.ratio S N p i) = u i := by
  classical
  change MvPolynomial.aeval _ (ProjSpace.chartDehomogenize S N p (ProjSpace.ratio S N p i)) = _
  rw [ProjSpace.chartDehomogenize_ratio]
  split
  · rename_i hi
    rw [map_one, hi, hp]
  · exact MvPolynomial.aeval_X _ _

private def ambientSection {S : Type} [CommRing S] [Algebra ℂ S] {N : ℕ}
    (p : Fin (N + 1)) (χ : Chart(S,N,p) →ₐ[S] S) :
    SpecR(S) ⟶ Product (degreeProjectiveSpace N) (coefficientSpec S) :=
  pullback.lift (spec(χ) ≫ away(S,N,p) ≫ ProjSpace.map ℂ S N) (𝟙 _) (by
    change (_ ≫ _ ≫ ProjSpace.map ℂ S N) ≫ ProjSpace.π ℂ N =
      𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ S))
    simp only [Category.assoc, Category.id_comp]
    rw [(ProjSpace.coefficientExtension_isPullback ℂ S N).w, ← Category.assoc (away(S,N,p)),
      ProjSpace.awayι_comp_π, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    have h : χ.toRingHom.comp (algebraMap S (Chart(S,N,p))) = RingHom.id S :=
      RingHom.ext χ.commutes
    rw [h]
    simp only [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp])

private theorem ambientSection_snd {S : Type} [CommRing S] [Algebra ℂ S] {N : ℕ}
    (p : Fin (N + 1)) (χ : Chart(S,N,p) →ₐ[S] S) :
    ambientSection p χ ≫ pullback.snd (degreeProjectiveSpace N).hom (coefficientSpec S).hom =
      𝟙 _ :=
  pullback.lift_snd _ _ _

private theorem ambientSection_fst {S : Type} [CommRing S] [Algebra ℂ S] {N : ℕ}
    (p : Fin (N + 1)) (χ : Chart(S,N,p) →ₐ[S] S) :
    ambientSection p χ ≫ pullback.fst (degreeProjectiveSpace N).hom (coefficientSpec S).hom =
      spec(χ) ≫ away(S,N,p) ≫ ProjSpace.map ℂ S N :=
  pullback.lift_fst _ _ _

private def pointChart {N : ℕ} (v : Fin (N + 1) → ℂ) (p : Fin (N + 1)) (hp : v p ≠ 0) :
    Chart(ℂ,N,p) →ₐ[ℂ] ℂ :=
  { __ := b54_awayEvaluation (G := grade(ℂ,N)) (MvPolynomial.eval v) (X p)
      (isUnit_iff_ne_zero.mpr (by simpa only [MvPolynomial.eval_X] using hp))
    commutes' := fun z ↦ by
      change b54_awayEvaluation (G := grade(ℂ,N)) (MvPolynomial.eval v) (X p) _
        (HomogeneousLocalization.fromZeroRingHom (grade(ℂ,N)) _
          (ProjSpace.grad0Equiv ℂ N z)) = z
      rw [b54_awayEvaluation_fromZero]
      exact MvPolynomial.eval_C z }

private theorem pointChart_ratio {N : ℕ} (v : Fin (N + 1) → ℂ) (p : Fin (N + 1))
    (hp : v p ≠ 0) (i : Fin (N + 1)) :
    pointChart v p hp (ProjSpace.ratio ℂ N p i) = v i / v p := by
  change b54_awayEvaluation (G := grade(ℂ,N)) (MvPolynomial.eval v) (X p) _
    (HomogeneousLocalization.Away.mk (grade(ℂ,N)) (ProjSpace.X_mem_one ℂ N p) 1 (X i) _) = _
  rw [b54_awayEvaluation_mk]
  simp only [MvPolynomial.eval_X, pow_one, div_eq_mul_inv]

private theorem ambientSection_eval {S : Type} [CommRing S] [Algebra ℂ S] {N : ℕ}
    (q : S →ₐ[ℂ] ℂ) (p : Fin (N + 1)) (χ : Chart(S,N,p) →ₐ[S] S)
    (v : Fin (N + 1) → ℂ) (hp : v p ≠ 0)
    (hχ : ∀ i, q (χ (ProjSpace.ratio S N p i)) = v i / v p) :
    spec(q) ≫ ambientSection p χ ≫ pullback.fst (degreeProjectiveSpace N).hom
        (coefficientSpec S).hom = spec(pointChart v p hp) ≫ away(ℂ,N,p) := by
  let m : Chart(ℂ,N,p) →ₐ[ℂ] ℂ :=
    { __ := q.toRingHom.comp (χ.toRingHom.comp (ProjSpace.chartCoefficientMap ℂ S N p))
      commutes' := fun z ↦ by
        change q (χ (ProjSpace.chartCoefficientMap ℂ S N p (algebraMap ℂ _ z))) = z
        rw [ProjSpace.chartCoefficientMap_algebraMap, χ.commutes]
        exact q.commutes z }
  have hm : m = pointChart v p hp := by
    apply AlgHom.ext_of_adjoin_eq_top (ProjSpace.adjoin_range_ratio ℂ N p)
    rintro _ ⟨i, rfl⟩
    change q (χ (ProjSpace.chartCoefficientMap ℂ S N p (ProjSpace.ratio ℂ N p i))) = _
    rw [ProjSpace.chartCoefficientMap_ratio, pointChart_ratio, hχ]
  have hm' : q.toRingHom.comp (χ.toRingHom.comp (ProjSpace.chartCoefficientMap ℂ S N p)) =
      (pointChart v p hp).toRingHom := congrArg AlgHom.toRingHom hm
  rw [ambientSection_fst, ProjSpace.awayι_comp_coefficientMap]
  simp only [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hm']

private theorem awayPoint_eq_mark {b : wtr_Domain 4} (n : ℕ)
    (w : (graphCubeFrameAt b).domain) (j : Fin 17) (p : Fin ((graphCubeFrameAt b).n + 1))
    (hp : retainedCubicMarkValues n w j p ≠ 0) :
    spec(pointChart (retainedCubicMarkValues n w j) p hp) ≫ away(ℂ,(graphCubeFrameAt b).n,p) =
      retainedCubicMarkImage n w j := by
  let N := (graphCubeFrameAt b).n
  let e := s2_polynomialProjectiveSpaceIso ℂ (Fin (N + 1))
  let z := retainedCubicMarkLift n w.val j
  let τ := (theta w.val (QuotientAddGroup.mk ((filtration w.val).mkQ (graphQuotientLift z)))).left
  let f := ((graphCubeFrameAt b).chart.2.2 w).choose
  have h := ((graphCubeFrameAt b).chart.2.2 w).choose_spec.2.2 z
  apply (cancel_mono e.hom).mp
  calc
    _ = ComplexProjectiveSpace.vectorToProjectiveSpace (retainedCubicMarkValues n w j) h.choose := by
      rw [Category.assoc]
      exact complexPolynomialAwayPoint (retainedCubicMarkValues n w j) p hp
    _ = τ ≫ f := h.choose_spec.symm
    _ = τ ≫ f ≫ ((ProjSpace.projectiveSpaceIso ℂ N).hom ≫ e.hom) := by
      rw [G34RetainedCubicMarkedComparison.retainedCubic_projectiveComparisons_comp, Category.comp_id]
    _ = _ := by
      change _ = (τ ≫ f ≫ (ProjSpace.projectiveSpaceIso ℂ N).hom) ≫ e.hom
      simp only [Category.assoc]


set_option maxHeartbeats 400000 in
theorem retainedCubic_exists_detectingCoefficients_aux
    {b : wtr_Domain 4} (n : ℕ) {d k s : ℕ}
    (W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain) (hb₀ : center(b) ∈ W₀)
    (sample : Fin k → Cover)
    (pivot : Fin k → RetainedCubicMonomial (graphCubeFrameAt b).n d)
    (B : Fin s → Fin k → (graphCubeFrameAt b).domain → ℂ)
    (c : Fin 17 → Fin ((graphCubeFrameAt b).n + 1))
    (hc : ∀ (w : W₀) j, retainedCubicMarkValues n w.val j (c j) ≠ 0)
    {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (q : W₀ → R →ₐ[ℂ] ℂ) (δ : R)
    (hδ : ∀ w : W₀, MvPolynomial.eval₂ (q w).toRingHom
      (retainedCubicJointEntries c (retainedCubicSampleMinor sample pivot w.val).det
        (fun j l ↦ B j l w.val) (retainedCubicMarkValues n w.val))
      (retainedCubicJointDenominator (graphCubeFrameAt b).n s k δ) ≠ 0) :
    ∃ (R₀ : Type) (ring : CommRing R₀), letI := ring
      ∃ (alg : Algebra ℂ R₀), letI := alg
        ∃ (a₀ : R →ₐ[ℂ] R₀) (q₀ : W₀ → R₀ →ₐ[ℂ] ℂ)
          (A₃ : A3MarkedPivots (graphCubeFrameAt b).n a₀ q q₀ ⟨center(b), hb₀⟩)
          (row : Fin s ≃ Fin A₃.degreeRows) (col : Fin k ≃ Fin A₃.degreeColumns),
          Algebra.FiniteType ℂ R₀ ∧ A₃.c = c ∧
          A₃.v = (fun w ↦ retainedCubicMarkValues n w.val) ∧
          A₃.p = (fun w ↦ retainedCubicMarkImage n w.val) ∧
          (∀ w j l, A₃.BAt w (row j) (col l) = B j l w.val) ∧
          ((∀ j l, ContMDiffOn 𝓘(ℂ, Fin (4 ^ 2) → ℂ) 𝓘(ℂ, ℂ) ω (B j l) W₀) →
            (∀ r, MDifferentiable 𝓘(ℂ, Fin (4 ^ 2) → ℂ) 𝓘(ℂ, ℂ)
              (fun w : W₀ ↦ q w r)) →
            ∀ x, MDifferentiable 𝓘(ℂ, Fin (4 ^ 2) → ℂ) 𝓘(ℂ, ℂ)
              (fun w : W₀ ↦ q₀ w x)) := by
  classical
  let N := (graphCubeFrameAt b).n
  let P := MvPolynomial (RetainedCubicJointIndex N s k) R
  let D : P := retainedCubicJointDenominator N s k δ
  let L := Localization.Away D
  let entries (w : W₀) := retainedCubicJointEntries c
    (retainedCubicSampleMinor sample pivot w.val).det (fun j l ↦ B j l w.val)
    (retainedCubicMarkValues n w.val)
  let e (w : W₀) : P →ₐ[ℂ] ℂ :=
    { __ := MvPolynomial.eval₂Hom (q w).toRingHom (entries w)
      commutes' := fun z ↦ by
        change MvPolynomial.eval₂Hom (q w).toRingHom (entries w) (algebraMap ℂ P z) = z
        rw [IsScalarTower.algebraMap_apply ℂ R P, MvPolynomial.algebraMap_eq, eval₂Hom_C]
        exact (q w).commutes z }
  have hu (w : W₀) : IsUnit (e w D) := isUnit_iff_ne_zero.mpr (hδ w)
  let ew (w : W₀) : L →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom D (hu w)
  let φ : L →ₐ[ℂ] (W₀ → ℂ) := AlgHom.pi ew
  let R₀ := φ.range
  let q₀ (w : W₀) : R₀ →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : W₀ ↦ ℂ) w).comp φ.range.val
  have hHol (hBhol : ∀ j l, ContMDiffOn PeriodI 𝓘(ℂ, ℂ) ω (B j l) W₀)
      (hq : ∀ r, MDifferentiable PeriodI 𝓘(ℂ, ℂ) (fun w : W₀ ↦ q w r)) (r : R₀) :
      MDifferentiable PeriodI 𝓘(ℂ, ℂ) (fun w : W₀ ↦ q₀ w r) := by
    have he (f : P) : MDifferentiable PeriodI 𝓘(ℂ, ℂ) (fun w ↦ e w f) :=
      polynomialEvaluation_holomorphic (fun w ↦ (q w).toRingHom) entries hq
        (jointEntries_holomorphic n W₀ sample pivot B c hc hBhol) f
    change MDifferentiable PeriodI 𝓘(ℂ, ℂ) (fun w : W₀ ↦ r.val w)
    exact rangeEvaluation_holomorphic ew (awayEvaluation_holomorphic D e hu he) r
  let a : P →ₐ[ℂ] R₀ := φ.rangeRestrict.comp (IsScalarTower.toAlgHom ℂ P L)
  let a₀ : R →ₐ[ℂ] R₀ := a.comp (IsScalarTower.toAlgHom ℂ R P)
  have hftP : Algebra.FiniteType ℂ P :=
    Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have hftL : Algebra.FiniteType ℂ L :=
    Algebra.FiniteType.trans (S := P) hftP inferInstance
  have hft : Algebra.FiniteType ℂ R₀ :=
    Algebra.FiniteType.of_surjective φ.rangeRestrict (AlgHom.rangeRestrict_surjective φ)
  have hEval (w : W₀) (f : P) : q₀ w (a f) = e w f :=
    IsLocalization.Away.lift_eq D (hu w) f
  have hOver : EvaluationsOver a₀ q q₀ := by
    intro w
    ext r
    change q₀ w (a (C r)) = q w r
    rw [hEval]
    exact eval₂Hom_C _ _ r
  have hDetect (r : R₀) (hr : ∀ w, q₀ w r = 0) : r = 0 :=
    Subtype.ext (funext hr)
  let newB (j : Fin s) (l : Fin k) : R₀ := a (X (Sum.inr (Sum.inl (j, l))))
  let u (j : Fin 17) (i : Fin (N + 1)) : R₀ := a (X (Sum.inr (Sum.inr (j, i))))
  have hB (w : W₀) (j : Fin s) (l : Fin k) : q₀ w (newB j l) = B j l w.val := by
    change q₀ w (a (X (Sum.inr (Sum.inl (j, l))))) = _
    rw [hEval]
    exact eval₂Hom_X' _ _ _
  have heval (w : W₀) (j : Fin 17) (i : Fin (N + 1)) :
      q₀ w (u j i) = retainedCubicMarkValues n w.val j i / retainedCubicMarkValues n w.val j (c j) := by
    change q₀ w (a (X (Sum.inr (Sum.inr (j, i))))) = _
    rw [hEval]
    exact eval₂Hom_X' _ _ _
  have hpivot (j : Fin 17) : u j (c j) = 1 := by
    apply eq_of_sub_eq_zero
    apply hDetect
    intro w
    rw [map_sub, map_one, heval, div_self (hc w j), sub_self]
  let A₃ : A3MarkedPivots N a₀ q q₀ ⟨center(b), hb₀⟩ :=
    { evaluationsOver := hOver
      detects := hDetect
      degreeRows := s
      degreeColumns := k
      B := newB
      BAt := fun w j l ↦ B j l w.val
      eval_B := hB
      c := c
      v := fun w ↦ retainedCubicMarkValues n w.val
      pivot_ne := hc
      u := u
      u_pivot := hpivot
      eval_u := heval
      chart := fun j ↦ tupleChart (c j) (u j)
      chart_u := fun j ↦ tupleChart_ratio (c j) (u j) (hpivot j)
      η := fun j ↦ ambientSection (c j) (tupleChart (c j) (u j))
      η_section := fun j ↦ ambientSection_snd (c j) (tupleChart (c j) (u j))
      η_chart := fun j ↦ ambientSection_fst (c j) (tupleChart (c j) (u j))
      p := fun w ↦ retainedCubicMarkImage n w.val
      η_at := fun w j ↦ (ambientSection_eval (q₀ w) (c j) (tupleChart (c j) (u j))
        (retainedCubicMarkValues n w.val j) (hc w j)
        (fun i ↦ (congrArg (q₀ w) (tupleChart_ratio (c j) (u j) (hpivot j) i)).trans
          (heval w j i))).trans (awayPoint_eq_mark n w.val j _ (hc w j)) }
  exact ⟨R₀, inferInstance, inferInstance, a₀, q₀, A₃, Equiv.refl _, Equiv.refl _,
    hft, rfl, rfl, rfl, fun _ _ _ ↦ rfl, hHol⟩

#print axioms retainedCubic_exists_markedPivots_aux
#print axioms retainedCubic_exists_detectingCoefficients_aux

end G34RetainedCubicMarkedProofs

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
