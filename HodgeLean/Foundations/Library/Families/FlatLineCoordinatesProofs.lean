module

public import HodgeLean.Foundations.Library.Families.ThetaAmpleDegreeOneDefs
public import HodgeLean.Foundations.LefschetzOneOne.Sequence
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifyFrames
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FramePicardDefs
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.UnitRationalQuotient
public import HodgeLean.Foundations.Library.Families.ComplexRosatiCocycleFrames
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.OpenFrameLiftChange
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicQuotientSection
import HodgeLean.Adapters.LefschetzOneOneAlgebraicAbelian8
import HodgeLean.Adapters.LefschetzOneOneAlgebraicAbelian9OrientationProofsPart2
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FrameComponents
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalizedExponentialCover
import Mathlib.Algebra.Homology.ShortComplex.Pushout
import HodgeLean.Foundations.Library.Singular.WindingDefectProofs
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RationalExponentialSingularClass
import HodgeLean.Foundations.AnalyticGermRemmertStein
import HodgeLean.Adapters.LefschetzOneOneAlgebraicAbelian11Normalization
import HodgeLean.Foundations.SingularComparisonNatural
import HodgeLean.Foundations.Library.Families.LocalFrameWindingPrimitive
import HodgeLean.Foundations.Library.Families.LocalFrameWindingTriangle
import HodgeLean.Foundations.Library.Topology.ConstantQuotientPullback
import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RawContinuousPullbackEvaluation
import HodgeLean.Foundations.Program.SchoenTowerProjectiveParacompact

/-! # Proofs for the Chern class and flat coordinates of an analytified line -/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open scoped CategoryTheory.MonObj Topology

namespace HodgeLean.Foundations.Library.Families.FlatLineCoordinates

open ComplexRosatiCocycleFrames
open AlgebraicTopology.Singular CategoryTheory.Limits
open HodgeLean.Topology.RationalSheafComparison

/-- The transition from the frame on `U` to the frame on `V`, evaluated on the
overlap using lifts separated by the period `l`. -/
private theorem factor_to_frame_transition
    {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {M : X.left.Modules} {u : MarkedUniformization X}
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (coords : HasCocycleCoordinates X M u e) {U V W : Opens (ComplexPoint X)}
    (frU : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (frV : ((analytifyModules X).obj M).over V ≅ SheafOfModules.unit ((analyticRing X).over V))
    (hWU : W ≤ U) (hWV : W ≤ V) (l : Fin u.rank → ℤ) (z : u.domain 0 W) :
    ComplexRosatiCocycleUnit.unitValue u (frameCoeff frV W hWV (frameSection frU W hWU))
        (u.shift l z) *
      (coords.sections V (frameSection frV V le_rfl)).val
        ⟨(u.shift l z).val, hWV (u.shift l z).2⟩ =
    e l z.val * (coords.sections U (frameSection frU U le_rfl)).val ⟨z.val, hWU z.2⟩ := by
  rw [← sections_eq_mul_frame coords frV hWV (frameSection frU W hWU) (u.shift l z)]
  rw [(coords.sections W (frameSection frU W hWU)).2.2 l z]
  rw [← frameSection_restrict frU le_rfl hWU, coords.restrict]

private theorem frame_coordinate_nonzero_dense
    {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {M : X.left.Modules} {u : MarkedUniformization X}
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (coords : HasCocycleCoordinates X M u e) {U : Opens (ComplexPoint X)}
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U)) :
    Dense {z | (coords.sections U (frameSection fr U le_rfl)).val z ≠ 0} := by
  let s := coords.sections U (frameSection fr U le_rfl)
  have hU : IsOpen (u.domain 0 U) :=
    U.isOpen.preimage (u.continuous_cover.comp (continuous_id.add continuous_const))
  refine dense_iff_inter_open.mpr fun O hO ⟨z₀, hz₀⟩ ↦ ?_
  by_contra hempty
  have hvanish (z : u.domain 0 U) (hz : z ∈ O) : s.val z = 0 := by
    by_contra hne
    exact hempty ⟨z, hz, hne⟩
  let W : Opens (ComplexPoint X) :=
    ⟨u.cover '' (Subtype.val '' O), u.isOpenMap_cover _ (hU.isOpenMap_subtype_val _ hO)⟩
  have hWU : W ≤ U := by
    rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩
    simpa only [add_zero] using (show u.cover (z.val + 0) ∈ U from z.2)
  have hzW : z₀.val ∈ u.domain 0 W :=
    ComplexRosatiCocycleUnit.domain_mem_of_cover u ⟨z₀.val, ⟨z₀, hz₀, rfl⟩, rfl⟩
  have hr : coords.sections W (frameSection fr W hWU) = 0 := by
    apply Subtype.ext
    funext w
    have hw : u.cover w.val ∈ W := by
      simpa only [add_zero] using (show u.cover (w.val + 0) ∈ W from w.2)
    obtain ⟨_, ⟨z, hz, rfl⟩, heq⟩ := hw
    obtain ⟨l, hl⟩ := (u.fibres z.val w.val).mp heq
    have hw' : (⟨w.val, hWU w.2⟩ : u.domain 0 U) = u.shift l z := Subtype.ext hl
    rw [← frameSection_restrict fr le_rfl hWU, coords.restrict, hw', s.2.2, hvanish z hz,
      mul_zero]
    rfl
  have hsection := (coords.sections W).injective (hr.trans (map_zero _).symm)
  have hone := congrArg (frameCoeff fr W hWU) hsection
  rw [frameCoeff_frameSection, frameCoeff_zero] at hone
  exact one_ne_zero (congrArg (fun g ↦ ComplexRosatiCocycleUnit.unitValue u g ⟨z₀.val, hzW⟩) hone)

private theorem continuous_factor_cocycle
    {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (A : AnalyticLine X) {M : X.left.Modules}
    (moduleIso : A.module ≅ (analytifyModules X).obj M) {u : MarkedUniformization X}
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (coords : HasCocycleCoordinates X M u e) (he : ∀ l, Continuous (e l))
    (l m : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) :
    e (l + m) z = e l (z + b5_lattice _ u.filtration m) * e m z := by
  obtain ⟨U, hU, ⟨fr⟩⟩ := A.trivial (u.cover z)
  let fr' := (SheafOfModules.overFunctor (analyticRing X) U).mapIso moduleIso.symm ≪≫ fr
  let s := coords.sections U (frameSection fr' U le_rfl)
  have hd : Dense {w | s.val w ≠ 0} := frame_coordinate_nonzero_dense coords fr'
  have hEq : Set.EqOn (fun w : u.domain 0 U ↦ e (l + m) w.val)
      (fun w ↦ e l (w.val + b5_lattice _ u.filtration m) * e m w.val) {w | s.val w ≠ 0} := by
    intro w hw
    have hshift : u.shift (l + m) w = u.shift l (u.shift m w) := Subtype.ext (by
      change w.val + b5_lattice _ u.filtration (l + m) =
        w.val + b5_lattice _ u.filtration m + b5_lattice _ u.filtration l
      rw [map_add, add_assoc, add_comm (b5_lattice _ u.filtration l)])
    have hs := s.2.2 (l + m) w
    rw [hshift, s.2.2 l (u.shift m w), s.2.2 m w, ← mul_assoc] at hs
    exact mul_right_cancel₀ hw hs.symm
  have hL : Continuous (fun w : u.domain 0 U ↦ e (l + m) w.val) :=
    (he _).comp continuous_subtype_val
  have hR : Continuous (fun w : u.domain 0 U ↦
      e l (w.val + b5_lattice _ u.filtration m) * e m w.val) :=
    ((he l).comp (continuous_subtype_val.add continuous_const)).mul
      ((he m).comp continuous_subtype_val)
  have hall := hEq.closure hL hR
  rw [hd.closure_eq] at hall
  exact hall (Set.mem_univ ⟨z, ComplexRosatiCocycleUnit.domain_mem_of_cover u hU⟩)

private theorem differentiableOn_continuous_factor_of_mul
    {n : ℕ} {V : Set (Fin n → ℂ)} (hV : IsOpen V) {δ F g : (Fin n → ℂ) → ℂ}
    (hδ : AnalyticOnNhd ℂ δ V) (hF : AnalyticOnNhd ℂ F V) (hg : Continuous g)
    (hnz : ∀ x ∈ V, ¬ (δ =ᶠ[𝓝 x] fun _ ↦ 0))
    (hprod : ∀ x ∈ V, F x = g x * δ x) : DifferentiableOn ℂ g V := by
  cases n with
  | zero =>
    exact fun x _ ↦ (hasFDerivAt_of_subsingleton (𝕜 := ℂ) g x).differentiableAt.differentiableWithinAt
  | succ d =>
    intro x hx
    let C := ‖g x‖ + 1
    let W := V ∩ {y | ‖g y‖ < C}
    have hW : IsOpen W := hV.inter (isOpen_lt hg.norm continuous_const)
    have hxW : x ∈ W := ⟨hx, lt_add_of_pos_right _ zero_lt_one⟩
    have hquot : AnalyticOnNhd ℂ g (W \ {y | δ y = 0}) := by
      intro y hy
      have hyV : y ∈ V := hy.1.1
      have hne : δ y ≠ 0 := hy.2
      apply ((hF y hyV).div (hδ y hyV) hne).congr
      filter_upwards [hV.mem_nhds hyV, (hδ y hyV).continuousAt.eventually_ne hne] with w hw hwne
      exact ((eq_div_iff hwne).2 (hprod w hw).symm).symm
    obtain ⟨G, hG, _, _, huniq⟩ := HodgeLean.Foundations.adim8_hypersurface_extension
      d W hW δ g (hδ.mono Set.inter_subset_left) (fun y hy ↦ hnz y hy.1) hquot C
      (fun _ hy ↦ le_of_lt hy.1.2)
    have heq := huniq g hg.continuousOn (fun _ _ ↦ rfl)
    exact ((hG x hxW).differentiableAt.congr_of_eventuallyEq
      (heq.eventuallyEq_of_mem (hW.mem_nhds hxW))).differentiableWithinAt

private theorem continuous_factor_differentiable
    {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (A : AnalyticLine X) {M : X.left.Modules}
    (moduleIso : A.module ≅ (analytifyModules X).obj M) {u : MarkedUniformization X}
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (coords : HasCocycleCoordinates X M u e) (he : ∀ l, Continuous (e l))
    (l : Fin u.rank → ℤ) : Differentiable ℂ (e l) := by
  intro z
  obtain ⟨U, hU, ⟨fr⟩⟩ := A.trivial (u.cover z)
  let fr' := (SheafOfModules.overFunctor (analyticRing X) U).mapIso moduleIso.symm ≪≫ fr
  let s := coords.sections U (frameSection fr' U le_rfl)
  have hD : IsOpen (u.domain 0 U) :=
    U.isOpen.preimage (u.continuous_cover.comp (continuous_id.add continuous_const))
  have hz : z ∈ u.domain 0 U := ComplexRosatiCocycleUnit.domain_mem_of_cover u hU
  obtain ⟨δ, hδdiff, hs⟩ := s.2.1
  have hδ := HodgeLean.Foundations.AnalyticDivisorAlgebraic2.spec_analyticOnNhd_of_differentiableOn
    hD hδdiff
  let shift := fun w : b5_V (Fin u.rank → ℤ) u.filtration ↦ w + b5_lattice _ u.filtration l
  have hshift : Set.MapsTo shift (u.domain 0 U) (u.domain 0 U) :=
    fun w hw ↦ (u.shift l ⟨w, hw⟩).2
  have hF : AnalyticOnNhd ℂ (δ ∘ shift) (u.domain 0 U) :=
    hδ.comp (analyticOnNhd_id.add analyticOnNhd_const) hshift
  have hd : Dense {w | s.val w ≠ 0} := frame_coordinate_nonzero_dense coords fr'
  have hnz : ∀ w ∈ u.domain 0 U, ¬ (δ =ᶠ[𝓝 w] fun _ ↦ 0) := by
    intro w hw hzero
    obtain ⟨O, hOzero, hO, hwO⟩ := mem_nhds_iff.mp hzero
    obtain ⟨v, hvO, hv⟩ := dense_iff_inter_open.mp hd (Subtype.val ⁻¹' O)
      (hO.preimage continuous_subtype_val) ⟨⟨w, hw⟩, hwO⟩
    exact hv ((hs v).trans (hOzero hvO))
  have hprod : ∀ w ∈ u.domain 0 U, (δ ∘ shift) w = e l w * δ w := by
    intro w hw
    change δ (u.shift l ⟨w, hw⟩).val = e l w * δ w
    rw [← hs (u.shift l ⟨w, hw⟩), ← hs ⟨w, hw⟩]
    exact s.2.2 l ⟨w, hw⟩
  exact (differentiableOn_continuous_factor_of_mul hD hδ hF (he l) hnz hprod z hz).differentiableAt
    (hD.mem_nhds hz)

private theorem frame_coordinate_ne_zero_of_continuous_factor
    {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (A : AnalyticLine X) {M : X.left.Modules}
    (moduleIso : A.module ≅ (analytifyModules X).obj M) {u : MarkedUniformization X}
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (coords : HasCocycleCoordinates X M u e) (he : ∀ l, Continuous (e l))
    (he0 : ∀ l z, e l z ≠ 0) {U : Opens (ComplexPoint X)}
    (fr : ((analytifyModules X).obj M).over U ≅ SheafOfModules.unit ((analyticRing X).over U))
    (z : u.domain 0 U) : (coords.sections U (frameSection fr U le_rfl)).val z ≠ 0 := by
  intro hz
  obtain ⟨W, hWU, hzW, s, hs⟩ := exists_local_section_ne_zero u
    (continuous_factor_differentiable A moduleIso coords he) he0
    (continuous_factor_cocycle A moduleIso coords he) z.val z.2
  apply hs
  calc s.val ⟨z.val, hzW⟩ =
      (coords.sections W ((coords.sections W).symm s)).val ⟨z.val, hzW⟩ :=
        congrArg (fun t ↦ t.val ⟨z.val, hzW⟩) ((coords.sections W).apply_symm_apply s).symm
    _ = 0 := by
      rw [sections_eq_mul_frame coords fr hWU _ ⟨z.val, hzW⟩]
      exact (congrArg (_ * ·) hz).trans (mul_zero _)

private theorem period_pair_eq_ordered_torus_coefficient
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (l m : abelianPeriodLattice X) (a : Fin (dim X.left) → ℂ) (b : HodgeLean.RealDefs.HQ X 2) :
    (bh4_periodPair X l m b : ℂ) =
      (bh8_torusCoefficient (AlgebraicTopology.Singular.cohomologyMap ℚ 2
        (TopCat.ofHom (bh8_periodTorus X l m a)) (cupComparison X 2 b)) : ℂ) := by
  rw [bh8_period_coefficient X l m a b]

/-- The two successive shifts are compared with the single shift by their sum. -/
private noncomputable def factorLogDefect
    {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {u : MarkedUniformization X}
    (f : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (l m : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) : ℂ :=
  f m (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) + f l z - f (m + l) z

private theorem factorLogDefect_exp
    {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : Line X.left) {u : MarkedUniformization X}
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (he : ∀ l, Differentiable ℂ (e l)) (coords : HasCocycleCoordinates X L.module u e)
    (f : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (hlog : ∀ l z, e l z = Complex.exp (2 * Real.pi * Complex.I * f l z))
    (l m : Fin u.rank → ℤ) (z : b5_V (Fin u.rank → ℤ) u.filtration) :
    normalizedExpCover (factorLogDefect (u := u) f l m z) = normalizedExpCover 0 := by
  have hco := continuous_factor_cocycle (AnalyticPullback.analytifiedLine X L) (Iso.refl _)
    coords (fun j ↦ (he j).continuous) m l z
  apply Subtype.ext
  change Complex.exp ((2 * Real.pi * Complex.I) *
    (f m (z + b5_lattice (Fin u.rank → ℤ) u.filtration l) + f l z - f (m + l) z)) =
      Complex.exp ((2 * Real.pi * Complex.I) * 0)
  rw [mul_sub, mul_add, Complex.exp_sub, Complex.exp_add, ← hlog, ← hlog, ← hlog,
    ← hco, div_self, mul_zero, Complex.exp_zero]
  rw [hlog]
  exact Complex.exp_ne_zero _

private theorem factorLogDefect_eq_int
    {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (L : Line X.left) {u : MarkedUniformization X}
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (he : ∀ l, Differentiable ℂ (e l)) (coords : HasCocycleCoordinates X L.module u e)
    (f : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (hlog : ∀ l z, e l z = Complex.exp (2 * Real.pi * Complex.I * f l z))
    (hf : ∀ l, Continuous (f l)) (l m : Fin u.rank → ℤ) :
    ∃ k : ℤ, ∀ z, factorLogDefect (u := u) f l m z = (k : ℂ) := by
  have hexp := factorLogDefect_exp L he coords f hlog l m
  have hconst : ∀ z, factorLogDefect (u := u) f l m z = factorLogDefect (u := u) f l m 0 :=
    fun z ↦ normalizedExpCover_isAddQuotient.isCoveringMap.const_of_comp
      (show Continuous (factorLogDefect (u := u) f l m) by
        unfold factorLogDefect
        exact (((hf m).comp (continuous_id.add continuous_const)).add (hf l)).sub (hf (m + l)))
      (fun a b ↦ (hexp a).trans (hexp b).symm) z 0
  have hzero := congrArg Subtype.val (hexp 0)
  change Complex.exp ((2 * Real.pi * Complex.I) * factorLogDefect (u := u) f l m 0) =
    Complex.exp ((2 * Real.pi * Complex.I) * 0) at hzero
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hzero
  have hconstant : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  refine ⟨k, fun z ↦ (hconst z).trans (mul_left_cancel₀ hconstant ?_)⟩
  linear_combination hk

private theorem factorLogDefect_cocycle
    {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {u : MarkedUniformization X}
    {f : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (k : (Fin u.rank → ℤ) → (Fin u.rank → ℤ) → ℤ)
    (hk : ∀ l m z, factorLogDefect (u := u) f l m z = (k l m : ℂ))
    (l m n : Fin u.rank → ℤ) :
    k m n - k (l + m) n + k l (m + n) - k l m = 0 := by
  have h₁ := hk m n (b5_lattice _ u.filtration l)
  have h₂ := hk (l + m) n 0
  have h₃ := hk l (m + n) 0
  have h₄ := hk l m 0
  simp only [factorLogDefect, zero_add, map_add, add_assoc, add_left_comm, add_comm]
    at h₁ h₂ h₃ h₄
  apply Int.cast_injective (α := ℂ)
  push_cast
  linear_combination -h₁ + h₂ - h₃ + h₄

private noncomputable abbrev torusSSet := TopCat.toSSet.obj (TopCat.of (UnitAddTorus (Fin 2)))

/-- The displacement of an edge lift relative to the lifts of its endpoints in the unit square. -/
private noncomputable def torusEdgeWinding (σ : torusSSet.obj (Opposite.op (SimplexCategory.mk 1))) (j : Fin 2) : ℤ :=
  circleWinding ((TopCat.toSSet.map
    (TopCat.ofHom ⟨fun t : UnitAddTorus (Fin 2) ↦ t j, continuous_apply j⟩)).app _ σ)

private theorem torusEdgeWinding_triangle (σ : torusSSet.obj (Opposite.op (SimplexCategory.mk 2))) :
    torusEdgeWinding (torusSSet.δ 1 σ) =
      torusEdgeWinding (torusSSet.δ 2 σ) + torusEdgeWinding (torusSSet.δ 0 σ) := by
  funext j
  change _ = torusEdgeWinding (torusSSet.δ 2 σ) j + torusEdgeWinding (torusSSet.δ 0 σ) j
  have h := congrArg
    (fun f : AlgebraicTopology.Simplicial.Cochain ℚ torusSSet 2 ↦
      f (AlgebraicTopology.Simplicial.chainOfSimplex ℚ σ))
    (bh9_coordinateWinding_closed j)
  change AlgebraicTopology.Simplicial.coboundary ℚ 1 (bh9_coordinateWinding j)
    (AlgebraicTopology.Simplicial.chainOfSimplex ℚ σ) = 0 at h
  rw [AlgebraicTopology.Simplicial.coboundary_chainOfSimplex, Fin.sum_univ_three] at h
  simp only [bh9_coordinateWinding, AlgebraicTopology.Simplicial.cochainMap_apply,
    AlgebraicTopology.Simplicial.chainOfSimplex_map, circleWindingCochain,
    simplexCochain_apply_chainOfSimplex] at h
  change (-1 : ℚ) ^ 0 • (torusEdgeWinding (torusSSet.δ 0 σ) j : ℚ) +
    (-1 : ℚ) ^ 1 • (torusEdgeWinding (torusSSet.δ 1 σ) j : ℚ) +
    (-1 : ℚ) ^ 2 • (torusEdgeWinding (torusSSet.δ 2 σ) j : ℚ) = 0 at h
  simp only [pow_zero, pow_one, neg_one_sq, one_smul, neg_one_smul] at h
  apply Int.cast_injective (α := ℚ)
  push_cast
  linear_combination -h

/-- Apply the negative logarithmic defect to the ordered front and back edge displacements. -/
private noncomputable def torusDefectCocycle
    (k : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℤ)
    (hk : ∀ l m n, k m n - k (l + m) n + k l (m + n) - k l m = 0) :
    AlgebraicTopology.Simplicial.Cocycle ℚ torusSSet 2 :=
  ⟨simplexCochain ℚ torusSSet 2 fun σ ↦
    -(k (torusEdgeWinding (torusSSet.δ 2 σ)) (torusEdgeWinding (torusSSet.δ 0 σ)) : ℚ), by
    apply LinearMap.mem_ker.mpr
    apply bh9_cochain_ext
    intro σ
    rw [AlgebraicTopology.Simplicial.coboundary_chainOfSimplex, LinearMap.zero_apply,
      Fin.sum_univ_four]
    simp only [simplexCochain_apply_chainOfSimplex]
    have h₀₁ : torusSSet.δ 2 (torusSSet.δ 2 σ) = torusSSet.δ 2 (torusSSet.δ 3 σ) :=
      (SSet.δ_comp_δ_apply (i := 2) (j := 2) (by decide) σ).symm
    have h₁₂ : torusSSet.δ 2 (torusSSet.δ 0 σ) = torusSSet.δ 0 (torusSSet.δ 3 σ) :=
      (SSet.δ_comp_δ_apply (i := 0) (j := 2) (by decide) σ).symm
    have h₂₃ : torusSSet.δ 0 (torusSSet.δ 1 σ) = torusSSet.δ 0 (torusSSet.δ 0 σ) :=
      SSet.δ_comp_δ_apply (i := 0) (j := 0) (by decide) σ
    have h₀₂ : torusSSet.δ 2 (torusSSet.δ 1 σ) = torusSSet.δ 1 (torusSSet.δ 3 σ) :=
      (SSet.δ_comp_δ_apply (i := 1) (j := 2) (by decide) σ).symm
    have h₁₃ : torusSSet.δ 0 (torusSSet.δ 2 σ) = torusSSet.δ 1 (torusSSet.δ 0 σ) :=
      SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ
    rw [h₀₁, h₁₂, h₂₃, h₀₂, h₁₃, torusEdgeWinding_triangle, torusEdgeWinding_triangle, h₁₂]
    have h := congrArg (fun a : ℤ ↦ (a : ℚ)) (hk
      (torusEdgeWinding (torusSSet.δ 2 (torusSSet.δ 3 σ)))
      (torusEdgeWinding (torusSSet.δ 0 (torusSSet.δ 3 σ)))
      (torusEdgeWinding (torusSSet.δ 0 (torusSSet.δ 0 σ))))
    push_cast at h
    norm_num
    linear_combination -h⟩

private theorem torusDefectCocycle_triangle
    (k : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℤ)
    (hk : ∀ l m n, k m n - k (l + m) n + k l (m + n) - k l m = 0) (upper : Bool) :
    (torusDefectCocycle k hk).1 (AlgebraicTopology.Simplicial.chainOfSimplex ℚ
      (bh9_squareTriangle upper)) =
      if upper then -(k ![0, 1] ![1, 0] : ℚ) else -(k ![1, 0] ![0, 1] : ℚ) := by
  change simplexCochain ℚ torusSSet 2 (fun σ ↦
    -(k (torusEdgeWinding (torusSSet.δ 2 σ)) (torusEdgeWinding (torusSSet.δ 0 σ)) : ℚ))
    (AlgebraicTopology.Simplicial.chainOfSimplex ℚ (bh9_squareTriangle upper)) = _
  rw [simplexCochain_apply_chainOfSimplex]
  have hfront :
      torusEdgeWinding (torusSSet.δ 2 (bh9_squareTriangle upper)) =
        if upper then ![0, 1] else ![1, 0] := by
    funext j
    cases upper <;> fin_cases j <;>
      norm_num [torusEdgeWinding, bh9_squareTriangle_winding, bh9_squareTriangleLift,
        show Fin.succAbove (2 : Fin 3) (1 : Fin 2) = 1 from rfl]
  have hback :
      torusEdgeWinding (torusSSet.δ 0 (bh9_squareTriangle upper)) =
        if upper then ![1, 0] else ![0, 1] := by
    funext j
    cases upper <;> fin_cases j <;>
      norm_num [torusEdgeWinding, bh9_squareTriangle_winding, bh9_squareTriangleLift]
  rw [hfront, hback]
  cases upper <;> rfl

private theorem ordered_torus_coefficient_of_cocycle
    (ψ : AlgebraicTopology.Simplicial.Cocycle ℚ (TopCat.toSSet.obj
      (TopCat.of (UnitAddTorus (Fin 2)))) 2) :
    bh8_torusCoefficient (HodgeLean.Foundations.Singular.cohomologyClass _ 2 ψ) =
      ψ.1 (AlgebraicTopology.Simplicial.chainOfSimplex ℚ (bh9_squareTriangle false)) -
        ψ.1 (AlgebraicTopology.Simplicial.chainOfSimplex ℚ (bh9_squareTriangle true)) := by
  rw [← bh9_torus_pairing_of_topCup bh9_squareClass bh9_squareClass_topCup_pairing,
    bh9_squareClass, cohomologyEquivDualHomology_cohomologyClass]
  change ψ.1 (_ - _) = _
  exact map_sub ψ.1 _ _

/-- Pushing out the frame extension sends the difference of its local generators
to the actual logarithmic singular section of the transition unit. -/
private theorem factorFramePushout_overlap
    {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {A : AnalyticLine X} (F : FrameExtension A) {U V : Opens (ComplexPoint X)}
    (frU : StageTwo.Frame A U) (frV : StageTwo.Frame A V) :
    let S := ShortComplex.mk F.inclusion F.projection F.zero
    let a := unitRationalQuotient X
    let P := S.push a
    let m : F.middle ⟶ P.X₂ := pushout.inl S.f a
    let W := U ⊓ V
    let frW₁ := restrictFrame (homOfLE (inf_le_left : W ≤ U)) frU
    let frW₂ := restrictFrame (homOfLE (inf_le_right : W ≤ V)) frV
    let t := SplitFrame.openFrameChangeSection frW₁ frW₂ W le_rfl
    let c := logarithmicRawOneCycle (TopCat.of (ComplexPoint X)) W
      (holomorphicUnitContinuous X W t.toMul)
    P.X₂.obj.map (homOfLE (inf_le_left : W ≤ U)).op
        (m.hom.app (Opposite.op U) (SplitFrame.openFrameLift F frU)) -
      P.X₂.obj.map (homOfLE (inf_le_right : W ≤ V)).op
        (m.hom.app (Opposite.op V) (SplitFrame.openFrameLift F frV)) =
      P.f.hom.app (Opposite.op W) (rawCycleQuotientSectionMap X W c) := by
  dsimp only
  rw [logarithmicRawOneCycle_quotientSection]
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← map_sub,
    SplitFrame.openFrameLift_restrict, SplitFrame.openFrameLift_restrict]
  let W := U ⊓ V
  let fu := restrictFrame (homOfLE (inf_le_left : W ≤ U)) frU
  let fv := restrictFrame (homOfLE (inf_le_right : W ≤ V)) frV
  let a := unitRationalQuotient X
  let S := ShortComplex.mk F.inclusion F.projection F.zero
  let P := S.push a
  have hw := sub_eq_iff_eq_add.mpr (SplitFrame.openFrameLift_change F fu fv)
  rw [hw]
  exact congrArg (fun k => k.hom.app (Opposite.op W)
    (SplitFrame.openFrameChangeSection fu fv W le_rfl))
    (pushout.condition : S.f ≫ pushout.inl S.f a = a ≫ P.f)

/-- Transporting both frames through the module isomorphism retains their transition unit. -/
private theorem factorFrameCoeff_eq_transition
    {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {A : AnalyticLine X} {M : X.left.Modules} (moduleIso : A.module ≅ (analytifyModules X).obj M)
    {U V : Opens (ComplexPoint X)} (frU : StageTwo.Frame A U) (frV : StageTwo.Frame A V) :
    let W := U ⊓ V
    let fu := (SheafOfModules.overFunctor (analyticRing X) U).mapIso moduleIso.symm ≪≫ frU
    let fv := (SheafOfModules.overFunctor (analyticRing X) V).mapIso moduleIso.symm ≪≫ frV
    let ru := restrictFrame (homOfLE (inf_le_left : W ≤ U)) frU
    let rv := restrictFrame (homOfLE (inf_le_right : W ≤ V)) frV
    frameCoeff fv W inf_le_right (frameSection fu W inf_le_left) =
      (transitionUnit ru rv W le_rfl).val := by
  let W := U ⊓ V
  let ru := restrictFrame (homOfLE (inf_le_left : W ≤ U)) frU
  let rv := restrictFrame (homOfLE (inf_le_right : W ≤ V)) frV
  have hunit : (transitionUnit ru rv W le_rfl).val =
      frameComponent rv W le_rfl ((frameComponent ru W le_rfl).symm 1) := rfl
  dsimp only
  rw [hunit, frameComponent_restrictFrame, frameComponent_restrictFrame]
  let vW := Opposite.op (Over.mk (homOfLE (inf_le_right : W ≤ V)))
  let s := (frameComponent frU W (inf_le_left : W ≤ U)).symm 1
  change frV.hom.val.app vW
    (moduleIso.inv.val.app (Opposite.op W) (moduleIso.hom.val.app (Opposite.op W) s)) =
      frV.hom.val.app vW s
  have hs : moduleIso.inv.val.app (Opposite.op W) (moduleIso.hom.val.app (Opposite.op W) s) = s :=
    congrArg (fun k : A.module ⟶ A.module => k.val.app (Opposite.op W) s) moduleIso.hom_inv_id
  exact congrArg (frV.hom.val.app vW) hs

/-- The lift followed by the marked cover descends along the product circle quotient. -/
private theorem factorCover_descend
    {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {J : Type} (u : MarkedUniformization X)
    (lift : C(J → ℝ, b5_V (Fin u.rank → ℤ) u.filtration))
    (deck : (J → ℤ) →+ (Fin u.rank → ℤ))
    (hdeck : ∀ (v : J → ℝ) (w : J → ℤ),
      lift (v + fun j ↦ (w j : ℝ)) = lift v + b5_lattice _ u.filtration (deck w)) :
    ∃ p : C(UnitAddTorus J, ComplexPoint X),
      ∀ v : J → ℝ, u.cover (lift v) = p (fun j ↦ (v j : UnitAddCircle)) := by
  classical
  let π : C(J → ℝ, UnitAddTorus J) :=
    ⟨Pi.map (fun _ ↦ (QuotientAddGroup.mk : ℝ → UnitAddCircle)),
      (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).continuous⟩
  have hπ : Topology.IsQuotientMap π :=
    (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
  let g : C(J → ℝ, ComplexPoint X) := ⟨u.cover ∘ lift, u.continuous_cover.comp lift.continuous⟩
  have hg : Function.FactorsThrough g π := by
    intro v v' hv
    have hw (j : J) : ∃ k : ℤ, (k : ℝ) = v' j - v j := by
      have h := congrFun hv j
      change (v j : UnitAddCircle) = (v' j : UnitAddCircle) at h
      have hz : ((v' j - v j : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, h, sub_self]
      simpa only [zsmul_one] using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    choose w hw using hw
    have hv' : v' = v + fun j ↦ (w j : ℝ) := by
      funext j
      change v' j = v j + (w j : ℝ)
      rw [hw]
      ring
    change u.cover (lift v) = u.cover (lift v')
    rw [hv', hdeck]
    exact (u.fibres _ _).2 ⟨deck w, rfl⟩
  refine ⟨hπ.lift g hg, fun v ↦ ?_⟩
  exact DFunLike.congr_fun (hπ.lift_comp g hg).symm v

private noncomputable def sheafifyWindingCochain {T : TopCat.{0}} {U : Opens T} {n : ℕ}
    (a : OpenCochains ℚ T (Opposite.op U) n) :
    (singularCochainSheaf ℚ T n).obj.obj (Opposite.op U) :=
  (toSheafify (Opens.grothendieckTopology T) (singularCochainPresheaf ℚ T n)).app
    (Opposite.op U) a

private theorem restrict_sheafifyWindingCochain {T : TopCat.{0}} {U V : Opens T} {n : ℕ}
    (i : U ⟶ V) (a : OpenCochains ℚ T (Opposite.op V) n) :
    (singularCochainSheaf ℚ T n).obj.map i.op (sheafifyWindingCochain a) =
      sheafifyWindingCochain ((singularCochainPresheaf ℚ T n).map i.op a) :=
  (ConcreteCategory.congr_hom
    ((toSheafify (Opens.grothendieckTopology T) (singularCochainPresheaf ℚ T n)).naturality i.op)
    a).symm

private theorem generator_image_eq_restriction {Y : TopCat.{0}} (U : Opens Y)
    (F : TopCat.Sheaf AddCommGrpCat Y) (s : F.obj.obj (Opposite.op ⊤)) :
    (((integerHomIso Y).inv.app F) s).hom.app (Opposite.op U)
      ((toSheafify (Opens.grothendieckTopology Y)
        ((Functor.const _).obj (AddCommGrpCat.of (ULift ℤ)))).app (Opposite.op U) ⟨1⟩) =
      F.obj.map (homOfLE (le_top : U ≤ ⊤)).op s := by
  let I := (integerHomIso Y).app F
  let g := I.inv s
  let site := Opens.grothendieckTopology Y
  let unitMap := toSheafify site ((Functor.const _).obj (AddCommGrpCat.of (ULift ℤ)))
  let i : U ⟶ ⊤ := homOfLE le_top
  let generator : ULift ℤ := ⟨1⟩
  have h : g.hom.app (Opposite.op ⊤) (unitMap.app (Opposite.op ⊤) generator) = s := by
    have hI : I.hom g = s := ConcreteCategory.congr_hom I.inv_hom_id s
    let adj := constantSheafAdj site AddCommGrpCat isTerminalTop
    change adj.homEquiv _ F g generator = s at hI
    exact (ConcreteCategory.congr_hom
      (adj.homEquiv_unit (AddCommGrpCat.of (ULift ℤ)) F g) generator).symm.trans hI
  have hn := ConcreteCategory.congr_hom (g.hom.naturality i.op) (unitMap.app (Opposite.op ⊤) generator)
  have hz := ConcreteCategory.congr_hom (unitMap.naturality i.op) generator
  exact (congrArg (g.hom.app (Opposite.op U)) hz).trans
    (hn.trans (congrArg (F.obj.map i.op) h))

private theorem restrict_singularGlobalComparison_cochain {T : TopCat.{0}}
    (U : Opens T) (n : ℕ) (a : (SingularCochainComplex ℚ T).X n) :
    (singularCochainSheaf ℚ T n).obj.map (homOfLE (le_top : U ≤ ⊤)).op
      ((singularGlobalComparison T).f n a) =
        sheafifyWindingCochain
          (a.comp ((singularChainComplexMap ℚ
            (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U, T)))).f n).hom) := by
  rw [singularGlobalComparison_apply]
  change (singularCochainSheaf ℚ T n).obj.map (homOfLE (le_top : U ≤ ⊤)).op
    (sheafifyWindingCochain (a.comp ((topOpenSingularChainComplexIso ℚ T).hom.f n).hom)) = _
  rw [restrict_sheafifyWindingCochain]
  let F := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)
  let i : U ⟶ (⊤ : Opens T) := homOfLE le_top
  have h := F.map_comp ((Opens.toTopCat T).map i) (Opens.inclusionTopIso T).hom
  apply congrArg (fun b : OpenCochains ℚ T (Opposite.op U) n ↦ sheafifyWindingCochain b)
  apply LinearMap.ext
  intro x
  change Module.Dual ℚ ((SingularChainComplex ℚ T).X n) at a
  exact congrArg (fun k => a ((k.f n).hom x)) h.symm

private theorem quotientOne_pullback_closed {T Y : TopCat.{0}} (p : T ⟶ Y) :
    (singularQuotientToOne Y ≫ singularCochainSheafPullback ℚ p 1) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat p).map
          ((singularCochainSheafComplex ℚ T).d 1 2) = 0 := by
  haveI : Epi (singularZeroQuotientSequence Y).g := (singularZeroQuotient_shortExact Y).epi_g
  apply (cancel_epi (singularZeroQuotientSequence Y).g).mp
  let S := singularZeroQuotientSequence Y
  let C := singularCochainSheafComplex ℚ Y
  let N := singularCochainSheafComplex ℚ T
  let F := TopCat.Sheaf.pushforward AddCommGrpCat p
  let k : S.X₃ ⟶ C.X 1 := singularQuotientToOne Y
  let P := singularCochainSheafComplexPullback ℚ p
  let p₁ : C.X 1 ⟶ F.obj (N.X 1) := P.f 1
  let p₂ : C.X 2 ⟶ F.obj (N.X 2) := P.f 2
  let d : F.obj (N.X 1) ⟶ F.obj (N.X 2) := F.map (N.d 1 2)
  have h₀ : S.g ≫ k = C.d 0 1 :=
    (singularZeroQuotient_comp_one Y).trans (singularCochainSheafComplex_d ℚ Y 0).symm
  have h₁ : p₁ ≫ d = C.d 1 2 ≫ p₂ := P.comm 1 2
  have h₂ : C.d 0 1 ≫ C.d 1 2 = 0 := C.d_comp_d 0 1 2
  have hz : C.d 0 1 ≫ (C.d 1 2 ≫ p₂) = 0 :=
    (Category.assoc (C.d 0 1) (C.d 1 2) p₂).symm.trans
      ((congrArg (fun v : C.X 0 ⟶ C.X 2 => v ≫ p₂) h₂).trans Limits.zero_comp)
  change S.g ≫ (k ≫ p₁) ≫ d = S.g ≫ 0
  rw [Category.assoc k p₁ d, h₁, ← Category.assoc S.g k (C.d 1 2 ≫ p₂), h₀]
  exact hz.trans Limits.comp_zero.symm

/-- On the product of circles, identify the coordinate winding cocycle with the
connecting class of the extension specified by the logarithmic frame transitions. -/
theorem factorDefectClass_eq_torusPushoutComparison_aux
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {J : Type} (p : C(UnitAddTorus J, ComplexPoint X))
    (A : AnalyticLine X) {M : X.left.Modules}
    (moduleIso : A.module ≅ (analytifyModules X).obj M) (u : MarkedUniformization X)
    (lift : C(J → ℝ, b5_V (Fin u.rank → ℤ) u.filtration))
    (deck : (J → ℤ) →+ (Fin u.rank → ℤ))
    (hcover : ∀ v : J → ℝ, u.cover (lift v) = p (fun j ↦ (v j : UnitAddCircle)))
    (hdeck : ∀ (v : J → ℝ) (w : J → ℤ),
      lift (v + fun j ↦ (w j : ℝ)) = lift v + b5_lattice _ u.filtration (deck w))
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (coords : HasCocycleCoordinates X M u e)
    (f : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (hlog : ∀ l z, e l z = Complex.exp (2 * Real.pi * Complex.I * f l z))
    (hf : ∀ l, Continuous (f l))
    (K : (J → ℤ) → (J → ℤ) → ℤ)
    (hK : ∀ w v z,
      f (deck v) (z + b5_lattice _ u.filtration (deck w)) + f (deck w) z -
        f (deck v + deck w) z = (K w v : ℂ))
    (ψ : AlgebraicTopology.Simplicial.Cocycle ℚ (TopCat.toSSet.obj (TopCat.of (UnitAddTorus J))) 2)
    (hψ : ∀ σ : (TopCat.toSSet.obj (TopCat.of (UnitAddTorus J))).obj (Opposite.op (SimplexCategory.mk 2)),
      let edge (i : Fin 3) (j : J) : ℤ := circleWinding
        ((TopCat.toSSet.map (TopCat.ofHom ⟨fun t : UnitAddTorus J ↦ t j, continuous_apply j⟩)).app _
          ((TopCat.toSSet.obj (TopCat.of (UnitAddTorus J))).δ i σ))
      ψ.1 (AlgebraicTopology.Simplicial.chainOfSimplex ℚ σ) = -(K (edge 0) (edge 2) : ℚ))
    {B : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X))}
    (inclusion : (singularZeroQuotientSequence (TopCat.of (ComplexPoint X))).X₃ ⟶ B)
    (projection : B ⟶ (TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
      (AddCommGrpCat.of (ULift ℤ)))
    (zero : inclusion ≫ projection = 0)
    (exactness : (ShortComplex.mk inclusion projection zero).ShortExact)
    (localLift : ∀ {U : Opens (ComplexPoint X)}, StageTwo.Frame A U →
      B.obj.obj (Opposite.op U))
    (lift_one : ∀ {U : Opens (ComplexPoint X)} (fr : StageTwo.Frame A U),
      projection.hom.app (Opposite.op U) (localLift fr) =
        (toSheafify (SplitFrame.site X) (SplitFrame.constantIntegers X)).app
          (Opposite.op U) ⟨1⟩)
    (overlap : ∀ {U V : Opens (ComplexPoint X)} (frU : StageTwo.Frame A U)
      (frV : StageTwo.Frame A V),
      let W := U ⊓ V
      let frW₁ := restrictFrame (homOfLE (inf_le_left : W ≤ U)) frU
      let frW₂ := restrictFrame (homOfLE (inf_le_right : W ≤ V)) frV
      let t := SplitFrame.openFrameChangeSection frW₁ frW₂ W le_rfl
      let c := logarithmicRawOneCycle (TopCat.of (ComplexPoint X)) W
        (holomorphicUnitContinuous X W t.toMul)
      B.obj.map (homOfLE (inf_le_left : W ≤ U)).op (localLift frU) -
        B.obj.map (homOfLE (inf_le_right : W ≤ V)).op (localLift frV) =
        inclusion.hom.app (Opposite.op W) (rawCycleQuotientSectionMap X W c) ∧
      let fu := (SheafOfModules.overFunctor (analyticRing X) U).mapIso moduleIso.symm ≪≫ frU
      let fv := (SheafOfModules.overFunctor (analyticRing X) V).mapIso moduleIso.symm ≪≫ frV
      ∀ (l : Fin u.rank → ℤ) (z : u.domain 0 W),
        ComplexRosatiCocycleUnit.unitValue u t.toMul.val (u.shift l z) *
          (coords.sections V (frameSection fv V le_rfl)).val
            ⟨(u.shift l z).val, (inf_le_right : W ≤ V) (u.shift l z).2⟩ =
        e l z.val * (coords.sections U (frameSection fu U le_rfl)).val ⟨z.val, (inf_le_left : W ≤ U) z.2⟩) :
    HodgeLean.Foundations.Singular.cohomologyClass (TopCat.of (UnitAddTorus J)) 2 ψ =
      -(cohomologyMap ℚ 2 (TopCat.ofHom p)
        (cupComparison X 2 ((ShortComplex.ShortExact.extClass.{0} exactness).comp
          (ShortComplex.ShortExact.extClass.{0}
            (singularZeroQuotient_shortExact (TopCat.of (ComplexPoint X)))) rfl))) := by
  have he (l : Fin u.rank → ℤ) : Continuous (e l) := by
    rw [show e l = _ from funext (hlog l)]
    exact Complex.continuous_exp.comp (continuous_const.mul (hf l))
  have he0 (l : Fin u.rank → ℤ) (w : b5_V (Fin u.rank → ℤ) u.filtration) : e l w ≠ 0 := by
    rw [hlog]
    exact Complex.exp_ne_zero _
  have hframe {U : Opens (ComplexPoint X)} (fr : StageTwo.Frame A U) (z : u.domain 0 U) :
      let fr' := (SheafOfModules.overFunctor (analyticRing X) U).mapIso moduleIso.symm ≪≫ fr
      (coords.sections U (frameSection fr' U le_rfl)).val z ≠ 0 :=
    frame_coordinate_ne_zero_of_continuous_factor A moduleIso coords he he0 _ z
  let T := TopCat.of (UnitAddTorus J)
  let Y := TopCat.of (ComplexPoint X)
  let q : T ⟶ Y := TopCat.ofHom p
  let pre := Opens.map q
  let push := TopCat.Sheaf.pushforward AddCommGrpCat q
  let F := push.obj (singularCochainSheaf ℚ T 1)
  let G := push.obj (singularCochainSheaf ℚ T 2)
  let j := singularQuotientToOne Y ≫ singularCochainSheafPullback ℚ q 1
  let d := push.map ((singularCochainSheafComplex ℚ T).d 1 2)
  obtain ⟨a, ha, hclass⟩ := exists_cohomologyClass_eq_homologyπ T ℚ 2 (-ψ)
  let t := (singularGlobalComparison T).f 2 ((SingularCochainComplex ℚ T).iCycles 2 a)
  let w : (TopCat.Sheaf.constantFunctor Y).obj (AddCommGrpCat.of (ULift ℤ)) ⟶ G :=
    -((integerHomIso Y).inv.app G) t
  choose U hx fr using fun x : Y ↦ A.trivial x
  let frame {V : Opens Y} (r : StageTwo.Frame A V) :
      C({z // u.cover z ∈ V}, {c : ℂ // c ≠ 0}) :=
    let r' := (SheafOfModules.overFunctor (analyticRing X) V).mapIso moduleIso.symm ≪≫ r
    let s := coords.sections V (frameSection r' V le_rfl)
    let domainMap (z : {z // u.cover z ∈ V}) : u.domain 0 V :=
      ⟨z.val, ComplexRosatiCocycleUnit.domain_mem_of_cover u z.2⟩
    ⟨fun z ↦ ⟨s.val (domainMap z), hframe r (domainMap z)⟩, by
      obtain ⟨g, hg, hval⟩ := s.2.1
      exact ((hg.continuousOn.comp_continuous continuous_subtype_val
        (fun z ↦ (domainMap z).2)).congr (fun z ↦ (hval (domainMap z)).symm)).subtype_mk _⟩
  have hfactor {V : Opens Y} (r : StageTwo.Frame A V) (l : Fin u.rank → ℤ)
      (z : b5_V (Fin u.rank → ℤ) u.filtration) (hz : u.cover z ∈ V)
      (hz' : u.cover (z + b5_lattice _ u.filtration l) ∈ V) :
      (frame r ⟨z + b5_lattice _ u.filtration l, hz'⟩).val =
        e l z * (frame r ⟨z, hz⟩).val := by
    let r' := (SheafOfModules.overFunctor (analyticRing X) V).mapIso moduleIso.symm ≪≫ r
    let s := coords.sections V (frameSection r' V le_rfl)
    let z₀ : u.domain 0 V := ⟨z, ComplexRosatiCocycleUnit.domain_mem_of_cover u hz⟩
    change s.val (u.shift l z₀) = e l z * s.val z₀
    exact s.2.2 l z₀
  let incl (V : Opens Y) : (Opens.toTopCat T).obj (pre.obj V) ⟶ T :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let edgeValue {V : Opens Y} (r : StageTwo.Frame A V)
      (σ : OpenSimplex T (Opposite.op (pre.obj V)) 1) : ℚ :=
    let s := ((Opens.toTopCat T).obj (pre.obj V)).toSSetObjEquiv _ σ
    localFrameWindingPrimitive p u.cover lift deck hcover f (frame r)
      ((incl V).hom.comp s) (fun x ↦ (s x).2)
  let bRaw {V : Opens Y} (r : StageTwo.Frame A V) :
      OpenCochains ℚ T (Opposite.op (pre.obj V)) 1 :=
    singularCochainOfSimplexFunction ℚ T (Opposite.op (pre.obj V)) 1 (edgeValue r)
  let b (x : Y) : F.obj.obj (Opposite.op (U x)) := sheafifyWindingCochain (bRaw (fr x).some)
  have differential {V : Opens Y} (r : StageTwo.Frame A V) :
      (openRawSingularCochainComplex ℚ T (pre.obj V)).d 1 2 (bRaw r) =
        ψ.1.comp ((singularChainComplexMap ℚ (incl V)).f 2).hom := by
    apply bh9_cochain_ext
    intro σ
    let S := (Opens.toTopCat T).obj (pre.obj V)
    let i := TopCat.toSSet.map (incl V)
    let σ' := i.app _ σ
    have hσ (s : Convexity.StdSimplex ℝ (Fin 3)) : p (T.toSSetObjEquiv _ σ' s) ∈ V :=
      (S.toSSetObjEquiv _ σ s).2
    have htri := localFrameWindingPrimitive_triangle p u.cover lift deck
      (b5_lattice _ u.filtration) hcover hdeck e f hlog hf (frame r) (hfactor r)
      K hK σ' hσ
    change AlgebraicTopology.Simplicial.coboundary ℚ 1 (bRaw r)
      (AlgebraicTopology.Simplicial.chainOfSimplex ℚ σ) =
        ψ.1 (((SSet.chainComplexMap i (ModuleCat.of ℚ ℚ)).f 2).hom
          (AlgebraicTopology.Simplicial.chainOfSimplex ℚ σ))
    have hdσ := AlgebraicTopology.Simplicial.coboundary_chainOfSimplex ℚ
      (X := TopCat.toSSet.obj S) (n := 1) (bRaw r) σ
    rw [hdσ, AlgebraicTopology.Simplicial.chainOfSimplex_map, hψ, Fin.sum_univ_three]
    let value (k : Fin 3) : ℚ :=
      (bRaw r) (AlgebraicTopology.Simplicial.chainOfSimplex ℚ ((TopCat.toSSet.obj S).δ k σ))
    let edge (k : Fin 3) : C(Convexity.StdSimplex ℝ (Fin 2), T) :=
      T.toSSetObjEquiv _ ((TopCat.toSSet.obj T).δ k σ')
    have hmem (k : Fin 3) (t : Convexity.StdSimplex ℝ (Fin 2)) : p (edge k t) ∈ V :=
      (congrArg (fun x ↦ p x ∈ V) (TopCat.toSSetObjEquiv_δ_apply (n := 1) σ' k t)).mpr
        (hσ (Convexity.StdSimplex.map k.succAbove t))
    let P (k : Fin 3) : ℚ :=
      localFrameWindingPrimitive p u.cover lift deck hcover f (frame r) (edge k) (hmem k)
    have hface (k : Fin 3) : value k = edgeValue r ((TopCat.toSSet.obj S).δ k σ) :=
      congrFun (singularCochainToSimplexFunction_ofFunction ℚ T (Opposite.op (pre.obj V)) 1
        (edgeValue r)) _
    have hedge (k : Fin 3) :
        (incl V).hom.comp (S.toSSetObjEquiv _ ((TopCat.toSSet.obj S).δ k σ)) = edge k := by
      ext t : 1
      change (incl V) (S.toSSetObjEquiv _ ((TopCat.toSSet.obj S).δ k σ) t) =
        T.toSSetObjEquiv _ ((TopCat.toSSet.obj T).δ k (i.app _ σ)) t
      rw [← SSet.δ_naturality_apply i k σ]
      exact (toSSetObjEquiv_map_apply (incl V) ((TopCat.toSSet.obj S).δ k σ) t).symm
    have hprimitive (s t : C(Convexity.StdSimplex ℝ (Fin 2), T)) (hst : s = t)
        (hs : ∀ x, p (s x) ∈ V) (ht : ∀ x, p (t x) ∈ V) :
        localFrameWindingPrimitive p u.cover lift deck hcover f (frame r) s hs =
          localFrameWindingPrimitive p u.cover lift deck hcover f (frame r) t ht := by
      subst t
      rfl
    have hvalue (k : Fin 3) : value k = P k :=
      (hface k).trans (hprimitive _ _ (hedge k)
        (fun x ↦ (S.toSSetObjEquiv _ ((TopCat.toSSet.obj S).δ k σ) x).2) (hmem k))
    have hsum : (-1 : ℚ) ^ (0 : Fin 3).val • value 0 +
        (-1 : ℚ) ^ (1 : Fin 3).val • value 1 +
        (-1 : ℚ) ^ (2 : Fin 3).val • value 2 = P 0 - P 1 + P 2 := by
      rw [hvalue 0, hvalue 1, hvalue 2]
      norm_num [sub_eq_add_neg]
    exact hsum.trans htri
  have hb (x : Y) : d.hom.app (Opposite.op (U x)) (b x) =
      w.hom.app (Opposite.op (U x)) (projection.hom.app (Opposite.op (U x))
        (localLift (fr x).some)) := by
    let V := U x
    let W := pre.obj V
    let r := (fr x).some
    rw [lift_one]
    change _ = -(((integerHomIso Y).inv.app G) t).hom.app (Opposite.op V)
      ((toSheafify (Opens.grothendieckTopology Y)
        ((Functor.const _).obj (AddCommGrpCat.of (ULift ℤ)))).app (Opposite.op V) ⟨1⟩)
    rw [generator_image_eq_restriction V G t]
    change _ = -((singularCochainSheaf ℚ T 2).obj.map
      (homOfLE (le_top : W ≤ ⊤)).op t)
    rw [restrict_singularGlobalComparison_cochain W 2 ((SingularCochainComplex ℚ T).iCycles 2 a)]
    change ((singularCochainSheafComplex ℚ T).d 1 2).hom.app
      (Opposite.op W) (sheafifyWindingCochain (bRaw r)) = _
    have h := ConcreteCategory.congr_hom
      ((openRawToSingularCochainSheafComplex ℚ T W).comm 1 2) (bRaw r)
    change ((singularCochainSheafComplex ℚ T).d 1 2).hom.app (Opposite.op W)
        (sheafifyWindingCochain (bRaw r)) =
      sheafifyWindingCochain ((openRawSingularCochainComplex ℚ T W).d 1 2 (bRaw r)) at h
    rw [h, differential]
    change _ = -sheafifyWindingCochain
      ((((SingularCochainComplex ℚ T).iCycles 2).hom a).comp
        ((singularChainComplexMap ℚ (incl V)).f 2).hom)
    rw [ha]
    let aV : OpenCochains ℚ T (Opposite.op W) 2 :=
      ψ.1.comp ((singularChainComplexMap ℚ (incl V)).f 2).hom
    change sheafifyWindingCochain aV = -sheafifyWindingCochain (-aV)
    have hneg := (ConcreteCategory.hom
      ((toSheafify (Opens.grothendieckTopology T)
        (singularCochainPresheaf ℚ T 2)).app (Opposite.op W))).map_neg (-aV)
    change sheafifyWindingCochain (-(-aV)) = -sheafifyWindingCochain (-aV) at hneg
    simpa only [neg_neg] using hneg
  have hcocycle (z : b5_V (Fin u.rank → ℤ) u.filtration) : e 0 z = e 0 z * e 0 z := by
    simpa only [zero_add, map_zero, add_zero] using
      continuous_factor_cocycle A moduleIso coords he 0 0 z
  have hab (x y : Y) := overlap (fr x).some (fr y).some
  dsimp only at hab
  have hbOverlap (x y : Y) :
      ∃ k : (singularZeroQuotientSequence Y).X₃.obj.obj (Opposite.op (U x ⊓ U y)),
        B.obj.map (homOfLE (inf_le_left : U x ⊓ U y ≤ U x)).op (localLift (fr x).some) -
          B.obj.map (homOfLE (inf_le_right : U x ⊓ U y ≤ U y)).op (localLift (fr y).some) =
            inclusion.hom.app (Opposite.op (U x ⊓ U y)) k ∧
        F.obj.map (homOfLE (inf_le_left : U x ⊓ U y ≤ U x)).op (b x) -
          F.obj.map (homOfLE (inf_le_right : U x ⊓ U y ≤ U y)).op (b y) =
            j.hom.app (Opposite.op (U x ⊓ U y)) k := by
    let V := U x ⊓ U y
    let i₁ : V ⟶ U x := homOfLE inf_le_left
    let i₂ : V ⟶ U y := homOfLE inf_le_right
    let r₁ := (fr x).some
    let r₂ := (fr y).some
    let τ := SplitFrame.openFrameChangeSection (restrictFrame i₁ r₁) (restrictFrame i₂ r₂) V le_rfl
    let τc := holomorphicUnitContinuous X V τ.toMul
    let c := logarithmicRawOneCycle Y V τc
    refine ⟨rawCycleQuotientSectionMap X V c, (hab x y).1, ?_⟩
    have hq := ConcreteCategory.congr_hom (rawCycleQuotientSectionMap_one X V) c
    change (singularQuotientToOne Y).hom.app (Opposite.op V)
      (rawCycleQuotientSectionMap X V c) =
      sheafifyWindingCochain ((openRawSingularCochainComplex ℚ Y V).iCycles 1 c) at hq
    change (singularCochainSheaf ℚ T 1).obj.map (pre.map i₁).op
        (sheafifyWindingCochain (bRaw r₁)) -
        (singularCochainSheaf ℚ T 1).obj.map (pre.map i₂).op
          (sheafifyWindingCochain (bRaw r₂)) =
      (singularCochainSheafPullback ℚ q 1).hom.app (Opposite.op V)
        ((singularQuotientToOne Y).hom.app (Opposite.op V) (rawCycleQuotientSectionMap X V c))
    rw [restrict_sheafifyWindingCochain, restrict_sheafifyWindingCochain, hq,
      show (openRawSingularCochainComplex ℚ Y V).iCycles 1 c =
        logarithmicRawOneCochain Y V τc from logarithmicRawOneCycle_ι Y V τc]
    have hu := ConcreteCategory.congr_hom
      (NatTrans.congr_app (singularCochainSheafPullback_unit ℚ q 1) (Opposite.op V))
      (logarithmicRawOneCochain Y V τc)
    change (singularCochainSheafPullback ℚ q 1).hom.app (Opposite.op V)
      (sheafifyWindingCochain (logarithmicRawOneCochain Y V τc)) =
        sheafifyWindingCochain ((singularOpenCochainMap ℚ q 1).app (Opposite.op V)
          (logarithmicRawOneCochain Y V τc)) at hu
    rw [hu]
    let unitMap := (toSheafify (Opens.grothendieckTopology T) (singularCochainPresheaf ℚ T 1)).app
      (Opposite.op (pre.obj V))
    change unitMap _ - unitMap _ = unitMap _
    rw [← map_sub]
    apply congrArg (fun v : OpenCochains ℚ T (Opposite.op (pre.obj V)) 1 ↦ unitMap v)
    apply_fun singularCochainToSimplexFunction ℚ T (Opposite.op (pre.obj V)) 1
    · funext σ
      let W := pre.obj V
      let s₁ := ((Opens.toTopCat T).map (pre.map i₁)).hom
      let s₂ := ((Opens.toTopCat T).map (pre.map i₂)).hom
      let pV := (openPreimageToTarget q).app V
      let a₁ : OpenCochains ℚ T (Opposite.op W) 1 :=
        (rawContinuousPullback T T W (pre.obj (U x)) s₁).f 1 (bRaw r₁)
      let a₂ : OpenCochains ℚ T (Opposite.op W) 1 :=
        (rawContinuousPullback T T W (pre.obj (U y)) s₂).f 1 (bRaw r₂)
      let a₃ : OpenCochains ℚ T (Opposite.op W) 1 :=
        (rawContinuousPullback T Y W V pV.hom).f 1 (logarithmicRawOneCochain Y V τc)
      let eval := singularCochainToSimplexFunction ℚ T (Opposite.op W) 1
      change eval (a₁ - a₂) σ = eval a₃ σ
      have hsub : eval (a₁ - a₂) σ = eval a₁ σ - eval a₂ σ :=
        congrFun (eval.map_sub a₁ a₂) σ
      refine hsub.trans ?_
      let w₁ := (TopCat.toSSet.map (TopCat.ofHom s₁)).app _ σ
      let w₂ := (TopCat.toSSet.map (TopCat.ofHom s₂)).app _ σ
      let w₃ := (TopCat.toSSet.map (TopCat.ofHom pV.hom)).app _ σ
      have h₁ : eval a₁ σ = edgeValue r₁ w₁ :=
        (rawContinuousPullback_eval T T W (pre.obj (U x)) s₁ 1 (bRaw r₁) σ).trans
          (congrFun (singularCochainToSimplexFunction_ofFunction ℚ T
            (Opposite.op (pre.obj (U x))) 1 (edgeValue r₁)) w₁)
      have h₂ : eval a₂ σ = edgeValue r₂ w₂ :=
        (rawContinuousPullback_eval T T W (pre.obj (U y)) s₂ 1 (bRaw r₂) σ).trans
          (congrFun (singularCochainToSimplexFunction_ofFunction ℚ T
            (Opposite.op (pre.obj (U y))) 1 (edgeValue r₂)) w₂)
      have h₃ : eval a₃ σ =
          logarithmicSimplexValue τc (((Opens.toTopCat Y).obj V).toSSetObjEquiv _ w₃) :=
        (rawContinuousPullback_eval T Y W V pV.hom 1 (logarithmicRawOneCochain Y V τc) σ).trans
          (congrFun (singularCochainToSimplexFunction_ofFunction ℚ Y (Opposite.op V) 1
            (fun w ↦ logarithmicSimplexValue τc (((Opens.toTopCat Y).obj V).toSSetObjEquiv _ w))) w₃)
      rw [h₁, h₂, h₃]
      let s := ((Opens.toTopCat T).obj W).toSSetObjEquiv _ σ
      have htrans (z : b5_V (Fin u.rank → ℤ) u.filtration) (hz : u.cover z ∈ V) :
          (τc ⟨u.cover z, hz⟩).val * (frame r₂ ⟨z, hz.2⟩).val =
            e 0 z * (frame r₁ ⟨z, hz.1⟩).val := by
        have hl := (hab x y).2 0 ⟨z, ComplexRosatiCocycleUnit.domain_mem_of_cover u hz⟩
        simpa only [τc, frame, holomorphicUnitContinuous, ContinuousMap.coe_mk,
          ComplexRosatiCocycleUnit.unitValue, MarkedUniformization.shift, map_zero, add_zero] using hl
      exact localFrameWindingPrimitive_overlap p u.cover lift deck hcover f (frame r₁) (frame r₂)
        τc (e 0) (he0 0) hcocycle htrans ((incl V).hom.comp s) (fun t ↦ (s t).2)
    · exact (show Function.LeftInverse
        (singularCochainOfSimplexFunction ℚ T (Opposite.op (pre.obj V)) 1)
        (singularCochainToSimplexFunction ℚ T (Opposite.op (pre.obj V)) 1) from
        singularCochainOfSimplexFunction_toFunction ℚ T (Opposite.op (pre.obj V)) 1).injective
  obtain ⟨m, hm, hd⟩ := exists_sheafMorphism_of_local_lifts_of_one U
    (fun x ↦ ⟨x, hx x⟩) inclusion projection zero exactness j d
    (quotientOne_pullback_closed q) w (fun x ↦ localLift (fr x).some) b
    (fun x ↦ lift_one (fr x).some) hb hbOverlap
  let E := (ShortComplex.ShortExact.extClass.{0} exactness).comp
    (ShortComplex.ShortExact.extClass.{0} (singularZeroQuotient_shortExact Y)) rfl
  let hY := AlgebraicGeometry.ComplexPoint.exists_contractibleOpen_le X
  have hcmp : comparison Y hY 2 (cupComparison X 2 E) =
      Sheaf.H.δ.{0} (singularZeroQuotient_shortExact Y) 1 2 rfl
        (ShortComplex.ShortExact.extClass.{0} exactness) := by
    let C := HodgeLean.Foundations.rationalCohomologyLinearEquivSingular X 2
    calc
      _ = C.symm (cupComparison X 2 E) :=
        (HodgeLean.Foundations.rationalCohomologyLinearEquivSingular_eq_comparison X
          hY 2 (cupComparison X 2 E)).symm
      _ = _ :=
        (congrArg C.symm (bh11_cupComparison_eq_raw X 2 E)).trans (C.symm_apply_apply _)
  letI : ∀ U : Opens Y, ParacompactSpace U :=
    fun U ↦ s2v_projective_openParacompactSpace X U
  have hboundary := singularClass_eq_pullback_boundary_of_lift hY q inclusion projection
    zero exactness a m hm hd _ hcmp
  rw [map_neg] at hclass
  rw [← hboundary, ← hclass, neg_neg]

/-- Identify the global winding cochain with the connecting class of an extension
presented by the local logarithmic singular sections of the analytic frames. -/
theorem factorDefectClass_eq_pushoutComparison_aux
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {T : TopCat.{0}} {J : Type} (p : C(T, ComplexPoint X)) (q : C(T, UnitAddTorus J))
    (A : AnalyticLine X) {M : X.left.Modules}
    (moduleIso : A.module ≅ (analytifyModules X).obj M) (u : MarkedUniformization X)
    (lift : C(J → ℝ, b5_V (Fin u.rank → ℤ) u.filtration))
    (deck : (J → ℤ) →+ (Fin u.rank → ℤ))
    (hcover : ∀ (t : T) (v : J → ℝ),
      (∀ j, (v j : UnitAddCircle) = q t j) → u.cover (lift v) = p t)
    (hdeck : ∀ (v : J → ℝ) (w : J → ℤ),
      lift (v + fun j ↦ (w j : ℝ)) = lift v + b5_lattice _ u.filtration (deck w))
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (coords : HasCocycleCoordinates X M u e)
    (f : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (hlog : ∀ l z, e l z = Complex.exp (2 * Real.pi * Complex.I * f l z))
    (hf : ∀ l, Continuous (f l))
    (K : (J → ℤ) → (J → ℤ) → ℤ)
    (hK : ∀ w v z,
      f (deck v) (z + b5_lattice _ u.filtration (deck w)) + f (deck w) z -
        f (deck v + deck w) z = (K w v : ℂ))
    (ψ : AlgebraicTopology.Simplicial.Cocycle ℚ (TopCat.toSSet.obj T) 2)
    (hψ : ∀ σ : (TopCat.toSSet.obj T).obj (Opposite.op (SimplexCategory.mk 2)),
      let edge (i : Fin 3) (j : J) : ℤ := circleWinding
        ((TopCat.toSSet.map (TopCat.ofHom ⟨fun t : T ↦ q t j,
          (continuous_apply j).comp q.continuous⟩)).app _ ((TopCat.toSSet.obj T).δ i σ))
      ψ.1 (AlgebraicTopology.Simplicial.chainOfSimplex ℚ σ) = -(K (edge 0) (edge 2) : ℚ))
    {B : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X))}
    (inclusion : (singularZeroQuotientSequence (TopCat.of (ComplexPoint X))).X₃ ⟶ B)
    (projection : B ⟶ (TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
      (AddCommGrpCat.of (ULift ℤ)))
    (zero : inclusion ≫ projection = 0)
    (exactness : (ShortComplex.mk inclusion projection zero).ShortExact)
    (localLift : ∀ {U : Opens (ComplexPoint X)}, StageTwo.Frame A U →
      B.obj.obj (Opposite.op U))
    (lift_one : ∀ {U : Opens (ComplexPoint X)} (fr : StageTwo.Frame A U),
      projection.hom.app (Opposite.op U) (localLift fr) =
        (toSheafify (SplitFrame.site X) (SplitFrame.constantIntegers X)).app
          (Opposite.op U) ⟨1⟩)
    (overlap : ∀ {U V : Opens (ComplexPoint X)} (frU : StageTwo.Frame A U)
      (frV : StageTwo.Frame A V),
      let W := U ⊓ V
      let frW₁ := restrictFrame (homOfLE (inf_le_left : W ≤ U)) frU
      let frW₂ := restrictFrame (homOfLE (inf_le_right : W ≤ V)) frV
      let t := SplitFrame.openFrameChangeSection frW₁ frW₂ W le_rfl
      let c := logarithmicRawOneCycle (TopCat.of (ComplexPoint X)) W
        (holomorphicUnitContinuous X W t.toMul)
      B.obj.map (homOfLE (inf_le_left : W ≤ U)).op (localLift frU) -
        B.obj.map (homOfLE (inf_le_right : W ≤ V)).op (localLift frV) =
        inclusion.hom.app (Opposite.op W) (rawCycleQuotientSectionMap X W c) ∧
      let fu := (SheafOfModules.overFunctor (analyticRing X) U).mapIso moduleIso.symm ≪≫ frU
      let fv := (SheafOfModules.overFunctor (analyticRing X) V).mapIso moduleIso.symm ≪≫ frV
      ∀ (l : Fin u.rank → ℤ) (z : u.domain 0 W),
        ComplexRosatiCocycleUnit.unitValue u t.toMul.val (u.shift l z) *
          (coords.sections V (frameSection fv V le_rfl)).val
            ⟨(u.shift l z).val, (inf_le_right : W ≤ V) (u.shift l z).2⟩ =
        e l z.val * (coords.sections U (frameSection fu U le_rfl)).val ⟨z.val, (inf_le_left : W ≤ U) z.2⟩) :
    HodgeLean.Foundations.Singular.cohomologyClass T 2 ψ =
      -(cohomologyMap ℚ 2 (TopCat.ofHom p)
        (cupComparison X 2 ((ShortComplex.ShortExact.extClass.{0} exactness).comp
          (ShortComplex.ShortExact.extClass.{0}
            (singularZeroQuotient_shortExact (TopCat.of (ComplexPoint X)))) rfl))) := by
  obtain ⟨p', hp'⟩ := factorCover_descend u lift deck hdeck
  have hp : p = p'.comp q := by
    apply ContinuousMap.ext
    intro t
    obtain ⟨v, hv⟩ : ∃ v : J → ℝ, ∀ j, (v j : UnitAddCircle) = q t j := by
      choose v hv using fun j ↦ QuotientAddGroup.mk_surjective (q t j)
      exact ⟨v, hv⟩
    exact (hcover t v hv).symm.trans ((hp' v).trans (congrArg p' (funext hv)))
  have hKadd (w v a : J → ℤ) : K v a - K (w + v) a + K w (v + a) - K w v = 0 := by
    have h₁ := hK v a (b5_lattice _ u.filtration (deck w))
    have h₂ := hK (w + v) a 0
    have h₃ := hK w (v + a) 0
    have h₄ := hK w v 0
    simp only [zero_add, map_add, add_left_comm, add_comm] at h₁ h₂ h₃ h₄
    apply Int.cast_injective (α := ℂ)
    push_cast
    linear_combination -h₁ + h₂ - h₃ + h₄
  let S := TopCat.of (UnitAddTorus J)
  let pr (j : J) : S ⟶ TopCat.of UnitAddCircle :=
    TopCat.ofHom ⟨fun t : UnitAddTorus J ↦ t j, continuous_apply j⟩
  let ψ' := HodgeLean.Foundations.Singular.WindingDefectProofs.windingDefectCocycle pr K hKadd
  have hψ' (σ : (TopCat.toSSet.obj S).obj (Opposite.op (SimplexCategory.mk 2))) :=
    HodgeLean.Foundations.Singular.WindingDefectProofs.windingDefectCocycle_apply pr K hKadd σ
  have htorus := factorDefectClass_eq_torusPushoutComparison_aux X p' A moduleIso u lift deck hp'
    hdeck coords f hlog hf K hK ψ' hψ' inclusion projection zero exactness localLift lift_one overlap
  have hclass := HodgeLean.Foundations.Singular.cohomologyMap_class S (TopCat.ofHom q) 2 ψ' ψ
    (by
      apply bh9_cochain_ext
      intro σ
      let F := TopCat.toSSet.map (TopCat.ofHom q)
      let prq (j : J) : T ⟶ TopCat.of UnitAddCircle :=
        TopCat.ofHom ⟨fun t : T ↦ q t j, (continuous_apply j).comp q.continuous⟩
      have he (i : Fin 3) :
          (fun j ↦ circleWinding ((TopCat.toSSet.map (pr j)).app _
            ((TopCat.toSSet.obj S).δ i (F.app _ σ)))) =
          fun j ↦ circleWinding ((TopCat.toSSet.map (prq j)).app _
            ((TopCat.toSSet.obj T).δ i σ)) := by
        funext j
        rfl
      rw [hψ, AlgebraicTopology.Simplicial.cochainMap_apply,
        AlgebraicTopology.Simplicial.chainOfSimplex_map, hψ']
      exact congrArg₂ (fun w v ↦ -(K w v : ℚ)) (he 0).symm (he 2).symm)
  let c := cupComparison X 2 ((ShortComplex.ShortExact.extClass.{0} exactness).comp
    (ShortComplex.ShortExact.extClass.{0}
      (singularZeroQuotient_shortExact (TopCat.of (ComplexPoint X)))) rfl)
  have hpcomp : TopCat.ofHom p = TopCat.ofHom q ≫ TopCat.ofHom p' :=
    (congrArg (fun g : C(T, ComplexPoint X) ↦ TopCat.ofHom g) hp).trans (TopCat.ofHom_comp q p')
  calc
    _ = cohomologyMap ℚ 2 (TopCat.ofHom q)
        (HodgeLean.Foundations.Singular.cohomologyClass S 2 ψ') := hclass.symm
    _ = -(cohomologyMap ℚ 2 (TopCat.ofHom q) (cohomologyMap ℚ 2 (TopCat.ofHom p') c)) := by
      rw [htorus, map_neg]
    _ = -(cohomologyMap ℚ 2 (TopCat.ofHom p) c) := by
      rw [hpcomp]
      exact congrArg Neg.neg
        (DFunLike.congr_fun (cohomologyMap_comp ℚ 2 (TopCat.ofHom q) (TopCat.ofHom p')) c).symm

/-- Identify the winding cochain of a logarithmic factor with the frame and
exponential extension product after pullback along a continuous map. The
real lifts of the circle parameters and the deck map specify which marked
translations the winding values represent. -/
theorem factorDefectClass_eq_pullback_frameChern_aux
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {T : TopCat.{0}} {J : Type} (p : C(T, ComplexPoint X)) (q : C(T, UnitAddTorus J))
    (A : AnalyticLine X) {M : X.left.Modules}
    (moduleIso : A.module ≅ (analytifyModules X).obj M) (u : MarkedUniformization X)
    (lift : C(J → ℝ, b5_V (Fin u.rank → ℤ) u.filtration))
    (deck : (J → ℤ) →+ (Fin u.rank → ℤ))
    (hcover : ∀ (t : T) (v : J → ℝ),
      (∀ j, (v j : UnitAddCircle) = q t j) → u.cover (lift v) = p t)
    (hdeck : ∀ (v : J → ℝ) (w : J → ℤ),
      lift (v + fun j ↦ (w j : ℝ)) = lift v + b5_lattice _ u.filtration (deck w))
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (coords : HasCocycleCoordinates X M u e)
    (f : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (hlog : ∀ l z, e l z = Complex.exp (2 * Real.pi * Complex.I * f l z))
    (hf : ∀ l, Continuous (f l))
    (K : (J → ℤ) → (J → ℤ) → ℤ)
    (hK : ∀ w v z,
      f (deck v) (z + b5_lattice _ u.filtration (deck w)) + f (deck w) z -
        f (deck v + deck w) z = (K w v : ℂ))
    (ψ : AlgebraicTopology.Simplicial.Cocycle ℚ (TopCat.toSSet.obj T) 2)
    (hψ : ∀ σ : (TopCat.toSSet.obj T).obj (Opposite.op (SimplexCategory.mk 2)),
      let edge (i : Fin 3) (j : J) : ℤ := circleWinding
        ((TopCat.toSSet.map (TopCat.ofHom ⟨fun t : T ↦ q t j,
          (continuous_apply j).comp q.continuous⟩)).app _ ((TopCat.toSSet.obj T).δ i σ))
      ψ.1 (AlgebraicTopology.Simplicial.chainOfSimplex ℚ σ) = -(K (edge 0) (edge 2) : ℚ)) :
    HodgeLean.Foundations.Singular.cohomologyClass T 2 ψ =
      -(cohomologyMap ℚ 2 (TopCat.ofHom p)
        (cupComparison X 2 ((SplitFrame.extension A).picardClass.comp
          ((Abelian.Ext.mk₀.{0} (unitRationalQuotient X)).comp
            (ShortComplex.ShortExact.extClass.{0}
              (singularZeroQuotient_shortExact (TopCat.of (ComplexPoint X)))) (zero_add 1)) rfl))) := by
  let F := SplitFrame.extension A
  let S := ShortComplex.mk F.inclusion F.projection F.zero
  let a := unitRationalQuotient X
  let P := S.push a
  let m : F.middle ⟶ P.X₂ := pushout.inl S.f a
  have hP : P.ShortExact := F.exact.push a
  have hin : S.f ≫ m = a ≫ P.f := pushout.condition
  have hproj : m ≫ P.g = S.g := pushout.inl_desc _ _ _
  let φ : S ⟶ P :=
    { τ₁ := a
      τ₂ := m
      τ₃ := 𝟙 _
      comm₁₂ := hin.symm
      comm₂₃ := hproj.trans (Category.comp_id _).symm }
  have hclass := ShortComplex.ShortExact.extClass_naturality.{0} F.exact hP φ
  change F.picardClass.comp (Abelian.Ext.mk₀ a) (add_zero 1) =
    (Abelian.Ext.mk₀ (𝟙 _)).comp (ShortComplex.ShortExact.extClass.{0} hP) (zero_add 1) at hclass
  rw [Abelian.Ext.mk₀_id_comp] at hclass
  rw [← Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 1) (by decide), hclass]
  refine factorDefectClass_eq_pushoutComparison_aux X p q A moduleIso u lift deck hcover hdeck
    coords f hlog hf K hK ψ hψ P.f P.g P.zero hP
    (fun fr ↦ m.hom.app _ (SplitFrame.openFrameLift F fr)) ?_ ?_
  · intro U fr
    have h := congrArg (fun k => k.hom.app (Opposite.op U)
      (SplitFrame.openFrameLift F fr)) hproj
    exact h.trans (SplitFrame.openFrameLift_projection F fr)
  · intro U V frU frV
    refine ⟨factorFramePushout_overlap F frU frV, ?_⟩
    dsimp only [SplitFrame.openFrameChangeSection, Additive.toMul, Additive.ofMul]
    intro l z
    let fu := (SheafOfModules.overFunctor (analyticRing X) U).mapIso moduleIso.symm ≪≫ frU
    let fv := (SheafOfModules.overFunctor (analyticRing X) V).mapIso moduleIso.symm ≪≫ frV
    have h := factor_to_frame_transition coords fu fv inf_le_left inf_le_right l z
    rw [factorFrameCoeff_eq_transition moduleIso frU frV] at h
    exact h

#print axioms factorFramePushout_overlap
#print axioms factorFrameCoeff_eq_transition
#print axioms frame_coordinate_nonzero_dense
#print axioms continuous_factor_cocycle
#print axioms frame_coordinate_ne_zero_of_continuous_factor
#print axioms factorDefectClass_eq_pullback_frameChern_aux

theorem logAlternation_eq_neg_integralChernPeriod_aux
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsCommMonObj X] [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (L : Line X.left) (u : MarkedUniformization X)
    (c : b5_V (Fin u.rank → ℤ) u.filtration ≃L[ℂ] (Fin (dim X.left) → ℂ))
    (a : Fin (dim X.left) → ℂ)
    (hcover : ∀ z, u.cover z = (complexExponential X (dim X.left) (c z + a)).toMul)
    (hperiod : ∀ l, c (b5_lattice (Fin u.rank → ℤ) u.filtration l) ∈ abelianPeriodLattice X)
    {e : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ}
    (he : ∀ l, Differentiable ℂ (e l)) (coords : HasCocycleCoordinates X L.module u e)
    (f : (Fin u.rank → ℤ) → b5_V (Fin u.rank → ℤ) u.filtration → ℂ)
    (hlog : ∀ l z, e l z = Complex.exp (2 * Real.pi * Complex.I * f l z))
    (hf : ∀ l, Continuous (f l)) (l m : Fin u.rank → ℤ) :
    f m (b5_lattice (Fin u.rank → ℤ) u.filtration l) + f l 0 -
      f l (b5_lattice (Fin u.rank → ℤ) u.filtration m) - f m 0 =
    -(bh4_periodPair X
      ⟨c (b5_lattice (Fin u.rank → ℤ) u.filtration l), hperiod l⟩
      ⟨c (b5_lattice (Fin u.rank → ℤ) u.filtration m), hperiod m⟩
      (rationalChernClass X
        (framePicardMap X (analyticLineClass X (AnalyticPullback.analytifiedLine X L)))) : ℂ) := by
  choose k hk using factorLogDefect_eq_int L he coords f hlog hf
  have halt : f m (b5_lattice (Fin u.rank → ℤ) u.filtration l) + f l 0 -
      f l (b5_lattice (Fin u.rank → ℤ) u.filtration m) - f m 0 = (k l m : ℂ) - k m l := by
    have h₀ := hk l m 0
    have h₁ := hk m l 0
    simp only [factorLogDefect, zero_add, add_comm m l] at h₀ h₁
    linear_combination h₀ - h₁
  let A := AnalyticPullback.analytifiedLine X L
  let firstPeriod : abelianPeriodLattice X := ⟨c (b5_lattice _ u.filtration l), hperiod l⟩
  let secondPeriod : abelianPeriodLattice X := ⟨c (b5_lattice _ u.filtration m), hperiod m⟩
  let T := TopCat.of (UnitAddTorus (Fin 2))
  let p := bh8_periodTorus X firstPeriod secondPeriod a
  let firstShift := b5_lattice _ u.filtration l
  let secondShift := b5_lattice _ u.filtration m
  let lift : C(Fin 2 → ℝ, b5_V (Fin u.rank → ℤ) u.filtration) :=
    ⟨fun v ↦ v 0 • firstShift + v 1 • secondShift,
      ((continuous_apply 0).smul continuous_const).add ((continuous_apply 1).smul continuous_const)⟩
  have hproj (v : Fin 2 → ℝ) : u.cover (lift v) = p (fun j ↦ (v j : UnitAddCircle)) := by
    have hloop (r : ℝ) (s : abelianPeriodLattice X) :
        abelianLatticeLoop X s (r : UnitAddCircle) =
          (complexExponential X (dim X.left) (r • (s : Fin (dim X.left) → ℂ))).toMul := by
      rw [complexExponential_smul] <;> rfl
    have hlin (r : ℝ) (z : b5_V (Fin u.rank → ℤ) u.filtration) :
        c (r • z) = r • c z := map_real_smul c c.continuous r z
    rw [hcover]
    change (complexExponential X (dim X.left) (c (v 0 • firstShift + v 1 • secondShift) + a)).toMul =
      abelianExp X a * abelianLatticeLoop X firstPeriod (v 0 : UnitAddCircle) *
        abelianLatticeLoop X secondPeriod (v 1 : UnitAddCircle)
    rw [map_add, hlin, hlin, hloop, hloop]
    let exp := complexExponentialHom X (dim X.left)
    change (exp (v 0 • c firstShift + v 1 • c secondShift + a)).toMul =
      (exp a).toMul * (exp (v 0 • c firstShift)).toMul * (exp (v 1 • c secondShift)).toMul
    rw [add_comm _ a, ← add_assoc, exp.map_add, exp.map_add] <;> rfl
  rw [halt, period_pair_eq_ordered_torus_coefficient X _ _ a, ← checkedRationalChernClass_eq X,
    checkedRationalChern_frame_yoneda X A (SplitFrame.extension A), rationalExponentialClass_singular X]
  let period : (Fin 2 → ℤ) →+ (Fin u.rank → ℤ) :=
    { toFun := fun w ↦ w 0 • l + w 1 • m
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, add_zsmul]
        abel }
  let K : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℤ := fun w v ↦ k (period w) (period v)
  have hK (v w y : Fin 2 → ℤ) : K w y - K (v + w) y + K v (w + y) - K v w = 0 := by
    simpa only [K, map_add] using
      factorLogDefect_cocycle k hk (period v) (period w) (period y)
  -- The square evaluator takes the front edge first and the frame comparison takes the back edge first.
  let reverseK : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℤ := fun v w ↦ K w v
  have hReverse (v w y : Fin 2 → ℤ) :
      reverseK w y - reverseK (v + w) y + reverseK v (w + y) - reverseK v w = 0 := by
    dsimp only [reverseK]
    rw [add_comm v w, add_comm w y]
    linear_combination -(hK y w v)
  let ψ := torusDefectCocycle reverseK hReverse
  have hdeck (v : Fin 2 → ℝ) (w : Fin 2 → ℤ) :
      lift (v + fun j ↦ (w j : ℝ)) = lift v + b5_lattice _ u.filtration (period w) := by
    change (v 0 + (w 0 : ℝ)) • firstShift + (v 1 + (w 1 : ℝ)) • secondShift =
      v 0 • firstShift + v 1 • secondShift + b5_lattice _ u.filtration (w 0 • l + w 1 • m)
    simp only [add_smul, map_add, map_zsmul, Int.cast_smul_eq_zsmul, firstShift, secondShift]
    abel
  have hclass := factorDefectClass_eq_pullback_frameChern_aux X (T := T) p (ContinuousMap.id T)
    A (Iso.refl _) u lift period
    (fun t v hv ↦ (hproj v).trans (congrArg p (funext hv))) hdeck
    coords f hlog hf K (fun w v z ↦ hk (period w) (period v) z) ψ
    (fun σ ↦ simplexCochain_apply_chainOfSimplex ℚ _ 2 _ σ)
  change (k l m : ℂ) - k m l = -(bh8_torusCoefficient (cohomologyMap ℚ 2 (TopCat.ofHom p)
    (cupComparison X 2 ((SplitFrame.extension A).picardClass.comp
      ((Abelian.Ext.mk₀.{0} (unitRationalQuotient X)).comp
        (ShortComplex.ShortExact.extClass.{0}
          (singularZeroQuotient_shortExact (TopCat.of (ComplexPoint X)))) (zero_add 1)) rfl))) : ℂ)
  rw [← Rat.cast_neg, ← map_neg, ← hclass, ordered_torus_coefficient_of_cocycle]
  dsimp only [ψ]
  rw [torusDefectCocycle_triangle, torusDefectCocycle_triangle]
  simp only [Bool.false_eq_true, ↓reduceIte, reverseK, K, period, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, zero_zsmul, one_zsmul,
    add_zero, zero_add, Rat.cast_sub, Rat.cast_neg, Rat.cast_intCast]
  ring

end HodgeLean.Foundations.Library.Families.FlatLineCoordinates
