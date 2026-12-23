module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsDefs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Order.Notation
import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianBranchTrack
import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLiftedSlice
import Mathlib.Topology.Order.IntermediateValue
import all HodgeLean.Foundations.Program.G34Native.MarkedPhiMeridianTorusProofs
import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromyDefs
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromyExactness
import all HodgeLean.Foundations.Program.G34Native.MarkedPhiCycleInputsProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedCoverSlitPresentation

noncomputable section

open Manifold Topology HodgeLean.Foundations.Program HodgeLean.Papers
open scoped UpperHalfPlane Manifold ContDiff
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre referenceParameter
  referenceConfiguration sheetSubgroup)
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseDescent (Configuration infinitySection parameterMeridian)

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlits

open MarkedFullBaseReferenceMonodromy (referenceFibre_range_eq_ker
  referenceParameterProjection)

local notation "Dref" => centreCover referenceParameter
local notation "yref" => centreInfinity referenceParameter
local notation "Fibre" =>
  FundamentalGroup (GaloisCurveCover.puncturedBase (centreCover referenceParameter)) yref
local notation "Total" => FundamentalGroup Configuration referenceConfiguration
local notation "centreMap" => (FundamentalGroup.map (includeCentre referenceParameter) yref :
  Fibre →* Total)

local infixl:70 " *ₜ " => @Mul.mul Total _
private def horizontalReferenceMeridian (k : Fin 17) :
    Path referenceParameter referenceParameter :=
  ((meridianHorizontal (fun _ ↦ markedRootPlumbingReference) k).map (boundary_cover 17).continuous).cast
    rfl (boundary_cover_deck k (fun _ ↦ markedRootPlumbingReference)).symm

-- Replace the path chosen in the definition by the horizontal deck path before taking powers.
example (k : Fin 17) :
    (parameterMeridian k).Homotopic
      ((horizontalReferenceMeridian k).map infinitySection.continuous) := by
  letI : SimplyConnectedSpace (Fin 17 → ℍ) := boundary_cover_simplyConnected 17
  unfold parameterMeridian boundary_loop horizontalReferenceMeridian
  exact (((SimplyConnectedSpace.paths_homotopic _ (meridianHorizontal (fun _ ↦ markedRootPlumbingReference) k)).map
    (boundary_cover 17)).pathCast rfl
      (boundary_cover_deck k (fun _ ↦ markedRootPlumbingReference)).symm).map infinitySection

-- The geometric comparison starts from the branch positions on this very path.
private theorem horizontalReferenceMeridian_poweredScales (k : Fin 17) (t : unitInterval) :
    let q := fun i : Fin 17 ↦
      ((markedRootPlumbingRadius : ℂ) * referenceParameter.val i) ^ markedRootPlumbingExponent i
    (fun i : Fin 17 ↦
      ((markedRootPlumbingRadius : ℂ) * (horizontalReferenceMeridian k t).val i) ^
        markedRootPlumbingExponent i) =
      Function.update q k (q k * meridianPhase (t : ℝ) ^ markedRootPlumbingExponent k) := by
  dsimp only
  funext i
  have h : (horizontalReferenceMeridian k t).val i =
      referenceParameter.val i * (if i = k then meridianPhase (t : ℝ) else 1) :=
    meridianHorizontal_cover (fun _ ↦ markedRootPlumbingReference) k i t
  rw [h]
  by_cases hi : i = k
  · subst i
    rw [if_pos rfl, Function.update_self, ← mul_assoc, mul_pow]
  · rw [if_neg hi, mul_one, Function.update_of_ne hi]

open MarkedPlumbingAtlasDefs in
private theorem horizontalReferenceMeridian_branchTrack (k : Fin 17) (t : unitInterval)
    (j : Fin 20) :
    let q := fun i : Fin 17 ↦
      ((markedRootPlumbingRadius : ℂ) * referenceParameter.val i) ^ markedRootPlumbingExponent i
    let chain := plumbingChain j
    let c := plumbingPosition q (plumbingCenter k) (chain.takeWhile (· != k))
    let x := MarkedFullBaseChart.position referenceParameter j
    MarkedFullBaseChart.position (horizontalReferenceMeridian k t) j =
      if k ∈ chain then
        c + meridianPhase (t : ℝ) ^ markedRootPlumbingExponent k * (x - c)
      else x := by
  dsimp only
  unfold MarkedFullBaseChart.position
  rw [horizontalReferenceMeridian_poweredScales k t]
  exact powered_coordinate_branch_track _ k _ j

-- At one twenty-fourth of the horizontal deck path, coordinate zero has made a
-- positive quarter turn after powering. The reversed quarter turn gives -I.
example :
    let t : unitInterval := ⟨1 / 24, by norm_num [Set.mem_Icc]⟩
    ((horizontalReferenceMeridian 0 t).val 0) ^ markedRootPlumbingExponent 0 =
        (referenceParameter.val 0) ^ markedRootPlumbingExponent 0 * Complex.I ∧
      (referenceParameter.val 0) ^ markedRootPlumbingExponent 0 * Complex.I ≠
        (referenceParameter.val 0) ^ markedRootPlumbingExponent 0 * (-Complex.I) := by
  let t : unitInterval := ⟨1 / 24, by norm_num [Set.mem_Icc]⟩
  have hr : referenceParameter.val 0 ≠ 0 :=
    norm_pos_iff.mp (referenceParameter.property 0).1
  change (horizontalReferenceMeridian 0 t).val 0 ^ 6 =
    referenceParameter.val 0 ^ 6 * Complex.I ∧
    referenceParameter.val 0 ^ 6 * Complex.I ≠ referenceParameter.val 0 ^ 6 * (-Complex.I)
  constructor
  · change (boundary_cover 17
      (meridianHorizontal (fun _ ↦ markedRootPlumbingReference) 0 t)).val 0 ^ 6 = _
    rw [meridianHorizontal_cover, if_pos rfl, mul_pow]
    have hphase : meridianPhase (t : ℝ) ^ 6 = Complex.I := by
      unfold meridianPhase
      rw [← Complex.exp_nat_mul]
      convert Complex.exp_pi_div_two_mul_I using 2 <;>
        norm_num [t] <;> ring
    rw [hphase]
  · intro h
    have he := mul_left_cancel₀ (pow_ne_zero 6 hr) h
    have him := congrArg Complex.im he
    norm_num at him

-- Exactness constructs the actual lift without the powered word or its wrapper.
example (γ : Fin 20 → Fibre) :
    let s : Total := FundamentalGroup.fromPath ⟦parameterMeridian 0⟧
    ∃ a : Fibre, centreMap a = s *ₜ centreMap (γ 0) *ₜ s⁻¹ := by
  dsimp only
  let s : Total := FundamentalGroup.fromPath ⟦parameterMeridian 0⟧
  let p := FundamentalGroup.map referenceParameterProjection referenceConfiguration
  have hγ : centreMap (γ 0) ∈ (centreMap).range := ⟨γ 0, rfl⟩
  rw [referenceFibre_range_eq_ker] at hγ
  change centreMap (γ 0) ∈ p.ker at hγ
  have hs : s *ₜ centreMap (γ 0) *ₜ s⁻¹ ∈ p.ker :=
    (inferInstance : p.ker.Normal).conj_mem _ hγ s
  change _ ∈ (FundamentalGroup.map referenceParameterProjection referenceConfiguration).ker at hs
  rw [← referenceFibre_range_eq_ker] at hs
  exact hs

-- The actual reference scales are real. This gives the knots for a real chart.
private theorem referenceParameter_coordinate (i : Fin 17) :
    referenceParameter.val i = ((Real.exp (-(2 * Real.pi)) : ℝ) : ℂ) := by
  change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * Complex.I / (1 : ℝ)) = _
  rw [Complex.ofReal_exp]
  congr 1
  rw [Complex.ofReal_one, div_one, mul_assoc (2 * (Real.pi : ℂ)), Complex.I_mul_I]
  push_cast
  ring

private theorem referencePosition_eq_real (j : Fin 20) :
    let q := Real.exp (-(2 * Real.pi))
    MarkedFullBaseChart.position referenceParameter j =
      Complex.ofReal ((MarkedPlumbingAtlasDefs.plumbingChain j).foldr
        (fun i (x : ℝ) ↦
          let c := ((MarkedPlumbingAtlasDefs.plumbingLeft i : ℝ) +
            (MarkedPlumbingAtlasDefs.plumbingRight i : ℝ)) / 2 - 1
          c + q ^ markedRootPlumbingExponent i * (x - c)) (j.val : ℝ)) := by
  dsimp only
  unfold MarkedFullBaseChart.position
  generalize MarkedPlumbingAtlasDefs.plumbingChain j = chain
  induction chain with
  | nil => simp only [List.foldr_nil, MarkedPlumbingAtlasDefs.plumbingPosition, Complex.ofReal_natCast]
  | cons i tail ih =>
      rw [MarkedPlumbingAtlasDefs.plumbingPosition, ih, List.foldr_cons]
      simp only [MarkedPlumbingAtlasDefs.plumbingCenter, markedRootPlumbingRadius,
        Complex.ofReal_one, one_mul, referenceParameter_coordinate, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
        Complex.ofReal_natCast, Complex.ofReal_ofNat]

-- The first moving knot lies on the real axis, and the chain of the
-- exterior label 19 is empty, so its coordinate is unchanged.
example :
    (MarkedFullBaseChart.position referenceParameter 0).im = 0 ∧
      MarkedFullBaseChart.position referenceParameter 19 = 19 := by
  exact ⟨by rw [referencePosition_eq_real, Complex.ofReal_im], rfl⟩

-- Deform all positive powered scales to one inside the plumbing polydisc.
private def referenceKnotScale (t : ℝ) (i : Fin 17) : ℝ :=
  (1 - t) * Real.exp (-(2 * Real.pi)) ^ markedRootPlumbingExponent i + t

private theorem referenceKnotScale_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 17) : 0 < referenceKnotScale t i ∧ referenceKnotScale t i ≤ 1 := by
  have hp : 0 < Real.exp (-(2 * Real.pi)) ^ markedRootPlumbingExponent i :=
    pow_pos (Real.exp_pos _) _
  have hle : Real.exp (-(2 * Real.pi)) ^ markedRootPlumbingExponent i ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  unfold referenceKnotScale
  constructor
  · rcases ht.1.eq_or_lt with h | h
    · rw [← h, sub_zero, one_mul, add_zero]
      exact hp
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hp.le) h
  · linarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ht.2)]

open MarkedPlumbingAtlasDefs in
private def referenceKnotTrack (j : Fin 20) (t : ℝ) : ℂ :=
  plumbingPosition (fun i ↦ Complex.ofReal (referenceKnotScale t i)) j.val (plumbingChain j)

open MarkedPlumbingAtlasDefs in
private theorem referenceKnotTrack_im (j : Fin 20) (t : ℝ) :
    (referenceKnotTrack j t).im = 0 := by
  unfold referenceKnotTrack
  have hcenter (i : Fin 17) : (plumbingCenter i).im = 0 := by
    unfold plumbingCenter
    rw [show ((plumbingLeft i : ℂ) + (plumbingRight i : ℂ)) / 2 - 1 =
        Complex.ofReal (((plumbingLeft i : ℝ) + (plumbingRight i : ℝ)) / 2 - 1) by
          push_cast; rfl, Complex.ofReal_im]
  induction plumbingChain j with
  | nil => exact Complex.natCast_im _
  | cons i tail ih =>
    simp only [plumbingPosition, Complex.add_im, Complex.mul_im, Complex.sub_im,
      Complex.ofReal_im, hcenter, ih, sub_self, mul_zero, zero_mul, add_zero]

open MarkedPlumbingAtlasDefs in
private theorem referenceKnotTrack_continuous (j : Fin 20) :
    Continuous (referenceKnotTrack j) :=
  (plumbingPosition_continuous j.val (plumbingChain j)).comp
    (continuous_pi fun i ↦ Complex.continuous_ofReal.comp
      (((continuous_const.sub continuous_id).mul continuous_const).add continuous_id))

open MarkedPlumbingAtlasDefs in
private theorem referenceKnotTrack_ne {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {i j : Fin 20} (hij : i ≠ j) : (referenceKnotTrack i t).re ≠ (referenceKnotTrack j t).re := by
  let q : Fin 17 → ℂ := fun k ↦ Complex.ofReal (referenceKnotScale t k)
  have hmem : q ∈ marked_plumbing_neighborhood := Set.mem_iInter.mpr fun k ↦ by
    change ‖Complex.ofReal (referenceKnotScale t k)‖ < (1001 / 1000 : ℝ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (referenceKnotScale_bounds ht k).1]
    exact (referenceKnotScale_bounds ht k).2.trans_lt (by norm_num)
  have hnz (k : Fin 17) : q k ≠ 0 := by
    change Complex.ofReal (referenceKnotScale t k) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (referenceKnotScale_bounds ht k).1.ne'
  intro h
  apply hij (marked_plumbing_distinct ⟨q, hmem⟩ hnz _)
  exact congrArg ((↑) : ℂ → OnePoint ℂ)
    (Complex.ext h ((referenceKnotTrack_im i t).trans (referenceKnotTrack_im j t).symm))

open MarkedPlumbingAtlasDefs in
private theorem referenceKnotTrack_zero (j : Fin 20) :
    referenceKnotTrack j 0 = MarkedFullBaseChart.position referenceParameter j := by
  unfold referenceKnotTrack MarkedFullBaseChart.position
  congr 1
  funext i
  simp only [referenceKnotScale, sub_zero, one_mul, add_zero, referenceParameter_coordinate,
    markedRootPlumbingRadius, Complex.ofReal_one, ← Complex.ofReal_pow]

open MarkedPlumbingAtlasDefs in
private theorem referenceKnotTrack_one (j : Fin 20) : referenceKnotTrack j 1 = j.val := by
  unfold referenceKnotTrack
  induction plumbingChain j with
  | nil => rfl
  | cons i tail ih =>
    rw [plumbingPosition, ih, referenceKnotScale, sub_self, zero_mul, zero_add,
      Complex.ofReal_one, one_mul]
    abel

-- Distinct real knots cannot cross along the scale deformation.
private theorem reference_knots_strictMono :
    StrictMono (fun j ↦ (MarkedFullBaseChart.position referenceParameter j).re) := by
  intro i j hij
  change (MarkedFullBaseChart.position referenceParameter i).re <
    (MarkedFullBaseChart.position referenceParameter j).re
  rw [← referenceKnotTrack_zero i, ← referenceKnotTrack_zero j]
  by_contra! h
  let d (t : ℝ) := (referenceKnotTrack j t).re - (referenceKnotTrack i t).re
  have hc : Continuous d :=
    (Complex.continuous_re.comp (referenceKnotTrack_continuous j)).sub
      (Complex.continuous_re.comp (referenceKnotTrack_continuous i))
  have h₀ : d 0 ≤ 0 := sub_nonpos.mpr h
  have h₁ : 0 ≤ d 1 := by
    have hcast : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij.le
    simpa only [d, referenceKnotTrack_one, Complex.natCast_re, sub_nonneg] using hcast
  obtain ⟨t, ht, hz⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn ⟨h₀, h₁⟩
  exact referenceKnotTrack_ne ht hij.ne (sub_eq_zero.mp hz).symm

-- At the outer end of the powered configuration the last moving knot remains
-- strictly to the left of the fixed knot at 19.
example : (MarkedFullBaseChart.position referenceParameter 17).re < 19 := by
  have h := reference_knots_strictMono (show (17 : Fin 20) < 19 by decide)
  change (MarkedFullBaseChart.position referenceParameter 17).re <
    (MarkedFullBaseChart.position referenceParameter 19).re at h
  have h₁₉ : (MarkedFullBaseChart.position referenceParameter 19).re = 19 := by
    rw [show MarkedFullBaseChart.position referenceParameter 19 = ((19 : ℕ) : ℂ) from rfl]
    norm_num
  rwa [h₁₉] at h

-- Rescale the right ray about its endpoint and fix the left ray pointwise.
private def rescaleRay (a r x : ℝ) : ℝ :=
  min x a + r * max (x - a) 0

private theorem rescaleRay_left {a r x : ℝ} (hx : x ≤ a) :
    rescaleRay a r x = x := by
  rw [rescaleRay, min_eq_left hx, max_eq_right (sub_nonpos.mpr hx), mul_zero, add_zero]

private theorem rescaleRay_right {a r x : ℝ} (hx : a ≤ x) :
    rescaleRay a r x = a + r * (x - a) := by
  rw [rescaleRay, min_eq_right hx, max_eq_left (sub_nonneg.mpr hx)]

private theorem rescaleRay_continuous (a r : ℝ) : Continuous (rescaleRay a r) :=
  (continuous_id.min continuous_const).add
    (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const))

private theorem rescaleRay_strictMono (a : ℝ) {r : ℝ} (hr : 0 < r) :
    StrictMono (rescaleRay a r) := by
  intro x y hxy
  rcases le_or_gt y a with hy | hy
  · rw [rescaleRay_left (hxy.le.trans hy), rescaleRay_left hy]
    exact hxy
  rw [rescaleRay_right hy.le]
  rcases le_or_gt x a with hx | hx
  · rw [rescaleRay_left hx]
    exact hx.trans_lt (lt_add_of_pos_right _ (mul_pos hr (sub_pos.mpr hy)))
  · rw [rescaleRay_right hx.le]
    linarith only [mul_lt_mul_of_pos_left (sub_lt_sub_right hxy a) hr]

private theorem rescaleRay_cancel (a : ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    rescaleRay a r⁻¹ (rescaleRay a r x) = x := by
  rcases le_or_gt x a with hx | hx
  · rw [rescaleRay_left hx, rescaleRay_left hx]
  · rw [rescaleRay_right hx.le, rescaleRay_right
      (le_add_of_nonneg_right (mul_nonneg hr.le (sub_nonneg.mpr hx.le))), add_sub_cancel_left,
      ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    ring

private def rescaleRayHomeomorph (a : ℝ) {r : ℝ} (hr : 0 < r) : ℝ ≃ₜ ℝ where
  toFun := rescaleRay a r
  invFun := rescaleRay a r⁻¹
  left_inv := rescaleRay_cancel a hr
  right_inv x := by
    simpa only [inv_inv] using rescaleRay_cancel a (inv_pos.mpr hr) x
  continuous_toFun := rescaleRay_continuous a r
  continuous_invFun := rescaleRay_continuous a r⁻¹

-- Fit each successive unit knot via a rescaling about the preceding target knot.
private def integerKnotChart (b : ℕ → ℝ) (n : ℕ)
    (hb : ∀ i < n, b i < b (i + 1)) :
    {f : ℝ ≃ₜ ℝ // StrictMono f ∧ ∀ i : ℕ, i ≤ n → f i = b i} :=
  match n with
  | 0 => ⟨Homeomorph.addRight (b 0), by
      refine ⟨?_, ?_⟩
      · intro x y h
        change x + b 0 < y + b 0
        linarith only [h]
      · intro i hi
        have he : i = 0 := Nat.le_zero.mp hi
        subst i
        change ((0 : ℕ) : ℝ) + b 0 = b 0
        rw [Nat.cast_zero, zero_add]⟩
  | n + 1 => by
    let f := integerKnotChart b n (fun i hi ↦ hb i (Nat.lt.step hi))
    let a := b n
    have ha : f.val n = a := f.property.2 n le_rfl
    have hn : a < f.val ((n + 1 : ℕ) : ℝ) := by
      rw [← ha]
      exact f.property.1 (by exact_mod_cast Nat.lt_succ_self n)
    let r := (b (n + 1) - a) / (f.val ((n + 1 : ℕ) : ℝ) - a)
    have hr : 0 < r := div_pos (sub_pos.mpr (hb n (Nat.lt_succ_self n))) (sub_pos.mpr hn)
    refine ⟨f.val.trans (rescaleRayHomeomorph a hr), (rescaleRay_strictMono a hr).comp
      f.property.1, ?_⟩
    intro i hi
    change rescaleRay a r (f.val i) = b i
    rcases Nat.eq_or_lt_of_le hi with he | hlt
    · subst i
      rw [rescaleRay_right hn.le]
      dsimp only [r]
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hn.ne')]
      ring
    · have hin := Nat.le_of_lt_succ hlt
      have hia : f.val i ≤ a := by
        rw [← ha]
        exact f.property.1.monotone (by exact_mod_cast hin)
      rw [rescaleRay_left hia]
      exact f.property.2 i hin

private def poweredReferenceKnot (i : ℕ) : ℝ :=
  (MarkedFullBaseChart.position referenceParameter (Fin.ofNat 20 i)).re

private theorem poweredReferenceKnot_step (i : ℕ) (hi : i < 19) :
    poweredReferenceKnot i < poweredReferenceKnot (i + 1) := by
  apply reference_knots_strictMono
  change i % 20 < (i + 1) % 20
  rw [Nat.mod_eq_of_lt (by omega : i < 20),
    Nat.mod_eq_of_lt (by omega : i + 1 < 20)]
  omega

private def poweredReferenceRealChart : ℝ ≃ₜ ℝ :=
  (integerKnotChart poweredReferenceKnot 19 poweredReferenceKnot_step).val

public def poweredReferenceSphereChart : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (Complex.equivRealProdCLM.toHomeomorph.trans
    ((poweredReferenceRealChart.prodCongr (Homeomorph.refl ℝ)).trans
      Complex.equivRealProdCLM.symm.toHomeomorph)).onePointCongr

private theorem poweredReferenceRealChart_at_knot (j : Fin 20) :
    poweredReferenceRealChart j.val = (MarkedFullBaseChart.position referenceParameter j).re := by
  have h : j.val ≤ 19 := by omega
  have he : Fin.ofNat 20 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  unfold poweredReferenceRealChart
  rw [(integerKnotChart poweredReferenceKnot 19 poweredReferenceKnot_step).property.2 _ h,
    poweredReferenceKnot, he]

private theorem poweredReferenceSphereChart_branch (j : Fin 20) :
    poweredReferenceSphereChart (AppendixAffineCut.affineBranch j) = (Dref).branch j := by
  rw [congrFun (MarkedFullBaseGlobalSheet.centre_branch referenceParameter) j]
  change ((⟨poweredReferenceRealChart (j.val : ℂ).re, (j.val : ℂ).im⟩ : ℂ) :
    OnePoint ℂ) = _
  apply congrArg OnePoint.some
  apply Complex.ext
  · rw [Complex.natCast_re, poweredReferenceRealChart_at_knot]
  · rw [Complex.natCast_im, referencePosition_eq_real, Complex.ofReal_im]

private def poweredReferencePuncturedChart :
    ↥(Set.range AppendixAffineCut.affineBranch)ᶜ ≃ₜ (Dref).puncturedBase :=
  poweredReferenceSphereChart.subtype (fun z ↦ by
    change z ∉ Set.range AppendixAffineCut.affineBranch ↔
      poweredReferenceSphereChart z ∉ Set.range (Dref).branch
    have hb : (Dref).branch = poweredReferenceSphereChart ∘ AppendixAffineCut.affineBranch :=
      funext fun j ↦ (poweredReferenceSphereChart_branch j).symm
    rw [hb, Set.range_comp]
    exact not_congr poweredReferenceSphereChart.injective.mem_set_image.symm)

private def appendixInfinity : ↥(Set.range AppendixAffineCut.affineBranch)ᶜ :=
  ⟨OnePoint.infty, by
    rintro ⟨j, hj⟩
    exact OnePoint.coe_ne_infty _ hj⟩

private theorem poweredReferencePuncturedChart_infty :
    poweredReferencePuncturedChart appendixInfinity = yref :=
  Subtype.ext rfl

-- Independent rational calibration at an interior knot and on its right ray.
example :
    let f := (integerKnotChart (fun i ↦ (3 : ℝ) * i + 2) 1 (by
      intro i hi
      have h : i = 0 := by omega
      subst i
      norm_num)).val
    f 1 = 5 ∧ f 2 = 8 := by
  let b (i : ℕ) : ℝ := 3 * i + 2
  change rescaleRay (b 0) ((b 1 - b 0) / (((1 : ℕ) : ℝ) + b 0 - b 0)) (1 + b 0) = 5 ∧
    rescaleRay (b 0) ((b 1 - b 0) / (((1 : ℕ) : ℝ) + b 0 - b 0)) (2 + b 0) = 8
  norm_num [b, rescaleRay, min_def, max_def]

-- Work in the inversion coordinate, where the base at infinity becomes zero.
private abbrev SlitComplement := ↥(Set.range AppendixAffineCut.slitBranch)ᶜ

private theorem slitBranch_ne_of_im_neg (z : ℂ) (hz : z.im < 0) :
    (z : OnePoint ℂ) ∉ Set.range AppendixAffineCut.slitBranch := by
  rintro ⟨j, hj⟩
  induction j using Fin.cases with
  | zero => exact OnePoint.coe_ne_infty z hj.symm
  | succ j =>
    have he : AppendixAffineCut.slitPoint j = z := OnePoint.coe_injective hj
    have hi : (AppendixAffineCut.slitPoint j).im = 0 := by
      simp [AppendixAffineCut.slitPoint, Complex.div_im]
    rw [← he, hi] at hz
    exact (lt_irrefl 0 hz)

private def slitOrigin : SlitComplement :=
  ⟨(0 : ℂ), by
    rintro ⟨j, hj⟩
    induction j using Fin.cases with
    | zero => exact OnePoint.coe_ne_infty 0 hj.symm
    | succ j =>
      have he : AppendixAffineCut.slitPoint j = 0 := OnePoint.coe_injective hj
      exact (div_ne_zero (by norm_num) (by exact_mod_cast
        (show j.val + 1 ≠ 0 by omega))) he⟩

private def lowerSlitPoint (z : ℂ) (hz : z.im < 0) : SlitComplement :=
  ⟨z, slitBranch_ne_of_im_neg z hz⟩

private def lowerSlitStem (z : ℂ) (hz : z.im < 0) :
    Path slitOrigin (lowerSlitPoint z hz) where
  toFun t := ⟨((t : ℝ) • z : ℂ), by
    rcases eq_or_lt_of_le t.2.1 with ht | ht
    · rw [← ht, zero_smul]
      exact slitOrigin.property
    · apply slitBranch_ne_of_im_neg
      rw [Complex.smul_im]
      exact mul_neg_of_pos_of_neg ht hz⟩
  continuous_toFun := (OnePoint.continuous_coe.comp (by fun_prop)).subtype_mk _
  source' := Subtype.ext (by
    change (((0 : ℝ) • z : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)
    rw [zero_smul])
  target' := Subtype.ext (by
    change (((1 : ℝ) • z : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ)
    rw [one_smul])

example :
    (lowerSlitStem (-(2 : ℂ) * Complex.I) (by norm_num [Complex.mul_im])
      ⟨1 / 2, by norm_num, by norm_num⟩ : OnePoint ℂ) = ((-Complex.I : ℂ) : OnePoint ℂ) := by
  apply congrArg OnePoint.some
  apply Complex.ext <;> norm_num [lowerSlitStem, Complex.smul_re, Complex.smul_im,
    Complex.mul_re, Complex.mul_im]

-- The finite slit circle starts at the lower point, where the straight stem ends.
private def finiteSlitCirclePoint (i : Fin 19) (r : ℝ) (t : unitInterval) : ℂ :=
  AppendixAffineCut.slitPoint i +
    Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) * (-(r : ℂ) * Complex.I)

private theorem finiteSlitCirclePoint_norm (i : Fin 19) (r : ℝ) (hr : 0 < r)
    (t : unitInterval) :
    ‖finiteSlitCirclePoint i r t - AppendixAffineCut.slitPoint i‖ = r := by
  simp only [finiteSlitCirclePoint, add_sub_cancel_left, norm_mul,
    Complex.norm_exp_ofReal_mul_I, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, Complex.norm_I, mul_one, one_mul]

private theorem finiteSlitCirclePoint_avoids (i : Fin 19) (r : ℝ) (hr : 0 < r)
    (hgap : ∀ j : Fin 19, j ≠ i → r < ‖AppendixAffineCut.slitPoint j -
      AppendixAffineCut.slitPoint i‖) (t : unitInterval) :
    (finiteSlitCirclePoint i r t : OnePoint ℂ) ∉ Set.range AppendixAffineCut.slitBranch := by
  rintro ⟨j, hj⟩
  induction j using Fin.cases with
  | zero => exact OnePoint.coe_ne_infty _ hj.symm
  | succ j =>
    have he : AppendixAffineCut.slitPoint j = finiteSlitCirclePoint i r t :=
      OnePoint.coe_injective hj
    by_cases hji : j = i
    · subst j
      have hn := finiteSlitCirclePoint_norm i r hr t
      rw [← he, sub_self, norm_zero] at hn
      exact (ne_of_gt hr) hn.symm
    · exact (ne_of_lt (hgap j hji)) (by rw [he, finiteSlitCirclePoint_norm i r hr t])

private theorem finiteSlitCirclePoint_start_im (i : Fin 19) (r : ℝ) (hr : 0 < r) :
    (finiteSlitCirclePoint i r 0).im < 0 := by
  have hi : (AppendixAffineCut.slitPoint i).im = 0 := by
    simp [AppendixAffineCut.slitPoint, Complex.div_im]
  simpa [finiteSlitCirclePoint, Complex.add_im, Complex.mul_im, hi] using neg_neg_of_pos hr

private def finiteSlitCircle (i : Fin 19) (r : ℝ) (hr : 0 < r)
    (hgap : ∀ j : Fin 19, j ≠ i → r < ‖AppendixAffineCut.slitPoint j -
      AppendixAffineCut.slitPoint i‖) :
    Path (lowerSlitPoint (finiteSlitCirclePoint i r 0) (finiteSlitCirclePoint_start_im i r hr))
      (lowerSlitPoint (finiteSlitCirclePoint i r 0) (finiteSlitCirclePoint_start_im i r hr)) where
  toFun t := ⟨_, finiteSlitCirclePoint_avoids i r hr hgap t⟩
  continuous_toFun := (OnePoint.continuous_coe.comp (by
    unfold finiteSlitCirclePoint
    fun_prop)).subtype_mk _
  source' := Subtype.ext rfl
  target' := by
    apply Subtype.ext
    change (finiteSlitCirclePoint i r 1 : OnePoint ℂ) = (finiteSlitCirclePoint i r 0 : OnePoint ℂ)
    congr 1
    simp [finiteSlitCirclePoint, Complex.ofReal_mul, Complex.exp_two_pi_mul_I]

-- The positive quarter-turn lies to the right of the first slit mark.
example :
    finiteSlitCirclePoint 0 (1 / 400) ⟨1 / 4, by norm_num, by norm_num⟩ =
      (-399 / 400 : ℂ) := by
  have harg : (((((⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval) : ℝ) *
      (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  unfold finiteSlitCirclePoint
  rw [harg, Complex.exp_pi_div_two_mul_I]
  apply Complex.ext <;>
    norm_num [AppendixAffineCut.slitPoint, Complex.div_re, Complex.div_im,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

private theorem appendixSlitPoint_ofReal (i : Fin 19) :
    AppendixAffineCut.slitPoint i = (((-1 : ℝ) / ((i.val : ℝ) + 1) : ℝ) : ℂ) := by
  push_cast
  rfl

private theorem appendixSlitRadius_gap (i j : Fin 19) (hji : j ≠ i) :
    (1 / 361 : ℝ) ≤ ‖AppendixAffineCut.slitPoint j - AppendixAffineCut.slitPoint i‖ := by
  have hgap (a b : Fin 19) (hab : a.val < b.val) :
      (1 / 361 : ℝ) ≤ (-1 : ℝ) / (b.val + 1) - (-1 : ℝ) / (a.val + 1) := by
    have ha : 0 < (a.val : ℝ) + 1 := by positivity
    have hb : 0 < (b.val : ℝ) + 1 := by positivity
    have ha19 : (a.val : ℝ) + 1 ≤ 19 := by exact_mod_cast (show a.val + 1 ≤ 19 by omega)
    have hb19 : (b.val : ℝ) + 1 ≤ 19 := by exact_mod_cast (show b.val + 1 ≤ 19 by omega)
    have hstep : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast (show a.val + 1 ≤ b.val by omega)
    rw [div_sub_div _ _ hb.ne' ha.ne']
    apply (div_le_div_iff₀ (by norm_num) (mul_pos hb ha)).2
    have hprod := mul_le_mul hb19 ha19 ha.le (by norm_num : (0 : ℝ) ≤ 19)
    nlinarith
  rw [appendixSlitPoint_ofReal, appendixSlitPoint_ofReal, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne (show j.val ≠ i.val from fun h ↦ hji (Fin.ext h)) with h | h
  · exact (hgap j i h).trans (by
      rw [← neg_sub]
      exact neg_le_abs _)
  · exact (hgap i j h).trans (le_abs_self _)

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

private def appendixSlitChart (i : Fin 19) : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  b4cov_chart0.trans (Homeomorph.addRight (-AppendixAffineCut.slitPoint i)).toOpenPartialHomeomorph

private theorem appendixSlitChart_symm (i : Fin 19) (z : ℂ) :
    (appendixSlitChart i).symm z = ((AppendixAffineCut.slitPoint i + z : ℂ) : OnePoint ℂ) := by
  change b4cov_chart0.symm (z - -AppendixAffineCut.slitPoint i) = _
  rw [b4cov_chart0_symm]
  congr 1
  abel

/-- The finite Appendix A peripheral charts and lassos in the inversion coordinate.
Source: G34 v1.5, Appendix A; `AppendixAffineCut.SlitBasis.lasso`. -/
private def appendixFiniteSlitLasso (i : Fin 19) :
    PeripheralLasso (Set.range AppendixAffineCut.slitBranch) slitOrigin
      (AppendixAffineCut.slitBranch i.succ) := by
  let a := AppendixAffineCut.slitPoint i
  let r : ℝ := 1 / 400
  have hr : 0 < r := by norm_num [r]
  have hmem : (a : OnePoint ℂ) ∈ b4cov_chart0.source := by
    rw [b4cov_chart0_source]
    exact Set.mem_range_self a
  refine {
    chart := appendixSlitChart i
    center_mem := ⟨hmem, Set.mem_univ _⟩
    center_zero := ?_
    holomorphic := ?_
    radius := 1 / 361
    ball_target := ?_
    isolated := ?_
    offset := -(r : ℂ) * Complex.I
    offset_ne := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne')) Complex.I_ne_zero
    offset_lt := ?_
    circleBase := lowerSlitPoint (finiteSlitCirclePoint i r 0)
      (finiteSlitCirclePoint_start_im i r hr)
    stem := lowerSlitStem (finiteSlitCirclePoint i r 0) (finiteSlitCirclePoint_start_im i r hr)
    circle := finiteSlitCircle i r hr (fun j hj ↦
      lt_of_lt_of_le (by norm_num [r]) (appendixSlitRadius_gap i j hj))
    circle_eq := ?_ }
  · change b4cov_chart0 (a : OnePoint ℂ) + -a = 0
    rw [b4cov_chart0_coe, add_neg_cancel]
  · have h := contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) (a : OnePoint ℂ)) hmem
    change ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z ↦ b4cov_chart0 z + -a) (a : OnePoint ℂ)
    exact h.add contMDiffAt_const
  · simp [appendixSlitChart, b4cov_chart0_target]
  · intro z hz hz0
    rw [appendixSlitChart_symm]
    rintro ⟨j, hj⟩
    induction j using Fin.cases with
    | zero => exact OnePoint.coe_ne_infty _ hj.symm
    | succ j =>
      have he : AppendixAffineCut.slitPoint j = a + z := OnePoint.coe_injective hj
      by_cases hji : j = i
      · subst j
        apply hz0
        change a = a + z at he
        linear_combination -he
      · have hgap := appendixSlitRadius_gap i j hji
        rw [he, add_sub_cancel_left] at hgap
        exact (not_lt_of_ge hgap) hz
  · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_I,
      mul_one]
    norm_num [r]
  · intro t
    rw [appendixSlitChart_symm]
    rfl

private def appendixFiniteSlitLoop (i : Fin 19) : Path slitOrigin slitOrigin :=
  (appendixFiniteSlitLasso i).loop

-- At time 9/16 both concatenations enter the positive circle at its quarter-turn.
private theorem appendixFiniteSlitLoop_quarter :
    (appendixFiniteSlitLoop 0 ⟨9 / 16, by norm_num, by norm_num⟩ : OnePoint ℂ) =
      ((-399 / 400 : ℂ) : OnePoint ℂ) := by
  have ht : ¬ (9 / 16 : ℝ) ≤ 1 / 2 := by norm_num
  have ht' : (2 : ℝ) * (9 / 16) - 1 ≤ 1 / 2 := by norm_num
  unfold appendixFiniteSlitLoop PeripheralLasso.loop appendixFiniteSlitLasso
  rw [Path.trans_apply, dite_eq_right ht, Path.trans_apply, dite_eq_left ht']
  change (finiteSlitCirclePoint 0 (1 / 400)
    ⟨2 * (2 * (9 / 16) - 1), by norm_num, by norm_num⟩ : OnePoint ℂ) = _
  have htq : (2 : ℝ) * (2 * (9 / 16) - 1) = 1 / 4 := by norm_num
  have htime : (⟨2 * (2 * (9 / 16) - 1), by norm_num, by norm_num⟩ : unitInterval) =
      ⟨1 / 4, by norm_num, by norm_num⟩ := Subtype.ext htq
  rw [htime]
  apply congrArg OnePoint.some
  have harg : ((((1 / 4 : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  change AppendixAffineCut.slitPoint 0 + Complex.exp
    (((((1 / 4 : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) *
      (-(↑(1 / 400 : ℝ) : ℂ) * Complex.I) = _
  rw [harg, Complex.exp_pi_div_two_mul_I]
  apply Complex.ext <;> norm_num [AppendixAffineCut.slitPoint, Complex.div_re, Complex.div_im,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

private theorem slitBranch_avoids_nonneg_re (z : ℂ) (hz : 0 ≤ z.re) :
    (z : OnePoint ℂ) ∉ Set.range AppendixAffineCut.slitBranch := by
  rintro ⟨j, hj⟩
  induction j using Fin.cases with
  | zero => exact OnePoint.coe_ne_infty _ hj.symm
  | succ j =>
    have he : AppendixAffineCut.slitPoint j = z := OnePoint.coe_injective hj
    rw [← he, appendixSlitPoint_ofReal, Complex.ofReal_re] at hz
    exact (not_lt_of_ge hz) (div_neg_of_neg_of_pos (by norm_num) (by positivity))

private def appendixOuterCirclePoint (t : unitInterval) : ℂ :=
  Complex.exp ((↑(-((t : ℝ) * (2 * Real.pi))) : ℂ) * Complex.I) * 3

private theorem appendixSlitPoint_norm_le_one (j : Fin 19) :
    ‖AppendixAffineCut.slitPoint j‖ ≤ 1 := by
  have hpos : 0 < (j.val : ℝ) + 1 := by positivity
  rw [appendixSlitPoint_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (div_neg_of_neg_of_pos (by norm_num) hpos), neg_div, neg_neg]
  exact (div_le_iff₀ hpos).mpr (by
    rw [one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _))

private theorem appendixOuterCirclePoint_avoids (t : unitInterval) :
    (appendixOuterCirclePoint t : OnePoint ℂ) ∉ Set.range AppendixAffineCut.slitBranch := by
  rintro ⟨j, hj⟩
  induction j using Fin.cases with
  | zero => exact OnePoint.coe_ne_infty _ hj.symm
  | succ j =>
    have he : AppendixAffineCut.slitPoint j = appendixOuterCirclePoint t :=
      OnePoint.coe_injective hj
    have hn : ‖appendixOuterCirclePoint t‖ = 3 := by
      rw [appendixOuterCirclePoint, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      norm_num
    have hbound := appendixSlitPoint_norm_le_one j
    rw [he, hn] at hbound
    norm_num at hbound

private def appendixOuterBase : SlitComplement :=
  ⟨(3 : ℂ), slitBranch_avoids_nonneg_re 3 (by norm_num)⟩

private def appendixOuterStem : Path slitOrigin appendixOuterBase where
  toFun t := ⟨((3 * (t : ℝ) : ℝ) : ℂ), slitBranch_avoids_nonneg_re _
    (by simpa only [Complex.ofReal_re] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) t.2.1)⟩
  continuous_toFun := (OnePoint.continuous_coe.comp (by fun_prop)).subtype_mk _
  source' := Subtype.ext (by
    change (((3 * (0 : ℝ) : ℝ) : ℂ) : OnePoint ℂ) = _
    simp [slitOrigin])
  target' := Subtype.ext (by
    change (((3 * (1 : ℝ) : ℝ) : ℂ) : OnePoint ℂ) = _
    simp [appendixOuterBase])

private def appendixOuterCircle : Path appendixOuterBase appendixOuterBase where
  toFun t := ⟨_, appendixOuterCirclePoint_avoids t⟩
  continuous_toFun := (OnePoint.continuous_coe.comp (by
    unfold appendixOuterCirclePoint
    fun_prop)).subtype_mk _
  source' := Subtype.ext (by
    change (appendixOuterCirclePoint 0 : OnePoint ℂ) = (3 : ℂ)
    simp [appendixOuterCirclePoint])
  target' := Subtype.ext (by
    change (appendixOuterCirclePoint 1 : OnePoint ℂ) = (3 : ℂ)
    simp [appendixOuterCirclePoint, Complex.ofReal_mul, neg_mul, Complex.exp_neg,
      Complex.exp_two_pi_mul_I])

/-- The outer Appendix A lasso uses the positive chart at infinity.
Source: G34 v1.5, Appendix A; `PeripheralLasso` at the outer slit mark. -/
private def appendixOuterLasso :
    PeripheralLasso (Set.range AppendixAffineCut.slitBranch) slitOrigin
      (AppendixAffineCut.slitBranch 0) := by
  have hmem : (OnePoint.infty : OnePoint ℂ) ∈ b4cov_chartInf.source := by
    rw [b4cov_chartInf_source]
    change b4cov_sphInv OnePoint.infty ≠ OnePoint.infty
    rw [b4cov_sphInv_infty]
    exact OnePoint.coe_ne_infty _
  have hthree : (3 : ℂ) ≠ 0 := by norm_num
  refine {
    chart := b4cov_chartInf
    center_mem := hmem
    center_zero := ?_
    holomorphic := ?_
    radius := 1
    ball_target := by simp [b4cov_chartInf, b4cov_chart0_target]
    isolated := ?_
    offset := (3 : ℂ)⁻¹
    offset_ne := inv_ne_zero hthree
    offset_lt := by rw [norm_inv]; norm_num
    circleBase := appendixOuterBase
    stem := appendixOuterStem
    circle := appendixOuterCircle
    circle_eq := ?_ }
  · change b4cov_chartInf OnePoint.infty = 0
    rw [b4cov_chartInf_apply, b4cov_sphInv_infty, b4cov_chart0_coe]
  · change ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω b4cov_chartInf OnePoint.infty
    exact contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω)
        (OnePoint.infty : OnePoint ℂ)) hmem
  · intro z hz hz0
    rw [b4cov_chartInf_symm, b4cov_sphInv_coe hz0]
    rintro ⟨j, hj⟩
    induction j using Fin.cases with
    | zero => exact OnePoint.coe_ne_infty _ hj.symm
    | succ j =>
      have he : AppendixAffineCut.slitPoint j = z⁻¹ := OnePoint.coe_injective hj
      have hb := appendixSlitPoint_norm_le_one j
      rw [he, norm_inv] at hb
      exact (not_le_of_gt ((one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr hz)) hb
  · intro t
    let u : ℂ := ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
    rw [b4cov_chartInf_symm,
      b4cov_sphInv_coe (mul_ne_zero (Complex.exp_ne_zero u) (inv_ne_zero hthree))]
    apply congrArg OnePoint.some
    change appendixOuterCirclePoint t = (Complex.exp u * (3 : ℂ)⁻¹)⁻¹
    unfold appendixOuterCirclePoint
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, mul_inv_rev, inv_inv]
    exact mul_comm _ _

private def appendixOuterLoop : Path slitOrigin slitOrigin :=
  appendixOuterLasso.loop

-- The stem lies on the positive real axis.
example :
    (appendixOuterLoop ⟨1 / 4, by norm_num, by norm_num⟩ : OnePoint ℂ) =
      ((3 / 2 : ℂ) : OnePoint ℂ) := by
  unfold appendixOuterLoop PeripheralLasso.loop appendixOuterLasso
  rw [Path.trans_apply, dite_eq_left (by norm_num)]
  apply congrArg OnePoint.some
  change (↑(3 * (2 * (1 / 4 : ℝ))) : ℂ) = _
  norm_num

-- The outer circle visits the lower half-plane first.
example :
    (appendixOuterCircle ⟨1 / 4, by norm_num, by norm_num⟩ : OnePoint ℂ) =
      ((-3 * Complex.I : ℂ) : OnePoint ℂ) := by
  apply congrArg OnePoint.some
  have harg : (↑(-((1 / 4 : ℝ) * (2 * Real.pi))) : ℂ) * Complex.I =
      -(Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  unfold appendixOuterCirclePoint
  rw [harg, Complex.exp_neg_pi_div_two_mul_I]
  ring

private def appendixSlitLoop (j : Fin 20) : Path slitOrigin slitOrigin :=
  Fin.cases appendixOuterLoop appendixFiniteSlitLoop j

private theorem appendixCoordinate_infty :
    MarkedCoverSlitPresentation.referenceCoordinate.e appendixInfinity = slitOrigin := by
  apply Subtype.ext
  exact MarkedCoverSlitPresentation.referenceCoordinate.hzero

private def appendixSourceLoop (j : Fin 20) : Path appendixInfinity appendixInfinity :=
  let e := MarkedCoverSlitPresentation.referenceCoordinate.e
  let h : appendixInfinity = e.symm slitOrigin :=
    (e.eq_symm_apply).2 appendixCoordinate_infty
  ((appendixSlitLoop j.rev).map e.symm.continuous).cast h h

private def poweredReferenceAppendixPath (j : Fin 20) : Path yref yref :=
  ((appendixSourceLoop j).map poweredReferencePuncturedChart.continuous).cast
    poweredReferencePuncturedChart_infty.symm poweredReferencePuncturedChart_infty.symm

private def poweredReferenceAppendixTuple : Fin 20 → Fibre :=
  fun j ↦ FundamentalGroup.fromPath ⟦poweredReferenceAppendixPath j⟧

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlits

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks

local notation "Fibre" =>
  FundamentalGroup (GaloisCurveCover.puncturedBase (centreCover referenceParameter))
    (centreInfinity referenceParameter)

/-- The explicit basepoint in the Appendix A inversion coordinate.
Source: G34 v1.5, Appendix A, inversion at the last affine mark. -/
public def appendixSlitOrigin : ↥(Set.range AppendixAffineCut.slitBranch)ᶜ :=
  MarkedFullBaseTransportedSlits.slitOrigin

example : (appendixSlitOrigin : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := rfl

/-- The actual outer and finite lassos, in slit order.
Source: G34 v1.5, Appendix A, positive peripheral circles in the slit coordinate. -/
public def appendixSlitClasses :
    Fin 20 → FundamentalGroup ↥(Set.range AppendixAffineCut.slitBranch)ᶜ appendixSlitOrigin :=
  fun j ↦ FundamentalGroup.fromPath ⟦MarkedFullBaseTransportedSlits.appendixSlitLoop j⟧

example : appendixSlitClasses 0 =
    FundamentalGroup.fromPath ⟦MarkedFullBaseTransportedSlits.appendixOuterLasso.loop⟧ := rfl

/-- The actual lasso classes mapped to the powered fibre, in affine label order.
Source: G34 v1.5, Appendix A, reversal of slit labels and transport through the real chart. -/
public def poweredAppendixClasses : Fin 20 → Fibre :=
  MarkedFullBaseTransportedSlits.poweredReferenceAppendixTuple

example : poweredAppendixClasses 18 =
    FundamentalGroup.fromPath ⟦MarkedFullBaseTransportedSlits.poweredReferenceAppendixPath 18⟧ :=
  rfl

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlits

-- Pull the actual transported lasso at affine label 18 back to the slit coordinate.
example :
    (MarkedCoverSlitPresentation.referenceCoordinate.e
      (poweredReferencePuncturedChart.symm
        (poweredReferenceAppendixPath 18 ⟨9 / 16, by norm_num, by norm_num⟩)) : OnePoint ℂ) =
      ((-399 / 400 : ℂ) : OnePoint ℂ) := by
  unfold poweredReferenceAppendixPath appendixSourceLoop
  dsimp only
  rw [Path.cast_coe, Path.map_coe, Function.comp_apply, Homeomorph.symm_apply_apply,
    Path.cast_coe, Path.map_coe, Function.comp_apply, Homeomorph.apply_symm_apply]
  rw [show (18 : Fin 20).rev = (0 : Fin 19).succ by decide]
  exact appendixFiniteSlitLoop_quarter

-- Specialize the branch track to the powers at the base of parameterMeridian.
example (k : Fin 17) (u : ℂ) (j : Fin 20) :
    let q := fun i : Fin 17 ↦
      ((markedRootPlumbingRadius : ℂ) * referenceParameter.val i) ^ markedRootPlumbingExponent i
    let chain := MarkedPlumbingAtlasDefs.plumbingChain j
    let c := MarkedPlumbingAtlasDefs.plumbingPosition q
      (MarkedPlumbingAtlasDefs.plumbingCenter k) (chain.takeWhile (· != k))
    MarkedPlumbingAtlasDefs.plumbingPosition (Function.update q k (q k * u)) j.val chain =
      if k ∈ chain then c + u * (MarkedFullBaseChart.position referenceParameter j - c)
      else MarkedFullBaseChart.position referenceParameter j :=
  powered_coordinate_branch_track _ k u j

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlits
