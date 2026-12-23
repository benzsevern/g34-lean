module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianBranchTrack
public import Mathlib.GroupTheory.Subgroup.Center
import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianIntervalWord
import HodgeLean.Foundations.Program.RiemannRochProofs.Part05Part2
import HodgeLean.Foundations.Program.ComponentTransportNormalizedPathAffine
import all HodgeLean.Foundations.Program.G34Native.RiemannAppendixAffineCutProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedCoverSlitPresentation
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsDefs
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlitsChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseReferenceMonodromyExactness

public section

noncomputable section

open Topology HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre referenceParameter
  referenceConfiguration)
open HodgeLean.Foundations.Program.G34Native.MarkedFullBaseDescent (Configuration infinitySection parameterMeridian)

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlits

local notation "Dref" => centreCover referenceParameter
local notation "yref" => centreInfinity referenceParameter
local notation "Fibre" =>
  FundamentalGroup (GaloisCurveCover.puncturedBase (centreCover referenceParameter)) yref
local notation "Total" => FundamentalGroup Configuration referenceConfiguration
local notation "centreMap" => (FundamentalGroup.map (includeCentre referenceParameter) yref :
  Fibre →* Total)

local infixl:70 " *ₜ " => @Mul.mul Total _

-- The endpoint supplies the direct word on the explicit tuple.
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses) in
open MarkedFullBaseMeridianMotion (reference_meridian_sweep_on_appendix_class
  powered_meridian_endpoint_interval_word) in
example (k : Fin 17) (j : Fin 20) :
    let s : Total := FundamentalGroup.fromPath ⟦parameterMeridian k⟧
    let w := poweredSlitConjugator poweredAppendixClasses k j
    s *ₜ centreMap (poweredAppendixClasses j) *ₜ s⁻¹ =
      centreMap (w * poweredAppendixClasses j * w⁻¹) := by
  exact (reference_meridian_sweep_on_appendix_class k j).trans
    (congrArg centreMap (powered_meridian_endpoint_interval_word k j))

-- One simultaneous change of basis gives the correction required by the descent.
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses) in
open MarkedFullBaseMeridianMotion (reference_meridian_sweep_on_appendix_class
  powered_meridian_endpoint_interval_word) in
open MarkedFullBaseReferenceMonodromy (referenceFibre_range_eq_ker
  referenceParameterProjection) in
set_option maxHeartbeats 400000 in
private theorem comparison_of_common_conjugator (γ : Fin 20 → Fibre) (k : Fin 17)
    (h : ∃ d : Fibre, ∀ j, γ j = d * poweredAppendixClasses j * d⁻¹) :
    let s : Total := FundamentalGroup.fromPath ⟦parameterMeridian k⟧
    ∃ c : Fibre, ∀ j : Fin 20,
      let w := c * poweredSlitConjugator γ k j
      s *ₜ centreMap (γ j) *ₜ s⁻¹ = centreMap (w * γ j * w⁻¹) := by
  obtain ⟨d, hd⟩ := h
  let s : Total := FundamentalGroup.fromPath ⟦parameterMeridian k⟧
  change ∃ c : Fibre, ∀ j : Fin 20, _
  have hnormal : (centreMap).range.Normal := by
    rw [referenceFibre_range_eq_ker]
    exact (FundamentalGroup.map referenceParameterProjection referenceConfiguration).normal_ker
  obtain ⟨a, ha⟩ := hnormal.conj_mem (centreMap d) ⟨d, rfl⟩ s
  let F : Fibre →* Fibre := (MulAut.conj d).toMonoidHom
  have htuple : γ = F ∘ poweredAppendixClasses := funext hd
  have hword (j : Fin 20) :
      poweredSlitConjugator γ k j = F (poweredSlitConjugator poweredAppendixClasses k j) := by
    rw [htuple]
    unfold poweredSlitConjugator peripheralIntervalProduct
    dsimp only
    split <;> simp only [*, List.map_map, map_inv, map_pow,
      map_list_prod, map_one]
  refine ⟨a * d⁻¹, ?_⟩
  intro j
  let p := poweredSlitConjugator poweredAppendixClasses k j
  have he :
      s *ₜ centreMap (poweredAppendixClasses j) *ₜ s⁻¹ =
        centreMap (p * poweredAppendixClasses j * p⁻¹) :=
    (reference_meridian_sweep_on_appendix_class k j).trans
      (congrArg centreMap (powered_meridian_endpoint_interval_word k j))
  change s *ₜ centreMap (γ j) *ₜ s⁻¹ =
    centreMap (((a * d⁻¹) * poweredSlitConjugator γ k j) * γ j *
      ((a * d⁻¹) * poweredSlitConjugator γ k j)⁻¹)
  rw [hword j, hd j]
  change s *ₜ centreMap (d * poweredAppendixClasses j * d⁻¹) *ₜ s⁻¹ =
    centreMap (((a * d⁻¹) * (d * p * d⁻¹)) * (d * poweredAppendixClasses j * d⁻¹) *
      ((a * d⁻¹) * (d * p * d⁻¹))⁻¹)
  have map_conjugate {A B : Type} [Group A] [Group B] (f : A →* B) (x y : A) :
      f (x * y * x⁻¹) = f x * f y * (f x)⁻¹ := by
    simp only [map_mul, map_inv]
  have conjugate_three (x y : Total) :
      s *ₜ (x *ₜ y *ₜ x⁻¹) *ₜ s⁻¹ =
        (s *ₜ x *ₜ s⁻¹) *ₜ (s *ₜ y *ₜ s⁻¹) *ₜ (s *ₜ x *ₜ s⁻¹)⁻¹ :=
    map_conjugate (MulAut.conj s).toMonoidHom x y
  have fibre_word (x : Fibre) :
      a * (p * x * p⁻¹) * a⁻¹ =
        (a * d⁻¹ * (d * p * d⁻¹)) * (d * x * d⁻¹) *
          (a * d⁻¹ * (d * p * d⁻¹))⁻¹ := by
    group
  let x := poweredAppendixClasses j
  have hmap :
      s *ₜ centreMap (d * x * d⁻¹) *ₜ s⁻¹ =
        s *ₜ (centreMap d *ₜ centreMap x *ₜ (centreMap d)⁻¹) *ₜ s⁻¹ :=
    congrArg (fun t : Total => s *ₜ t *ₜ s⁻¹) (map_conjugate centreMap d x)
  have hreplace :
      (s *ₜ centreMap d *ₜ s⁻¹) *ₜ (s *ₜ centreMap x *ₜ s⁻¹) *ₜ
          (s *ₜ centreMap d *ₜ s⁻¹)⁻¹ =
        centreMap a *ₜ centreMap (p * x * p⁻¹) *ₜ (centreMap a)⁻¹ :=
    congrArg₂ (fun u v : Total => u *ₜ v *ₜ u⁻¹) ha.symm he
  have hcollect :
      centreMap a *ₜ centreMap (p * x * p⁻¹) *ₜ (centreMap a)⁻¹ =
        centreMap (a * (p * x * p⁻¹) * a⁻¹) :=
    (map_conjugate centreMap a (p * x * p⁻¹)).symm
  exact hmap.trans ((conjugate_three (centreMap d) (centreMap x)).trans
    (hreplace.trans (hcollect.trans (congrArg centreMap (fibre_word x)))))

open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses) in
example (γ : Fin 20 → Fibre) (k : Fin 17)
    (h : ∃ d : Fibre, ∀ j, γ j = d * poweredAppendixClasses j * d⁻¹) :
    let s : Total := FundamentalGroup.fromPath ⟦parameterMeridian k⟧
    ∃ c : Fibre, ∀ j : Fin 20,
      let w := c * poweredSlitConjugator γ k j
      s *ₜ centreMap (γ j) *ₜ s⁻¹ = centreMap (w * γ j * w⁻¹) :=
  comparison_of_common_conjugator γ k h

set_option quotPrecheck false in
local notation "SourceBase" => ↥(Set.range AppendixAffineCut.affineBranch)ᶜ

open AppendixAffineCut in
set_option maxHeartbeats 400000 in
private theorem explicit_outer_class_eq
    (L : PeripheralLasso (Set.range slitBranch) slitOrigin (slitBranch 0))
    (hstem : ∀ t, (L.stem t : OnePoint ℂ) ∈ upperSlitComplement (Set.range slitPoint))
    (R : ℝ) (hR : ∀ j, ‖slitPoint j‖ < R)
    (hcircle : ∀ t, (L.circle t : OnePoint ℂ) =
      ((Complex.exp (((-((t : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) *
        (R : ℂ) : ℂ) : OnePoint ℂ)) :
    FundamentalGroup.fromPath ⟦L.loop⟧ = FundamentalGroup.fromPath ⟦appendixOuterLoop⟧ := by
  obtain ⟨e, he⟩ := exists_slit_plane_chart
  let k := L.stem.map e.symm.continuous
  let k' := appendixOuterStem.map e.symm.continuous
  let c := L.circle.map e.symm.continuous
  let c' := appendixOuterCircle.map e.symm.continuous
  let r (s : unitInterval) := (1 - (s : ℝ)) * R + (s : ℝ) * 3
  let phase (t : unitInterval) := Complex.exp
    (((-((t : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I)
  have hphase₀ : phase 0 = 1 := by
    simp only [phase, Set.Icc.coe_zero, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero]
  have hphase₁ : phase 1 = 1 := by
    have he : (((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        -(2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    change Complex.exp (((-(1 * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) = 1
    rw [one_mul, he, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  let F : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun q ↦ phase q.2 * (r q.1 : ℂ), by unfold phase r; fun_prop⟩
  have hnorm (s : unitInterval) (j : Fin 19) : ‖slitPoint j‖ < r s := by
    have ht := s.property
    have h₁ := hR j
    have h₂ : ‖slitPoint j‖ < 3 := (appendixSlitPoint_norm_le_one j).trans_lt (by norm_num)
    dsimp only [r]
    by_cases hs : (s : ℝ) = 0
    · rw [hs, sub_zero, one_mul, zero_mul, add_zero]
      exact h₁
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h₁.le),
        mul_pos (lt_of_le_of_ne ht.1 (Ne.symm hs)) (sub_pos.mpr h₂)]
  have hpos (s : unitInterval) : 0 < r s := (norm_nonneg _).trans_lt (hnorm s 0)
  have hav (q : unitInterval × unitInterval) : F q ∉ Set.range slitPoint := by
    rintro ⟨j, hj⟩
    have h := hnorm q.1 j
    rw [hj] at h
    change ‖phase q.2 * (r q.1 : ℂ)‖ < r q.1 at h
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hpos q.1)] at h
    exact (lt_irrefl _) h
  have hk (t : unitInterval) : k t ∈ slitStemRegion := by
    obtain ⟨z, hz, h⟩ := hstem t
    have heq : (k t : ℂ) = z := slit_plane_chart_symm_coe e he _ _ hz
    change ∀ b ∈ Set.range slitPoint, (k t : ℂ).re = b.re → (k t : ℂ).im < b.im
    rw [heq]
    exact h
  have hnonneg (z : SlitPlane) (hz : 0 ≤ (z : ℂ).re) : z ∈ slitStemRegion := by
    rintro b ⟨j, rfl⟩ hj
    have hneg : (slitPoint j).re < 0 := by
      rw [MarkedCoverSlitPresentation.slitPoint_re]
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
    exact (hneg.not_ge (hj ▸ hz)).elim
  have hk' (t : unitInterval) : k' t ∈ slitStemRegion := by
    apply hnonneg
    rw [show (k' t : ℂ) = ((3 * (t : ℝ) : ℝ) : ℂ) from
      slit_plane_chart_symm_coe e he _ _ rfl, Complex.ofReal_re]
    exact mul_nonneg (by norm_num) t.2.1
  have hm := plane_circle_family_based_homotopic k k' c c' F hav
    (fun t ↦ by
      change phase 1 * (r t : ℂ) = phase 0 * (r t : ℂ)
      rw [hphase₁, hphase₀])
    (fun t ↦ by
      change phase t * (r 0 : ℂ) = (c t : ℂ)
      have h₀ : r 0 = R := by simp only [r, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      rw [h₀]
      exact (slit_plane_chart_symm_coe e he _ _ (hcircle t)).symm)
    (fun t ↦ by
      change phase t * (r 1 : ℂ) = (c' t : ℂ)
      have h₁ : r 1 = 3 := by simp only [r, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
      rw [h₁]
      exact (slit_plane_chart_symm_coe e he _ _ rfl).symm)
    hk hk' (fun t ↦ by
      apply hnonneg
      change 0 ≤ (phase 0 * (r t : ℂ)).re
      rw [hphase₀, one_mul, Complex.ofReal_re]
      exact (hpos t).le)
  have hloop (U : PeripheralLasso (Set.range slitBranch) slitOrigin (slitBranch 0)) :
      (U.loop.map e.symm.continuous) =
        (U.stem.map e.symm.continuous).trans
          ((U.circle.map e.symm.continuous).trans (U.stem.map e.symm.continuous).symm) := by
    simp only [PeripheralLasso.loop, Path.map_trans, Path.map_symm]
  change ((L.stem.map e.symm.continuous).trans
    ((L.circle.map e.symm.continuous).trans (L.stem.map e.symm.continuous).symm)).Homotopic
      ((appendixOuterLasso.stem.map e.symm.continuous).trans
        ((appendixOuterLasso.circle.map e.symm.continuous).trans
          (appendixOuterLasso.stem.map e.symm.continuous).symm)) at hm
  rw [← hloop L, ← hloop appendixOuterLasso] at hm
  obtain ⟨G, hG⟩ := RiemannRochTop_homeomorph_pi1_map e.symm slitOrigin
  apply G.injective
  change G (FundamentalGroup.fromPath ⟦L.loop⟧) =
    G (FundamentalGroup.fromPath ⟦appendixOuterLasso.loop⟧)
  rw [hG, hG]
  exact congrArg FundamentalGroup.fromPath (Quotient.sound hm)

open AppendixAffineCut in
set_option maxHeartbeats 400000 in
/-- Compare the source marking with the explicit lassos through the fixed powered chart.
Source: G34 v1.5, Appendix A; inversion and the ordered peripheral relation. -/
private theorem appendix_source_classes_compare
    (y : SourceBase) (δ : Fin 20 → FundamentalGroup SourceBase y)
    (hδ : MarkedCoverSlitPresentation.ReferenceSlits
      (Set.range AppendixAffineCut.affineBranch) y (fun j ↦ δ j.rev)) :
    ∃ hy : poweredReferencePuncturedChart y = yref, ∀ j,
      FundamentalGroup.mapOfEq
        ⟨poweredReferencePuncturedChart, poweredReferencePuncturedChart.continuous⟩ hy
        (δ j) = MarkedFullBaseTransportedSlitsChecks.poweredAppendixClasses j := by
  obtain ⟨hb, hδ⟩ := hδ
  have hb₀ : hb = rfl := Subsingleton.elim _ _
  cases hb₀
  change MarkedCoverSlitPresentation.OnAffineBase y (fun j ↦ δ j.rev) at hδ
  obtain ⟨C, hy, S, G, hG, hγ, L, hL, hk, R, _, hR, hc⟩ := hδ
  subst y
  have hC := AppendixAffineCut.coordinate_eq_of_inversion C
    MarkedCoverSlitPresentation.referenceCoordinate
  subst C
  let C := MarkedCoverSlitPresentation.referenceCoordinate
  let classes := MarkedFullBaseTransportedSlitsChecks.appendixSlitClasses
  let γ (j : Fin 20) : FundamentalGroup _ (C.e C.o) :=
    Fin.cases (((List.ofFn fun i : Fin 19 ↦ classes i.succ).prod)⁻¹)
      (fun i ↦ classes i.succ) j
  let T : AppendixAffineCut.SlitBasis C := {
    gamma := γ
    relation := by
      rw [List.ofFn_succ, List.prod_cons]
      change ((List.ofFn fun i : Fin 19 ↦ classes i.succ).prod)⁻¹ *
        (List.ofFn fun i : Fin 19 ↦ classes i.succ).prod = 1
      exact inv_mul_cancel _
    lasso := appendixFiniteSlitLasso
    represents := fun _ ↦ rfl
    stem := by
      intro i t
      let z := finiteSlitCirclePoint i (1 / 400) 0
      refine ⟨(t : ℝ) • z, rfl, ?_⟩
      intro j hre
      have ht : 0 < (t : ℝ) := by
        rcases eq_or_lt_of_le t.2.1 with h | h
        · rw [← h, zero_smul, Complex.zero_re,
            MarkedCoverSlitPresentation.slitPoint_re] at hre
          exact ((div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0)
            (by positivity : 0 < (j.val : ℝ) + 1)).ne hre.symm).elim
        · exact h
      rw [Complex.smul_im]
      exact mul_neg_of_pos_of_neg ht (finiteSlitCirclePoint_start_im i _ (by norm_num))
    circle := by
      intro i
      refine ⟨-(↑(1 / 400 : ℝ) : ℂ) * Complex.I, ?_, ?_, fun _ ↦ rfl⟩
      · exact mul_ne_zero (neg_ne_zero.mpr (by norm_num)) Complex.I_ne_zero
      · intro j hj
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 400), Complex.norm_I, mul_one]
        exact (show (1 / 400 : ℝ) < 1 / 361 by norm_num).trans_le
          (by simpa only [appendixSlitPoint_ofReal, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re] using
              appendixSlitRadius_gap i j hj) }
  have hS (j : Fin 20) : S.gamma j = classes j := by
    refine Fin.cases ?_ (AppendixAffineCut.slitBasis_finite_class_eq S T) j
    exact hL.symm.trans (explicit_outer_class_eq L hk R hR hc)
  let f : C(SourceBase, (Dref).puncturedBase) :=
    ⟨poweredReferencePuncturedChart, poweredReferencePuncturedChart.continuous⟩
  have hy : f C.o = yref := poweredReferencePuncturedChart_infty
  refine ⟨hy, fun j ↦ ?_⟩
  let p : Path C.o C.o := appendixSourceLoop j
  have hclass : δ j = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := by
    apply G.injective
    have hh : G (δ j) = classes j.rev := by
      simpa only [Fin.rev_rev] using (hγ j.rev).trans (hS j.rev)
    refine hh.trans (?_ : classes j.rev = G _)
    refine Eq.trans ?_ (hG p).symm
    change FundamentalGroup.fromPath ⟦appendixSlitLoop j.rev⟧ =
      FundamentalGroup.fromPath ⟦p.map C.e.continuous⟧
    apply congrArg FundamentalGroup.fromPath
    congr 1
    apply Path.ext
    funext t
    exact (C.e.apply_symm_apply (appendixSlitLoop j.rev t)).symm
  change FundamentalGroup.mapOfEq f hy (δ j) =
    MarkedFullBaseTransportedSlitsChecks.poweredAppendixClasses j
  refine (congrArg (FundamentalGroup.mapOfEq f hy) hclass).trans ?_
  exact FundamentalGroup.mapOfEq_apply f hy _

#print axioms appendix_source_classes_compare

set_option maxHeartbeats 400000 in
/-- Horizontal charts with the same marked images induce the fixed based map.
Source: G34 v1.5, Appendix A; interpolation of increasing real coordinates. -/
private theorem appendix_horizontal_chart_map_eq
    (f : ℝ ≃ₜ ℝ) (E : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (e : SourceBase ≃ₜ (Dref).puncturedBase)
    (y : SourceBase) (hy : e y = yref)
    (hy' : poweredReferencePuncturedChart y = yref)
    (hf : StrictMono f) (hinfty : E OnePoint.infty = OnePoint.infty)
    (hform : ∀ z : ℂ, E (z : OnePoint ℂ) = ((⟨f z.re, z.im⟩ : ℂ) : OnePoint ℂ))
    (hbranch : ∀ j, E (AppendixAffineCut.affineBranch j) = (Dref).branch j)
    (hrestrict : ∀ p : SourceBase, (e p : OnePoint ℂ) = E p) :
    FundamentalGroup.mapOfEq ⟨e, e.continuous⟩ hy =
      FundamentalGroup.mapOfEq
        ⟨poweredReferencePuncturedChart, poweredReferencePuncturedChart.continuous⟩ hy' := by
  have hy₀ : y = appendixInfinity := e.injective (hy.trans (by
    symm
    apply Subtype.ext
    exact (hrestrict appendixInfinity).trans hinfty))
  subst y
  let g := poweredReferenceRealChart
  have hg : StrictMono g := (integerKnotChart poweredReferenceKnot 19 poweredReferenceKnot_step).property.1
  let r (t : unitInterval) (x : ℝ) := (1 - (t : ℝ)) * f x + (t : ℝ) * g x
  let F (t : unitInterval) (z : ℂ) : ℂ := ⟨r t z.re, z.im⟩
  let H₀ (v : unitInterval × OnePoint ℂ) := OnePoint.map (F v.1) v.2
  have hr (t : unitInterval) : StrictMono (r t) := by
    intro x y hxy
    have h₁ := hf hxy
    have h₂ := hg hxy
    have ht := t.property
    dsimp only [r]
    by_cases h : (t : ℝ) = 0
    · rw [h, sub_zero, one_mul, zero_mul, add_zero, one_mul, zero_mul, add_zero]
      exact h₁
    · exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr ht.2))
        (mul_lt_mul_of_pos_left h₂ (lt_of_le_of_ne ht.1 (Ne.symm h)))
  have hF : Continuous H₀ := by
    apply rtc_uniform_proper_lift F
    · change Continuous (fun q : unitInterval × ℂ ↦
        (⟨(1 - (q.1 : ℝ)) * f q.2.re + (q.1 : ℝ) * g q.2.re, q.2.im⟩ : ℂ))
      have hf' : Continuous f := f.continuous
      have hg' : Continuous g := g.continuous
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (by fun_prop) (Complex.continuous_im.comp continuous_snd))
    · intro R
      let B := max R 0 + 1
      let M := B + |f.symm B| + |f.symm (-B)| + |g.symm B| + |g.symm (-B)|
      have hB : R < B := (le_max_left R 0).trans_lt (lt_add_of_pos_right _ zero_lt_one)
      have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
      have hMB : B ≤ M := by
        dsimp only [M]
        linarith [abs_nonneg (f.symm B), abs_nonneg (f.symm (-B)),
          abs_nonneg (g.symm B), abs_nonneg (g.symm (-B))]
      have hfB : B ≤ f M := by
        calc
          B = f (f.symm B) := (f.apply_symm_apply B).symm
          _ ≤ f M := hf.monotone (by
            dsimp only [M]
            linarith [le_abs_self (f.symm B), abs_nonneg (f.symm (-B)),
              abs_nonneg (g.symm B), abs_nonneg (g.symm (-B))])
      have hfnB : f (-M) ≤ -B := by
        calc
          f (-M) ≤ f (f.symm (-B)) := hf.monotone (by
            dsimp only [M]
            linarith [abs_nonneg (f.symm B), neg_le_abs (f.symm (-B)),
              abs_nonneg (g.symm B), abs_nonneg (g.symm (-B))])
          _ = -B := f.apply_symm_apply _
      have hgB : B ≤ g M := by
        calc
          B = g (g.symm B) := (g.apply_symm_apply B).symm
          _ ≤ g M := hg.monotone (by
            dsimp only [M]
            linarith [abs_nonneg (f.symm B), abs_nonneg (f.symm (-B)),
              le_abs_self (g.symm B), abs_nonneg (g.symm (-B))])
      have hgnB : g (-M) ≤ -B := by
        calc
          g (-M) ≤ g (g.symm (-B)) := hg.monotone (by
            dsimp only [M]
            linarith [abs_nonneg (f.symm B), abs_nonneg (f.symm (-B)),
              abs_nonneg (g.symm B), neg_le_abs (g.symm (-B))])
          _ = -B := g.apply_symm_apply _
      refine ⟨M + M, fun t z hz ↦ ?_⟩
      have ht := t.property
      by_cases hi : B ≤ |z.im|
      · exact hB.trans_le (hi.trans (Complex.abs_im_le_norm (F t z)))
      · have hreal : M ≤ |z.re| := by
          have hh := calc
            ‖z‖ = ‖((z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I‖ := by
              rw [Complex.re_add_im]
            _ ≤ |z.re| + |z.im| := by
              simpa only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I,
                mul_one] using norm_add_le ((z.re : ℝ) : ℂ) ((z.im : ℂ) * Complex.I)
          linarith [lt_of_not_ge hi]
        have habs := Complex.abs_re_le_norm (F t z)
        change |r t z.re| ≤ ‖F t z‖ at habs
        apply hB.trans_le
        apply le_trans _ habs
        rcases le_total 0 z.re with hpos | hneg
        · rw [abs_of_nonneg hpos] at hreal
          have h₁ := hfB.trans (hf.monotone hreal)
          have h₂ := hgB.trans (hg.monotone hreal)
          exact (show B ≤ r t z.re by
            dsimp only [r]
            nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h₁),
              mul_nonneg ht.1 (sub_nonneg.mpr h₂)]).trans (le_abs_self _)
        · rw [abs_of_nonpos hneg] at hreal
          have hl : z.re ≤ -M := by linarith
          have h₁ := (hf.monotone hl).trans hfnB
          have h₂ := (hg.monotone hl).trans hgnB
          exact (show B ≤ -r t z.re by
            dsimp only [r]
            nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h₁),
              mul_nonneg ht.1 (sub_nonneg.mpr h₂)]).trans (neg_le_abs _)
  have hk (j : Fin 20) : f j.val = g j.val := by
    have h := (hform (j.val : ℂ)).symm.trans
      ((hbranch j).trans (poweredReferenceSphereChart_branch j).symm)
    change ((⟨f (j.val : ℂ).re, (j.val : ℂ).im⟩ : ℂ) : OnePoint ℂ) =
      ((⟨g (j.val : ℂ).re, (j.val : ℂ).im⟩ : ℂ) : OnePoint ℂ) at h
    simpa only [Complex.natCast_re] using congrArg Complex.re (OnePoint.coe_injective h)
  have hmark (t : unitInterval) (j : Fin 20) :
      H₀ (t, AppendixAffineCut.affineBranch j) = (Dref).branch j := by
    rw [← poweredReferenceSphereChart_branch]
    change ((F t (j.val : ℂ) : ℂ) : OnePoint ℂ) =
      ((⟨g (j.val : ℂ).re, (j.val : ℂ).im⟩ : ℂ) : OnePoint ℂ)
    apply congrArg OnePoint.some
    apply Complex.ext
    · change r t (j.val : ℂ).re = g (j.val : ℂ).re
      simp only [Complex.natCast_re, r]
      rw [hk j]
      ring
    · rfl
  have hav (v : unitInterval × SourceBase) : H₀ (v.1, v.2.val) ∉ Set.range (Dref).branch := by
    rintro ⟨j, hj⟩
    apply v.2.property
    refine ⟨j, ?_⟩
    have he := (hmark v.1 j).trans hj
    cases hv : v.2.val using OnePoint.rec with
    | infty =>
      rw [hv] at he
      exact (OnePoint.coe_ne_infty _ he).elim
    | coe z =>
      rw [hv] at he
      have hz : F v.1 (j.val : ℂ) = F v.1 z := OnePoint.coe_injective he
      apply congrArg OnePoint.some
      have him := congrArg Complex.im hz
      exact Complex.ext ((hr v.1).injective (congrArg Complex.re hz)) him
  let a : C(SourceBase, (Dref).puncturedBase) := ⟨e, e.continuous⟩
  let b : C(SourceBase, (Dref).puncturedBase) :=
    ⟨poweredReferencePuncturedChart, poweredReferencePuncturedChart.continuous⟩
  let H : a.Homotopy b :=
    { toFun := fun v ↦ ⟨H₀ (v.1, v.2.val), hav v⟩
      continuous_toFun := (hF.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun p ↦ Subtype.ext (by
        change H₀ (0, p.val) = (e p : OnePoint ℂ)
        rw [hrestrict]
        cases hp : p.val using OnePoint.rec with
        | infty =>
          change OnePoint.infty = E OnePoint.infty
          exact hinfty.symm
        | coe z =>
          rw [hform]
          apply congrArg OnePoint.some
          apply Complex.ext
          · change r 0 z.re = f z.re
            simp only [r, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
          · rfl)
      map_one_left := fun p ↦ Subtype.ext (by
        change H₀ (1, p.val) = poweredReferenceSphereChart p.val
        cases hp : p.val using OnePoint.rec with
        | infty => rfl
        | coe z =>
          apply congrArg OnePoint.some
          apply Complex.ext
          · change r 1 z.re = g z.re
            simp only [r, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
          · rfl) }
  ext1 x
  obtain ⟨p, hp⟩ := Quotient.exists_rep x.toPath
  have hx : FundamentalGroup.fromPath ⟦p⟧ = x := congrArg FundamentalGroup.fromPath hp
  change FundamentalGroup.mapOfEq a hy x = FundamentalGroup.mapOfEq b hy' x
  rw [← hx, FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
  let p₀ := (p.map a.continuous).cast hy.symm hy.symm
  let p₁ := (p.map b.continuous).cast hy'.symm hy'.symm
  change FundamentalGroup.fromPath ⟦p₀⟧ = FundamentalGroup.fromPath ⟦p₁⟧
  have hleft : ((p.map a.continuous).trans (H.evalAt appendixInfinity)).cast
      hy.symm hy'.symm = p₀.trans (Path.refl yref) := by ext t; rfl
  have hright : ((H.evalAt appendixInfinity).trans (p.map b.continuous)).cast
      hy.symm hy'.symm = (Path.refl yref).trans p₁ := by ext t; rfl
  have hs := (Path.Homotopic.map_trans_evalAt H p).pathCast hy.symm hy'.symm
  rw [hleft, hright] at hs
  exact congrArg FundamentalGroup.fromPath (Quotient.sound
    ((Path.Homotopic.symm ⟨Path.Homotopy.transRefl p₀⟩).trans
      (hs.trans ⟨Path.Homotopy.reflTrans p₁⟩)))

#print axioms appendix_horizontal_chart_map_eq

set_option maxHeartbeats 400000 in
theorem transported_appendix_meridian_aux
    (γ : Fin 20 → Fibre) (hslits : IsTransportedAppendixBasis γ)
    (k : Fin 17) :
    let s : Total := FundamentalGroup.fromPath ⟦parameterMeridian k⟧
    ∃ c : Fibre, ∀ j : Fin 20,
      let w := c * poweredSlitConjugator γ k j
      s *ₜ centreMap (γ j) *ₜ s⁻¹ = centreMap (w * γ j * w⁻¹) := by
  unfold IsTransportedAppendixBasis at hslits
  obtain ⟨f, E, e, y, δ, hy, hf, hinfty, hform, hbranch, hrestrict, hδ, rfl⟩ := hslits
  obtain ⟨hy', hsource⟩ := appendix_source_classes_compare y δ hδ
  have hchart := appendix_horizontal_chart_map_eq f E e y hy hy' hf hinfty hform
    hbranch hrestrict
  apply comparison_of_common_conjugator
  refine ⟨1, fun j ↦ ?_⟩
  simpa only [hchart, one_mul, inv_one, mul_one] using hsource j

#print axioms transported_appendix_meridian_aux

theorem transported_slit_label_of_central_correction_aux
    {A B G : Type*} [Group A] [Group B] [Group G]
    (i : A →* B) (m : A →* G) (a δ w : A) (z d : G)
    (hker : i.ker ≤ m.ker) (hlift : i a = i (w * δ * w⁻¹))
    (hz : z ∈ Subgroup.center G) (hw : m w = z * d) :
    m a = d * m δ * d⁻¹ := by
  let b := w * δ * w⁻¹
  have hk : a * b⁻¹ ∈ i.ker :=
    MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, hlift, mul_inv_cancel])
  have hm := MonoidHom.mem_ker.mp (hker hk)
  rw [map_mul, map_inv, mul_inv_eq_one] at hm
  have hcomm : Commute (d * m δ * d⁻¹) z := Subgroup.mem_center_iff.mp hz _
  calc
    m a = m b := hm
    _ = z * (d * m δ * d⁻¹) * z⁻¹ := by
      dsimp only [b]
      rw [map_mul, map_mul, map_inv, hw]
      group
    _ = d * m δ * d⁻¹ := by rw [← hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]

#print axioms transported_slit_label_of_central_correction_aux

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseTransportedSlits
