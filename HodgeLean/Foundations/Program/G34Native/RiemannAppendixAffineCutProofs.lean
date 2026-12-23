module

public import HodgeLean.Foundations.Program.G34Native.RiemannAppendixAffineCutDefs
import HodgeLean.Foundations.Program.RiemannRochProofs.Part05Part2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

@[expose] public section

open Topology

namespace HodgeLean.Foundations.Program.G34Native.AppendixAffineCut

private theorem moving_circle_based_homotopic
    {X : Type} [TopologicalSpace X] (D : Set X) [SimplyConnectedSpace D]
    {x y z : X} (k : Path x y) (k' : Path x z) (c : Path y y) (c' : Path z z)
    (F : c.toContinuousMap.Homotopy c'.toContinuousMap)
    (hclosed : ∀ s, F (s, 1) = F (s, 0))
    (hk : ∀ t, k t ∈ D) (hk' : ∀ t, k' t ∈ D) (hF : ∀ s, F (s, 0) ∈ D) :
    (k.trans (c.trans k.symm)).Homotopic (k'.trans (c'.trans k'.symm)) := by
  let T : Path y z := (F.evalAt 0).cast c.source.symm c'.source.symm
  have hT (s : unitInterval) : T s ∈ D := hF s
  have hleft : (k.trans T).Homotopic k' :=
    RiemannRochTop_paths_homotopic_in_subset D _ _ (fun t ↦ by
      have ht : (k.trans T) t ∈ Set.range k ∪ Set.range T := by
        rw [← Path.trans_range]
        exact ⟨t, rfl⟩
      rcases ht with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact hu ▸ hk u
      · exact hu ▸ hT u) hk'
  have hright : (T.trans k'.symm).Homotopic k.symm := by
    have h : (k'.trans T.symm).Homotopic k :=
      RiemannRochTop_paths_homotopic_in_subset D _ _ (fun t ↦ by
        have ht : (k'.trans T.symm) t ∈ Set.range k' ∪ Set.range T.symm := by
          rw [← Path.trans_range]
          exact ⟨t, rfl⟩
        rcases ht with ⟨u, hu⟩ | ⟨u, hu⟩
        · exact hu ▸ hk' u
        · exact hu ▸ hT _) hk
    simpa only [Path.trans_symm, Path.symm_symm] using h.symm₂
  have hm := (Path.Homotopic.map_trans_evalAt F Path.id).pathCast c.source.symm c'.target.symm
  have he₀ : (((Path.id.map c.continuous).trans (F.evalAt 1)).cast
      c.source.symm c'.target.symm) = c.trans T := by
    ext t
    simp only [Path.cast_coe, Path.trans_apply, Path.map_coe, Path.id, T]
    split <;> first | rfl | exact hclosed _
  have he₁ : ((((F.evalAt 0).trans (Path.id.map c'.continuous))).cast
      c.source.symm c'.target.symm) = T.trans c' := by
    ext t
    simp only [Path.cast_coe, Path.trans_apply, Path.map_coe, Path.id, T]
    split <;> rfl
  rw [he₀, he₁] at hm
  exact (Path.Homotopic.trans_assoc k c k.symm).symm.trans
    ((RiemannRochTop_based_path_squares k c k.symm k' c' k'.symm T T
      hleft hm hright).trans (Path.Homotopic.trans_assoc k' c' k'.symm))

private theorem slitPoint_ofReal (j : Fin 19) :
    slitPoint j = ((-1 / ((j.val : ℝ) + 1) : ℝ) : ℂ) := by
  unfold slitPoint
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_add, Complex.ofReal_natCast]

private theorem slitPoint_re (j : Fin 19) :
    (slitPoint j).re = -1 / ((j.val : ℝ) + 1) := by
  rw [slitPoint_ofReal, Complex.ofReal_re]

private theorem slitPoint_im (j : Fin 19) : (slitPoint j).im = 0 := by
  rw [slitPoint_ofReal, Complex.ofReal_im]

private theorem slitPoint_strictMono : StrictMono (fun j : Fin 19 ↦ (slitPoint j).re) := by
  intro i j hij
  have hs : (i.val : ℝ) < (j.val : ℝ) := by
    exact_mod_cast (show i.val < j.val from hij)
  change (slitPoint i).re < (slitPoint j).re
  rw [slitPoint_re, slitPoint_re]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  linarith

private theorem slit_ordered_enumeration {n : ℕ}
    (J : Fin n ≃ Set.range slitPoint)
    (hJ : StrictMono (fun i ↦ (J i : ℂ).re)) :
    ∃ hn : n = 19, ∀ i, (J i : ℂ) = slitPoint (Fin.cast hn i) := by
  let J₀ := Equiv.ofInjective slitPoint
    (fun i j h ↦ slitPoint_strictMono.injective (congrArg Complex.re h))
  have hn := Fintype.card_congr (J.trans J₀.symm)
  simp only [Fintype.card_fin] at hn
  subst n
  refine ⟨rfl, ?_⟩
  have hr : Set.range (fun i ↦ (J i : ℂ).re) = Set.range (fun i : Fin 19 ↦ (slitPoint i).re) := by
    ext u
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := (J i).property
      exact ⟨j, (congrArg Complex.re hj).trans hi⟩
    · rintro ⟨j, hj⟩
      obtain ⟨i, hi⟩ := J.surjective (J₀ j)
      exact ⟨i, (congrArg (fun z : Set.range slitPoint ↦ z.val.re) hi).trans hj⟩
  have hre := (hJ.range_inj_of_wellFoundedLT slitPoint_strictMono).mp hr
  intro i
  apply Complex.ext
  · exact congrFun hre i
  · obtain ⟨j, hj⟩ := (J i).property
    rw [← hj, slitPoint_im, slitPoint_im]

private theorem slitPoint_norm_le_one (j : Fin 19) : ‖slitPoint j‖ ≤ 1 := by
  have h : 0 < (j.val : ℝ) + 1 := by positivity
  rw [slitPoint_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (div_neg_of_neg_of_pos (by norm_num) h), neg_div, neg_neg]
  exact (div_le_iff₀ h).mpr (by rw [one_mul]; exact le_add_of_nonneg_left (Nat.cast_nonneg _))

private theorem norm_sub_slitPoint (j l : Fin 19) :
    ‖slitPoint l - slitPoint j‖ = |(slitPoint l).re - (slitPoint j).re| := by
  rw [slitPoint_ofReal l, slitPoint_ofReal j, Complex.ofReal_re, Complex.ofReal_re,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private theorem mem_slitBranch_coe (z : ℂ) :
    (z : OnePoint ℂ) ∈ Set.range slitBranch ↔ z ∈ Set.range slitPoint := by
  constructor
  · rintro ⟨j, hj⟩
    refine Fin.cases (motive := fun k ↦ slitBranch k = (z : OnePoint ℂ) →
      z ∈ Set.range slitPoint) ?_ ?_ j hj
    · intro h
      exact (OnePoint.coe_ne_infty z h.symm).elim
    · intro k hk
      exact ⟨k, OnePoint.coe_injective hk⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.succ, rfl⟩

private theorem exists_slit_plane_chart :
    ∃ e : ↥(Set.range slitPoint)ᶜ ≃ₜ ↥(Set.range slitBranch)ᶜ,
      ∀ z, (e z : OnePoint ℂ) = (z.val : OnePoint ℂ) := by
  have hsub : (Set.range slitBranch)ᶜ ⊆ Set.range ((↑) : ℂ → OnePoint ℂ) := by
    intro y hy
    apply OnePoint.ne_infty_iff_exists.mp
    intro h
    exact hy ⟨0, h.symm⟩
  have hpre (z : ℂ) :
      z ∈ (Set.range slitPoint)ᶜ ↔ (z : OnePoint ℂ) ∈ (Set.range slitBranch)ᶜ :=
    (mem_slitBranch_coe z).not.symm
  let e := OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphOfSubsetRange hsub
  exact ⟨(Homeomorph.setCongr (Set.ext hpre)).trans e, fun _ ↦ rfl⟩

private abbrev SlitPlane := ↥(Set.range slitPoint)ᶜ

private def slitStemRegion : Set SlitPlane :=
  {z | ∀ b ∈ Set.range slitPoint, (z : ℂ).re = b.re → (z : ℂ).im < b.im}

private theorem slitStemRegion_contractible : ContractibleSpace slitStemRegion := by
  let B : Set ℂ := Set.range slitPoint
  let D : Set ℂ := {z | ∀ b ∈ B, z.re = b.re → z.im < b.im}
  obtain ⟨_, hDB, hD⟩ := RiemannRochTop_finite_slit_domain B (Set.finite_range slitPoint)
  letI : ContractibleSpace D := hD
  exact RiemannRochTop_contractible_nested_subset D Bᶜ hDB

private theorem below_mem_slitStemRegion {z : SlitPlane} (hz : (z : ℂ).im < 0) :
    z ∈ slitStemRegion := by
  rintro b ⟨j, rfl⟩ _
  rw [slitPoint_im]
  exact hz

private theorem zero_mem_slitStemRegion {z : SlitPlane} (hz : (z : ℂ) = 0) :
    z ∈ slitStemRegion := by
  rintro b ⟨j, rfl⟩ hre
  rw [hz, Complex.zero_re, slitPoint_re] at hre
  exact ((div_neg_of_neg_of_pos (by norm_num : -(1 : ℝ) < 0)
    (by positivity : 0 < (j.val : ℝ) + 1)).ne hre.symm).elim

private theorem finite_label_distance {i : Fin 20} {j : Fin 19} (h : i.rev = j.succ) :
    (i.val : ℂ) - 19 = -((j.val : ℂ) + 1) := by
  have hv := congrArg Fin.val h
  change i.rev.val = j.val + 1 at hv
  have hs : i.val + (j.val + 1) = 19 := hv ▸ i.add_rev_cast
  have hc : (i.val : ℂ) + ((j.val : ℂ) + 1) = 19 := by exact_mod_cast hs
  linear_combination hc

private theorem mapped_stem_below_real_axis {C : Coordinate} (A : VerticalCut C)
    (i : Fin 20) (t : unitInterval) :
    (C.e ((A.lasso i).stem t) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) ∨
      ∃ w : ℂ, (C.e ((A.lasso i).stem t) : OnePoint ℂ) = (w : OnePoint ℂ) ∧ w.im < 0 := by
  rcases A.stem i t with h | ⟨y, hy, h⟩
  · have he : (A.lasso i).stem t = C.o := Subtype.ext (h.trans C.ho.symm)
    exact Or.inl (by rw [he, C.hzero])
  · let z : ℂ := (i.val : ℂ) + (y : ℂ) * Complex.I - 19
    have him : z.im = y := by simp [z, Complex.add_im, Complex.sub_im, Complex.mul_im]
    have hz : z ≠ 0 := by
      intro he
      rw [he, Complex.zero_im] at him
      exact (ne_of_gt hy) him.symm
    refine Or.inr ⟨z⁻¹, ?_, ?_⟩
    · simpa only [z, one_div] using C.hinv ((A.lasso i).stem t) _ h
    · rw [Complex.inv_im, him]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hy) (Complex.normSq_pos.mpr hz)

private theorem slit_plane_chart_symm_coe
    (e : SlitPlane ≃ₜ ↥(Set.range slitBranch)ᶜ)
    (he : ∀ z, (e z : OnePoint ℂ) = (z.val : OnePoint ℂ))
    (x : ↥(Set.range slitBranch)ᶜ) (z : ℂ)
    (hz : (x : OnePoint ℂ) = (z : OnePoint ℂ)) : (e.symm x : ℂ) = z := by
  apply OnePoint.coe_injective
  rw [← he, Homeomorph.apply_symm_apply, hz]

private theorem mapped_stem_mem_slitStemRegion {C : Coordinate} (A : VerticalCut C)
    (e : SlitPlane ≃ₜ ↥(Set.range slitBranch)ᶜ)
    (he : ∀ z, (e z : OnePoint ℂ) = (z.val : OnePoint ℂ))
    (i : Fin 20) (t : unitInterval) :
    e.symm (C.e ((A.lasso i).stem t)) ∈ slitStemRegion := by
  rcases mapped_stem_below_real_axis A i t with h | ⟨z, hz, hbelow⟩
  · exact zero_mem_slitStemRegion (slit_plane_chart_symm_coe e he _ 0 h)
  · exact below_mem_slitStemRegion (by
      rw [slit_plane_chart_symm_coe e he _ z hz]
      exact hbelow)

private theorem basis_stem_mem_slitStemRegion {C : Coordinate} (S : SlitBasis C)
    (e : SlitPlane ≃ₜ ↥(Set.range slitBranch)ᶜ)
    (he : ∀ z, (e z : OnePoint ℂ) = (z.val : OnePoint ℂ))
    (j : Fin 19) (t : unitInterval) : e.symm ((S.lasso j).stem t) ∈ slitStemRegion := by
  obtain ⟨z, hz, hslit⟩ := S.stem j t
  rintro b ⟨k, rfl⟩ hre
  have hval := slit_plane_chart_symm_coe e he _ z hz
  rw [hval] at hre
  rw [hval, slitPoint_im]
  exact hslit k hre

private theorem inverse_successor_product {G : Type*} [Group G] (γ : Fin 20 → G)
    (h : (List.ofFn γ).prod = 1) :
    ((List.ofFn (fun i : Fin 19 ↦ γ i.succ)).prod)⁻¹ = γ 0 := by
  rw [List.ofFn_succ, List.prod_cons] at h
  exact (eq_inv_of_mul_eq_one_left h).symm

private theorem finite_circle_deformation_bound (d : ℝ) (hd : 1 ≤ d)
    (q : ℂ) (hq : ‖q‖ < 1 / 100) (s : unitInterval) :
    ‖q / ((d : ℂ) * ((d : ℂ) - (s : ℝ) • q))‖ < 1 / (d * (d + 1)) := by
  have hdpos : 0 < d := by linarith
  have hnormd : ‖(d : ℂ)‖ = d := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdpos]
  have hs : ‖(s : ℝ) • q‖ ≤ ‖q‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg s.property.1]
    exact mul_le_of_le_one_left (norm_nonneg q) s.property.2
  have hnorm : d - ‖q‖ ≤ ‖(d : ℂ) - (s : ℝ) • q‖ := by
    have h := norm_sub_norm_le (d : ℂ) ((s : ℝ) • q)
    rw [hnormd] at h
    linarith
  have hsmall : ‖q‖ * (d + 1) < d - ‖q‖ := by
    have h₁ := mul_lt_mul_of_pos_right hq (show 0 < d + 1 by linarith)
    linarith
  rw [norm_div, norm_mul, hnormd]
  apply (div_lt_div_iff₀ (mul_pos hdpos (by linarith))
    (mul_pos hdpos (by linarith))).2
  calc
    ‖q‖ * (d * (d + 1)) = d * (‖q‖ * (d + 1)) := by ring
    _ < d * ‖(d : ℂ) - (s : ℝ) • q‖ :=
      mul_lt_mul_of_pos_left (hsmall.trans_le hnorm) hdpos
    _ = 1 * (d * ‖(d : ℂ) - (s : ℝ) • q‖) := (one_mul _).symm

private theorem finite_slit_gap (i j : Fin 19) (hij : j ≠ i) :
    1 / (((i.val : ℝ) + 1) * ((i.val : ℝ) + 2)) ≤
      |(slitPoint j).re - (slitPoint i).re| := by
  have hreal (k : Fin 19) : (slitPoint k).re = -1 / ((k.val : ℝ) + 1) := by
    unfold slitPoint
    exact_mod_cast (show ((-(1 : ℝ) / ((k.val : ℝ) + 1) : ℝ) : ℂ).re =
      -1 / ((k.val : ℝ) + 1) from Complex.ofReal_re _)
  rw [hreal, hreal]
  have hi : 0 < (i.val : ℝ) + 1 := by positivity
  have hj : 0 < (j.val : ℝ) + 1 := by positivity
  have hnext : 0 < (i.val : ℝ) + 2 := by positivity
  have hmono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      -1 / a ≤ -1 / b := by
    have hb := ha.trans_le hab
    apply (div_le_div_iff₀ ha hb).2
    linarith
  rcases lt_or_gt_of_ne (show j.val ≠ i.val from fun h ↦ hij (Fin.ext h)) with h | h
  · have hstep : (j.val : ℝ) + 2 ≤ (i.val : ℝ) + 1 := by exact_mod_cast (show j.val + 2 ≤ i.val + 1 by omega)
    have hle := hmono hj (show (j.val : ℝ) + 1 ≤ (i.val : ℝ) + 1 by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    have hadd := hmono hj (show (j.val : ℝ) + 1 ≤ (i.val : ℝ) by linarith)
    have hip : 0 < (i.val : ℝ) := by linarith
    calc
      1 / (((i.val : ℝ) + 1) * ((i.val : ℝ) + 2)) ≤
          1 / (((i.val : ℝ) + 1) * (i.val : ℝ)) := by
        apply (div_le_div_iff₀ (mul_pos hi hnext) (mul_pos hi hip)).2
        nlinarith
      _ = -1 / ((i.val : ℝ) + 1) - (-1 / (i.val : ℝ)) := by
        field_simp
        ring
      _ ≤ _ := by linarith
  · have hstep : (i.val : ℝ) + 2 ≤ (j.val : ℝ) + 1 := by exact_mod_cast (show i.val + 2 ≤ j.val + 1 by omega)
    have hadd := hmono hnext hstep
    have hle := hmono hi (show (i.val : ℝ) + 1 ≤ (j.val : ℝ) + 1 by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    calc
      1 / (((i.val : ℝ) + 1) * ((i.val : ℝ) + 2)) =
          -1 / ((i.val : ℝ) + 2) - (-1 / ((i.val : ℝ) + 1)) := by
        field_simp
        ring
      _ ≤ _ := by linarith

private theorem finite_deformation_denominator_ne_zero (d : ℝ) (hd : 1 ≤ d)
    (q : ℂ) (hq : ‖q‖ < 1 / 100) (s : unitInterval) :
    (d : ℂ) * ((d : ℂ) - (s : ℝ) • q) ≠ 0 := by
  have hdpos : 0 < d := by linarith
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr hdpos.ne')
  intro he
  have heq := congrArg norm (sub_eq_zero.mp he)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdpos, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg s.property.1] at heq
  have hs := mul_le_of_le_one_left (norm_nonneg q) s.property.2
  linarith

private theorem finite_deformation_avoids_slitPoints (j : Fin 19)
    (q : ℂ) (hq : ‖q‖ < 1 / 100) (hq₀ : q ≠ 0) (s : unitInterval) :
    slitPoint j + -(q / (((j.val : ℝ) + 1 : ℝ) *
      ((((j.val : ℝ) + 1 : ℝ) : ℂ) - (s : ℝ) • q))) ∉ Set.range slitPoint := by
  let d : ℝ := (j.val : ℝ) + 1
  have hd : 1 ≤ d := by exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  let v : ℂ := -(q / ((d : ℂ) * ((d : ℂ) - (s : ℝ) • q)))
  change slitPoint j + v ∉ Set.range slitPoint
  rintro ⟨k, hk⟩
  by_cases he : k = j
  · subst k
    have hv : v = 0 := by
      apply add_left_cancel (a := slitPoint j)
      rw [add_zero, ← hk]
    exact (neg_ne_zero.mpr (div_ne_zero hq₀ (finite_deformation_denominator_ne_zero d hd q hq s))) hv
  · have hv : ‖v‖ < 1 / (d * (d + 1)) := by
      rw [show ‖v‖ = ‖q / ((d : ℂ) * ((d : ℂ) - (s : ℝ) • q))‖ from norm_neg _]
      exact finite_circle_deformation_bound d hd q hq s
    have hgap := finite_slit_gap j k he
    have hre : (slitPoint k).re - (slitPoint j).re = v.re := by
      rw [hk, Complex.add_re, add_sub_cancel_left]
    rw [hre] at hgap
    have hd₂ : d + 1 = (j.val : ℝ) + 2 := by
      dsimp only [d]
      ring
    rw [hd₂] at hv
    exact (not_lt_of_ge (hgap.trans (Complex.abs_re_le_norm v))) hv

private noncomputable def positivePhase (t : unitInterval) : ℂ :=
  Complex.exp ((((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)

private theorem positivePhase_continuous : Continuous positivePhase := by
  unfold positivePhase
  fun_prop

private theorem positivePhase_zero : positivePhase 0 = 1 := by
  simp only [positivePhase, Set.Icc.coe_zero, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero]

private theorem positivePhase_one : positivePhase 1 = 1 := by
  simp only [positivePhase, Set.Icc.coe_one, one_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]

private theorem positivePhase_norm (t : unitInterval) : ‖positivePhase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem positivePhase_symm (t : unitInterval) :
    positivePhase (unitInterval.symm t) = (positivePhase t)⁻¹ := by
  unfold positivePhase
  rw [unitInterval.coe_symm_eq]
  have he : (((1 - (t : ℝ)) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      2 * (Real.pi : ℂ) * Complex.I - (((t : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, sub_eq_add_neg, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, Complex.exp_neg]

private theorem finite_deformation_start_below (d r : ℝ) (hd : 1 ≤ d)
    (hr : 0 < r) (hrsmall : r < 1 / 100) (s : unitInterval) :
    (-(((r : ℂ) * Complex.I) / ((d : ℂ) *
      ((d : ℂ) - (s : ℝ) • ((r : ℂ) * Complex.I))))).im < 0 := by
  have hdpos : 0 < d := by linarith
  let q : ℂ := (r : ℂ) * Complex.I
  let b : ℂ := (d : ℂ) * ((d : ℂ) - (s : ℝ) • q)
  have hq : ‖q‖ < 1 / 100 := by
    simpa only [q, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr] using hrsmall
  have hb : 0 < Complex.normSq b :=
    Complex.normSq_pos.mpr (finite_deformation_denominator_ne_zero d hd q hq s)
  have hqr : q.re = 0 := by
    simp only [q, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero]
  have hqi : q.im = r := by
    simp only [q, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero]
  have hbr : b.re = d * d := by
    simp only [b, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.smul_re, smul_eq_mul, hqr, mul_zero, zero_mul, sub_zero]
  change (-(q / b)).im < 0
  rw [Complex.neg_im, Complex.div_im, hqr, hqi, hbr, zero_mul, zero_div, sub_zero]
  exact neg_neg_of_pos (div_pos (mul_pos hr (mul_pos hdpos hdpos)) hb)

private theorem finite_inversion_deformation (j : Fin 19) (r : ℝ) (hr : 0 < r)
    (hrsmall : r < 1 / 100) :
    ∃ F : C(unitInterval × unitInterval, ℂ),
      (∀ p, F p ∉ Set.range slitPoint) ∧
      (∀ s, F (s, 1) = F (s, 0)) ∧ (∀ s, (F (s, 0)).im < 0) ∧
      (∀ t, F (1, t) = 1 / (positivePhase t * ((r : ℂ) * Complex.I) -
        ((j.val : ℂ) + 1))) ∧
      (∀ t, F (0, t) = slitPoint j +
        positivePhase t * (-((r : ℂ) * Complex.I) / (((j.val : ℂ) + 1) ^ 2))) := by
  let d : ℝ := (j.val : ℝ) + 1
  have hd : 1 ≤ d := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hd₀ : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  let q : unitInterval → ℂ := fun t ↦ positivePhase t * ((r : ℂ) * Complex.I)
  have hqcont : Continuous q := positivePhase_continuous.mul continuous_const
  have hq (t : unitInterval) : ‖q t‖ < 1 / 100 := by
    simpa only [q, norm_mul, positivePhase_norm, one_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hrsmall
  have hq₀ (t : unitInterval) : q t ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero)
  let den : unitInterval × unitInterval → ℂ :=
    fun p ↦ (d : ℂ) * ((d : ℂ) - (p.1 : ℝ) • q p.2)
  have hden (p : unitInterval × unitInterval) : den p ≠ 0 :=
    finite_deformation_denominator_ne_zero d hd (q p.2) (hq p.2) p.1
  have hcont : Continuous den := by dsimp only [den]; fun_prop
  let F : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun p ↦ slitPoint j + -(q p.2 / den p),
      continuous_const.add (((hqcont.comp continuous_snd).div hcont hden).neg)⟩
  have hqzero : q 0 = (r : ℂ) * Complex.I := by
    simp only [q, positivePhase_zero, one_mul]
  have hqone : q 1 = q 0 := by simp only [q, positivePhase_one, positivePhase_zero]
  have hcast : (d : ℂ) = (j.val : ℂ) + 1 := by
    simp only [d, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  refine ⟨F, fun p ↦ finite_deformation_avoids_slitPoints j (q p.2) (hq p.2) (hq₀ p.2) p.1,
    ?_, ?_, ?_, ?_⟩
  · intro s
    change slitPoint j + -(q 1 / den (s, 1)) = slitPoint j + -(q 0 / den (s, 0))
    simp only [den, hqone]
  · intro s
    change (slitPoint j + -(q 0 / den (s, 0))).im < 0
    simpa only [Complex.add_im, slitPoint_im, zero_add, den, hqzero] using
      finite_deformation_start_below d r hd hr hrsmall s
  · intro t
    change slitPoint j + -(q t / den (1, t)) = 1 / (q t - ((j.val : ℂ) + 1))
    rw [← hcast]
    have hne : (d : ℂ) - q t ≠ 0 := by
      simpa only [den, Set.Icc.coe_one, one_smul] using right_ne_zero_of_mul (hden (1, t))
    simp only [slitPoint, ← hcast, den, Set.Icc.coe_one, one_smul]
    field_simp [hd₀, hne, sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hne))]
    <;> ring
  · intro t
    change slitPoint j + -(q t / den (0, t)) = _
    simp only [den, Set.Icc.coe_zero, zero_smul, sub_zero, q, ← hcast, pow_two,
      div_eq_mul_inv, neg_mul_eq_neg_mul, mul_assoc]
    ring

private theorem plane_circle_family_based_homotopic
    {x y z : SlitPlane} (k : Path x y) (k' : Path x z) (c : Path y y) (c' : Path z z)
    (F : C(unitInterval × unitInterval, ℂ))
    (havoid : ∀ p, F p ∉ Set.range slitPoint)
    (hclosed : ∀ s, F (s, 1) = F (s, 0))
    (hleft : ∀ t, F (0, t) = (c t : ℂ)) (hright : ∀ t, F (1, t) = (c' t : ℂ))
    (hk : ∀ t, k t ∈ slitStemRegion) (hk' : ∀ t, k' t ∈ slitStemRegion)
    (hF : ∀ s, (⟨F (s, 0), havoid (s, 0)⟩ : SlitPlane) ∈ slitStemRegion) :
    (k.trans (c.trans k.symm)).Homotopic (k'.trans (c'.trans k'.symm)) := by
  let M : C(unitInterval × unitInterval, SlitPlane) :=
    ⟨fun p ↦ ⟨F p, havoid p⟩, F.continuous.subtype_mk _⟩
  let H : ContinuousMap.Homotopy c.toContinuousMap c'.toContinuousMap :=
    { toContinuousMap := M
      map_zero_left := fun t ↦ Subtype.ext (hleft t)
      map_one_left := fun t ↦ Subtype.ext (hright t) }
  letI : ContractibleSpace slitStemRegion := slitStemRegion_contractible
  exact moving_circle_based_homotopic slitStemRegion k k' c c' H
    (fun s ↦ Subtype.ext (hclosed s)) hk hk' hF

private theorem segment_to_negative_imaginary {u w : ℂ} (hwre : w.re = 0)
    (hwim : w.im < 0) (hu : u.re = 0 → u.im < 0) (t : unitInterval) :
    (Path.segment u w t).re = 0 → (Path.segment u w t).im < 0 := by
  intro hre
  by_cases ht : (t : ℝ) = 1
  · have ht' : t = 1 := Subtype.ext ht
    rw [ht', Path.target]
    exact hwim
  · simp only [Path.segment_apply, AffineMap.lineMap_apply_module, Complex.add_re,
      Complex.smul_re, smul_eq_mul, hwre, mul_zero, add_zero] at hre
    have huim := hu ((mul_eq_zero.mp hre).resolve_left (sub_ne_zero.mpr (Ne.symm ht)))
    have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module, Complex.add_im,
      Complex.smul_im, smul_eq_mul]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr htlt) huim)
      (mul_nonpos_of_nonneg_of_nonpos t.property.1 hwim.le)

private theorem finite_offsets_joined (j : Fin 19) (u v : ℂ) (hu : u ≠ 0)
    (hur : ∀ k : Fin 19, k ≠ j → ‖u‖ < |(slitPoint k).re - (slitPoint j).re|)
    (hvr : ∀ k : Fin 19, k ≠ j → ‖v‖ < |(slitPoint k).re - (slitPoint j).re|)
    (hus : u.re = 0 → u.im < 0) (hvs : v.re = 0 → v.im < 0) :
    ∃ P : Path u v,
      (∀ t, (P t).re = 0 → (P t).im < 0) ∧
      (∀ t k, k ≠ j → ‖P t‖ < |(slitPoint k).re - (slitPoint j).re|) := by
  let w : ℂ := ⟨0, -‖u‖⟩
  have hwre : w.re = 0 := rfl
  have hwim : w.im < 0 := neg_neg_of_pos (norm_pos_iff.mpr hu)
  have hwn : ‖w‖ = ‖u‖ := by
    have he : w = (-(‖u‖ : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im]
    rw [he, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg u)]
  let P : Path u v := (Path.segment u w).trans (Path.segment v w).symm
  have hP (t : unitInterval) : P t ∈
      Set.range (Path.segment u w) ∪ Set.range (Path.segment v w).symm := by
    rw [← Path.trans_range]
    exact ⟨t, rfl⟩
  refine ⟨P, ?_, ?_⟩
  · intro t
    rcases hP t with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]
      exact segment_to_negative_imaginary hwre hwim hus s
    · rw [← hs]
      exact segment_to_negative_imaginary hwre hwim hvs (unitInterval.symm s)
  · intro t k hk
    let R := |(slitPoint k).re - (slitPoint j).re|
    have hball (a : ℂ) (ha : ‖a‖ < R) (s : unitInterval) :
        ‖Path.segment a w s‖ < R := by
      have hseg : Set.range (Path.segment a w) ⊆ Metric.ball (0 : ℂ) R := by
        rw [Path.range_segment]
        exact (convex_ball (0 : ℂ) R).segment_subset
          (by simpa only [Metric.mem_ball, dist_zero_right] using ha)
          (by simpa only [Metric.mem_ball, dist_zero_right, hwn] using hur k hk)
      simpa only [Metric.mem_ball, dist_zero_right] using hseg ⟨s, rfl⟩
    rcases hP t with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]
      exact hball u (hur k hk) s
    · rw [← hs]
      exact hball v (hvr k hk) (unitInterval.symm s)

private theorem finite_circles_based_homotopic
    (j : Fin 19) {x y z : SlitPlane} (k : Path x y) (k' : Path x z)
    (c : Path y y) (c' : Path z z) (u v : ℂ) (hu : u ≠ 0)
    (hur : ∀ l : Fin 19, l ≠ j → ‖u‖ < |(slitPoint l).re - (slitPoint j).re|)
    (hvr : ∀ l : Fin 19, l ≠ j → ‖v‖ < |(slitPoint l).re - (slitPoint j).re|)
    (hk : ∀ t, k t ∈ slitStemRegion) (hk' : ∀ t, k' t ∈ slitStemRegion)
    (hc : ∀ t, (c t : ℂ) = slitPoint j + positivePhase t * u)
    (hc' : ∀ t, (c' t : ℂ) = slitPoint j + positivePhase t * v) :
    (k.trans (c.trans k.symm)).Homotopic (k'.trans (c'.trans k'.symm)) := by
  have hstart {a : SlitPlane} (w : ℂ) (ha : (a : ℂ) = slitPoint j + w)
      (h : a ∈ slitStemRegion) (hr : w.re = 0) : w.im < 0 := by
    change ∀ b ∈ Set.range slitPoint, (a : ℂ).re = b.re → (a : ℂ).im < b.im at h
    have hlt := h (slitPoint j) ⟨j, rfl⟩ (by rw [ha, Complex.add_re, hr, add_zero])
    rwa [ha, Complex.add_im, slitPoint_im, zero_add] at hlt
  have hus : u.re = 0 → u.im < 0 := hstart u
    (by simpa only [Path.source, positivePhase_zero, one_mul] using hc 0)
    (by simpa only [Path.target] using hk 1)
  have hvs : v.re = 0 → v.im < 0 := hstart v
    (by simpa only [Path.source, positivePhase_zero, one_mul] using hc' 0)
    (by simpa only [Path.target] using hk' 1)
  obtain ⟨P, hPslit, hPnorm⟩ := finite_offsets_joined j u v hu hur hvr hus hvs
  let F : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun p ↦ slitPoint j + positivePhase p.2 * P p.1,
      continuous_const.add ((positivePhase_continuous.comp continuous_snd).mul
        (P.continuous.comp continuous_fst))⟩
  have havoid (p : unitInterval × unitInterval) : F p ∉ Set.range slitPoint := by
    rintro ⟨l, hl⟩
    change slitPoint l = slitPoint j + positivePhase p.2 * P p.1 at hl
    by_cases hlj : l = j
    · subst l
      have hz : positivePhase p.2 * P p.1 = 0 :=
        add_left_cancel (by rw [← hl, add_zero])
      have hP0 := (mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero _)
      have hlt := hPslit p.1 (by rw [hP0, Complex.zero_re])
      rw [hP0, Complex.zero_im] at hlt
      exact (lt_irrefl 0) hlt
    · have hgap : (slitPoint l).re - (slitPoint j).re =
          (positivePhase p.2 * P p.1).re := by
        rw [hl, Complex.add_re, add_sub_cancel_left]
      have hle := Complex.abs_re_le_norm (positivePhase p.2 * P p.1)
      rw [← hgap, norm_mul, positivePhase_norm, one_mul] at hle
      exact (not_lt_of_ge hle) (hPnorm p.1 l hlj)
  refine plane_circle_family_based_homotopic k k' c c' F havoid ?_ ?_ ?_ hk hk' ?_
  · intro s
    change slitPoint j + positivePhase 1 * P s = slitPoint j + positivePhase 0 * P s
    rw [positivePhase_one, positivePhase_zero]
  · intro t
    change slitPoint j + positivePhase t * P 0 = _
    rw [P.source, hc]
  · intro t
    change slitPoint j + positivePhase t * P 1 = _
    rw [P.target, hc']
  · rintro s b ⟨l, rfl⟩ hr
    change (slitPoint j + positivePhase 0 * P s).re = (slitPoint l).re at hr
    rw [positivePhase_zero, one_mul, Complex.add_re] at hr
    by_cases hlj : l = j
    · subst l
      change (slitPoint j + positivePhase 0 * P s).im < (slitPoint j).im
      rw [positivePhase_zero, one_mul, Complex.add_im, slitPoint_im, zero_add]
      exact hPslit s (by linarith only [hr])
    · have hre : (slitPoint l).re - (slitPoint j).re = (P s).re := by linarith only [hr]
      exact ((not_lt_of_ge (Complex.abs_re_le_norm (P s))) (hre ▸ hPnorm s l hlj)).elim

/-- The finite generators agree for any two slit bases in the same coordinate.
Source: the based homotopy of finite circles with stems in the slit complement. -/
theorem slitBasis_finite_class_eq {C : Coordinate} (S T : SlitBasis C) (j : Fin 19) :
    S.gamma j.succ = T.gamma j.succ := by
  obtain ⟨e, he⟩ := exists_slit_plane_chart
  obtain ⟨u, hu, hur, hcu⟩ := S.circle j
  obtain ⟨v, hv, hvr, hcv⟩ := T.circle j
  have hm := finite_circles_based_homotopic j
    ((S.lasso j).stem.map e.symm.continuous) ((T.lasso j).stem.map e.symm.continuous)
    ((S.lasso j).circle.map e.symm.continuous) ((T.lasso j).circle.map e.symm.continuous)
    u v hu hur hvr
    (basis_stem_mem_slitStemRegion S e he j) (basis_stem_mem_slitStemRegion T e he j)
    (fun t ↦ slit_plane_chart_symm_coe e he _ _ (hcu t))
    (fun t ↦ slit_plane_chart_symm_coe e he _ _ (hcv t))
  have hloop (U : SlitBasis C) :
      ((((U.lasso j).loop.map e.symm.continuous).map e.continuous).cast
        (e.apply_symm_apply (C.e C.o)).symm (e.apply_symm_apply (C.e C.o)).symm) =
        (U.lasso j).loop := by
    apply Path.ext
    funext t
    exact e.apply_symm_apply _
  have hl (U : SlitBasis C) :
      let k := (U.lasso j).stem.map e.symm.continuous
      let c := (U.lasso j).circle.map e.symm.continuous
      k.trans (c.trans k.symm) = (U.lasso j).loop.map e.symm.continuous := by
    simp only [PeripheralLasso.loop, Path.map_trans, Path.map_symm]
  rw [hl S, hl T] at hm
  have hmap := (hm.map (⟨e, e.continuous⟩ : C(SlitPlane, ↥(Set.range slitBranch)ᶜ))).pathCast
    (e.apply_symm_apply (C.e C.o)).symm (e.apply_symm_apply (C.e C.o)).symm
  rw [hloop S, hloop T] at hmap
  exact (S.represents j).symm.trans
    ((congrArg FundamentalGroup.fromPath (Quotient.sound hmap)).trans (T.represents j))

#print axioms slitBasis_finite_class_eq

/-- In a common coordinate the ordered relation also identifies the outer generator.
Source: the finite based homotopies and the product relation in `SlitBasis`. -/
theorem slitBasis_class_eq {C : Coordinate} (S T : SlitBasis C) :
    S.gamma = T.gamma := by
  have hfinite : (fun j : Fin 19 ↦ S.gamma j.succ) =
      (fun j : Fin 19 ↦ T.gamma j.succ) :=
    funext (slitBasis_finite_class_eq S T)
  funext j
  refine Fin.cases ?_ (slitBasis_finite_class_eq S T) j
  exact (inverse_successor_product S.gamma S.relation).symm.trans
    ((congrArg (fun f : Fin 19 → _ ↦ (List.ofFn f).prod⁻¹) hfinite).trans
      (inverse_successor_product T.gamma T.relation))

#print axioms slitBasis_class_eq

/-- The prescribed basepoint and inversion determine the slit coordinate.
Source: the formulas in `Coordinate`. -/
theorem coordinate_eq_of_inversion (C D : Coordinate) : C = D := by
  have ho : C.o = D.o := Subtype.ext (C.ho.trans D.ho.symm)
  have he : C.e = D.e := by
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    cases hx : (x : OnePoint ℂ) using OnePoint.rec with
    | infty =>
      have hC : x = C.o := Subtype.ext (hx.trans C.ho.symm)
      rw [hC, C.hzero, ho, D.hzero]
    | coe z =>
      exact (C.hinv x z hx).trans (D.hinv x z hx).symm
  cases C
  cases D
  cases ho
  cases he
  rfl

#print axioms coordinate_eq_of_inversion

private theorem outer_circles_based_homotopic
    {x y z : SlitPlane} (k : Path x y) (k' : Path x z) (c : Path y y) (c' : Path z z)
    (r L : ℝ) (hr : 2 < r) (hL : 2 < L)
    (hk : ∀ t, k t ∈ slitStemRegion) (hk' : ∀ t, k' t ∈ slitStemRegion)
    (hc : ∀ t, (c t : ℂ) = positivePhase (unitInterval.symm t) * ((r : ℂ) * -Complex.I))
    (hc' : ∀ t, (c' t : ℂ) = positivePhase (unitInterval.symm t) * (L : ℂ)) :
    (k.trans (c.trans k.symm)).Homotopic (k'.trans (c'.trans k'.symm)) := by
  let P : Path ((r : ℂ) * -Complex.I) (L : ℂ) := Path.segment _ _
  have hre (s : unitInterval) : (P s).re = (s : ℝ) * L := by
    simp only [P, Path.segment_apply, AffineMap.lineMap_apply_module, Complex.add_re,
      Complex.smul_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.I_re, neg_zero, mul_zero, zero_mul, sub_zero, zero_add]
  have him (s : unitInterval) : (P s).im = (1 - (s : ℝ)) * -r := by
    simp only [P, Path.segment_apply, AffineMap.lineMap_apply_module, Complex.add_im,
      Complex.smul_im, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_im, Complex.I_im, zero_mul, mul_zero, add_zero, mul_neg, mul_one]
  have hn (s : unitInterval) : 1 < ‖P s‖ := by
    by_cases h : (1 / 2 : ℝ) ≤ s
    · have hle := Complex.abs_re_le_norm (P s)
      rw [hre, abs_of_nonneg (mul_nonneg s.property.1 (by linarith))] at hle
      exact (show 1 < (s : ℝ) * L by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ L by linarith)]).trans_le hle
    · have hle := Complex.abs_im_le_norm (P s)
      rw [him, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr s.property.2) (by linarith))] at hle
      exact (show 1 < -((1 - (s : ℝ)) * -r) by
        push_neg at h
        nlinarith [mul_nonneg (show 0 ≤ 1 / 2 - (s : ℝ) by linarith) (show 0 ≤ r by linarith)]).trans_le hle
  let F : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun p ↦ positivePhase (unitInterval.symm p.2) * P p.1,
      (positivePhase_continuous.comp (unitInterval.continuous_symm.comp continuous_snd)).mul
        (P.continuous.comp continuous_fst)⟩
  have havoid (p : unitInterval × unitInterval) : F p ∉ Set.range slitPoint := by
    rintro ⟨j, hj⟩
    have hb := slitPoint_norm_le_one j
    rw [hj] at hb
    change ‖positivePhase (unitInterval.symm p.2) * P p.1‖ ≤ 1 at hb
    rw [norm_mul, positivePhase_norm, one_mul] at hb
    exact (not_lt_of_ge hb) (hn p.1)
  refine plane_circle_family_based_homotopic k k' c c' F havoid ?_ ?_ ?_ hk hk' ?_
  · intro s
    change positivePhase (unitInterval.symm 1) * P s = positivePhase (unitInterval.symm 0) * P s
    rw [unitInterval.symm_one, unitInterval.symm_zero, positivePhase_zero, positivePhase_one]
  · intro t
    change positivePhase (unitInterval.symm t) * P 0 = _
    rw [P.source, hc]
  · intro t
    change positivePhase (unitInterval.symm t) * P 1 = _
    rw [P.target, hc']
  · rintro s b ⟨j, rfl⟩ he
    change (positivePhase (unitInterval.symm 0) * P s).re = (slitPoint j).re at he
    rw [unitInterval.symm_zero, positivePhase_one, one_mul, hre, slitPoint_re] at he
    have hneg := div_neg_of_neg_of_pos (by norm_num : -(1 : ℝ) < 0)
      (by positivity : 0 < (j.val : ℝ) + 1)
    exact ((not_lt_of_ge (mul_nonneg s.property.1 (by linarith : 0 ≤ L))) (he ▸ hneg)).elim

/-- Evaluate the inverse letter at the reversed label.
Source: the signed word table in `RiemannAppendixAffineCutDefs`. -/
theorem eval_eq_inv_rev {G : Type*} [Group G] (γ : Fin 20 → G) (i : Fin 20) :
    eval γ i = (γ i.rev)⁻¹ := by
  have h : word i = [(i.rev, false)] := by
    revert i
    decide
  simp only [eval, h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Bool.false_eq_true, if_false, mul_one]

#print axioms mapped_stem_below_real_axis
#print axioms inverse_successor_product
#print axioms finite_circle_deformation_bound
#print axioms finite_slit_gap
#print axioms eval_eq_inv_rev
#print axioms slitPoint_strictMono
#print axioms slitPoint_im
#print axioms mem_slitBranch_coe
#print axioms exists_slit_plane_chart
#print axioms finite_label_distance
#print axioms moving_circle_based_homotopic
#print axioms finite_deformation_avoids_slitPoints

/-- Compare the inverted positive affine lasso with the positive finite slit lasso.
Source: the finite crossing calculation in the G34 affine-cut note. -/
theorem mapped_finite_lasso_homotopic_aux {C : Coordinate} (A : VerticalCut C)
    (S : SlitBasis C) (i : Fin 20) (j : Fin 19) (h : i.rev = j.succ) :
    Path.Homotopic ((A.lasso i).loop.map C.e.continuous) (S.lasso j).loop := by
  obtain ⟨e, he⟩ := exists_slit_plane_chart
  let f : C(↥(Set.range affineBranch)ᶜ, SlitPlane) :=
    ⟨e.symm ∘ C.e, e.symm.continuous.comp C.e.continuous⟩
  let k := (A.lasso i).stem.map f.continuous
  let c := (A.lasso i).circle.map f.continuous
  let k' := (S.lasso j).stem.map e.symm.continuous
  let c' := (S.lasso j).circle.map e.symm.continuous
  let r := A.radius i
  have hr : 0 < r := (A.small i).1
  have hrsmall : r < 1 / 100 := (A.small i).2
  obtain ⟨F, havoid, hclosed, hbelow, hF₁, hF₀⟩ := finite_inversion_deformation j r hr hrsmall
  have hc (t : unitInterval) : F (1, t) = (c t : ℂ) := by
    rw [hF₁]
    apply Eq.symm
    apply slit_plane_chart_symm_coe e he
    have hinv := C.hinv ((A.lasso i).circle t) _ (A.circle i t)
    change (C.e ((A.lasso i).circle t) : OnePoint ℂ) =
      ((1 / (positivePhase t * ((r : ℂ) * Complex.I) - ((j.val : ℂ) + 1)) : ℂ) : OnePoint ℂ)
    rw [hinv]
    change ((1 / ((i.val : ℂ) + positivePhase t * ((r : ℂ) * Complex.I) - 19) : ℂ) :
      OnePoint ℂ) = _
    have heq : (i.val : ℂ) + positivePhase t * ((r : ℂ) * Complex.I) - 19 =
        positivePhase t * ((r : ℂ) * Complex.I) - ((j.val : ℂ) + 1) := by
      linear_combination finite_label_distance h
    rw [heq]
  let y₀ : SlitPlane := ⟨F (0, 0), havoid (0, 0)⟩
  let d₀ : Path y₀ y₀ :=
    { toFun := fun t ↦ ⟨F (0, t), havoid (0, t)⟩
      continuous_toFun := (F.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
      source' := rfl
      target' := Subtype.ext (hclosed 0) }
  have hk (t : unitInterval) : k t ∈ slitStemRegion := mapped_stem_mem_slitStemRegion A e he i t
  have hk' (t : unitInterval) : k' t ∈ slitStemRegion := basis_stem_mem_slitStemRegion S e he j t
  have hx : f C.o ∈ slitStemRegion := by simpa only [k, Path.source] using hk 0
  have hy₀ : y₀ ∈ slitStemRegion := below_mem_slitStemRegion (hbelow 0)
  letI : ContractibleSpace slitStemRegion := slitStemRegion_contractible
  have hconn : IsPathConnected slitStemRegion :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  obtain ⟨k₀, hk₀⟩ := hconn.joinedIn (f C.o) hx y₀ hy₀
  have hm := plane_circle_family_based_homotopic k₀ k d₀ c F havoid hclosed
    (fun _ ↦ rfl) hc hk₀ hk (fun s ↦ below_mem_slitStemRegion (hbelow s))
  obtain ⟨v, _, hv, hcv⟩ := S.circle j
  let d : ℝ := (j.val : ℝ) + 1
  let u : ℂ := -((r : ℂ) * Complex.I) / ((j.val : ℂ) + 1) ^ 2
  have hd : 1 ≤ d := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hdc : (d : ℂ) = ((j.val : ℂ) + 1) := by
    simp only [d, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  have hu : u ≠ 0 := by
    rw [show u = -((r : ℂ) * Complex.I) / (d : ℂ) ^ 2 from by rw [hdc]]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
      Complex.I_ne_zero)) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by linarith)))
  have hur (l : Fin 19) (hl : l ≠ j) : ‖u‖ < |(slitPoint l).re - (slitPoint j).re| := by
    have hn : ‖(r : ℂ) * Complex.I‖ < 1 / 100 := by
      simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr] using hrsmall
    have hb := finite_circle_deformation_bound d hd ((r : ℂ) * Complex.I) hn 0
    have hd₂ : d + 1 = (j.val : ℝ) + 2 := by dsimp only [d]; ring
    rw [hd₂] at hb
    apply lt_of_lt_of_le ?_ (finite_slit_gap j l hl)
    simpa only [u, ← hdc, neg_div, norm_neg, Set.Icc.coe_zero, zero_smul, sub_zero, pow_two]
      using hb
  have hd₀ (t : unitInterval) : (d₀ t : ℂ) = slitPoint j + positivePhase t * u := hF₀ t
  have hc' (t : unitInterval) : (c' t : ℂ) = slitPoint j + positivePhase t * v :=
    slit_plane_chart_symm_coe e he _ _ (hcv t)
  have hcomp := hm.symm.trans (finite_circles_based_homotopic j k₀ k' d₀ c' u v
    hu hur hv hk₀ hk' hd₀ hc')
  have hmap := (hcomp.map (⟨e, e.continuous⟩ : C(SlitPlane, ↥(Set.range slitBranch)ᶜ))).pathCast
    (e.apply_symm_apply (C.e C.o)).symm (e.apply_symm_apply (C.e C.o)).symm
  have hl : (((k.trans (c.trans k.symm)).map e.continuous).cast
      (e.apply_symm_apply (C.e C.o)).symm (e.apply_symm_apply (C.e C.o)).symm) =
      (A.lasso i).loop.map C.e.continuous := by
    rw [show k.trans (c.trans k.symm) = (A.lasso i).loop.map f.continuous by
      simp only [PeripheralLasso.loop, Path.map_trans, Path.map_symm, k, c]]
    apply Path.ext
    funext t
    exact e.apply_symm_apply _
  have hr' : (((k'.trans (c'.trans k'.symm)).map e.continuous).cast
      (e.apply_symm_apply (C.e C.o)).symm (e.apply_symm_apply (C.e C.o)).symm) =
      (S.lasso j).loop := by
    rw [show k'.trans (c'.trans k'.symm) = (S.lasso j).loop.map e.symm.continuous by
      simp only [PeripheralLasso.loop, Path.map_trans, Path.map_symm, k', c']]
    apply Path.ext
    funext t
    exact e.apply_symm_apply _
  simpa only [hl, hr'] using hmap

/-- Read the inverted positive affine lasso at label 20 in the finite slit generators.
Source: the outer crossing calculation in the G34 affine-cut note. -/
theorem mapped_outer_lasso_class_aux {C : Coordinate} (A : VerticalCut C)
    (S : SlitBasis C) (i : Fin 20) (h : i.rev = 0) :
    FundamentalGroup.fromPath ⟦(A.lasso i).loop.map C.e.continuous⟧ =
      ((List.ofFn fun j : Fin 19 ↦ S.gamma j.succ).prod)⁻¹ := by
  obtain ⟨e, he⟩ := exists_slit_plane_chart
  let x : SlitPlane := e.symm (C.e C.o)
  let B : Set ℂ := Set.range slitPoint
  have hx : x ∈ slitStemRegion := zero_mem_slitStemRegion
    (slit_plane_chart_symm_coe e he (C.e C.o) 0 C.hzero)
  have hinj : Set.InjOn Complex.re B := by
    rintro _ ⟨j, rfl⟩ _ ⟨l, rfl⟩ hjl
    exact congrArg slitPoint (slitPoint_strictMono.injective hjl)
  obtain ⟨γ, hγ, ⟨n, J, R, L, hR, hRL, hbound, hJ, y, k, c, hk, hc, hout⟩, _⟩ :=
    RiemannRochTop_positive_basis_outer_relation B (Set.finite_range slitPoint)
      ⟨slitPoint 0, ⟨0, rfl⟩⟩ hinj x hx
  obtain ⟨g, hg⟩ := RiemannRochTop_homeomorph_pi1_map e.symm (C.e C.o)
  let point : Fin 19 → B := fun j ↦ ⟨slitPoint j, ⟨j, rfl⟩⟩
  have hgen (j : Fin 19) : g (S.gamma j.succ) = γ (point j) := by
    obtain ⟨ρ, w, hw, hρ, hdisk, z, k₀, c₀, hk₀, hc₀, hclass⟩ := hγ (point j)
    obtain ⟨v, _, hv, hcv⟩ := S.circle j
    have hwr (l : Fin 19) (hl : l ≠ j) :
        ‖w‖ < |(slitPoint l).re - (slitPoint j).re| := by
      apply hρ.trans_le
      rw [← norm_sub_slitPoint]
      apply le_of_not_gt
      intro hlt
      have hne : slitPoint l - slitPoint j ≠ 0 :=
        sub_ne_zero.mpr (fun heq ↦ hl (slitPoint_strictMono.injective (congrArg Complex.re heq)))
      apply hdisk _ hlt hne
      exact ⟨l, by change slitPoint l = slitPoint j + (slitPoint l - slitPoint j); ring⟩
    let k' := (S.lasso j).stem.map e.symm.continuous
    let c' := (S.lasso j).circle.map e.symm.continuous
    have hc' (t : unitInterval) : (c' t : ℂ) = slitPoint j + positivePhase t * v :=
      slit_plane_chart_symm_coe e he _ _ (hcv t)
    have hm := (finite_circles_based_homotopic j k₀ k' c₀ c' w v hw hwr hv hk₀
      (basis_stem_mem_slitStemRegion S e he j) hc₀ hc').symm
    rw [← S.represents j, hg, ← hclass]
    have heq : (S.lasso j).loop.map e.symm.continuous = k'.trans (c'.trans k'.symm) := by
      simp only [PeripheralLasso.loop, Path.map_trans, Path.map_symm, k', c']
    rw [heq]
    exact congrArg FundamentalGroup.fromPath
      (Quotient.sound (hm.trans (Path.Homotopic.trans_assoc k₀ c₀ k₀.symm).symm))
  obtain ⟨hn, henum⟩ := slit_ordered_enumeration J hJ
  have hn' : n = 18 := by omega
  subst n
  have henum' (j : Fin 19) : J j = point j := Subtype.ext (henum j)
  let f : C(↥(Set.range affineBranch)ᶜ, SlitPlane) :=
    ⟨e.symm ∘ C.e, e.symm.continuous.comp C.e.continuous⟩
  let kA := (A.lasso i).stem.map f.continuous
  let cA := (A.lasso i).circle.map f.continuous
  have hval : (i.val : ℂ) = 19 := by
    have hv := congrArg Fin.val h
    change i.rev.val = 0 at hv
    have hi := i.add_rev_cast
    rw [hv, Nat.add_zero] at hi
    exact_mod_cast hi
  let r := A.radius i
  have hr := (A.small i).1
  have hrsmall := (A.small i).2
  have hcA (t : unitInterval) :
      (cA t : ℂ) = positivePhase (unitInterval.symm t) * (((r⁻¹ : ℝ) : ℂ) * -Complex.I) := by
    apply slit_plane_chart_symm_coe e he
    have hi := C.hinv ((A.lasso i).circle t) _ (A.circle i t)
    change (C.e ((A.lasso i).circle t) : OnePoint ℂ) = _
    rw [hi]
    change ((1 / ((i.val : ℂ) + positivePhase t * ((r : ℂ) * Complex.I) - 19) : ℂ) :
      OnePoint ℂ) = _
    congr 1
    rw [hval, add_comm (19 : ℂ), add_sub_cancel_right, positivePhase_symm,
      one_div, mul_inv_rev, mul_inv_rev, Complex.inv_I, Complex.ofReal_inv]
    ring
  have hrInv : 2 < r⁻¹ := by
    rw [← one_div]
    apply (lt_div_iff₀ hr).2
    linarith
  have hR₁ : 1 ≤ R := by
    have hb := hbound (slitPoint 0) ⟨0, rfl⟩
    simpa only [show ‖slitPoint 0‖ = 1 by norm_num [slitPoint]] using hb
  have hL : 2 < L := by linarith
  have hcSymm (t : unitInterval) : (c.symm t : ℂ) =
      positivePhase (unitInterval.symm t) * (L : ℂ) := hc _
  have hm := outer_circles_based_homotopic kA k cA c.symm r⁻¹ L hrInv hL
    (mapped_stem_mem_slitStemRegion A e he i) hk hcA hcSymm
  apply g.injective
  rw [hg, map_inv, map_list_prod, List.map_ofFn]
  have ha : (((A.lasso i).loop.map C.e.continuous).map e.symm.continuous) =
      kA.trans (cA.trans kA.symm) := by
    simp only [Path.map_map, PeripheralLasso.loop, Path.map_trans, Path.map_symm, kA, cA, f]
  rw [ha]
  calc
    FundamentalGroup.fromPath ⟦kA.trans (cA.trans kA.symm)⟧ =
        FundamentalGroup.fromPath ⟦(k.trans c.symm).trans k.symm⟧ :=
      congrArg FundamentalGroup.fromPath
        (Quotient.sound (hm.trans (Path.Homotopic.trans_assoc k c.symm k.symm).symm))
    _ = _ := by
      rw [hout]
      apply congrArg Inv.inv
      apply congrArg List.prod
      apply congrArg List.ofFn
      funext j
      rw [henum', Function.comp_apply, hgen]

theorem clockwise_class_aux {C : Coordinate} (A : VerticalCut C) (S : SlitBasis C) (i : Fin 20) :
    (FundamentalGroup.fromPath ⟦(A.lasso i).loop.map C.e.continuous⟧)⁻¹ = eval S.gamma i := by
  rw [eval_eq_inv_rev]
  apply congrArg Inv.inv
  refine Fin.cases (motive := fun k ↦ i.rev = k →
    FundamentalGroup.fromPath ⟦(A.lasso i).loop.map C.e.continuous⟧ = S.gamma k) ?_ ?_ i.rev rfl
  · intro h
    rw [mapped_outer_lasso_class_aux A S i h]
    exact inverse_successor_product S.gamma S.relation
  · intro j h
    exact (congrArg FundamentalGroup.fromPath
      (Quotient.sound (mapped_finite_lasso_homotopic_aux A S i j h))).trans (S.represents j)

#print axioms clockwise_class_aux
#print axioms mapped_finite_lasso_homotopic_aux
#print axioms mapped_outer_lasso_class_aux

end HodgeLean.Foundations.Program.G34Native.AppendixAffineCut
