module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part10

@[expose] public section
set_option maxHeartbeats 400000
noncomputable section
open Manifold Set Filter Topology
open TauCeti.Contour
open MeasureTheory
open scoped ContDiff
namespace HodgeLean.Foundations.Program
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C]

section RiemannRochAnaMeromorphicDifferential
set_option backward.isDefEq.respectTransparency false
attribute [local instance] b3Forms_isManifold_real

/-- RiemannRochRR: vanishing of the new point coefficient places the restriction
in the smaller divisor's section range. -/
theorem RiemannRochRR_coefficient_kernel_restriction
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (p : C)
    (S : Finset C) (hDS : D.support ⊆ S)
    (hBS : (D + Finsupp.single p 1).support ⊆ S)
    (a : b4c_L (E := E) (D + Finsupp.single p 1))
    (ha : RiemannRochRR_L_coefficientLinear hE (D + Finsupp.single p 1) p
      (-(D p) - 1) a = 0) :
    RiemannRochAna_L_restrictOffFinset (E := E) (D + Finsupp.single p 1) S hBS a ∈
      LinearMap.range (RiemannRochAna_L_restrictOffFinset (E := E) D S hDS) := by
  have hm : a.1 ∈ (b4c_L (E := E) (D + Finsupp.single p 1) : Set _) := a.property
  rw [b4c_L_eq_restrictions_aux hE] at hm
  rcases hm with hz | ⟨F, hFn, _, hbound, hval⟩
  · have ha0 : a = 0 := Subtype.ext hz
    rw [ha0, map_zero]
    exact Submodule.zero_mem _
  · have hbp : ((-D p - 1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt
        (fun z : ℂ ↦ RiemannRochAna_L_scalarLinear (D + Finsupp.single p 1) a
          ((extChartAt 𝓘(ℂ, E) p).symm
            (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z))) 0 := by
      simpa [Finsupp.add_apply, Finsupp.single_eq_same, neg_add_rev, sub_eq_add_neg,
        add_comm] using RiemannRochAna_L_scalar_order_bound hE
          (D + Finsupp.single p 1) a p
    have hp := (RiemannRochRR_coefficient_zero_iff _
      (RiemannRochAna_L_scalar_meromorphic hE (D + Finsupp.single p 1) a p)
      (-D p - 1) hbp).mp ha
    rw [meromorphicOrderAt_congr
      (RiemannRochAna_L_scalar_germ hE (D + Finsupp.single p 1) a F hval p),
      ← RiemannRochAna_ord_eq_local hE F hFn p] at hp
    have hboundD : ∀ x, 0 ≤ b4c_ord E F x + D x := by
      intro x
      by_cases hx : x = p
      · subst x
        norm_cast at hp
        omega
      · have hh := hbound x
        simpa [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hx] using hh
    have hmem : (fun x : {x : C // x ∉ D.support} ↦ (F x.1).elim 0 id) ∈
        b4c_L (E := E) D := by
      change (fun x : {x : C // x ∉ D.support} ↦ (F x.1).elim 0 id) ∈
        (b4c_L (E := E) D : Set ({x : C // x ∉ D.support} → ℂ))
      rw [b4c_L_eq_restrictions_aux hE D]
      refine Or.inr ⟨F, hFn, ?_, hboundD, rfl⟩
      intro x hx
      apply RiemannRochAna_ne_infty_of_ord_nonneg hE F x
      simpa only [Finsupp.notMem_support_iff.mp hx, add_zero] using hboundD x
    refine ⟨⟨_, hmem⟩, ?_⟩
    funext x
    change (F x.1).elim 0 id = a.1 ⟨x.1, _⟩
    rw [hval]

/-- RiemannRochRR: A point increases section dimension by at most one. -/
theorem RiemannRochRR_step_le
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (p : C) :
    Module.finrank ℂ (b4c_L (E := E) (D + Finsupp.single p 1)) ≤ Module.finrank ℂ (b4c_L (E := E) (D)) + 1 := by
  classical
  let B := D + Finsupp.single p 1
  let S := D.support ∪ B.support
  have hDS : D.support ⊆ S := Finset.subset_union_left
  have hBS : B.support ⊆ S := Finset.subset_union_right
  let f := RiemannRochAna_L_restrictOffFinset (E := E) D S hDS
  let g := RiemannRochAna_L_restrictOffFinset (E := E) B S hBS
  let T := RiemannRochRR_L_coefficientLinear hE B p (-D p - 1)
  letI := RiemannRochAna_L_finite hE B
  letI := RiemannRochAna_L_finite hE D
  have hf : Function.Injective f :=
    RiemannRochAna_L_restrictOffFinset_injective hE D S hDS
  have hg : Function.Injective g :=
    RiemannRochAna_L_restrictOffFinset_injective hE B S hBS
  let j : LinearMap.ker T →ₗ[ℂ] LinearMap.range f :=
    (g.comp (LinearMap.ker T).subtype).codRestrict _ (by
      intro a
      exact RiemannRochRR_coefficient_kernel_restriction hE D p S hDS hBS a.1
        (LinearMap.mem_ker.mp a.property))
  have hj : Function.Injective j := by
    intro a b h
    apply Subtype.ext
    apply hg
    exact congrArg Subtype.val h
  have hk := LinearMap.finrank_le_finrank_of_injective hj
  have he := (LinearEquiv.ofInjective f hf).finrank_eq
  have hr := T.finrank_range_add_finrank_ker
  have ht := Submodule.finrank_le (LinearMap.range T)
  have ht' : Module.finrank ℂ (LinearMap.range T) ≤ 1 := by
    simpa using ht
  change Module.finrank ℂ (LinearMap.ker T) ≤ Module.finrank ℂ (LinearMap.range f) at hk
  change Module.finrank ℂ (b4c_L (E := E) B) ≤ Module.finrank ℂ (b4c_L (E := E) D) + 1
  omega

/-- RiemannRochRR: the coefficient kernel has at most the smaller section dimension. -/
theorem RiemannRochRR_coefficient_ker_finrank_le
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (p : C) :
    Module.finrank ℂ (LinearMap.ker
      (RiemannRochRR_L_coefficientLinear hE (D + Finsupp.single p 1) p (-D p - 1))) ≤
      Module.finrank ℂ (b4c_L (E := E) D) := by
  classical
  let B := D + Finsupp.single p 1
  let S := D.support ∪ B.support
  have hDS : D.support ⊆ S := Finset.subset_union_left
  have hBS : B.support ⊆ S := Finset.subset_union_right
  let f := RiemannRochAna_L_restrictOffFinset (E := E) D S hDS
  let g := RiemannRochAna_L_restrictOffFinset (E := E) B S hBS
  let T := RiemannRochRR_L_coefficientLinear hE B p (-D p - 1)
  letI := RiemannRochAna_L_finite hE B
  letI := RiemannRochAna_L_finite hE D
  have hf : Function.Injective f :=
    RiemannRochAna_L_restrictOffFinset_injective hE D S hDS
  have hg : Function.Injective g :=
    RiemannRochAna_L_restrictOffFinset_injective hE B S hBS
  let j : LinearMap.ker T →ₗ[ℂ] LinearMap.range f :=
    (g.comp (LinearMap.ker T).subtype).codRestrict _ (by
      intro a
      exact RiemannRochRR_coefficient_kernel_restriction hE D p S hDS hBS a.1
        (LinearMap.mem_ker.mp a.property))
  have hj : Function.Injective j := by
    intro a b h
    apply Subtype.ext
    apply hg
    exact congrArg Subtype.val h
  have hk := LinearMap.finrank_le_finrank_of_injective hj
  have he := (LinearEquiv.ofInjective f hf).finrank_eq
  change Module.finrank ℂ (LinearMap.ker T) ≤ Module.finrank ℂ (b4c_L (E := E) D)
  omega

/-- RiemannRochRR: a strict point increment supplies a meromorphic section
whose order reaches the new bound at that point. -/
theorem RiemannRochRR_exists_exact_order
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (p : C)
    (hlt : Module.finrank ℂ (b4c_L (E := E) D) <
      Module.finrank ℂ (b4c_L (E := E) (D + Finsupp.single p 1))) :
    ∃ F : b4c_MeroFun E C, (∃ x, F x ≠ (0 : ℂ)) ∧
      (∀ x : C, 0 ≤ b4c_ord E F x + (D + Finsupp.single p 1 : C →₀ ℤ) x) ∧
      b4c_ord E F p = -D p - 1 := by
  let B := D + Finsupp.single p 1
  let T := RiemannRochRR_L_coefficientLinear hE B p (-D p - 1)
  have hk := RiemannRochRR_coefficient_ker_finrank_le hE D p
  have hex : ∃ a, T a ≠ 0 := by
    by_contra hn
    have hT : T = 0 := by
      ext a
      exact not_not.mp (fun h ↦ hn ⟨a, h⟩)
    change Module.finrank ℂ (LinearMap.ker T) ≤ _ at hk
    rw [hT, LinearMap.ker_zero, finrank_top] at hk
    exact (not_le.mpr hlt) hk
  obtain ⟨a, ha⟩ := hex
  have hm : a.1 ∈ (b4c_L (E := E) B : Set _) := a.property
  rw [b4c_L_eq_restrictions_aux hE] at hm
  rcases hm with hz | ⟨F, hFn, _, hbound, hval⟩
  · have ha0 : a = 0 := Subtype.ext hz
    exact (ha (by rw [ha0, map_zero])).elim
  · refine ⟨F, hFn, hbound, ?_⟩
    have hb : -D p - 1 ≤ b4c_ord E F p := by
      have hh := hbound p
      simp only [B, Finsupp.add_apply, Finsupp.single_eq_same] at hh
      omega
    have he : meromorphicOrderAt
        (fun z : ℂ ↦ RiemannRochAna_L_scalarLinear B a
          ((extChartAt 𝓘(ℂ, E) p).symm
            (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z))) 0 =
        (b4c_ord E F p : WithTop ℤ) := by
      rw [meromorphicOrderAt_congr (RiemannRochAna_L_scalar_germ hE B a F hval p),
        ← RiemannRochAna_ord_eq_local hE F hFn p]
    have hbp : ((-D p - 1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt
        (fun z : ℂ ↦ RiemannRochAna_L_scalarLinear B a
          ((extChartAt 𝓘(ℂ, E) p).symm
            (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE z))) 0 := by
      rw [he]
      exact_mod_cast hb
    have hh := (RiemannRochRR_coefficient_zero_iff _
      (RiemannRochAna_L_scalar_meromorphic hE B a p) (-D p - 1) hbp).not.mp ha
    rw [he] at hh
    norm_cast at hh
    omega


/-- RiemannRochRR: multiplying two meromorphic functions and a meromorphic
form gives a meromorphic form, with its scalar values filled by zero at poles. -/
noncomputable def RiemannRochRR_productForm
    (hE : Module.finrank ℂ E = 1) (F G : b4c_MeroFun E C)
    (w : b4c_MeroForm E C hE) : b4c_MeroForm E C hE :=
  ⟨fun p ↦ (F p.proj).elim 0 id * (G p.proj).elim 0 id * w p, by
    refine ⟨?_, ?_⟩
    · intro x a v u
      dsimp only
      rw [w.property.1 x a v u]
      ring
    · intro x
      exact ((RiemannRochAna_sphere_map_meromorphic hE F F.property.1 x).mul
        (RiemannRochAna_sphere_map_meromorphic hE G G.property.1 x)).mul (w.property.2 x)⟩

/-- RiemannRochRR: Complementary point increments cannot both increase dimension. -/
theorem RiemannRochRR_not_both
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (p : C)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    ¬ (Module.finrank ℂ (b4c_L (E := E) (D)) < Module.finrank ℂ (b4c_L (E := E) (D + Finsupp.single p 1)) ∧
      Module.finrank ℂ (b4c_L (E := E) (b4c_divForm (hE := hE) w - D - Finsupp.single p 1)) < Module.finrank ℂ (b4c_L (E := E) (b4c_divForm (hE := hE) w - D))) := by
  rintro ⟨hD, hK⟩
  obtain ⟨F, hFn, hF, hFp⟩ := RiemannRochRR_exists_exact_order hE D p hD
  have hK' : Module.finrank ℂ (b4c_L (E := E)
      (b4c_divForm (hE := hE) w - D - Finsupp.single p 1)) <
      Module.finrank ℂ (b4c_L (E := E)
        ((b4c_divForm (hE := hE) w - D - Finsupp.single p 1) + Finsupp.single p 1)) := by
    rw [sub_add_cancel]
    exact hK
  obtain ⟨G, hGn, hG, hGp⟩ := RiemannRochRR_exists_exact_order hE
    (b4c_divForm (hE := hE) w - D - Finsupp.single p 1) p hK'
  simp only [sub_add_cancel] at hG
  let η := RiemannRochRR_productForm hE F G w
  have ho (x : C) : meromorphicOrderAt (HurwitzPrymRR_loc hE η x) 0 =
      ((b4c_ord E F x + b4c_ord E G x + b4c_divForm (hE := hE) w x : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt
      ((RiemannRochAna_functionLocal hE F x * RiemannRochAna_functionLocal hE G x) *
        HurwitzPrymRR_loc hE w x) 0 = _
    have hf : MeromorphicAt (RiemannRochAna_functionLocal hE F x) 0 :=
      RiemannRochAna_sphere_map_meromorphic hE F F.property.1 x
    have hg : MeromorphicAt (RiemannRochAna_functionLocal hE G x) 0 :=
      RiemannRochAna_sphere_map_meromorphic hE G G.property.1 x
    rw [meromorphicOrderAt_mul (hf.mul hg) (w.property.2 x),
      meromorphicOrderAt_mul hf hg,
      ← RiemannRochAna_ord_eq_local hE F hFn x,
      ← RiemannRochAna_ord_eq_local hE G hGn x,
      ← RiemannRochAna_coe_divForm_apply hE w
        (b4c_meroForm_orderSupport_finite_aux hE w) x
        (RiemannRochAna_meroForm_order_ne_top hE w hw hgw x),
      ← WithTop.coe_add, ← WithTop.coe_add]
  have hp : meromorphicOrderAt (HurwitzPrymRR_loc hE η p) 0 = -1 := by
    rw [ho]
    have he : b4c_ord E F p + b4c_ord E G p + b4c_divForm (hE := hE) w p = -1 := by
      simp only [Finsupp.sub_apply, Finsupp.single_eq_same] at hGp
      omega
    rw [he]
    rfl
  have hz (x : C) (hx : x ≠ p) : b4c_res (hE := hE) η x = 0 := by
    apply residue_eq_zero_of_meromorphicOrderAt_nonneg
    rw [ho]
    have hf := hF x
    have hg := hG x
    simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hx), add_zero] at hf
    simp only [Finsupp.sub_apply] at hg
    exact_mod_cast (show 0 ≤ b4c_ord E F x + b4c_ord E G x + b4c_divForm (hE := hE) w x by omega)
  have hs : b4c_res (hE := hE) η p = 0 := by
    have hh := b4c_residue_sum_aux hE η
    rwa [finsum_eq_single _ p hz] at hh
  change residue (HurwitzPrymRR_loc hE η p) 0 = 0 at hs
  rw [residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one hp] at hs
  exact (η.property.2 p).meromorphicTrailingCoeffAt_ne_zero (by rw [hp]; simp) hs

/-- RiemannRochRR: The dimension difference increases by at most one. -/
theorem RiemannRochRR_chi_step
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (p : C)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    RiemannRochRR_chi (E := E) (b4c_divForm (hE := hE) w) (D + Finsupp.single p 1) -
      RiemannRochRR_chi (E := E) (b4c_divForm (hE := hE) w) (D) ≤ 1 := by
  have h₁ := RiemannRochRR_step_le hE D p
  have h₂ := RiemannRochRR_step_le hE
    (b4c_divForm (hE := hE) w - D - Finsupp.single p 1) p
  rw [sub_add_cancel] at h₂
  have hn := RiemannRochRR_not_both hE D p w hw hgw
  unfold RiemannRochRR_chi
  rw [sub_add_eq_sub_sub]
  omega

/-- RiemannRochRR: The effective identity in dimension-difference notation. -/
theorem RiemannRochRR_chi_effective
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (hD : ∀ x, 0 ≤ D x)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    RiemannRochRR_chi (E := E) (b4c_divForm (hE := hE) w) (D) =
      b4c_deg D - Module.finrank ℂ (b3_HolForm E C) + 1 := by
  exact RiemannRochAna_riemannRoch_effective hE D hD w hw hgw

/-- RiemannRochRR: summing the point inequality up to an effective majorant
gives the Riemann--Roch lower bound for any divisor. -/
theorem RiemannRochRR_chi_lower
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    b4c_deg D - Module.finrank ℂ (b3_HolForm E C) + 1 ≤
      RiemannRochRR_chi (E := E) (b4c_divForm (hE := hE) w) D := by
  let B : C →₀ ℤ := D ⊔ 0
  have hB : ∀ x, 0 ≤ B x := fun _ ↦ le_sup_right
  have hDB : ∀ x, 0 ≤ (B - D) x := fun x ↦ sub_nonneg.mpr le_sup_left
  have hs := RiemannRochRR_effective_increment
    (RiemannRochRR_chi (E := E) (b4c_divForm (hE := hE) w))
    (fun A p ↦ by have hh := RiemannRochRR_chi_step hE A p w hw hgw; omega)
    D (B - D) hDB
  rw [add_sub_cancel, RiemannRochRR_chi_effective hE B hB w hw hgw,
    RiemannRochAna_deg_sub] at hs
  omega


/-- RiemannRochRR: Exchanging complementary divisors negates their dimension difference. -/
theorem RiemannRochRR_chi_dual
    (K D : C →₀ ℤ) :
    RiemannRochRR_chi (E := E) K (K - D) = -RiemannRochRR_chi (E := E) K D := by
  unfold RiemannRochRR_chi
  rw [sub_sub_cancel]
  omega

/-- RiemannRochRR: duality converts the lower bound into an upper bound
that retains the canonical degree. -/
theorem RiemannRochRR_chi_upper
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    RiemannRochRR_chi (E := E) (b4c_divForm (hE := hE) w) D ≤
      b4c_deg D - b4c_deg (b4c_divForm (hE := hE) w) +
        Module.finrank ℂ (b3_HolForm E C) - 1 := by
  have h := RiemannRochRR_chi_lower hE (b4c_divForm (hE := hE) w - D) w hw hgw
  rw [RiemannRochRR_chi_dual, RiemannRochAna_deg_sub] at h
  omega

theorem b4c_riemannRoch_aux [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    (Module.finrank ℂ (b4c_L (E := E) D) : ℤ) - Module.finrank ℂ
      (b4c_L (E := E) (b4c_divForm (hE := hE) w - D)) =
        b4c_deg D - Module.finrank ℂ (b3_HolForm E C) + 1 := by
  have hdeg : b4c_deg (b4c_divForm (hE := hE) w) =
      2 * (Module.finrank ℂ (b3_HolForm E C) : ℤ) - 2 := by
    by_cases hg : Module.finrank ℂ (b3_HolForm E C) = 0
    · simpa only [hg, Nat.cast_zero, mul_zero, zero_sub] using
        RiemannRochRR_canonical_degree_of_genus_zero hE w hw hgw hg
    · exact RiemannRochRR_canonical_degree_of_genus_pos hE w hw hgw (Nat.pos_of_ne_zero hg)
  have hlo := RiemannRochRR_chi_lower hE D w hw hgw
  have hhi := RiemannRochRR_chi_upper hE D w hw hgw
  rw [hdeg] at hhi
  change RiemannRochRR_chi (E := E) (b4c_divForm (hE := hE) w) D = _
  omega

/-- The Riemann--Roch space of the zero divisor consists of constants and has dimension one. -/
lemma RiemannRochEichler_L_zero_finrank [CompactSpace C] [ConnectedSpace C] :
    Module.finrank ℂ (b4c_L (E := E) (0 : C →₀ ℤ)) = 1 := by
  classical
  let x₀ : C := Classical.choice inferInstance
  let U := {x : C // x ∉ (0 : C →₀ ℤ).support}
  have hspace : b4c_L (E := E) (0 : C →₀ ℤ) = ℂ ∙ (1 : U → ℂ) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro g ⟨f, _, hf, _, rfl⟩
      have hconst (x : C) : f x = f x₀ := by
        by_contra hx
        obtain ⟨y, hy⟩ := b4cov_surjective (by simp : Module.finrank ℂ ℂ = 1)
          f f.property.1 ⟨x, x₀, hx⟩ OnePoint.infty
        exact hf y (by simp) hy
      refine Submodule.mem_span_singleton.mpr ⟨(f x₀).elim 0 id, ?_⟩
      funext x
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hconst x.1]
    · apply Submodule.span_le.mpr
      rintro g (rfl : g = 1)
      apply Submodule.subset_span
      let f : b4c_MeroFun E C :=
        ⟨fun _ ↦ (1 : ℂ), contMDiff_const, x₀, OnePoint.coe_ne_infty 1⟩
      refine ⟨f, ?_, ?_, ?_, ?_⟩
      · refine ⟨x₀, ?_⟩
        change ((1 : ℂ) : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ)
        simp
      · intro x hx
        exact OnePoint.coe_ne_infty 1
      · intro x
        change 0 ≤ b4c_ord E (fun _ : C ↦ ((1 : ℂ) : OnePoint ℂ)) x + 0
        simp [b4c_ord]
      · rfl
  rw [hspace]
  apply finrank_span_singleton
  intro h
  have hx := congrFun h (⟨x₀, by simp⟩ : U)
  exact one_ne_zero hx


/-- Riemann--Roch gives at least genus plus one sections after adding two points to a canonical divisor. -/
lemma RiemannRochEichler_two_point_finrank [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤)
    (p q : C) :
    Module.finrank ℂ (b3_HolForm E C) + 1 ≤ Module.finrank ℂ
      (b4c_L (E := E) (b4c_divForm (hE := hE) w + Finsupp.single p 1 + Finsupp.single q 1)) := by
  let K := b4c_divForm (hE := hE) w
  let D := K + Finsupp.single p 1 + Finsupp.single q 1
  have h0 := b4c_riemannRoch_aux hE (0 : C →₀ ℤ) w hw hgw
  have hK := b4c_riemannRoch_aux hE K w hw hgw
  have hD := b4c_riemannRoch_aux hE D w hw hgw
  have hzero : b4c_deg (0 : C →₀ ℤ) = 0 := rfl
  rw [sub_zero, RiemannRochEichler_L_zero_finrank, hzero] at h0
  change (Module.finrank ℂ (b4c_L (E := E) K) : ℤ) -
    Module.finrank ℂ (b4c_L (E := E) (K - K)) = _ at hK
  rw [sub_self, RiemannRochEichler_L_zero_finrank] at hK
  have hdeg : b4c_deg D = b4c_deg K + 1 + 1 := by
    simp [D, b4c_deg, Finsupp.sum_add_index]
  rw [hdeg] at hD
  have hn : (0 : ℤ) ≤ Module.finrank ℂ (b4c_L (E := E) (K - D)) := Int.natCast_nonneg _
  change Module.finrank ℂ (b3_HolForm E C) + 1 ≤ Module.finrank ℂ (b4c_L (E := E) D)
  change (1 : ℤ) - Module.finrank ℂ (b4c_L (E := E) K) = _ at h0
  change (Module.finrank ℂ (b4c_L (E := E) D) : ℤ) -
    Module.finrank ℂ (b4c_L (E := E) (K - D)) = _ at hD
  omega


/-- Two distinct points support a meromorphic differential with prescribed opposite unit residues. -/
lemma RiemannRochEichler_third_kind [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (p q : C) (hpq : p ≠ q) :
    ∃ w : b4c_MeroForm E C hE,
      b4c_res (hE := hE) w p = -1 ∧ b4c_res (hE := hE) w q = 1 ∧
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0) ∧
      ∀ x, x ≠ p → x ≠ q → 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 := by
  classical
  obtain ⟨w, hw, hgw⟩ := b4c_exists_meroForm_aux (C := C) hE
  let K := b4c_divForm (hE := hE) w
  let D := K + Finsupp.single p 1 + Finsupp.single q 1
  obtain ⟨M, hM, hm⟩ := RiemannRochEichler_L_mul_linear hE D w
  have hbound (g : b4c_L (E := E) D) (x : C) :
      ((K x - D x : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (HurwitzPrymRR_loc hE (M g) x) 0 := by
    have he : M g = fun t ↦ if ht : t.1 ∉ D.support then g.1 ⟨t.1, ht⟩ * w t else 0 :=
      funext (hM g)
    rw [he]
    exact RiemannRochEichler_L_mul_order hE D w hgw g x
  apply RiemannRochEichler_third_kind_of_family hE M hm p q hpq
  · intro g x
    apply le_trans (b := ((K x - D x : ℤ) : WithTop ℤ)) _ (hbound g x)
    have hi : (-1 : ℤ) ≤ K x - D x := by
      by_cases hxp : x = p
      · subst x
        simp [D, Finsupp.single_apply, hpq, Ne.symm hpq]
      · by_cases hxq : x = q
        · subst x
          simp [D, Finsupp.single_apply, hpq, Ne.symm hpq]
        · simp [D, Finsupp.single_apply, Ne.symm hxp, Ne.symm hxq]
    have hc : (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) := by norm_cast
    rw [hc]
    exact WithTop.coe_le_coe.mpr hi
  · intro g x hxp hxq
    have he : K x - D x = 0 := by
      simp [D, Finsupp.single_apply, Ne.symm hxp, Ne.symm hxq]
    simpa only [he, WithTop.coe_zero] using hbound g x
  · exact RiemannRochEichler_L_mul_germ_separating hE D w
      (RiemannRochEichler_finite_orders hE w hgw) M hM
  · have hd := RiemannRochEichler_two_point_finrank hE w hw hgw p q
    exact Nat.lt_of_succ_le hd


/-- At finitely many points without poles, changing fibre values makes the coefficients analytic. -/
lemma RiemannRochEichler_regularize_finite [T1Space C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (S : Set C) (hS : S.Finite)
    (ho : ∀ p ∈ S, 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0) :
    ∃ w' : b4c_MeroForm E C hE,
      (∀ p, HurwitzPrymRR_loc hE w' p =ᶠ[𝓝[≠] 0] HurwitzPrymRR_loc hE w p) ∧
      ∀ p ∈ S, AnalyticAt ℂ (HurwitzPrymRR_loc hE w' p) 0 := by
  classical
  have hex (p : C) : ∃ g : ℂ → ℂ, p ∈ S →
      AnalyticAt ℂ g 0 ∧ HurwitzPrymRR_loc hE w p =ᶠ[𝓝[≠] 0] g := by
    by_cases hp : p ∈ S
    · obtain ⟨g, hg, he⟩ := (w.property.2 p).meromorphicOrderAt_nonneg_iff.mp (ho p hp)
      exact ⟨g, fun _ ↦ ⟨hg, he⟩⟩
    · exact ⟨0, fun h ↦ (hp h).elim⟩
  choose g hg using hex
  let L := b4cov_lineEquiv hE
  let W : TangentBundle 𝓘(ℂ, E) C → ℂ :=
    fun t ↦ if t.1 ∈ S then L.symm t.2 * g t.1 0 else w t
  have hW : HurwitzPrymRR_IsLinear W := by
    intro p a u v
    change E at u v
    by_cases hp : p ∈ S
    · change (if p ∈ S then _ else _) = a * (if p ∈ S then _ else _) +
        (if p ∈ S then _ else _)
      simp only [if_pos hp]
      change L.symm (a • (u : E) + (v : E)) * g p 0 =
        a * (L.symm (u : E) * g p 0) + L.symm (v : E) * g p 0
      rw [map_add, map_smul]
      simp only [smul_eq_mul]
      ring
    · change (if p ∈ S then _ else _) = a * (if p ∈ S then _ else _) +
        (if p ∈ S then _ else _)
      simp only [if_neg hp]
      exact w.property.1 p a u v
  have he : ∀ p, HurwitzPrymRR_loc hE W p =ᶠ[𝓝[≠] 0] HurwitzPrymRR_loc hE w p :=
    RiemannRochEichler_loc_congr_off_finite hE S hS W w (by
      intro p hp u
      exact if_neg hp)
  refine ⟨⟨W, hW, fun p ↦ (w.property.2 p).congr (he p).symm⟩, he, ?_⟩
  intro p hp
  have heq := (he p).trans (hg p hp).2
  have hz : HurwitzPrymRR_loc hE W p 0 = g p 0 := by
    change W ⟨(extChartAt 𝓘(ℂ, E) p).symm
      (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE 0), _⟩ = _
    rw [map_zero, add_zero, extChartAt_to_inv, b4cov_vec_self]
    change (if p ∈ S then L.symm (L 1) * g p 0 else _) = _
    rw [if_pos hp, ContinuousLinearEquiv.symm_apply_apply, one_mul]
  exact (hg p hp).1.congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE heq hz).symm


/-- Subtracting a holomorphic differential preserves meromorphy and every residue. -/
lemma RiemannRochEichler_sub_holForm (hE : Module.finrank ℂ E = 1)
    (w : b4c_MeroForm E C hE) (v : b3_HolForm E C) :
    b4c_IsMeroForm hE (fun t ↦ w t - v.1 t) ∧
      ∀ p, b4c_res (hE := hE) (fun t ↦ w t - v.1 t) p = b4c_res (hE := hE) w p := by
  have hloc (p : C) : HurwitzPrymRR_loc hE (fun t ↦ w t - v.1 t) p =
      HurwitzPrymRR_loc hE w p - HurwitzPrymRR_loc hE v p := rfl
  constructor
  · refine ⟨?_, fun p ↦ ?_⟩
    · intro x a u t
      change w ⟨x, a • u + t⟩ - v.1 ⟨x, a • u + t⟩ = _
      rw [w.property.1 x a u t, v.property.2 x a u t]
      ring
    · rw [hloc]
      exact (w.property.2 p).sub (RiemannRochEichler_loc_analytic hE v p).meromorphicAt
  · intro p
    change residue (HurwitzPrymRR_loc hE (fun t ↦ w t - v.1 t) p) 0 = _
    rw [hloc, residue_sub (w.property.2 p)
      (RiemannRochEichler_loc_analytic hE v p).meromorphicAt,
      residue_eq_zero_of_analyticAt (RiemannRochEichler_loc_analytic hE v p), sub_zero]
    rfl


/-- A normalized evaluation basis removes auxiliary values without altering residues. -/
lemma RiemannRochEichler_normalize_meroForm (hE : Module.finrank ℂ E = 1)
    {ι : Type} [Fintype ι] (p : ι → C) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (p i) (b j) = if i = j then 1 else 0)
    (w : b4c_MeroForm E C hE) :
    ∃ (v : b3_HolForm E C) (w' : b4c_MeroForm E C hE),
      (∀ t, w' t = w t - v.1 t) ∧
      (∀ i, w' ⟨p i, b4cov_lineEquiv hE 1⟩ = 0) ∧
      ∀ x, b4c_res (hE := hE) w' x = b4c_res (hE := hE) w x := by
  classical
  let v : b3_HolForm E C := ∑ j, w ⟨p j, b4cov_lineEquiv hE 1⟩ • b j
  obtain ⟨hm, hr⟩ := RiemannRochEichler_sub_holForm hE w v
  refine ⟨v, ⟨fun t ↦ w t - v.1 t, hm⟩, fun _ ↦ rfl, ?_, hr⟩
  intro i
  change w ⟨p i, b4cov_lineEquiv hE 1⟩ - RiemannRochEichler_eval hE (p i) v = 0
  have hv : RiemannRochEichler_eval hE (p i) v = w ⟨p i, b4cov_lineEquiv hE 1⟩ := by
    simp only [v, map_sum, map_smul, hb, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hv, sub_self]


/-- Holomorphic normalization preserves simple poles and regularity at the auxiliary points. -/
lemma RiemannRochEichler_normalize_simple_poles (hE : Module.finrank ℂ E = 1)
    {ι : Type} [Fintype ι] (p : ι → C) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (p i) (b j) = if i = j then 1 else 0)
    (w : b4c_MeroForm E C hE)
    (ho : ∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0)
    (ha : ∀ i, AnalyticAt ℂ (HurwitzPrymRR_loc hE w (p i)) 0) :
    ∃ w' : b4c_MeroForm E C hE,
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w' x) 0) ∧
      (∀ i, AnalyticAt ℂ (HurwitzPrymRR_loc hE w' (p i)) 0) ∧
      (∀ i, w' ⟨p i, b4cov_lineEquiv hE 1⟩ = 0) ∧
      ∀ x, b4c_res (hE := hE) w' x = b4c_res (hE := hE) w x := by
  obtain ⟨v, w', he, hz, hr⟩ := RiemannRochEichler_normalize_meroForm hE p b hb w
  have hloc (x : C) : HurwitzPrymRR_loc hE w' x =
      HurwitzPrymRR_loc hE w x - HurwitzPrymRR_loc hE v x := by
    funext z
    exact he _
  refine ⟨w', ?_, ?_, hz, hr⟩
  · intro x
    rw [hloc, sub_eq_add_neg]
    have hv := (RiemannRochEichler_loc_analytic hE v x).neg
    have hn : (-1 : WithTop ℤ) ≤ 0 := by
      have hc : (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) := by norm_cast
      rw [hc, show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_le_coe]
      omega
    exact (le_min (ho x) (hn.trans hv.meromorphicOrderAt_nonneg)).trans
        (meromorphicOrderAt_add (w.property.2 x) hv.meromorphicAt)
  · intro i
    rw [hloc]
    exact (ha i).sub (RiemannRochEichler_loc_analytic hE v (p i))


/-- Third-kind differentials can be normalized at a prescribed holomorphic evaluation basis. -/
lemma RiemannRochEichler_normalized_third_kind
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (a : ι → C) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (a i) (b j) = if i = j then 1 else 0)
    (p q : C) (hpq : p ≠ q) (hap : ∀ i, a i ≠ p) (haq : ∀ i, a i ≠ q) :
    ∃ w : b4c_MeroForm E C hE,
      b4c_res (hE := hE) w p = -1 ∧ b4c_res (hE := hE) w q = 1 ∧
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0) ∧
      (∀ x, x ≠ p → x ≠ q → 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0) ∧
      (∀ i, AnalyticAt ℂ (HurwitzPrymRR_loc hE w (a i)) 0) ∧
      ∀ i, w ⟨a i, b4cov_lineEquiv hE 1⟩ = 0 := by
  obtain ⟨w, hp, hq, ho, hout⟩ := RiemannRochEichler_third_kind hE p q hpq
  obtain ⟨v, he, ha⟩ := RiemannRochEichler_regularize_finite hE w (Set.range a)
    (Set.finite_range a) (by rintro x ⟨i, rfl⟩; exact hout (a i) (hap i) (haq i))
  have hvord (x : C) : meromorphicOrderAt (HurwitzPrymRR_loc hE v x) 0 =
      meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 := meromorphicOrderAt_congr (he x)
  have hvres (x : C) : b4c_res (hE := hE) v x = b4c_res (hE := hE) w x :=
    residue_congr_nhdsNE (he x)
  obtain ⟨u, huo, hua, huz, hur⟩ := RiemannRochEichler_normalize_simple_poles hE a b hb v
    (fun x ↦ by rw [hvord]; exact ho x) (fun i ↦ ha (a i) ⟨i, rfl⟩)
  refine ⟨u, (hur p).trans ((hvres p).trans hp),
    (hur q).trans ((hvres q).trans hq), huo, ?_, hua, huz⟩
  intro x hxp hxq
  apply (u.property.2 x).meromorphicOrderAt_nonneg_iff.mpr
  apply (RiemannRochEichler_simple_pole_removable (u.property.2 x) (huo x)).mp
  change b4c_res (hE := hE) u x = 0
  rw [hur, hvres]
  exact residue_eq_zero_of_meromorphicOrderAt_nonneg (hout x hxp hxq)


/-- The centred coefficient at zero is the differential evaluated on the chosen unit vector. -/
lemma RiemannRochEichler_loc_zero (hE : Module.finrank ℂ E = 1)
    (w : TangentBundle 𝓘(ℂ, E) C → ℂ) (p : C) :
    HurwitzPrymRR_loc hE w p 0 = w ⟨p, b4cov_lineEquiv hE 1⟩ := by
  change w ⟨(extChartAt 𝓘(ℂ, E) p).symm
    (extChartAt 𝓘(ℂ, E) p p + b4cov_lineEquiv hE 0), _⟩ = _
  rw [map_zero, add_zero, extChartAt_to_inv, b4cov_vec_self]


/-- Differential germs have representatives analytic away from a prescribed pole set. -/
lemma RiemannRochEichler_regularize_off_poles [T1Space C] [CompactSpace C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE) (P : Set C)
    (ho : ∀ p ∉ P, 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w p) 0) :
    ∃ v : b4c_MeroForm E C hE,
      (∀ p, HurwitzPrymRR_loc hE v p =ᶠ[𝓝[≠] 0] HurwitzPrymRR_loc hE w p) ∧
      (∀ p ∉ P, AnalyticAt ℂ (HurwitzPrymRR_loc hE v p) 0) ∧
      ∀ p, AnalyticAt ℂ (HurwitzPrymRR_loc hE w p) 0 →
        ∀ u, v ⟨p, u⟩ = w ⟨p, u⟩ := by
  classical
  let S := {p : C | ¬ AnalyticAt ℂ (HurwitzPrymRR_loc hE w p) 0} \ P
  have hS : S.Finite := (RiemannRochEichler_nonanalytic_finite hE w).sdiff
  obtain ⟨v, hv, hva⟩ := RiemannRochEichler_regularize_finite hE w S hS
    (fun p hp ↦ ho p hp.2)
  let W : TangentBundle 𝓘(ℂ, E) C → ℂ := fun t ↦ if t.1 ∈ S then v t else w t
  have hW : HurwitzPrymRR_IsLinear W := by
    intro p a u t
    change (if p ∈ S then _ else _) = a * (if p ∈ S then _ else _) +
      (if p ∈ S then _ else _)
    by_cases hp : p ∈ S
    · simp only [if_pos hp]
      exact v.property.1 p a u t
    · simp only [if_neg hp]
      exact w.property.1 p a u t
  have he : ∀ p, HurwitzPrymRR_loc hE W p =ᶠ[𝓝[≠] 0] HurwitzPrymRR_loc hE w p :=
    RiemannRochEichler_loc_congr_off_finite hE S hS W w (by
      intro p hp u
      exact if_neg hp)
  refine ⟨⟨W, hW, fun p ↦ (w.property.2 p).congr (he p).symm⟩, he, ?_, ?_⟩
  · intro p hp
    by_cases hpS : p ∈ S
    · have heq := (he p).trans (hv p).symm
      have hz : HurwitzPrymRR_loc hE W p 0 = HurwitzPrymRR_loc hE v p 0 := by
        rw [RiemannRochEichler_loc_zero, RiemannRochEichler_loc_zero]
        exact if_pos hpS
      exact (hva p hpS).congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE heq hz).symm
    · have ha : AnalyticAt ℂ (HurwitzPrymRR_loc hE w p) 0 := by
        by_contra h
        exact hpS ⟨h, hp⟩
      have hz : HurwitzPrymRR_loc hE W p 0 = HurwitzPrymRR_loc hE w p 0 := by
        rw [RiemannRochEichler_loc_zero, RiemannRochEichler_loc_zero]
        exact if_neg hpS
      exact ha.congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE (he p) hz).symm
  · intro p hp u
    have hpS : p ∉ S := fun h ↦ h.1 hp
    exact if_neg hpS


/-- Normalized third-kind differentials have representatives analytic at every point other than their poles. -/
lemma RiemannRochEichler_regular_third_kind
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (a : ι → C) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (a i) (b j) = if i = j then 1 else 0)
    (p q : C) (hpq : p ≠ q) (hap : ∀ i, a i ≠ p) (haq : ∀ i, a i ≠ q) :
    ∃ w : b4c_MeroForm E C hE,
      b4c_res (hE := hE) w p = -1 ∧ b4c_res (hE := hE) w q = 1 ∧
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0) ∧
      (∀ x, x ≠ p → x ≠ q → AnalyticAt ℂ (HurwitzPrymRR_loc hE w x) 0) ∧
      ∀ i, w ⟨a i, b4cov_lineEquiv hE 1⟩ = 0 := by
  obtain ⟨w, hp, hq, ho, hout, ha, hz⟩ :=
    RiemannRochEichler_normalized_third_kind hE a b hb p q hpq hap haq
  obtain ⟨v, he, hva, hv⟩ := RiemannRochEichler_regularize_off_poles hE w ({p, q} : Set C)
    (by intro x hx; exact hout x (fun h ↦ hx (Or.inl h)) (fun h ↦ hx (Or.inr h)))
  refine ⟨v, (residue_congr_nhdsNE (he p)).trans hp,
    (residue_congr_nhdsNE (he q)).trans hq, ?_, ?_, ?_⟩
  · intro x
    rw [meromorphicOrderAt_congr (he x)]
    exact ho x
  · intro x hxp hxq
    exact hva x (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using And.intro hxp hxq)
  · intro i
    exact (hv (a i) (ha i) (b4cov_lineEquiv hE 1)).trans (hz i)


/-- A Riemann--Roch space of dimension at least two contains a nonconstant meromorphic generator. -/
lemma RiemannRochEichler_meroFun_of_two_le_finrank [Nonempty C]
    (D : C →₀ ℤ) (hD : 2 ≤ Module.finrank ℂ (b4c_L (E := E) D)) :
    ∃ f : b4c_MeroFun E C, (∃ x y, f x ≠ f y) ∧
      (∀ x, x ∉ D.support → f x ≠ OnePoint.infty) ∧
      (∀ x, 0 ≤ b4c_ord E f x + D x) := by
  classical
  by_contra h
  let x₀ : C := Classical.choice inferInstance
  have hconst (f : b4c_MeroFun E C)
      (hf : ∀ x, x ∉ D.support → f x ≠ OnePoint.infty)
      (ho : ∀ x, 0 ≤ b4c_ord E f x + D x) : ∀ x y, f x = f y := by
    intro x y
    by_contra hxy
    exact h ⟨f, ⟨x, y, hxy⟩, hf, ho⟩
  have hle : b4c_L (E := E) D ≤
      ℂ ∙ (1 : {x : C // x ∉ D.support} → ℂ) := by
    apply Submodule.span_le.mpr
    rintro g ⟨f, _, hf, ho, rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(f x₀).elim 0 id, ?_⟩
    funext x
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hconst f hf ho x.1 x₀]
  have hdim := Submodule.finrank_mono hle
  have hone : Module.finrank ℂ (ℂ ∙ (1 : {x : C // x ∉ D.support} → ℂ)) ≤ 1 := by
    simpa using finrank_span_le_card ({(1 : {x : C // x ∉ D.support} → ℂ)} : Set _)
  omega


/-- Riemann--Roch supplies a nonconstant meromorphic function with poles bounded by a large divisor. -/
lemma RiemannRochEichler_meroFun_of_large_degree
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : (Module.finrank ℂ (b3_HolForm E C) : ℤ) + 1 ≤ b4c_deg D) :
    ∃ f : b4c_MeroFun E C, (∃ x y, f x ≠ f y) ∧
      (∀ x, x ∉ D.support → f x ≠ OnePoint.infty) ∧
      (∀ x, 0 ≤ b4c_ord E f x + D x) := by
  obtain ⟨w, hw, hgw⟩  := b4c_exists_meroForm_aux (C := C) hE
  have hRR := b4c_riemannRoch_aux hE D w hw hgw
  have hnonneg : (0 : ℤ) ≤ Module.finrank ℂ
      (b4c_L (E := E) (b4c_divForm (hE := hE) w - D)) := Int.natCast_nonneg _
  apply RiemannRochEichler_meroFun_of_two_le_finrank D
  omega


/-- An analytic factor multiplies a simple-pole residue by its value at the centre. -/
lemma RiemannRochEichler_residue_mul_analytic {f g : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) (ho : (-1 : WithTop ℤ) ≤ meromorphicOrderAt f z)
    (hg : AnalyticAt ℂ g z) :
    residue (f * g) z = residue f z * g z := by
  apply residue_eq_of_tendsto_sub_mul (hf.mul hg.meromorphicAt)
  have h := (tendsto_sub_mul_nhds_residue hf ho).mul
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  convert h using 1
  funext t
  simp only [Pi.mul_apply]
  ring


/-- A meromorphic function with only simple poles at normalized evaluation points is constant. -/
lemma RiemannRochEichler_constant_of_auxiliary_poles
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type}
    (a : ι → C) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (a i) (b j) = if i = j then 1 else 0)
    (f : b4c_MeroFun E C)
    (ho : ∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt
      (RiemannRochEichler_functionLocal hE f x) 0)
    (hout : ∀ x, x ∉ Set.range a → 0 ≤ meromorphicOrderAt
      (RiemannRochEichler_functionLocal hE f x) 0) :
    ∀ x y, f x = f y := by
  classical
  have hres (i : ι) : residue (RiemannRochEichler_functionLocal hE f (a i)) 0 = 0 := by
    let v : b4c_MeroForm E C hE := ⟨(b i).1, (b i).property.2,
      fun x ↦ (RiemannRochEichler_loc_analytic hE (b i) x).meromorphicAt⟩
    let w : b4c_MeroForm E C hE := ⟨fun t ↦ (f t.1).elim 0 id * v t,
      RiemannRochEichler_mul_meroForm hE f v⟩
    have hr (x : C) : b4c_res (hE := hE) w x =
        residue (RiemannRochEichler_functionLocal hE f x) 0 *
          RiemannRochEichler_eval hE x (b i) := by
      have hf : MeromorphicAt (RiemannRochEichler_functionLocal hE f x) 0 :=
        RiemannRochEichler_fun_loc_meromorphic hE f x
      have h := RiemannRochEichler_residue_mul_analytic hf (ho x)
        (RiemannRochEichler_loc_analytic hE (b i) x)
      change residue (RiemannRochEichler_functionLocal hE f x *
        HurwitzPrymRR_loc hE (b i).1 x) 0 = _
      rw [h]
      congr 1
      change (b i).1 ⟨(extChartAt 𝓘(ℂ, E) x).symm
        (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE 0), _⟩ = _
      rw [map_zero, add_zero, extChartAt_to_inv, b4cov_vec_self]
      rfl
    have hs : Function.support (b4c_res (hE := hE) w) ⊆ ({a i} : Finset C) := by
      intro x hx
      by_contra hn
      have hxi : x ≠ a i := by simpa only [Finset.mem_coe, Finset.mem_singleton] using hn
      apply hx
      rw [hr]
      by_cases hxA : x ∈ Set.range a
      · obtain ⟨j, rfl⟩ := hxA
        have hji : j ≠ i := fun h ↦ hxi (congrArg a h)
        rw [hb, if_neg hji, mul_zero]
      · rw [residue_eq_zero_of_meromorphicOrderAt_nonneg (hout x hxA), zero_mul]
    have hsum := b4c_residue_sum_aux hE w
    rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_singleton, hr, hb,
      if_pos rfl, mul_one] at hsum
    exact hsum
  have hn (x : C) : 0 ≤ meromorphicOrderAt (RiemannRochEichler_functionLocal hE f x) 0 := by
    by_cases hx : x ∈ Set.range a
    · obtain ⟨i, rfl⟩ := hx
      apply (RiemannRochEichler_fun_loc_meromorphic hE f (a i)).meromorphicOrderAt_nonneg_iff.mpr
      exact (RiemannRochEichler_simple_pole_removable
        (RiemannRochEichler_fun_loc_meromorphic hE f (a i)) (ho (a i))).mp (hres i)
    · exact hout x hx
  by_contra h
  push_neg at h
  have hf0 : ∃ x, f x ≠ (0 : ℂ) := by
    obtain ⟨x, y, hxy⟩ := h
    by_cases hx : f x = (0 : ℂ)
    · exact ⟨y, fun hy ↦ hxy (hx.trans hy.symm)⟩
    · exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ := b4cov_surjective (by simp : Module.finrank ℂ ℂ = 1)
    f f.property.1 h OnePoint.infty
  have hpos := b4cov_ramIndex_pos f f.property.1 h x
  have hn' := hn x
  rw [← RiemannRochEichler_ord_eq_local hE f hf0 x] at hn'
  have hx0 : f x ≠ (0 : ℂ) := by rw [hx]; exact OnePoint.infty_ne_coe 0
  rw [b4c_ord, if_neg hx0, if_pos hx] at hn'
  have hi : (0 : ℤ) ≤ -(b4_ramIndex E ℂ f x : ℤ) := WithTop.coe_le_coe.mp hn'
  omega


/-- Adding one point to normalized evaluation points supplies a function with a genuine pole there. -/
lemma RiemannRochEichler_function_with_extra_pole
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} [Fintype ι]
    (a : ι → C) (ha : Function.Injective a) (b : Module.Basis ι ℂ (b3_HolForm E C))
    (hb : ∀ i j, RiemannRochEichler_eval hE (a i) (b j) = if i = j then 1 else 0)
    (y : C) (hy : y ∉ Set.range a) :
    ∃ f : b4c_MeroFun E C, f y = OnePoint.infty ∧
      (∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt
        (RiemannRochEichler_functionLocal hE f x) 0) ∧
      (∀ x, x ∉ Set.range a → x ≠ y → 0 ≤ meromorphicOrderAt
        (RiemannRochEichler_functionLocal hE f x) 0) ∧
      residue (RiemannRochEichler_functionLocal hE f y) 0 ≠ 0 := by
  classical
  let A : C →₀ ℤ := ∑ i, Finsupp.single (a i) 1
  let D := A + Finsupp.single y 1
  have hdeg (s : Finset ι) : b4c_deg (∑ i ∈ s, Finsupp.single (a i) 1) = (s.card : ℤ) := by
    induction s using Finset.induction_on with
    | empty => simp [b4c_deg]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have he : b4c_deg (Finsupp.single (a i) 1 + ∑ j ∈ s, Finsupp.single (a j) 1) =
          1 + b4c_deg (∑ j ∈ s, Finsupp.single (a j) 1) := by
        simp [b4c_deg, Finsupp.sum_add_index]
      rw [he, ih, Finset.card_insert_of_notMem hi]
      simp only [Nat.cast_add, Nat.cast_one]
      omega
  have hDdeg : (Module.finrank ℂ (b3_HolForm E C) : ℤ) + 1 ≤ b4c_deg D := by
    have hAdeg : b4c_deg A = Fintype.card ι := hdeg Finset.univ
    have he : b4c_deg D = b4c_deg A + 1 := by simp [D, b4c_deg, Finsupp.sum_add_index]
    rw [he, hAdeg, Module.finrank_eq_card_basis b]
  have hAval (x : C) : A x = if x ∈ Set.range a then 1 else 0 := by
    change (∑ i, Finsupp.single (a i) (1 : ℤ)) x = _
    rw [Finsupp.finsetSum_apply]
    by_cases hx : x ∈ Set.range a
    · obtain ⟨i, rfl⟩ := hx
      rw [if_pos ⟨i, rfl⟩, Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        simp [Finsupp.single_apply, ha.ne hji]
      · simp
    · rw [if_neg hx]
      apply Finset.sum_eq_zero
      intro i hi
      exact Finsupp.single_eq_of_ne (fun h ↦ hx ⟨i, h.symm⟩)
  have hDle (x : C) : D x ≤ 1 := by
    change A x + Finsupp.single y 1 x ≤ 1
    rw [hAval]
    by_cases hxy : x = y
    · subst x
      simp [hy]
    · simp only [Finsupp.single_eq_of_ne hxy]
      split <;> omega
  obtain ⟨f, hnc, _, hfo⟩ := RiemannRochEichler_meroFun_of_large_degree hE D hDdeg
  have hf0 : ∃ x, f x ≠ (0 : ℂ) := by
    obtain ⟨x, z, hxz⟩ := hnc
    by_cases hx : f x = (0 : ℂ)
    · exact ⟨z, fun hz ↦ hxz (hx.trans hz.symm)⟩
    · exact ⟨x, hx⟩
  have ho (x : C) : (-1 : WithTop ℤ) ≤ meromorphicOrderAt
      (RiemannRochEichler_functionLocal hE f x) 0 := by
    rw [← RiemannRochEichler_ord_eq_local hE f hf0 x]
    have hi : (-1 : ℤ) ≤ b4c_ord E f x := by have := hfo x; have := hDle x; omega
    have hc : (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) := by norm_cast
    rw [hc]
    exact WithTop.coe_le_coe.mpr hi
  have hout (x : C) (hx : x ∉ Set.range a) (hxy : x ≠ y) :
      0 ≤ meromorphicOrderAt (RiemannRochEichler_functionLocal hE f x) 0 := by
    rw [← RiemannRochEichler_ord_eq_local hE f hf0 x]
    have he : D x = 0 := by
      change A x + Finsupp.single y 1 x = 0
      rw [hAval, if_neg hx, Finsupp.single_eq_of_ne hxy, add_zero]
    have hi : (0 : ℤ) ≤ b4c_ord E f x := by simpa only [he, add_zero] using hfo x
    exact WithTop.coe_le_coe.mpr hi
  have hny : ¬ 0 ≤ meromorphicOrderAt (RiemannRochEichler_functionLocal hE f y) 0 := by
    intro hn
    have hc := RiemannRochEichler_constant_of_auxiliary_poles hE a b hb f ho (by
      intro x hx
      by_cases hxy : x = y
      · simpa only [hxy] using hn
      · exact hout x hx hxy)
    obtain ⟨x, z, hxz⟩ := hnc
    exact hxz (hc x z)
  have hfy : f y = OnePoint.infty := by
    by_contra h
    apply hny
    rw [← RiemannRochEichler_ord_eq_local hE f hf0 y]
    have hi : (0 : ℤ) ≤ b4c_ord E f y := by
      rw [b4c_ord]
      split
      · exact Int.natCast_nonneg _
      · exact le_rfl
    exact WithTop.coe_le_coe.mpr hi
  refine ⟨f, hfy, ho, hout, ?_⟩
  intro hr
  apply hny
  apply (RiemannRochEichler_fun_loc_meromorphic hE f y).meromorphicOrderAt_nonneg_iff.mpr
  exact (RiemannRochEichler_simple_pole_removable
    (RiemannRochEichler_fun_loc_meromorphic hE f y) (ho y)).mp hr


/-- Away from infinity, a sphere-valued meromorphic function has an analytic scalar coefficient. -/
lemma RiemannRochEichler_functionLocal_analytic
    (hE : Module.finrank ℂ E = 1) (f : b4c_MeroFun E C) (x : C)
    (hx : f x ≠ OnePoint.infty) :
    AnalyticAt ℂ (RiemannRochEichler_functionLocal hE f x) 0 := by
  have he := RiemannRochEichler_functionLocal_target_germ hE f f.property.1 x
  rw [if_neg hx] at he
  have hz : RiemannRochEichler_functionLocal hE f x 0 =
      RiemannRochEichler_targetLocal hE f x 0 := by
    rw [RiemannRochEichler_targetLocal_zero]
    simp only [RiemannRochEichler_functionLocal, map_zero, add_zero, extChartAt_to_inv]
  exact (RiemannRochEichler_targetLocal_analytic hE f f.property.1 x).congr
    (eventuallyEq_nhds_of_eventuallyEq_nhdsNE he hz).symm


/-- The scalar germ of a sphere-valued meromorphic function has no pole exactly at finite values. -/
lemma RiemannRochEichler_functionLocal_nonneg_iff [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (f : b4c_MeroFun E C) (x : C) :
    0 ≤ meromorphicOrderAt (RiemannRochEichler_functionLocal hE f x) 0 ↔
      f x ≠ OnePoint.infty := by
  constructor
  · intro hn hx
    obtain ⟨z, hz⟩ := f.property.2
    have hnc : ∃ p q, f p ≠ f q := ⟨x, z, fun h ↦ hz (h.symm.trans hx)⟩
    have hf0 : ∃ p, f p ≠ (0 : ℂ) := ⟨x, by rw [hx]; exact OnePoint.infty_ne_coe 0⟩
    have hp := b4cov_ramIndex_pos f f.property.1 hnc x
    rw [← RiemannRochEichler_ord_eq_local hE f hf0 x] at hn
    have hx0 : f x ≠ (0 : ℂ) := by rw [hx]; exact OnePoint.infty_ne_coe 0
    rw [b4c_ord, if_neg hx0, if_pos hx] at hn
    have hi : (0 : ℤ) ≤ -(b4_ramIndex E ℂ f x : ℤ) := WithTop.coe_le_coe.mp hn
    omega
  · intro hx
    exact (RiemannRochEichler_functionLocal_analytic hE f x hx).meromorphicOrderAt_nonneg


/-- The residue after division by the coordinate recovers the value of an analytic representative. -/
lemma RiemannRochEichler_residue_germ_value {f g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) (he : f =ᶠ[𝓝[≠] 0] g) :
    residue (fun z ↦ f z / z) 0 = g 0 := by
  have he' : (fun z ↦ f z / z) =ᶠ[𝓝[≠] 0] (fun z ↦ g z / z) := by
    filter_upwards [he] with z hz
    rw [hz]
  rw [residue_congr_nhdsNE he']
  simpa using residue_div_sub_pow_of_analyticAt hg 0


/-- A pole-free meromorphic factor contributes its analytic germ value to a simple-pole residue. -/
lemma RiemannRochEichler_residue_mul_regular {f g : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (ho : (-1 : WithTop ℤ) ≤ meromorphicOrderAt f 0)
    (hg : MeromorphicAt g 0) (hgo : 0 ≤ meromorphicOrderAt g 0) :
    residue (f * g) 0 = residue f 0 * residue (fun z ↦ g z / z) 0 := by
  obtain ⟨g', ha, he⟩ := hg.meromorphicOrderAt_nonneg_iff.mp hgo
  have hp : f * g =ᶠ[𝓝[≠] 0] f * g' := by
    filter_upwards [he] with z hz
    exact congrArg (fun t ↦ f z * t) hz
  rw [residue_congr_nhdsNE hp, RiemannRochEichler_residue_mul_analytic hf ho ha,
    RiemannRochEichler_residue_germ_value ha he]


/-- The residue theorem expresses a normalized third-kind coefficient using an extra-pole function. -/
lemma RiemannRochEichler_third_kind_reciprocity
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) {ι : Type} (a : ι → C)
    (p q y : C) (hpq : p ≠ q) (hyp : y ≠ p) (hyq : y ≠ q)
    (f : b4c_MeroFun E C) (w : b4c_MeroForm E C hE)
    (hfp : f p ≠ OnePoint.infty) (hfq : f q ≠ OnePoint.infty)
    (hfo : ∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt
      (RiemannRochEichler_functionLocal hE f x) 0)
    (hfout : ∀ x, x ∉ Set.range a → x ≠ y → 0 ≤ meromorphicOrderAt
      (RiemannRochEichler_functionLocal hE f x) 0)
    (hwp : b4c_res (hE := hE) w p = -1) (hwq : b4c_res (hE := hE) w q = 1)
    (hwo : ∀ x, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0)
    (hwout : ∀ x, x ≠ p → x ≠ q → 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0)
    (hwa : ∀ i, AnalyticAt ℂ (HurwitzPrymRR_loc hE w (a i)) 0)
    (hwz : ∀ i, w ⟨a i, b4cov_lineEquiv hE 1⟩ = 0) :
    residue (RiemannRochEichler_functionLocal hE f y) 0 *
        residue (fun z ↦ HurwitzPrymRR_loc hE w y z / z) 0 =
      (f p).elim 0 id - (f q).elim 0 id := by
  classical
  let v : b4c_MeroForm E C hE := ⟨fun t ↦ (f t.1).elim 0 id * w t,
    RiemannRochEichler_mul_meroForm hE f w⟩
  have hfm (x : C) : MeromorphicAt (RiemannRochEichler_functionLocal hE f x) 0 :=
    RiemannRochEichler_fun_loc_meromorphic hE f x
  have hloc (x : C) : HurwitzPrymRR_loc hE v x =
      RiemannRochEichler_functionLocal hE f x * HurwitzPrymRR_loc hE w x := rfl
  have hr (x : C) (hx : f x ≠ OnePoint.infty) :
      b4c_res (hE := hE) v x = b4c_res (hE := hE) w x * (f x).elim 0 id := by
    change residue (HurwitzPrymRR_loc hE v x) 0 = _
    rw [hloc, mul_comm, RiemannRochEichler_residue_mul_analytic (w.property.2 x)
      (hwo x) (RiemannRochEichler_functionLocal_analytic hE f x hx)]
    simp only [RiemannRochEichler_functionLocal, map_zero, add_zero, extChartAt_to_inv]
    rfl
  have hry : b4c_res (hE := hE) v y =
      residue (RiemannRochEichler_functionLocal hE f y) 0 *
        residue (fun z ↦ HurwitzPrymRR_loc hE w y z / z) 0 :=
    RiemannRochEichler_residue_mul_regular (hfm y) (hfo y) (w.property.2 y) (hwout y hyp hyq)
  have hs : Function.support (b4c_res (hE := hE) v) ⊆ ({p, q, y} : Finset C) := by
    intro x hx
    by_contra hn
    have hx' : x ≠ p ∧ x ≠ q ∧ x ≠ y := by
      simpa only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] using hn
    apply hx
    change residue (HurwitzPrymRR_loc hE v x) 0 = 0
    rw [hloc]
    by_cases hxA : x ∈ Set.range a
    · obtain ⟨i, rfl⟩ := hxA
      rw [RiemannRochEichler_residue_mul_analytic (hfm (a i)) (hfo (a i)) (hwa i)]
      have hz : HurwitzPrymRR_loc hE w (a i) 0 = 0 := by
        change w ⟨(extChartAt 𝓘(ℂ, E) (a i)).symm
          (extChartAt 𝓘(ℂ, E) (a i) (a i) + b4cov_lineEquiv hE 0), _⟩ = _
        rw [map_zero, add_zero, extChartAt_to_inv, b4cov_vec_self]
        exact hwz i
      rw [hz, mul_zero]
    · apply residue_eq_zero_of_meromorphicOrderAt_nonneg
      rw [meromorphicOrderAt_mul (hfm x) (w.property.2 x)]
      exact add_nonneg (hfout x hxA hx'.2.2) (hwout x hx'.1 hx'.2.1)
  have hsum := b4c_residue_sum_aux hE v
  rw [finsum_eq_sum_of_support_subset _ hs] at hsum
  have hpmem : p ∉ ({q, y} : Finset C) := by simp [hpq, Ne.symm hyp]
  rw [Finset.sum_insert hpmem, Finset.sum_pair (Ne.symm hyq),
    hr p hfp, hr q hfq, hwp, hwq, hry] at hsum
  linear_combination hsum

end RiemannRochAnaMeromorphicDifferential

end HodgeLean.Foundations.Program
