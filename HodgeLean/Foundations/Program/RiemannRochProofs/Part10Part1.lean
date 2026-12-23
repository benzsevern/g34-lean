module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part09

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

/-- RiemannRochAna: a meromorphic-form divisor with finite order support
evaluates to the local meromorphic order. -/
theorem RiemannRochAna_divForm_apply_of_finite
    (hE : Module.finrank ℂ E = 1)
    (w : TangentBundle 𝓘(ℂ, E) C → ℂ)
    (hfin : (Function.support (b4c_ordForm (hE := hE) w)).Finite)
    (x : C) :
    b4c_divForm (hE := hE) w x = b4c_ordForm (hE := hE) w x := by
  simp only [b4c_divForm, dif_pos hfin, Finsupp.onFinset_apply]

/-- RiemannRochAna: a punctured neighborhood eventually avoids any
fixed finite set. -/
theorem RiemannRochAna_punctured_eventually_not_mem_finset [T1Space C]
    (S : Finset C) (x : C) : ∀ᶠ y in 𝓝[≠] x, y ∉ S := by
  classical
  have hn (z : C) (_ : z ∈ S) : ∀ᶠ y in 𝓝[≠] x, y ≠ z := by
    by_cases hz : z = x
    · subst z
      exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds (Ne.symm hz)).filter_mono nhdsWithin_le_nhds
  filter_upwards [(Filter.eventually_all_finset S).mpr hn] with y hy
  intro hys
  exact hy y hys rfl

/-- RiemannRochAna: at a finite-order germ, the integer coefficient of the
meromorphic-form divisor coerces back to the local meromorphic order. -/
theorem RiemannRochAna_coe_divForm_apply
    (hE : Module.finrank ℂ E = 1)
    (w : TangentBundle 𝓘(ℂ, E) C → ℂ)
    (hfin : (Function.support (b4c_ordForm (hE := hE) w)).Finite)
    (x : C)
    (hx : meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    ((b4c_divForm (hE := hE) w x : ℤ) : WithTop ℤ) =
      meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 := by
  rw [RiemannRochAna_divForm_apply_of_finite hE w hfin x]
  exact WithTop.coe_untop₀_of_ne_top hx

/-- RiemannRochAna: the self-ratio of a meromorphic form detects whether
its local germ vanishes. -/
theorem RiemannRochAna_formRatio_self
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE) (x : C) :
    b4c_formRatio (hE := hE) w w x =
      if meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 = ⊤ then
        (0 : ℂ) else (1 : ℂ) := by
  by_cases hx : meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 = ⊤
  · have hg : (fun z ↦ HurwitzPrymRR_loc hE w x z /
        HurwitzPrymRR_loc hE w x z) =ᶠ[𝓝[≠] 0] fun _ ↦ (0 : ℂ) := by
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp hx] with z hz
      simp [hz]
    rw [if_pos hx, b4c_formRatio, meromorphicOrderAt_congr hg]
    simp [meromorphicOrderAt_const]
  · have hg : (fun z ↦ HurwitzPrymRR_loc hE w x z /
        HurwitzPrymRR_loc hE w x z) =ᶠ[𝓝[≠] 0] fun _ ↦ (1 : ℂ) := by
      filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero
        (w.property.2 x)).mp hx] with z hz
      exact div_self hz
    rw [if_neg hx, b4c_formRatio, meromorphicOrderAt_congr hg,
      meromorphicTrailingCoeffAt_congr_nhdsNE hg]
    simp [meromorphicOrderAt_const, meromorphicTrailingCoeffAt_const]

/-- RiemannRochAna: on a connected surface, one nonzero meromorphic-form
germ forces every local germ to have finite order. -/
theorem RiemannRochAna_meroForm_order_ne_top
    [ConnectedSpace C] (hE : Module.finrank ℂ E = 1)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤)
    (x : C) : meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤ := by
  let F : C → OnePoint ℂ := b4c_formRatio (hE := hE) w w
  have hc : Continuous F :=
    (b4c_formRatio_isMeroFun_aux hE w w hw hw hgw hgw).1.continuous
  have hr : (Set.range F).Finite := by
    apply ((Set.finite_singleton ((1 : ℂ) : OnePoint ℂ)).insert
      ((0 : ℂ) : OnePoint ℂ)).subset
    rintro z ⟨y, rfl⟩
    change b4c_formRatio (hE := hE) w w y ∈ _
    rw [RiemannRochAna_formRatio_self hE w y]
    split_ifs <;> simp
  obtain ⟨y, hy⟩ := hgw
  intro hx
  have hxy : F x ≠ F y := by
    dsimp only [F]
    rw [RiemannRochAna_formRatio_self hE w x,
      RiemannRochAna_formRatio_self hE w y, if_pos hx, if_neg hy]
    exact OnePoint.coe_injective.ne zero_ne_one
  exact (isPreconnected_range hc).infinite_of_nontrivial
    ⟨F x, ⟨x, rfl⟩, F y, ⟨y, rfl⟩, hxy⟩ hr

theorem b4c_divForm_sub_aux [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (w₁ w₂ : b4c_MeroForm E C hE)
    (hw₁ : (w₁ : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hw₂ : (w₂ : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hg₁ : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w₁ x) 0 ≠ ⊤)
    (hg₂ : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w₂ x) 0 ≠ ⊤) :
    b4c_divForm (hE := hE) w₁ - b4c_divForm (hE := hE) w₂ =
      b4c_div E (b4c_formRatio (hE := hE) w₁ w₂) := by
  have hfin₁ := b4c_meroForm_orderSupport_finite_aux hE w₁
  have hfin₂ := b4c_meroForm_orderSupport_finite_aux hE w₂
  have hfinr := b4c_formRatio_spec_aux hE w₁ w₂ hw₁ hw₂ hg₁ hg₂
  unfold b4c_divForm b4c_div
  rw [dif_pos hfin₁, dif_pos hfin₂, dif_pos hfinr]
  ext x
  simp only [Finsupp.sub_apply, Finsupp.onFinset_apply]
  rw [b4c_formRatio_order_aux hE w₁ w₂ hw₁ hw₂ hg₁ hg₂ x]

/-- RiemannRochAna: divisor degree is additive. -/
theorem RiemannRochAna_deg_add (A B : C →₀ ℤ) :
    b4c_deg (A + B) = b4c_deg A + b4c_deg B := by
  classical
  exact Finsupp.sum_add_index (by simp) (by simp)

/-- RiemannRochAna: negating a divisor negates its degree. -/
theorem RiemannRochAna_deg_neg (A : C →₀ ℤ) :
    b4c_deg (-A) = -b4c_deg A := by
  classical
  simp [b4c_deg, Finsupp.sum_neg_index]

/-- RiemannRochAna: subtracting divisors subtracts their degrees. -/
theorem RiemannRochAna_deg_sub (A B : C →₀ ℤ) :
    b4c_deg (A - B) = b4c_deg A - b4c_deg B := by
  rw [sub_eq_add_neg, RiemannRochAna_deg_add, RiemannRochAna_deg_neg,
    sub_eq_add_neg]

/-- RiemannRochRR: two nonzero meromorphic forms have divisors of equal degree. -/
theorem RiemannRochRR_canonical_degree_eq
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (v w : b4c_MeroForm E C hE)
    (hv : (v : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgv : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE v x) 0 ≠ ⊤)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    b4c_deg (b4c_divForm (hE := hE) v) = b4c_deg (b4c_divForm (hE := hE) w) := by
  classical
  let S := (b4c_divForm (hE := hE) v).support ∪ (b4c_divForm (hE := hE) w).support
  let x₀ := Classical.choose hgv
  letI := RiemannRochAna_punctured_neBot hE x₀
  obtain ⟨x, hx⟩ := (RiemannRochAna_punctured_eventually_not_mem_finset S x₀).exists
  have hvo : meromorphicOrderAt (HurwitzPrymRR_loc hE v x) 0 = 0 := by
    rw [← RiemannRochAna_coe_divForm_apply hE v
      (b4c_meroForm_orderSupport_finite_aux hE v) x
      (RiemannRochAna_meroForm_order_ne_top hE v hv hgv x),
      Finsupp.notMem_support_iff.mp (fun h ↦ hx (Finset.mem_union_left _ h))]
    rfl
  have hwo : meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 = 0 := by
    rw [← RiemannRochAna_coe_divForm_apply hE w
      (b4c_meroForm_orderSupport_finite_aux hE w) x
      (RiemannRochAna_meroForm_order_ne_top hE w hw hgw x),
      Finsupp.notMem_support_iff.mp (fun h ↦ hx (Finset.mem_union_right _ h))]
    rfl
  let F : b4c_MeroFun E C := ⟨b4c_formRatio (hE := hE) v w,
    b4c_formRatio_isMeroFun_aux hE v w hv hw hgv hgw⟩
  have hq : meromorphicOrderAt
      (fun z ↦ HurwitzPrymRR_loc hE v x z / HurwitzPrymRR_loc hE w x z) 0 = 0 := by
    rw [b4c_formRatio_germ_order, hvo, hwo]
    rfl
  have hFn : ∃ x, F x ≠ (0 : ℂ) := by
    refine ⟨x, ?_⟩
    change b4c_formRatio (hE := hE) v w x ≠ (0 : ℂ)
    simp only [b4c_formRatio, hq, lt_self_iff_false, ite_false, ite_true]
    exact OnePoint.coe_injective.ne
      (((v.property.2 x).div (w.property.2 x)).meromorphicTrailingCoeffAt_ne_zero
        (by change meromorphicOrderAt (fun z ↦ HurwitzPrymRR_loc hE v x z / HurwitzPrymRR_loc hE w x z) 0 ≠ ⊤
            rw [hq]; simp))
  have hdeg := b4c_deg_div_meroFun_aux hE F hFn
  have he := congrArg b4c_deg (b4c_divForm_sub_aux hE v w hv hw hgv hgw)
  rw [RiemannRochAna_deg_sub] at he
  change b4c_deg (b4c_div E (b4c_formRatio (hE := hE) v w)) = 0 at hdeg
  omega


/-- RiemannRochRR: in genus zero, the degree-one sphere map pulls the affine
differential back to a form with one double pole and no zeros. -/
theorem RiemannRochRR_canonical_degree_of_genus_zero
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤)
    (hg : Module.finrank ℂ (b3_HolForm E C) = 0) :
    b4c_deg (b4c_divForm (hE := hE) w) = -2 := by
  classical
  let d := RiemannRochRR_genusZeroMapData (C := C) hE hg
  let f := d.toFun
  have hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f := d.contMDiff_toFun
  have hnc : ∃ x y, f x ≠ f y := by
    obtain ⟨x, hx⟩ := d.bijective.2 (0 : ℂ)
    obtain ⟨y, hy⟩ := d.bijective.2 OnePoint.infty
    exact ⟨x, y, by change d.toFun x ≠ d.toFun y; rw [hx, hy]; exact OnePoint.coe_ne_infty _⟩
  let v : b4c_MeroForm E C hE := ⟨b3_pullback E ℂ f b4c_dz_sphere, by
    refine ⟨?_, RiemannRochAna_pullback_meromorphic hE (by simp) f hf _
      ⟨RiemannRochAna_sphere_differential_linear,
        RiemannRochAna_sphere_differential_meromorphic⟩⟩
    intro x a u v
    change b4c_dz_sphere ⟨f x, (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f x) (a • u + v)⟩ = _
    rw [map_add, map_smul]
    exact RiemannRochAna_sphere_differential_linear (f x) a _ _⟩
  have ho (x : C) : meromorphicOrderAt (HurwitzPrymRR_loc hE v x) 0 =
      meromorphicOrderAt (HurwitzPrymRR_loc (by simp) b4c_dz_sphere (f x)) 0 := by
    have hh := HurwitzPrymRR_ord_pullback hE (by simp) f hf hnc x b4c_dz_sphere
      RiemannRochAna_sphere_differential_linear
      (RiemannRochAna_sphere_differential_meromorphic (f x))
    have hr : b4_ramIndex E ℂ f x = 1 := d.ramIndex_one x
    simpa only [hr, Nat.cast_one, WithTop.coe_one, mul_one, sub_self, WithTop.coe_zero, add_zero] using hh
  have hoi (x : C) : b4c_ordForm (hE := hE) v x =
      b4c_ordForm (hE := by simp) b4c_dz_sphere (f x) := congrArg WithTop.untop₀ (ho x)
  obtain ⟨x, hx⟩ := d.bijective.2 (0 : ℂ)
  have hx0 : meromorphicOrderAt (HurwitzPrymRR_loc hE v x) 0 = 0 := by
    change f x = (0 : ℂ) at hx
    rw [ho, hx, RiemannRochAna_sphere_differential_loc_finite, meromorphicOrderAt_const,
      if_neg (b4cov_lineEquiv_one_ne_zero _)]
  have hgv : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE v x) 0 ≠ ⊤ :=
    ⟨x, hx0.trans_ne (by simp)⟩
  have hv : (v : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0 := by
    intro hh
    have ht : meromorphicOrderAt (HurwitzPrymRR_loc hE v x) 0 ≠ ⊤ := hx0.trans_ne (by simp)
    rw [hh] at ht
    apply ht
    change meromorphicOrderAt (fun _ : ℂ ↦ (0 : ℂ)) 0 = ⊤
    rw [meromorphicOrderAt_const, if_pos rfl]
  obtain ⟨p, hp⟩ := d.bijective.2 OnePoint.infty
  change f p = OnePoint.infty at hp
  have hdiv : b4c_divForm (hE := hE) v = Finsupp.single p (-2) := by
    ext y
    rw [RiemannRochAna_divForm_apply_of_finite hE v
      (b4c_meroForm_orderSupport_finite_aux hE v), hoi]
    by_cases hy : y = p
    · subst y
      rw [hp, b4c_dz_sphere_ordForm_infty, Finsupp.single_eq_same]
    · have hfy : f y ≠ OnePoint.infty := fun h ↦ hy (d.bijective.1 (h.trans hp.symm))
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hfy
      rw [← hz, b4c_dz_sphere_ordForm_coe, Finsupp.single_eq_of_ne hy]
  rw [← RiemannRochRR_canonical_degree_eq hE v w hv hw hgv hgw, hdiv]
  exact Finsupp.sum_single_index (by simp)


/-- RiemannRochAna: multiplying a corrected zero-class principal scalar
by a holomorphic differential gives a meromorphic differential. -/
noncomputable def RiemannRochAna_principalKernelProduct [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D))
    (θ : b3_HolForm E C) : b4c_MeroForm E C hE :=
  ⟨fun p ↦ RiemannRochAna_correctedPrincipal hE D c.1
      (RiemannRochAna_dbarRangeLift (E := E) (C := C)
        (RiemannRochAna_principalKernelToDbarRange hE D c)) p.proj * θ.1 p, by
    refine ⟨?_, ?_⟩
    · intro x a v u
      dsimp only
      rw [θ.property.2 x a v u]
      ring
    · intro x
      exact (RiemannRochAna_correctedPrincipal_meromorphic hE D c x).mul
        (RiemannRochAna_hol_loc_analytic hE θ x).meromorphicAt⟩

/-- RiemannRochAna: an analytic scalar on the surface is analytic in
the centered inverse coordinate. -/
theorem RiemannRochAna_scalar_centered_analytic
    (hE : Module.finrank ℂ E = 1) (f : C → ℂ) (x : C)
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f x) :
    AnalyticAt ℂ (fun t ↦ f ((extChartAt 𝓘(ℂ, E) x).symm
      (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t))) 0 := by
  let A : ℂ → C := fun t ↦ (extChartAt 𝓘(ℂ, E) x).symm
    (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t)
  have hA0 : A 0 = x := by
    simp only [A, map_zero, add_zero]
    exact (extChartAt 𝓘(ℂ, E) x).left_inv (mem_extChartAt_source x)
  have hf' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f (A 0) := by
    rwa [hA0]
  exact (contMDiffAt_iff_contDiffAt.mp
    (hf'.comp 0 (RiemannRochAna_centered_symm_analytic hE x))).analyticAt

/-- RiemannRochAna: corrected principal products have zero residues away
from the support of the prescribed principal data. -/
theorem RiemannRochAna_principalKernelProduct_residue_off_support [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D))
    (θ : b3_HolForm E C) (x : C) (hx : x ∉ D.support) :
    b4c_res (hE := hE) (RiemannRochAna_principalKernelProduct hE D c θ) x = 0 := by
  let u := RiemannRochAna_dbarRangeLift (E := E) (C := C)
    (RiemannRochAna_principalKernelToDbarRange hE D c)
  have hf := RiemannRochAna_scalar_centered_analytic hE
    (RiemannRochAna_correctedPrincipal hE D c.1 u) x
    (RiemannRochAna_correctedPrincipal_analytic hE D c.1 u
      (RiemannRochAna_principalKernelPotential_spec hE D c) x hx)
  exact residue_eq_zero_of_analyticAt
    (hf.mul (RiemannRochAna_hol_loc_analytic hE θ x))

/-- RiemannRochAna: analytic corrections do not affect the residue of
a finite polar polynomial multiplied by an analytic coefficient. -/
theorem RiemannRochAna_polarProduct_residue (m : ℕ) (a : Fin m → ℂ)
    (b u : ℂ → ℂ) (hb : AnalyticAt ℂ b 0) (hu : AnalyticAt ℂ u 0) :
    residue (fun z ↦ ((∑ n, a n / z ^ ((n : ℕ) + 1)) - u z) * b z) 0 =
      ∑ n, a n * residue (fun z ↦ b z / z ^ ((n : ℕ) + 1)) 0 := by
  let f : Fin m → ℂ → ℂ := fun n z ↦ a n * (b z / z ^ ((n : ℕ) + 1))
  have hf (n : Fin m) : MeromorphicAt (f n) 0 :=
    analyticAt_const.meromorphicAt.mul
      (hb.meromorphicAt.div ((analyticAt_id (𝕜 := ℂ)).pow ((n : ℕ) + 1)).meromorphicAt)
  have he : (fun z ↦ ((∑ n, a n / z ^ ((n : ℕ) + 1)) - u z) * b z) =
      (∑ n, f n) - (fun z ↦ u z * b z) := by
    funext z
    simp only [Finset.sum_apply, Pi.sub_apply, sub_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [f]
    ring
  have hsum : MeromorphicAt (∑ n, f n) 0 := MeromorphicAt.sum fun n _ ↦ hf n
  rw [he]
  change residue ((∑ n, f n) - u * b) 0 = _
  rw [residue_sub hsum (hu.mul hb).meromorphicAt,
    residue_eq_zero_of_analyticAt (hu.mul hb), sub_zero,
    residue_sum Finset.univ (fun n _ ↦ hf n)]
  simp only [f, residue_const_mul]

/-- RiemannRochAna: at a support point the residue of a corrected
principal product is the local principal residue pairing. -/
theorem RiemannRochAna_principalKernelProduct_residue_at_support [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D))
    (θ : b3_HolForm E C) (i : D.support) :
    b4c_res (hE := hE) (RiemannRochAna_principalKernelProduct hE D c θ) i.1 =
      ∑ n, c.1 i n * residue (fun z : ℂ ↦
        HurwitzPrymRR_loc hE θ i.1 z / z ^ ((n : ℕ) + 1)) 0 := by
  let u := RiemannRochAna_dbarRangeLift (E := E) (C := C)
    (RiemannRochAna_principalKernelToDbarRange hE D c)
  let A : ℂ → C := fun t ↦ (extChartAt 𝓘(ℂ, E) i.1).symm
    (extChartAt 𝓘(ℂ, E) i.1 i.1 + b4cov_lineEquiv hE t)
  have hA0 : A 0 = i.1 := by
    simp only [A, map_zero, add_zero]
    exact (extChartAt 𝓘(ℂ, E) i.1).left_inv (mem_extChartAt_source i.1)
  have ht : Tendsto A (𝓝 0) (𝓝 i.1) := by
    have ha : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω A 0 :=
      RiemannRochAna_centered_symm_analytic hE i.1
    simpa only [hA0] using ha.continuousAt.tendsto
  have hu : AnalyticAt ℂ (fun z ↦ u.1 (A z)) 0 :=
    RiemannRochAna_scalar_centered_analytic hE u i.1
      (RiemannRochAna_principalPotential_analytic hE D c.1 u
        (RiemannRochAna_principalKernelPotential_spec hE D c) i)
  have hg : HurwitzPrymRR_loc hE (RiemannRochAna_principalKernelProduct hE D c θ) i.1
      =ᶠ[𝓝[≠] 0] fun z ↦
        ((∑ n, c.1 i n / z ^ ((n : ℕ) + 1)) - u.1 (A z)) *
          HurwitzPrymRR_loc hE θ i.1 z := by
    filter_upwards [((RiemannRochAna_correctedPrincipal_germ hE D c.1 u i).comp_tendsto ht).filter_mono
      nhdsWithin_le_nhds,
      (RiemannRochAna_coordinate_centered_symm_germ hE i.1).filter_mono
        nhdsWithin_le_nhds] with z hz hc
    change RiemannRochAna_correctedPrincipal hE D c.1 u (A z) *
      HurwitzPrymRR_loc hE θ i.1 z = _
    dsimp only [Function.comp_apply] at hz
    change RiemannRochAna_coordinate hE i.1 (A z) = z at hc
    rw [hz]
    simp only [RiemannRochAna_principalPartAt, hc, id_eq]
  change residue _ 0 = _
  rw [residue_congr_nhdsNE hg]
  exact RiemannRochAna_polarProduct_residue _ (c.1 i) _ _
    (RiemannRochAna_hol_loc_analytic hE θ i.1) hu

/-- RiemannRochAna: the global residue theorem annihilates the principal
residue pairing of every zero-obstruction datum. -/
theorem RiemannRochAna_principalClassKernel_residuePairing_eq_zero
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (c : LinearMap.ker (RiemannRochAna_principalClassLinear hE D))
    (θ : b3_HolForm E C) :
    RiemannRochAna_principalResiduePairing hE D c.1 θ = 0 := by
  let w := RiemannRochAna_principalKernelProduct hE D c θ
  have hs : Function.support (fun x ↦ b4c_res (hE := hE) w x) ⊆ (D.support : Set C) := by
    intro x hx
    by_contra hn
    exact hx (RiemannRochAna_principalKernelProduct_residue_off_support hE D c θ x hn)
  calc
    _ = ∑ i : D.support, b4c_res (hE := hE) w i.1 := by
      unfold RiemannRochAna_principalResiduePairing
      apply Finset.sum_congr rfl
      intro i _
      exact (RiemannRochAna_principalKernelProduct_residue_at_support hE D c θ i).symm
    _ = ∑ x ∈ D.support, b4c_res (hE := hE) w x := Finset.sum_coe_sort _ _
    _ = ∑ᶠ x, b4c_res (hE := hE) w x := (finsum_eq_sum_of_support_subset _ hs).symm
    _ = 0 := b4c_residue_sum_aux hE w

/-- RiemannRochAna: zero-class principal data belong to the kernel of
the principal residue map. -/
theorem RiemannRochAna_principalClass_kernel_le_residueKernel
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) :
    LinearMap.ker (RiemannRochAna_principalClassLinear hE D) ≤
      LinearMap.ker (RiemannRochAna_principalResidueLinear hE D) := by
  intro c hc
  rw [LinearMap.mem_ker]
  ext θ
  exact RiemannRochAna_principalClassKernel_residuePairing_eq_zero hE D ⟨c, hc⟩ θ

/-- RiemannRochAna: a decreasing family of subspaces in finite dimension
that excludes every nonzero vector reaches the zero subspace. -/
theorem RiemannRochAna_antitone_submodules_reach_bot
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (K : ℕ → Submodule ℂ V) (hK : Antitone K)
    (hsep : ∀ v : V, v ≠ 0 → ∃ n, v ∉ K n) :
    ∃ m, K m = ⊥ := by
  have hex : ∃ r : ℕ, ∃ m : ℕ, Module.finrank ℂ (K m) = r := ⟨_, 0, rfl⟩
  obtain ⟨m, hm⟩ := Nat.find_spec hex
  have hmin (n : ℕ) : Module.finrank ℂ (K m) ≤ Module.finrank ℂ (K n) := by
    rw [hm]
    exact Nat.find_min' hex ⟨n, rfl⟩
  refine ⟨m, le_antisymm ?_ bot_le⟩
  intro v hv
  change v = 0
  by_contra hn
  obtain ⟨n, hn⟩ := hsep v hn
  have he : K (max m n) = K m :=
    Submodule.eq_of_le_of_finrank_le (hK (le_max_left m n)) (hmin (max m n))
  have hv' : v ∈ K (max m n) := by rwa [he]
  exact hn (hK (le_max_right m n) hv')

/-- RiemannRochAna: increasing an effective divisor decreases its
holomorphic principal residue kernel. -/
theorem RiemannRochAna_holPrincipalResidueKernel_antitone
    (hE : Module.finrank ℂ E = 1) (D B : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (hB : ∀ x, 0 ≤ B x) (hDB : ∀ x, D x ≤ B x) :
    LinearMap.ker (RiemannRochAna_holPrincipalResidueLinear hE B) ≤
      LinearMap.ker (RiemannRochAna_holPrincipalResidueLinear hE D) := by
  intro θ hθ
  apply (RiemannRochAna_mem_holPrincipalResidueKernel_iff_meromorphicOrder hE D hD θ).mpr
  intro i
  have hi : D i.1 ≠ 0 := Finsupp.mem_support_iff.mp i.2
  have hib : i.1 ∈ B.support := by
    apply Finsupp.mem_support_iff.mpr
    have hd := hD i.1
    have hb := hDB i.1
    omega
  have ho := (RiemannRochAna_mem_holPrincipalResidueKernel_iff_meromorphicOrder
    hE B hB θ).mp hθ ⟨i.1, hib⟩
  have hle : (D i.1 : WithTop ℤ) ≤ (B i.1 : WithTop ℤ) := by exact_mod_cast hDB i.1
  exact hle.trans ho

/-- RiemannRochAna: at a finite holomorphic germ, a `WithTop` order bound is
equivalent to the corresponding integer form-order bound. -/
theorem RiemannRochAna_le_hol_order_iff_le_ordForm
    (hE : Module.finrank ℂ E = 1) (θ : b3_HolForm E C)
    (x : C) (m : ℤ)
    (hx : meromorphicOrderAt (HurwitzPrymRR_loc hE θ x) 0 ≠ ⊤) :
    (m : WithTop ℤ) ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE θ x) 0 ↔
      m ≤ b4c_ordForm (hE := hE) θ x := by
  rw [← WithTop.coe_untop₀_of_ne_top hx, WithTop.coe_le_coe]
  rfl

/-- RiemannRochAna: the zero set of a nonzero holomorphic differential does
not contain a neighborhood of any point. -/
theorem RiemannRochAna_hol_not_eventually_zero
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (θ : b3_HolForm E C) (hθ : θ ≠ 0)
    (x : C) : ¬∀ᶠ y in 𝓝 x, y ∈ b3Unimod_Z θ := by
  letI : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  haveI : NeBot (𝓝[≠] x) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhds]
    intro N hN
    obtain ⟨U, hUN, -, -, -, z, hzU, hzx⟩ := b4cov_goodPoint hE x N hN
    exact ⟨z, hUN hzU, hzx⟩
  intro hz
  exact (infinite_of_mem_nhds x hz) (b3Unimod_Z_finite hE hθ)

/-- RiemannRochAna: neighborhood vanishing of a centered coefficient forces
the holomorphic differential to vanish on a neighborhood of its centre. -/
theorem RiemannRochAna_eventually_hol_zero_of_loc_zero
    (hE : Module.finrank ℂ E = 1) (θ : b3_HolForm E C) (x : C)
    (hz : ∀ᶠ t in 𝓝 (0 : ℂ), HurwitzPrymRR_loc hE θ x t = 0) :
    ∀ᶠ y in 𝓝 x, y ∈ b3Unimod_Z θ := by
  let L := b4cov_lineEquiv hE
  let τ : C → ℂ := fun y ↦ L.symm
    (extChartAt 𝓘(ℂ, E) x y - extChartAt 𝓘(ℂ, E) x x)
  have hτ : Tendsto τ (𝓝 x) (𝓝 0) := by
    have hc := (continuousAt_extChartAt (I := 𝓘(ℂ, E)) x).sub
      (continuousAt_const : ContinuousAt
        (fun _ : C ↦ extChartAt 𝓘(ℂ, E) x x) x)
    have ht := L.symm.continuous.continuousAt.comp hc
    convert ht.tendsto using 1
    · simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
        PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
        OpenPartialHomeomorph.coe_toPartialHomeomorph, map_sub, map_comp_sub, τ]
      ext y
      rfl
    · simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
        PartialEquiv.trans_refl, PartialHomeomorph.toFun_eq_coe,
        OpenPartialHomeomorph.coe_toPartialHomeomorph, Function.comp_apply, Pi.sub_apply,
        sub_self, map_zero]
  filter_upwards [hτ.eventually hz,
    extChartAt_source_mem_nhds (I := 𝓘(ℂ, E)) x] with y hy hys
  have hb : θ.1 ⟨y, b4cov_vec x y (L 1)⟩ = 0 := by
    have he : extChartAt 𝓘(ℂ, E) x x + L (τ y) =
        extChartAt 𝓘(ℂ, E) x y := by
      dsimp only [τ]
      rw [L.apply_symm_apply]
      abel
    change θ.1 ⟨(extChartAt 𝓘(ℂ, E) x).symm
      (extChartAt 𝓘(ℂ, E) x x + L (τ y)),
        b4cov_vec x ((extChartAt 𝓘(ℂ, E) x).symm
          (extChartAt 𝓘(ℂ, E) x x + L (τ y))) (L 1)⟩ = 0 at hy
    rw [he, (extChartAt 𝓘(ℂ, E) x).left_inv hys] at hy
    exact hy
  intro v
  let u : E := (trivializationAt E (TangentSpace 𝓘(ℂ, E)) x ⟨y, v⟩).2
  have hv : b4cov_vec x y u = v := b4cov_vec_triv x y hys v
  have hu : u = L.symm u • L 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact (L.apply_symm_apply u).symm
  rw [← hv, hu, b4cov_vec_smul x y hys,
    HurwitzPrymRR_IsLinear.smul θ.2.2, hb, mul_zero]

/-- RiemannRochAna: every centered coefficient germ of a nonzero
holomorphic differential has finite meromorphic order. -/
theorem RiemannRochAna_hol_order_ne_top
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (θ : b3_HolForm E C) (hθ : θ ≠ 0)
    (x : C) :
    meromorphicOrderAt (HurwitzPrymRR_loc hE θ x) 0 ≠ ⊤ := by
  intro hx
  have ha := RiemannRochAna_hol_loc_analytic hE θ x
  have ho : analyticOrderAt (HurwitzPrymRR_loc hE θ x) 0 = ⊤ := by
    rw [ha.meromorphicOrderAt_eq] at hx
    exact ENat.map_eq_top_iff.mp hx
  apply RiemannRochAna_hol_not_eventually_zero hE θ hθ x
  apply RiemannRochAna_eventually_hol_zero_of_loc_zero hE θ x
  exact analyticOrderAt_eq_top.mp ho

/-- RiemannRochAna: a holomorphic differential has nonnegative integer
meromorphic order at every point. -/
theorem RiemannRochAna_hol_ordForm_nonneg
    (hE : Module.finrank ℂ E = 1) (θ : b3_HolForm E C) (x : C) :
    0 ≤ b4c_ordForm (hE := hE) θ x := by
  exact WithTop.untop₀_nonneg.mpr
    (RiemannRochAna_hol_loc_analytic hE θ x).meromorphicOrderAt_nonneg

/-- RiemannRochAna: a nonzero form in the effective residue kernel has
integer form order at least the divisor multiplicity at every point. -/
theorem RiemannRochAna_holKernel_divisor_bound
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (θ : b3_HolForm E C) (hθ : θ ≠ 0)
    (hker : θ ∈ LinearMap.ker
      (RiemannRochAna_holPrincipalResidueLinear hE D)) (x : C) :
    D x ≤ b4c_ordForm (hE := hE) θ x := by
  by_cases hx : x ∈ D.support
  · have hm :=
      (RiemannRochAna_mem_holPrincipalResidueKernel_iff_meromorphicOrder
        hE D hD θ).mp hker ⟨x, hx⟩
    exact (RiemannRochAna_le_hol_order_iff_le_ordForm hE θ x (D x)
      (RiemannRochAna_hol_order_ne_top hE θ hθ x)).mp hm
  · have hx0 : D x = 0 := by simpa [Finsupp.mem_support_iff] using hx
    rw [hx0]
    exact RiemannRochAna_hol_ordForm_nonneg hE θ x

/-- RiemannRochAna: sufficiently many jets at one point distinguish all
holomorphic differentials on the compact connected surface. -/
theorem RiemannRochAna_exists_single_holResidueKernel_bot
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (x : C) :
    ∃ m : ℕ, LinearMap.ker
      (RiemannRochAna_holPrincipalResidueLinear hE (Finsupp.single x (m : ℤ))) = ⊥ := by
  letI : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  letI : FiniteDimensional ℂ (b3_HolForm E C) := b3Forms_holForm_finiteDimensional hE
  have heff (m : ℕ) (y : C) : 0 ≤ (Finsupp.single x (m : ℤ)) y := by
    simp only [Finsupp.single_apply]
    split_ifs <;> positivity
  apply RiemannRochAna_antitone_submodules_reach_bot
  · intro m n hmn
    apply RiemannRochAna_holPrincipalResidueKernel_antitone hE _ _ (heff m) (heff n)
    intro y
    simp only [Finsupp.single_apply]
    split_ifs <;> omega
  · intro θ hθ
    let n := (b4c_ordForm (hE := hE) θ x).toNat + 1
    refine ⟨n, ?_⟩
    intro hk
    have hb := RiemannRochAna_holKernel_divisor_bound hE
      (Finsupp.single x (n : ℤ)) (heff n) θ hθ hk x
    rw [Finsupp.single_eq_same] at hb
    have hn := RiemannRochAna_hol_ordForm_nonneg hE θ x
    dsimp only [n] at hb
    omega

/-- RiemannRochAna: every effective divisor is dominated by an effective
divisor with zero holomorphic residue kernel. -/
theorem RiemannRochAna_exists_dominating_holResidueKernel_bot
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (hD : ∀ y, 0 ≤ D y) (x : C) :
    ∃ B : C →₀ ℤ, (∀ y, 0 ≤ B y) ∧ (∀ y, D y ≤ B y) ∧
      LinearMap.ker (RiemannRochAna_holPrincipalResidueLinear hE B) = ⊥ := by
  obtain ⟨m, hm⟩ := RiemannRochAna_exists_single_holResidueKernel_bot hE x
  let S : C →₀ ℤ := Finsupp.single x (m : ℤ)
  have hS (y : C) : 0 ≤ S y := by
    simp only [S, Finsupp.single_apply]
    split_ifs <;> positivity
  refine ⟨D + S, ?_, ?_, ?_⟩
  · intro y
    exact add_nonneg (hD y) (hS y)
  · intro y
    change D y ≤ D y + S y
    exact le_add_of_nonneg_right (hS y)
  · apply le_antisymm _ bot_le
    rw [← hm]
    apply RiemannRochAna_holPrincipalResidueKernel_antitone hE S (D + S) hS
      (fun y ↦ add_nonneg (hD y) (hS y))
    intro y
    change S y ≤ D y + S y
    exact le_add_of_nonneg_left (hD y)

/-- RiemannRochAna: principal coefficients extend by zero to the slots
of another divisor. -/
noncomputable def RiemannRochAna_principalDataExtend (D B : C →₀ ℤ) :
    RiemannRochAna_PrincipalData D →ₗ[ℂ] RiemannRochAna_PrincipalData B := by
  classical
  exact
    { toFun := fun c i n ↦ if hi : i.1 ∈ D.support then
        if hn : (n : ℕ) < (D i.1).toNat then c ⟨i.1, hi⟩ ⟨n, hn⟩ else 0 else 0
      map_add' := by
        intro c d
        funext i n
        dsimp only
        by_cases hi : i.1 ∈ D.support <;>
          by_cases hn : (n : ℕ) < (D i.1).toNat <;>
          simp only [Pi.add_apply, hi, hn, dite_true, dite_false, zero_add]
      map_smul' := by
        intro a c
        funext i n
        dsimp only
        by_cases hi : i.1 ∈ D.support <;>
          by_cases hn : (n : ℕ) < (D i.1).toNat <;>
          simp only [Pi.smul_apply, RingHom.id_apply, hi, hn, dite_true, dite_false, smul_zero] }

/-- RiemannRochAna: extension by zero preserves the principal residue
pairing under effective divisor enlargement. -/
theorem RiemannRochAna_principalDataExtend_residuePairing
    (hE : Module.finrank ℂ E = 1) (D B : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (hDB : ∀ x, D x ≤ B x)
    (c : RiemannRochAna_PrincipalData D) (θ : b3_HolForm E C) :
    RiemannRochAna_principalResiduePairing hE B (RiemannRochAna_principalDataExtend D B c) θ =
      RiemannRochAna_principalResiduePairing hE D c θ := by
  classical
  have hs (i : D.support) : i.1 ∈ B.support := by
    apply Finsupp.mem_support_iff.mpr
    have hn := Finsupp.mem_support_iff.mp i.2
    have hd := hD i.1
    have hb := hDB i.1
    omega
  let e : D.support → B.support := fun i ↦ ⟨i.1, hs i⟩
  have he : Function.Injective e := by
    intro i j hij
    exact Subtype.ext (congrArg (fun j : B.support ↦ j.1) hij)
  unfold RiemannRochAna_principalResiduePairing
  symm
  apply Fintype.sum_of_injective e he
  · intro i hi
    have hnot : i.1 ∉ D.support := by
      intro hiD
      apply hi
      exact ⟨⟨i.1, hiD⟩, Subtype.ext rfl⟩
    apply Finset.sum_eq_zero
    intro n _
    simp only [RiemannRochAna_principalDataExtend, LinearMap.coe_mk, AddHom.coe_mk,
      dif_neg hnot, zero_mul]
  · intro i
    let h : (D i.1).toNat ≤ (B i.1).toNat := Int.toNat_le_toNat (hDB i.1)
    apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
    · intro n hn
      have hnd : ¬(n : ℕ) < (D i.1).toNat := by
        intro hn'
        exact hn ⟨⟨n, hn'⟩, rfl⟩
      simp only [e, RiemannRochAna_principalDataExtend, LinearMap.coe_mk, AddHom.coe_mk,
        dif_pos i.2, dif_neg hnd, zero_mul]
    · intro n
      simp only [e, RiemannRochAna_principalDataExtend, LinearMap.coe_mk, AddHom.coe_mk,
        dif_pos i.2, Fin.coe_castLE, dif_pos n.isLt]

/-- RiemannRochAna: transposing the finite principal residue pairing
preserves the dimension of its range. -/
theorem RiemannRochAna_holPrincipalResidue_range_finrank
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) :
    Module.finrank ℂ
        (LinearMap.range (RiemannRochAna_holPrincipalResidueLinear hE D)) =
      Module.finrank ℂ
        (LinearMap.range (RiemannRochAna_principalResidueLinear hE D)) := by
  letI : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  letI : FiniteDimensional ℂ (b3_HolForm E C) :=
    b3Forms_holForm_finiteDimensional hE
  let B := RiemannRochAna_principalResidueLinear hE D
  change Module.finrank ℂ
      (LinearMap.range (B.dualMap.comp
        (Module.evalEquiv ℂ (b3_HolForm E C)).toLinearMap)) =
    Module.finrank ℂ (LinearMap.range B)
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.finrank_range_dualMap_eq_finrank_range]

/-- RiemannRochAna: the rank of the principal residue map and the dimension
of its transposed holomorphic kernel add to the holomorphic dimension. -/
theorem RiemannRochAna_principalResidue_rank_add_holKernel
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) :
    Module.finrank ℂ
        (LinearMap.range (RiemannRochAna_principalResidueLinear hE D)) +
      Module.finrank ℂ
        (LinearMap.ker (RiemannRochAna_holPrincipalResidueLinear hE D)) =
      Module.finrank ℂ (b3_HolForm E C) := by
  letI : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  letI : FiniteDimensional ℂ (b3_HolForm E C) :=
    b3Forms_holForm_finiteDimensional hE
  rw [← RiemannRochAna_holPrincipalResidue_range_finrank hE D]
  exact (RiemannRochAna_holPrincipalResidueLinear hE D).finrank_range_add_finrank_ker

/-- RiemannRochAna: the principal residue rank is bounded by the
Dolbeault principal-obstruction rank. -/
theorem RiemannRochAna_principalResidue_rank_le_principalClass_rank
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) :
    Module.finrank ℂ (LinearMap.range (RiemannRochAna_principalResidueLinear hE D)) ≤
      Module.finrank ℂ (LinearMap.range (RiemannRochAna_principalClassLinear hE D)) := by
  have hk := Submodule.finrank_mono
    (RiemannRochAna_principalClass_kernel_le_residueKernel hE D)
  have hc := (RiemannRochAna_principalClassLinear hE D).finrank_range_add_finrank_ker
  have hr := (RiemannRochAna_principalResidueLinear hE D).finrank_range_add_finrank_ker
  omega

/-- RiemannRochAna: when holomorphic jets distinguish all forms, the
principal obstruction kernel equals the principal residue kernel. -/
theorem RiemannRochAna_principalClass_kernel_eq_of_holKernel_bot
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hbot : LinearMap.ker (RiemannRochAna_holPrincipalResidueLinear hE D) = ⊥) :
    LinearMap.ker (RiemannRochAna_principalClassLinear hE D) =
      LinearMap.ker (RiemannRochAna_principalResidueLinear hE D) := by
  letI := (b4c_dolbeault_finite_aux (E := E) (C := C) hE).1
  have hr := RiemannRochAna_principalResidue_rank_add_holKernel hE D
  rw [hbot, finrank_bot, add_zero] at hr
  have hc := (LinearMap.range (RiemannRochAna_principalClassLinear hE D)).finrank_le
  rw [(b4c_dolbeault_finite_aux (E := E) (C := C) hE).2] at hc
  have hrc := RiemannRochAna_principalResidue_rank_le_principalClass_rank hE D
  apply Submodule.eq_of_le_of_finrank_eq
    (RiemannRochAna_principalClass_kernel_le_residueKernel hE D)
  have hc' := (RiemannRochAna_principalClassLinear hE D).finrank_range_add_finrank_ker
  have hr' := (RiemannRochAna_principalResidueLinear hE D).finrank_range_add_finrank_ker
  omega

/-- RiemannRochAna: extending coefficients to a dominating divisor
preserves the polar polynomial at every original support point. -/
theorem RiemannRochAna_principalDataExtend_principalPart
    (hE : Module.finrank ℂ E = 1) (D B : C →₀ ℤ)
    (hDB : ∀ x, D x ≤ B x) (c : RiemannRochAna_PrincipalData D)
    (x : C) (hxD : x ∈ D.support) (hxB : x ∈ B.support) :
    RiemannRochAna_principalPartAt hE B (RiemannRochAna_principalDataExtend D B c) ⟨x, hxB⟩ =
      RiemannRochAna_principalPartAt hE D c ⟨x, hxD⟩ := by
  classical
  funext y
  unfold RiemannRochAna_principalPartAt
  symm
  let h : (D x).toNat ≤ (B x).toNat := Int.toNat_le_toNat (hDB x)
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro n hn
    have hnd : ¬(n : ℕ) < (D x).toNat := by
      intro hn'
      exact hn ⟨⟨n, hn'⟩, rfl⟩
    simp only [RiemannRochAna_principalDataExtend, LinearMap.coe_mk, AddHom.coe_mk,
      dif_pos hxD, dif_neg hnd, zero_div]
  · intro n
    simp only [RiemannRochAna_principalDataExtend, LinearMap.coe_mk, AddHom.coe_mk,
      dif_pos hxD, Fin.coe_castLE, dif_pos n.isLt]

/-- RiemannRochAna: extended principal data have zero polar polynomial
at newly added support points. -/
theorem RiemannRochAna_principalDataExtend_principalPart_zero
    (hE : Module.finrank ℂ E = 1) (D B : C →₀ ℤ)
    (c : RiemannRochAna_PrincipalData D) (i : B.support) (hi : i.1 ∉ D.support) :
    RiemannRochAna_principalPartAt hE B (RiemannRochAna_principalDataExtend D B c) i = 0 := by
  funext y
  simp only [RiemannRochAna_principalPartAt, RiemannRochAna_principalDataExtend,
    LinearMap.coe_mk, AddHom.coe_mk, dif_neg hi, zero_div, Finset.sum_const_zero,
    Pi.zero_apply]

/-- RiemannRochAna: cutoff scalars for the same extended principal data
differ by a globally smooth function. -/
theorem RiemannRochAna_principalScalar_extension_difference_smooth [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D B : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (hDB : ∀ x, D x ≤ B x)
    (c : RiemannRochAna_PrincipalData D) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
      (RiemannRochAna_principalScalar hE D c -
        RiemannRochAna_principalScalar hE B (RiemannRochAna_principalDataExtend D B c)) := by
  intro x
  let e := RiemannRochAna_principalDataExtend D B c
  by_cases hxD : x ∈ D.support
  · have hxB : x ∈ B.support := by
      apply Finsupp.mem_support_iff.mpr
      have hn := Finsupp.mem_support_iff.mp hxD
      have hd := hD x
      have hb := hDB x
      omega
    apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [RiemannRochAna_principalScalar_germ hE D c ⟨x, hxD⟩,
      RiemannRochAna_principalScalar_germ hE B e ⟨x, hxB⟩] with y hyD hyB
    change RiemannRochAna_principalScalar hE D c y -
      RiemannRochAna_principalScalar hE B e y = 0
    rw [hyD, hyB, RiemannRochAna_principalDataExtend_principalPart hE D B hDB c x hxD hxB]
    exact sub_self _
  · have hsD := RiemannRochAna_principalScalar_smooth_off_support hE D c x hxD
    have hsB : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
        (RiemannRochAna_principalScalar hE B e) x := by
      by_cases hxB : x ∈ B.support
      · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        have hg := RiemannRochAna_principalScalar_germ hE B e ⟨x, hxB⟩
        rwa [RiemannRochAna_principalDataExtend_principalPart_zero hE D B c ⟨x, hxB⟩ hxD] at hg
      · exact RiemannRochAna_principalScalar_smooth_off_support hE B e x hxB
    exact hsD.sub hsB

/-- RiemannRochAna: a constant vector in a chart trivialization gives
an analytic local section through the central tangent fibre. -/
theorem RiemannRochAna_chartVectorSection_analyticAt (x : C) (v : E) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ω
      (fun y : C ↦ (⟨y, b4cov_vec x y v⟩ : TangentBundle 𝓘(ℂ, E) C)) x := by
  let e := trivializationAt E (TangentSpace 𝓘(ℂ, E)) x
  have hs : (⟨x, b4cov_vec x x v⟩ : TangentBundle 𝓘(ℂ, E) C) ∈ e.source :=
    e.mem_source.mpr (b4cov_mem_baseSet x x (mem_extChartAt_source x))
  rw [e.contMDiffAt_iff (f := fun y : C ↦
    (⟨y, b4cov_vec x y v⟩ : TangentBundle 𝓘(ℂ, E) C)) hs]
  refine ⟨contMDiffAt_id, ?_⟩
  apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ, E)) x] with y hy
  exact b4cov_triv_vec x y hy v

/-- RiemannRochAna: continuous differentials agreeing on punctured base
fibres agree on the central fibre as well. -/
theorem RiemannRochAna_fibre_eq_of_punctured_germ
    (hE : Module.finrank ℂ E = 1) (η θ : TangentBundle 𝓘(ℂ, E) C → ℂ)
    (x : C) (v : E) (hη : ContinuousAt η ⟨x, v⟩) (hθ : ContinuousAt θ ⟨x, v⟩)
    (hg : ∀ᶠ y in 𝓝[≠] x, ∀ u : E, η ⟨y, u⟩ = θ ⟨y, u⟩) :
    η ⟨x, v⟩ = θ ⟨x, v⟩ := by
  letI := RiemannRochAna_punctured_neBot hE x
  let σ : C → TangentBundle 𝓘(ℂ, E) C := fun y ↦ ⟨y, b4cov_vec x y v⟩
  have hs : σ x = ⟨x, v⟩ := by simp only [σ, b4cov_vec_self]
  have hc : ContinuousAt σ x := (RiemannRochAna_chartVectorSection_analyticAt x v).continuousAt
  rw [← hs] at hη hθ
  have he : (η ∘ σ) =ᶠ[𝓝[≠] x] (θ ∘ σ) := by
    filter_upwards [hg] with y hy
    exact hy (b4cov_vec x y v)
  have he0 := ((hη.comp hc).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (hθ.comp hc)).mp he |>.self_of_nhds
  simpa only [Function.comp_apply, hs] using he0

/-- RiemannRochAna: subtraction commutes with the conjugate differential
at real differentiable points. -/
theorem RiemannRochAna_dbar_sub_at (u v : C → ℂ) (x : C)
    (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) u x)
    (hv : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) v x) (w : E) :
    b4c_dbar E C (u - v) ⟨x, w⟩ =
      b4c_dbar E C u ⟨x, w⟩ - b4c_dbar E C v ⟨x, w⟩ := by
  unfold b4c_dbar
  rw [mfderiv_sub hu hv]
  simp only [ContinuousLinearMap.sub_apply]
  ring

/-- RiemannRochAna: the difference between extended principal obstruction
forms is the conjugate differential of their smooth scalar difference. -/
theorem RiemannRochAna_principalScalar_extension_difference_dbar [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D B : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (hDB : ∀ x, D x ≤ B x)
    (c : RiemannRochAna_PrincipalData D) :
    b4c_dbar E C (RiemannRochAna_principalScalar hE D c -
        RiemannRochAna_principalScalar hE B (RiemannRochAna_principalDataExtend D B c)) =
      (RiemannRochAna_principalObstructionLinear hE D c).1 -
        (RiemannRochAna_principalObstructionLinear hE B
          (RiemannRochAna_principalDataExtend D B c)).1 := by
  let e := RiemannRochAna_principalDataExtend D B c
  let u : b4c_SmoothFun E C := ⟨RiemannRochAna_principalScalar hE D c -
    RiemannRochAna_principalScalar hE B e,
    RiemannRochAna_principalScalar_extension_difference_smooth hE D B hD hDB c⟩
  let βD := RiemannRochAna_principalObstructionLinear hE D c
  let βB := RiemannRochAna_principalObstructionLinear hE B e
  funext p
  apply RiemannRochAna_fibre_eq_of_punctured_germ hE
    (b4c_dbar E C u) (βD.1 - βB.1) p.proj p.2
    (b4c_dbar_mem_aux u).1.continuous.continuousAt
    (βD.property.1.sub βB.property.1).continuous.continuousAt
  filter_upwards [RiemannRochAna_punctured_eventually_not_mem_finset B.support p.proj] with y hy
  intro v
  have hyD : y ∉ D.support := by
    intro hyD
    have hd := hD y
    have hb := hDB y
    have hn := Finsupp.mem_support_iff.mp hyD
    have hz : B y = 0 := by simpa [Finsupp.mem_support_iff] using hy
    omega
  have hd := (RiemannRochAna_principalScalar_smooth_off_support hE D c y hyD).mdifferentiableAt
    (by simp)
  have hb := (RiemannRochAna_principalScalar_smooth_off_support hE B e y hy).mdifferentiableAt
    (by simp)
  change b4c_dbar E C (RiemannRochAna_principalScalar hE D c -
    RiemannRochAna_principalScalar hE B e) ⟨y, v⟩ = βD.1 ⟨y, v⟩ - βB.1 ⟨y, v⟩
  rw [RiemannRochAna_dbar_sub_at _ _ y hd hb v,
    RiemannRochAna_principalScalar_dbar hE D c y hyD v,
    RiemannRochAna_principalScalar_dbar hE B e y hy v]

/-- RiemannRochAna: extension by zero preserves the Dolbeault class
of principal data under effective divisor enlargement. -/
theorem RiemannRochAna_principalDataExtend_class [T2Space C]
    (hE : Module.finrank ℂ E = 1) (D B : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (hDB : ∀ x, D x ≤ B x)
    (c : RiemannRochAna_PrincipalData D) :
    RiemannRochAna_principalClassLinear hE D c =
      RiemannRochAna_principalClassLinear hE B (RiemannRochAna_principalDataExtend D B c) := by
  let e := RiemannRochAna_principalDataExtend D B c
  let u : b4c_SmoothFun E C := ⟨RiemannRochAna_principalScalar hE D c -
    RiemannRochAna_principalScalar hE B e,
    RiemannRochAna_principalScalar_extension_difference_smooth hE D B hD hDB c⟩
  let βD := RiemannRochAna_principalObstructionLinear hE D c
  let βB := RiemannRochAna_principalObstructionLinear hE B e
  have hz : (Submodule.Quotient.mk (βD - βB) : b4c_Dolbeault01 E C) = 0 := by
    apply (RiemannRochAna_class_eq_zero_iff hE (βD - βB)).mpr
    exact ⟨u, RiemannRochAna_principalScalar_extension_difference_dbar hE D B hD hDB c⟩
  rw [Submodule.Quotient.mk_sub] at hz
  exact sub_eq_zero.mp hz

/-- RiemannRochAna: for effective divisors, vanishing of all principal
residue pairings is equivalent to vanishing of the Dolbeault obstruction. -/
theorem RiemannRochAna_principalClass_kernel_eq_residueKernel_effective
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (hD : ∀ x, 0 ≤ D x) (x : C) :
    LinearMap.ker (RiemannRochAna_principalClassLinear hE D) =
      LinearMap.ker (RiemannRochAna_principalResidueLinear hE D) := by
  apply le_antisymm (RiemannRochAna_principalClass_kernel_le_residueKernel hE D)
  intro c hc
  obtain ⟨B, -, hDB, hbot⟩ :=
    RiemannRochAna_exists_dominating_holResidueKernel_bot hE D hD x
  have hb : RiemannRochAna_principalDataExtend D B c ∈
      LinearMap.ker (RiemannRochAna_principalResidueLinear hE B) := by
    rw [LinearMap.mem_ker]
    ext θ
    change RiemannRochAna_principalResiduePairing hE B
      (RiemannRochAna_principalDataExtend D B c) θ = 0
    rw [RiemannRochAna_principalDataExtend_residuePairing hE D B hD hDB c θ]
    exact congrArg (fun f : Module.Dual ℂ (b3_HolForm E C) ↦ f θ)
      (LinearMap.mem_ker.mp hc)
  have hbC : RiemannRochAna_principalDataExtend D B c ∈
      LinearMap.ker (RiemannRochAna_principalClassLinear hE B) := by
    rw [RiemannRochAna_principalClass_kernel_eq_of_holKernel_bot hE B hbot]
    exact hb
  change RiemannRochAna_principalClassLinear hE D c = 0
  rw [RiemannRochAna_principalDataExtend_class hE D B hD hDB c]
  exact hbC

/-- RiemannRochAna: constant Laurent coefficients of form ratios depend
linearly on the holomorphic numerator. -/
noncomputable def RiemannRochAna_holRatioValueLinear
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE) :
    b3_HolForm E C →ₗ[ℂ] (C → ℂ) where
  toFun θ x := residue (fun z : ℂ ↦
    (HurwitzPrymRR_loc hE θ x z / HurwitzPrymRR_loc hE w x z) / z) 0
  map_add' θ η := by
    funext x
    change residue (fun z : ℂ ↦
      (HurwitzPrymRR_loc hE (θ + η) x z / HurwitzPrymRR_loc hE w x z) / z) 0 = _
    rw [show (fun z : ℂ ↦
        (HurwitzPrymRR_loc hE (θ + η) x z / HurwitzPrymRR_loc hE w x z) / z) =
      (fun z : ℂ ↦ (HurwitzPrymRR_loc hE θ x z / HurwitzPrymRR_loc hE w x z) / z) +
      (fun z : ℂ ↦ (HurwitzPrymRR_loc hE η x z / HurwitzPrymRR_loc hE w x z) / z) by
        funext z
        simp only [HurwitzPrymRR_loc, b4cov_coef, Submodule.coe_add, Pi.add_apply]
        ring]
    exact residue_add
      (((RiemannRochAna_hol_loc_analytic hE θ x).meromorphicAt.div
        (w.property.2 x)).div analyticAt_id.meromorphicAt)
      (((RiemannRochAna_hol_loc_analytic hE η x).meromorphicAt.div
        (w.property.2 x)).div analyticAt_id.meromorphicAt)
  map_smul' a θ := by
    funext x
    change residue (fun z : ℂ ↦
      (HurwitzPrymRR_loc hE (a • θ) x z / HurwitzPrymRR_loc hE w x z) / z) 0 = _
    rw [show (fun z : ℂ ↦
        (HurwitzPrymRR_loc hE (a • θ) x z / HurwitzPrymRR_loc hE w x z) / z) =
      (fun z : ℂ ↦ a *
        ((HurwitzPrymRR_loc hE θ x z / HurwitzPrymRR_loc hE w x z) / z)) by
        funext z
        simp only [HurwitzPrymRR_loc, b4cov_coef, Submodule.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        ring,
      residue_const_mul]
    rfl

/-- RiemannRochAna: a meromorphic function of nonnegative order cannot
take the value at infinity. -/
theorem RiemannRochAna_ne_infty_of_ord_nonneg
    [T2Space C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (F : b4c_MeroFun E C) (x : C)
    (hx : 0 ≤ b4c_ord E F x) : F x ≠ OnePoint.infty := by
  intro hxi
  have hx0 : F x ≠ (0 : ℂ) := by
    intro hxz
    exact OnePoint.coe_ne_infty (0 : ℂ) (hxz.symm.trans hxi)
  obtain ⟨y, hy⟩ := F.property.2
  have hnc : ∃ a b, F a ≠ F b := by
    refine ⟨x, y, ?_⟩
    intro hxy
    apply hy
    rw [← hxy, hxi]
  have hr := b4cov_ramIndex_pos F F.property.1 hnc x
  rw [b4c_ord, if_neg hx0, if_pos hxi] at hx
  omega

/-- RiemannRochAna: a meromorphic-function divisor with finite order support
evaluates to the local integer order. -/
theorem RiemannRochAna_div_apply_of_finite
    (F : C → OnePoint ℂ)
    (hfin : (Function.support (b4c_ord E F)).Finite) (x : C) :
    b4c_div E F x = b4c_ord E F x := by
  simp only [b4c_div, dif_pos hfin, Finsupp.onFinset_apply]

/-- RiemannRochAna: the global meromorphic form ratio has local integer
order equal to the difference of numerator and denominator form orders. -/
theorem RiemannRochAna_formRatio_ord
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (θ : b3_HolForm E C) (hθ : θ ≠ 0)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤)
    (x : C) :
    b4c_ord E (b4c_formRatio (hE := hE) θ w) x =
      b4c_ordForm (hE := hE) θ x - b4c_ordForm (hE := hE) w x := by
  let η : b4c_MeroForm E C hE := ⟨θ, RiemannRochAna_hol_isMeroForm hE θ⟩
  have hη : (η : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0 := by
    intro hz
    apply hθ
    exact Subtype.ext hz
  obtain ⟨y, hy⟩ := RiemannRochAna_hol_nonzero_germ hE θ hθ
  have hgη : ∃ y, meromorphicOrderAt (HurwitzPrymRR_loc hE η y) 0 ≠ ⊤ :=
    ⟨y, hy.trans_ne (by simp)⟩
  have hd := congrArg (fun A : C →₀ ℤ ↦ A x)
    (b4c_divForm_sub_aux hE η w hη hw hgη hgw)
  rw [Finsupp.sub_apply,
    RiemannRochAna_divForm_apply_of_finite hE η
      (b4c_meroForm_orderSupport_finite_aux hE η),
    RiemannRochAna_divForm_apply_of_finite hE w
      (b4c_meroForm_orderSupport_finite_aux hE w),
    RiemannRochAna_div_apply_of_finite
      (b4c_formRatio (hE := hE) η w)
      (b4c_formRatio_spec_aux hE η w hη hw hgη hgw)] at hd
  exact hd.symm

/-- RiemannRochAna: adding the canonical-divisor coefficient to the local
form-ratio order cancels the denominator order. -/
theorem RiemannRochAna_hol_ratio_add_canonical_sub
    (hE : Module.finrank ℂ E = 1) (θ : b3_HolForm E C)
    (w : b4c_MeroForm E C hE)
    (hfin : (Function.support (b4c_ordForm (hE := hE) w)).Finite)
    (D : C →₀ ℤ) (x : C) :
    b4c_ordForm (hE := hE) θ x - b4c_ordForm (hE := hE) w x +
        (b4c_divForm (hE := hE) w - D) x =
      b4c_ordForm (hE := hE) θ x - D x := by
  rw [Finsupp.sub_apply, RiemannRochAna_divForm_apply_of_finite hE w hfin]
  ring

/-- RiemannRochAna: the ratio of an effective-kernel form by a fixed
meromorphic form is bounded by the corresponding canonical divisor. -/
theorem RiemannRochAna_formRatio_canonical_bound
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (θ : b3_HolForm E C) (hθ : θ ≠ 0)
    (hker : θ ∈ LinearMap.ker
      (RiemannRochAna_holPrincipalResidueLinear hE D))
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤)
    (x : C) :
    0 ≤ b4c_ord E (b4c_formRatio (hE := hE) θ w) x +
      (b4c_divForm (hE := hE) w - D) x := by
  rw [RiemannRochAna_formRatio_ord hE θ hθ w hw hgw x,
    RiemannRochAna_hol_ratio_add_canonical_sub hE θ w
      (b4c_meroForm_orderSupport_finite_aux hE w) D x]
  exact sub_nonneg.mpr
    (RiemannRochAna_holKernel_divisor_bound hE D hD θ hθ hker x)

end RiemannRochAnaMeromorphicDifferential

end HodgeLean.Foundations.Program
