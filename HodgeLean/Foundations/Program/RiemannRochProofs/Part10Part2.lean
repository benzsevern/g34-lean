module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part10Part1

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

/-- RiemannRochAna: a nonnegative-order germ has its normalized value
given by the residue of its quotient by the coordinate. -/
theorem RiemannRochAna_residue_coordinate_value
    (f : ℂ → ℂ) (hf : MeromorphicAt f 0)
    (ho : 0 ≤ meromorphicOrderAt f 0) :
    residue (fun z ↦ f z / z) 0 =
      if meromorphicOrderAt f 0 = 0 then meromorphicTrailingCoeffAt f 0 else 0 := by
  obtain ⟨g, hg, hfg⟩ :=
    RiemannRochAna_analytic_extension_of_order_nonnegative f hf ho
  have hr : residue (fun z ↦ f z / z) 0 = g 0 := by
    calc
      _ = residue (fun z ↦ g z / z) 0 := by
        apply residue_congr_nhdsNE
        filter_upwards [hfg] with z hz
        rw [hz]
      _ = g 0 := by
        simpa using residue_div_sub_pow_of_analyticAt hg 0
  rw [hr, meromorphicOrderAt_congr hfg,
    meromorphicTrailingCoeffAt_congr_nhdsNE hfg]
  have hz : meromorphicOrderAt g 0 = 0 ↔ g 0 ≠ 0 := by
    rw [hg.meromorphicOrderAt_eq, ENat.map_natCast_eq_zero,
      hg.analyticOrderAt_eq_zero]
  by_cases hg0 : g 0 = 0
  · rw [if_neg (by simpa [hz] using hg0), hg0]
  · rw [if_pos (hz.mpr hg0), hg.meromorphicTrailingCoeffAt_of_ne_zero hg0]

/-- RiemannRochAna: at finite ratio values, the constant Laurent
coefficient agrees with the normalized sphere-valued ratio. -/
theorem RiemannRochAna_holRatioValueLinear_eq
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (θ : b3_HolForm E C) (x : C)
    (hx : b4c_formRatio (hE := hE) θ w x ≠ OnePoint.infty) :
    RiemannRochAna_holRatioValueLinear hE w θ x =
      (b4c_formRatio (hE := hE) θ w x).elim 0 id := by
  let q : ℂ → ℂ := fun z ↦
    HurwitzPrymRR_loc hE θ x z / HurwitzPrymRR_loc hE w x z
  have hq : MeromorphicAt q 0 :=
    (RiemannRochAna_hol_loc_analytic hE θ x).meromorphicAt.div (w.property.2 x)
  have ho : 0 ≤ meromorphicOrderAt q 0 := by
    apply le_of_not_gt
    intro hn
    apply hx
    simp only [b4c_formRatio, show meromorphicOrderAt
      (fun z ↦ HurwitzPrymRR_loc hE θ x z / HurwitzPrymRR_loc hE w x z) 0 < 0
        from hn, if_true]
  change residue (fun z ↦ q z / z) 0 = _
  rw [RiemannRochAna_residue_coordinate_value q hq ho]
  change (if meromorphicOrderAt q 0 = 0 then meromorphicTrailingCoeffAt q 0 else 0) =
    (if meromorphicOrderAt q 0 < 0 then OnePoint.infty
      else if meromorphicOrderAt q 0 = 0 then
        ((meromorphicTrailingCoeffAt q 0 : ℂ) : OnePoint ℂ) else (0 : ℂ)).elim 0 id
  rw [if_neg (not_lt.mpr ho)]
  split_ifs <;> rfl

/-- RiemannRochAna: division by the fixed meromorphic form sends the
effective residue kernel into the complementary Riemann--Roch space. -/
theorem RiemannRochAna_holKernelRatio_mem
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (θ : b3_HolForm E C) (hθ : θ ≠ 0)
    (hker : θ ∈ LinearMap.ker
      (RiemannRochAna_holPrincipalResidueLinear hE D))
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    (fun x : {x : C // x ∉ (b4c_divForm (hE := hE) w - D).support} ↦
      (b4c_formRatio (hE := hE) θ w x.1).elim 0 id) ∈
        b4c_L (E := E) (b4c_divForm (hE := hE) w - D) := by
  let η : b4c_MeroForm E C hE :=
    ⟨θ, RiemannRochAna_hol_isMeroForm hE θ⟩
  have hη : (η : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0 := by
    intro hz
    apply hθ
    exact Subtype.ext hz
  obtain ⟨y, hy⟩ := RiemannRochAna_hol_nonzero_germ hE θ hθ
  have hgη : ∃ y, meromorphicOrderAt (HurwitzPrymRR_loc hE η y) 0 ≠ ⊤ :=
    ⟨y, hy.trans_ne (by simp)⟩
  let F : b4c_MeroFun E C :=
    ⟨b4c_formRatio (hE := hE) η w,
      b4c_formRatio_isMeroFun_aux hE η w hη hw hgη hgw⟩
  change (fun x : {x : C // x ∉ (b4c_divForm (hE := hE) w - D).support} ↦
      (F x.1).elim 0 id) ∈
    (b4c_L (E := E) (b4c_divForm (hE := hE) w - D) : Set _)
  rw [b4c_L_eq_restrictions_aux hE]
  by_cases hz : (fun x : {x : C // x ∉
      (b4c_divForm (hE := hE) w - D).support} ↦
        (F x.1).elim 0 id) = 0
  · exact Or.inl hz
  · right
    have hFn : ∃ x, F x ≠ (0 : ℂ) := by
      have hxn : ∃ x : {x : C // x ∉
          (b4c_divForm (hE := hE) w - D).support}, (F x.1).elim 0 id ≠ 0 := by
        by_contra hn
        apply hz
        funext x
        exact not_ne_iff.mp (not_exists.mp hn x)
      obtain ⟨x, hx⟩ := hxn
      refine ⟨x.1, ?_⟩
      intro hx0
      apply hx
      simp [hx0]
    refine ⟨F, hFn, ?_, ?_, rfl⟩
    · intro x hx
      apply RiemannRochAna_ne_infty_of_ord_nonneg hE F x
      have hb := RiemannRochAna_formRatio_canonical_bound
        hE D hD θ hθ hker w hw hgw x
      have hx0 : (b4c_divForm (hE := hE) w - D) x = 0 := by
        simpa [Finsupp.mem_support_iff] using hx
      rw [hx0, add_zero] at hb
      exact hb
    · exact RiemannRochAna_formRatio_canonical_bound
        hE D hD θ hθ hker w hw hgw

/-- RiemannRochAna: the linear Laurent-coefficient construction takes
the effective residue kernel into the complementary divisor space. -/
theorem RiemannRochAna_holRatioValueLinear_mem
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (θ : b3_HolForm E C)
    (hker : θ ∈ LinearMap.ker
      (RiemannRochAna_holPrincipalResidueLinear hE D))
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    (fun x : {x : C // x ∉ (b4c_divForm (hE := hE) w - D).support} ↦
      RiemannRochAna_holRatioValueLinear hE w θ x.1) ∈
        b4c_L (E := E) (b4c_divForm (hE := hE) w - D) := by
  by_cases hθ : θ = 0
  · subst θ
    have hz : (fun x : {x : C // x ∉
        (b4c_divForm (hE := hE) w - D).support} ↦
        RiemannRochAna_holRatioValueLinear hE w 0 x.1) = 0 := by
      funext x
      exact congrFun (map_zero (RiemannRochAna_holRatioValueLinear hE w)) x.1
    rw [hz]
    exact (b4c_L (E := E) (b4c_divForm (hE := hE) w - D)).zero_mem
  let η : b4c_MeroForm E C hE := ⟨θ, RiemannRochAna_hol_isMeroForm hE θ⟩
  have hη : (η : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0 := by
    intro hz
    exact hθ (Subtype.ext hz)
  obtain ⟨y, hy⟩ := RiemannRochAna_hol_nonzero_germ hE θ hθ
  have hgη : ∃ y, meromorphicOrderAt (HurwitzPrymRR_loc hE η y) 0 ≠ ⊤ :=
    ⟨y, hy.trans_ne (by simp)⟩
  let F : b4c_MeroFun E C := ⟨b4c_formRatio (hE := hE) η w,
    b4c_formRatio_isMeroFun_aux hE η w hη hw hgη hgw⟩
  have hfin (x : {x : C // x ∉ (b4c_divForm (hE := hE) w - D).support}) :
      b4c_formRatio (hE := hE) θ w x.1 ≠ OnePoint.infty := by
    apply RiemannRochAna_ne_infty_of_ord_nonneg hE F x.1
    have hb := RiemannRochAna_formRatio_canonical_bound
      hE D hD θ hθ hker w hw hgw x.1
    have hx0 : (b4c_divForm (hE := hE) w - D) x.1 = 0 := by
      simpa [Finsupp.mem_support_iff] using x.2
    simpa only [hx0, add_zero] using hb
  have heq : (fun x : {x : C // x ∉ (b4c_divForm (hE := hE) w - D).support} ↦
      RiemannRochAna_holRatioValueLinear hE w θ x.1) =
      fun x ↦ (b4c_formRatio (hE := hE) θ w x.1).elim 0 id := by
    funext x
    exact RiemannRochAna_holRatioValueLinear_eq hE w θ x.1 (hfin x)
  rw [heq]
  exact RiemannRochAna_holKernelRatio_mem hE D hD θ hθ hker w hw hgw

/-- RiemannRochAna: division by a fixed meromorphic differential defines
a linear map from the effective residue kernel to the complementary space. -/
noncomputable def RiemannRochAna_holKernelRatioLinear
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    LinearMap.ker (RiemannRochAna_holPrincipalResidueLinear hE D) →ₗ[ℂ]
      b4c_L (E := E) (b4c_divForm (hE := hE) w - D) where
  toFun θ := ⟨fun x ↦ RiemannRochAna_holRatioValueLinear hE w θ.1 x.1,
    RiemannRochAna_holRatioValueLinear_mem hE D hD θ.1 θ.2 w hw hgw⟩
  map_add' θ η := by
    apply Subtype.ext
    funext x
    exact congrFun ((RiemannRochAna_holRatioValueLinear hE w).map_add θ.1 η.1) x.1
  map_smul' a θ := by
    apply Subtype.ext
    funext x
    exact congrFun ((RiemannRochAna_holRatioValueLinear hE w).map_smul a θ.1) x.1

/-- RiemannRochAna: locally dividing a holomorphic differential by a
meromorphic differential subtracts their meromorphic orders. -/
theorem RiemannRochAna_hol_div_form_local_order
    (hE : Module.finrank ℂ E = 1) (θ : b3_HolForm E C)
    (w : b4c_MeroForm E C hE) (x : C) :
    meromorphicOrderAt (fun z : ℂ ↦
        HurwitzPrymRR_loc hE θ x z / HurwitzPrymRR_loc hE w x z) 0 =
      meromorphicOrderAt (HurwitzPrymRR_loc hE θ x) 0 -
        meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 := by
  exact meromorphicOrderAt_div
    (RiemannRochAna_hol_loc_analytic hE θ x).meromorphicAt (w.2.2 x)

/-- RiemannRochAna: a nonzero holomorphic numerator has a nonzero
constant ratio coefficient outside any prescribed finite set. -/
theorem RiemannRochAna_holRatioValue_nonzero_off_finset
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (θ : b3_HolForm E C) (hθ : θ ≠ 0)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤)
    (S : Finset C) :
    ∃ x, x ∉ S ∧ RiemannRochAna_holRatioValueLinear hE w θ x ≠ 0 := by
  classical
  let η : b4c_MeroForm E C hE := ⟨θ, RiemannRochAna_hol_isMeroForm hE θ⟩
  let A := b4c_divForm (hE := hE) η
  let B := b4c_divForm (hE := hE) w
  let T := S ∪ (A.support ∪ B.support)
  obtain ⟨y, hy⟩ := hgw
  obtain ⟨x, hx⟩ := RiemannRochAna_exists_unmarked hE y (fun i : T ↦ i.1)
  have hxT : x ∉ T := by
    intro hxT
    exact hx ⟨⟨x, hxT⟩, rfl⟩
  have hxS : x ∉ S := fun h ↦ hxT (Finset.mem_union_left _ h)
  have hxA : x ∉ A.support := fun h ↦
    hxT (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hxB : x ∉ B.support := fun h ↦
    hxT (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have ha0 : A x = 0 := by simpa [Finsupp.mem_support_iff] using hxA
  have hb0 : B x = 0 := by simpa [Finsupp.mem_support_iff] using hxB
  have ha : meromorphicOrderAt (HurwitzPrymRR_loc hE θ x) 0 = 0 := by
    have hh := RiemannRochAna_coe_divForm_apply hE η
      (b4c_meroForm_orderSupport_finite_aux hE η) x
      (RiemannRochAna_hol_order_ne_top hE θ hθ x)
    change ((A x : ℤ) : WithTop ℤ) = _ at hh
    rw [ha0] at hh
    exact hh.symm
  have hb : meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 = 0 := by
    have hh := RiemannRochAna_coe_divForm_apply hE w
      (b4c_meroForm_orderSupport_finite_aux hE w) x
      (RiemannRochAna_meroForm_order_ne_top hE w hw ⟨y, hy⟩ x)
    change ((B x : ℤ) : WithTop ℤ) = _ at hh
    rw [hb0] at hh
    exact hh.symm
  let q : ℂ → ℂ := fun z ↦
    HurwitzPrymRR_loc hE θ x z / HurwitzPrymRR_loc hE w x z
  have hq : MeromorphicAt q 0 :=
    (RiemannRochAna_hol_loc_analytic hE θ x).meromorphicAt.div (w.property.2 x)
  have hqo : meromorphicOrderAt q 0 = 0 := by
    change meromorphicOrderAt (fun z ↦
      HurwitzPrymRR_loc hE θ x z / HurwitzPrymRR_loc hE w x z) 0 = 0
    rw [RiemannRochAna_hol_div_form_local_order, ha, hb]
    simp
  refine ⟨x, hxS, ?_⟩
  change residue (fun z ↦ q z / z) 0 ≠ 0
  rw [RiemannRochAna_residue_coordinate_value q hq (le_of_eq hqo.symm), if_pos hqo]
  exact hq.meromorphicTrailingCoeffAt_ne_zero (by rw [hqo]; simp)

/-- RiemannRochAna: dividing holomorphic forms by the fixed meromorphic
differential is injective on the effective residue kernel. -/
theorem RiemannRochAna_holKernelRatioLinear_injective
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (hD : ∀ x, 0 ≤ D x) (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    Function.Injective (RiemannRochAna_holKernelRatioLinear hE D hD w hw hgw) := by
  intro θ₁ θ₂ heq
  apply sub_eq_zero.mp
  have hzero : RiemannRochAna_holKernelRatioLinear hE D hD w hw hgw (θ₁ - θ₂) = 0 := by
    exact (map_sub (RiemannRochAna_holKernelRatioLinear hE D hD w hw hgw) θ₁ θ₂).trans
      ((congrArg (fun v ↦ v - RiemannRochAna_holKernelRatioLinear hE D hD w hw hgw θ₂)
        heq).trans (sub_self _))
  let θ := θ₁ - θ₂
  apply Subtype.ext
  change θ.1 = 0
  by_contra hθ
  obtain ⟨x, hx, hne⟩ := RiemannRochAna_holRatioValue_nonzero_off_finset
    hE θ.1 hθ w hw hgw (b4c_divForm (hE := hE) w - D).support
  apply hne
  exact congrArg (fun f : b4c_L (E := E) (b4c_divForm (hE := hE) w - D) ↦
    (f : {x : C // x ∉ (b4c_divForm (hE := hE) w - D).support} → ℂ) ⟨x, hx⟩)
    hzero

/-- RiemannRochAna: local analytic differential extensions of common
punctured fibre data agree near each centre. -/
theorem RiemannRochAna_glue_differential_germs [T1Space C]
    (hE : Module.finrank ℂ E = 1)
    (f : TangentBundle 𝓘(ℂ, E) C → ℂ)
    (η : C → TangentBundle 𝓘(ℂ, E) C → ℂ)
    (hη : ∀ x, ∀ᶠ y in 𝓝 x, ∀ v : E,
      ContMDiffAt (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, ℂ) ω (η x) ⟨y, v⟩)
    (hg : ∀ x, ∀ᶠ y in 𝓝[≠] x, ∀ v : E, η x ⟨y, v⟩ = f ⟨y, v⟩) :
    ∀ x, ∀ᶠ y in 𝓝 x, ∀ v : E, η y ⟨y, v⟩ = η x ⟨y, v⟩ := by
  intro x
  have he : ∀ᶠ z in 𝓝 x, z ≠ x → ∀ v : E, η x ⟨z, v⟩ = f ⟨z, v⟩ := by
    simpa only [eventually_nhdsWithin_iff, mem_compl_iff, mem_singleton_iff] using hg x
  filter_upwards [he.eventually_nhds, hη x] with y hy hya
  intro v
  by_cases hyx : y = x
  · subst y; rfl
  have hxy : ∀ᶠ z in 𝓝 y, ∀ u : E, η x ⟨z, u⟩ = f ⟨z, u⟩ := by
    filter_upwards [hy, eventually_ne_nhds hyx] with z hz hzx
    exact hz hzx
  have hsame : ∀ᶠ z in 𝓝[≠] y, ∀ u : E, η y ⟨z, u⟩ = η x ⟨z, u⟩ := by
    filter_upwards [hg y, hxy.filter_mono nhdsWithin_le_nhds] with z hz hzx u
    exact (hz u).trans (hzx u).symm
  exact RiemannRochAna_fibre_eq_of_punctured_germ hE (η y) (η x) y v
    (((hη y).self_of_nhds v).continuousAt) ((hya v).continuousAt) hsame

/-- RiemannRochAna: compatible analytic local differential extensions
assemble into a global holomorphic differential. -/
theorem RiemannRochAna_holForm_of_punctured_extensions [T1Space C]
    (hE : Module.finrank ℂ E = 1)
    (f : TangentBundle 𝓘(ℂ, E) C → ℂ)
    (h : ∀ x, ∃ η : TangentBundle 𝓘(ℂ, E) C → ℂ,
      HurwitzPrymRR_IsLinear η ∧
      (∀ᶠ y in 𝓝 x, ∀ v : E,
        ContMDiffAt 𝓘(ℂ, E).tangent 𝓘(ℂ, ℂ) ω η ⟨y, v⟩) ∧
      ∀ᶠ y in 𝓝[≠] x, ∀ v : E, η ⟨y, v⟩ = f ⟨y, v⟩) :
    ∃ θ : b3_HolForm E C,
      ∀ x, ∀ᶠ y in 𝓝[≠] x, ∀ v : E, θ.1 ⟨y, v⟩ = f ⟨y, v⟩ := by
  choose η hlin hhol hg using h
  have hglue := RiemannRochAna_glue_differential_germs hE f η hhol hg
  let Θ : TangentBundle 𝓘(ℂ, E) C → ℂ := fun p ↦ η p.proj p
  have hΘ : Θ ∈ b3_HolForm E C := by
    refine ⟨?_, ?_⟩
    · intro p
      have hp : ContMDiffAt 𝓘(ℂ, E).tangent 𝓘(ℂ, ℂ) ω (η p.proj) p :=
        (hhol p.proj).self_of_nhds p.2
      apply hp.congr_of_eventuallyEq
      have hproj := (FiberBundle.continuous_proj E
        (TangentSpace 𝓘(ℂ, E) : C → Type)).continuousAt (x := p)
      filter_upwards [hproj.preimage_mem_nhds (hglue p.proj)] with q hq
      exact hq q.2
    · intro y a v u
      exact hlin y y a v u
  refine ⟨⟨Θ, hΘ⟩, ?_⟩
  intro x
  filter_upwards [(hglue x).filter_mono nhdsWithin_le_nhds, hg x] with y hy hgy
  intro v
  exact (hy v).trans (hgy v)

/-- RiemannRochAna: multiplying a function bounded by the complementary
divisor by the fixed differential gives the required local form order. -/
theorem RiemannRochAna_canonicalProduct_local_order_bound
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤)
    (F : b4c_MeroFun E C) (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hbound : ∀ x, 0 ≤ b4c_ord E F x + (b4c_divForm (hE := hE) w - D) x)
    (x : C) :
    (D x : WithTop ℤ) ≤ meromorphicOrderAt (fun z : ℂ ↦
      RiemannRochAna_functionLocal hE F x z * HurwitzPrymRR_loc hE w x z) 0 := by
  have hf : MeromorphicAt (RiemannRochAna_functionLocal hE F x) 0 :=
    RiemannRochAna_sphere_map_meromorphic hE F F.property.1 x
  change (D x : WithTop ℤ) ≤ meromorphicOrderAt
    (RiemannRochAna_functionLocal hE F x * HurwitzPrymRR_loc hE w x) 0
  rw [meromorphicOrderAt_mul hf (w.property.2 x),
    ← RiemannRochAna_ord_eq_local hE F hFn x,
    ← RiemannRochAna_coe_divForm_apply hE w
      (b4c_meroForm_orderSupport_finite_aux hE w) x
      (RiemannRochAna_meroForm_order_ne_top hE w hw hgw x)]
  have hb : D x ≤ b4c_ord E F x + b4c_divForm (hE := hE) w x := by
    have hb := hbound x
    rw [Finsupp.sub_apply] at hb
    omega
  exact_mod_cast hb

/-- RiemannRochAna: effective complementary bounds give analytic local
product extensions with the prescribed vanishing jets. -/
theorem RiemannRochAna_canonicalProduct_analytic_extension
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (hD : ∀ x, 0 ≤ D x)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤)
    (F : b4c_MeroFun E C) (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hbound : ∀ x, 0 ≤ b4c_ord E F x + (b4c_divForm (hE := hE) w - D) x)
    (x : C) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      (fun z : ℂ ↦ RiemannRochAna_functionLocal hE F x z *
        HurwitzPrymRR_loc hE w x z) =ᶠ[𝓝[≠] 0] g ∧
      ∀ n : ℕ, n < (D x).toNat → iteratedDeriv n g 0 = 0 := by
  let f : ℂ → ℂ := fun z ↦ RiemannRochAna_functionLocal hE F x z *
    HurwitzPrymRR_loc hE w x z
  have hf : MeromorphicAt f 0 :=
    (RiemannRochAna_sphere_map_meromorphic hE F F.property.1 x).mul (w.property.2 x)
  have ho : (D x : WithTop ℤ) ≤ meromorphicOrderAt f 0 :=
    RiemannRochAna_canonicalProduct_local_order_bound hE D w hw hgw F hFn hbound x
  have hn : (0 : WithTop ℤ) ≤ (D x : WithTop ℤ) := by exact_mod_cast hD x
  obtain ⟨g, hg, hfg⟩ :=
    RiemannRochAna_analytic_extension_of_order_nonnegative f hf (hn.trans ho)
  refine ⟨g, hg, hfg, ?_⟩
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg).mp
  apply (RiemannRochAna_nat_le_analyticOrder_iff_le_meromorphicOrder
    g hg (D x).toNat).mpr
  rw [Int.toNat_of_nonneg (hD x)]
  rwa [meromorphicOrderAt_congr hfg] at ho

/-- RiemannRochAna: a scalar coefficient in a centered chart determines
a fibrewise linear differential on its chart domain. -/
noncomputable def RiemannRochAna_chartDifferential
    (hE : Module.finrank ℂ E = 1) (x : C) (g : ℂ → ℂ) :
    TangentBundle 𝓘(ℂ, E) C → ℂ :=
  fun p ↦ g (RiemannRochAna_coordinate hE x p.proj) *
    (b4cov_lineEquiv hE).symm
      ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x).linearMapAt ℂ p.proj p.2)

/-- RiemannRochAna: the differential constructed in a chart is linear
on every tangent fibre. -/
theorem RiemannRochAna_chartDifferential_linear
    (hE : Module.finrank ℂ E = 1) (x : C) (g : ℂ → ℂ) :
    HurwitzPrymRR_IsLinear (RiemannRochAna_chartDifferential hE x g) := by
  intro y a v w
  simp only [RiemannRochAna_chartDifferential, map_add, map_smul, smul_eq_mul]
  ring

/-- RiemannRochAna: agreement of centered scalar germs gives agreement
of the reconstructed differentials on punctured fibres. -/
theorem RiemannRochAna_chartDifferential_germ
    (hE : Module.finrank ℂ E = 1) (x : C) (g : ℂ → ℂ)
    (θ : TangentBundle 𝓘(ℂ, E) C → ℂ) (hθ : HurwitzPrymRR_IsLinear θ)
    (hg : HurwitzPrymRR_loc hE θ x =ᶠ[𝓝[≠] 0] g) :
    ∀ᶠ y in 𝓝[≠] x, ∀ v : E,
      RiemannRochAna_chartDifferential hE x g ⟨y, v⟩ = θ ⟨y, v⟩ := by
  let L := b4cov_lineEquiv hE
  let z := RiemannRochAna_coordinate hE x
  let φ := extChartAt 𝓘(ℂ, E) x
  have hz : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω z x :=
    RiemannRochAna_coordinate_analytic hE x x (mem_extChartAt_source x)
  have hz0 : z x = 0 := RiemannRochAna_coordinate_self hE x
  have hs : ∀ᶠ y in 𝓝 x, y ∈ φ.source :=
    (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
  have ht : Tendsto z (𝓝[≠] x) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [hz0] using hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hys hyx
      exact RiemannRochAna_coordinate_ne hE x y hys hyx
  filter_upwards [ht hg, hs.filter_mono nhdsWithin_le_nhds] with y hy hys
  have he : φ x + L (z y) = φ y := by
    dsimp only [z, RiemannRochAna_coordinate]
    rw [L.apply_symm_apply]
    abel
  have hcoef : θ ⟨y, b4cov_vec x y (L 1)⟩ = g (z y) := by
    change θ ⟨φ.symm (φ x + L (z y)),
      b4cov_vec x (φ.symm (φ x + L (z y))) (L 1)⟩ = g (z y) at hy
    rw [he, φ.left_inv hys] at hy
    exact hy
  intro v
  let u := (trivializationAt E (TangentSpace 𝓘(ℂ, E)) x ⟨y, v⟩).2
  have hu : u = L.symm u • L 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact (L.apply_symm_apply u).symm
  have hv : L.symm u • b4cov_vec x y (L 1) = v := by
    rw [← b4cov_vec_smul x y hys, ← hu]
    exact b4cov_vec_triv x y hys v
  dsimp only [RiemannRochAna_chartDifferential]
  rw [Bundle.Trivialization.linearMapAt_apply, if_pos (b4cov_mem_baseSet x y hys)]
  change g (z y) * L.symm u = θ ⟨y, v⟩
  rw [← hcoef, mul_comm, ← hθ.smul y (L.symm u) (b4cov_vec x y (L 1)), hv]

/-- RiemannRochAna: an analytic chart coefficient gives an analytic
differential at every vector over a point of that chart. -/
theorem RiemannRochAna_chartDifferential_analyticAt
    (hE : Module.finrank ℂ E = 1) (x y : C) (g : ℂ → ℂ)
    (hy : y ∈ (extChartAt 𝓘(ℂ, E) x).source)
    (hg : AnalyticAt ℂ g (RiemannRochAna_coordinate hE x y)) (v : E) :
    ContMDiffAt 𝓘(ℂ, E).tangent 𝓘(ℂ, ℂ) ω
      (RiemannRochAna_chartDifferential hE x g) ⟨y, v⟩ := by
  let e := trivializationAt E (TangentSpace 𝓘(ℂ, E)) x
  let p : TangentBundle 𝓘(ℂ, E) C := ⟨y, v⟩
  have hp : p ∈ e.source := e.mem_source.mpr (b4cov_mem_baseSet x y hy)
  have heq : RiemannRochAna_chartDifferential hE x g =ᶠ[𝓝 p]
      fun q ↦ g (RiemannRochAna_coordinate hE x q.proj) *
        (b4cov_lineEquiv hE).symm (e q).2 := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    dsimp only [RiemannRochAna_chartDifferential]
    rw [Bundle.Trivialization.linearMapAt_apply, if_pos (e.mem_source.mp hq)]
  have hcoord : ContMDiffAt 𝓘(ℂ, E).tangent 𝓘(ℂ, ℂ) ω
      (fun q : TangentBundle 𝓘(ℂ, E) C ↦ RiemannRochAna_coordinate hE x q.proj) p :=
    ContMDiffAt.comp (g := RiemannRochAna_coordinate hE x)
      (f := fun q : TangentBundle 𝓘(ℂ, E) C ↦ q.proj) p
      (RiemannRochAna_coordinate_analytic hE x y hy)
      (Bundle.contMDiffAt_proj (TangentSpace 𝓘(ℂ, E)))
  have hcoef := hg.contDiffAt.contMDiffAt.comp p hcoord
  have ht := (e.contMDiffOn (IB := 𝓘(ℂ, E)) (n := ω)).contMDiffAt
    (e.open_source.mem_nhds hp)
  have hv : ContMDiffAt 𝓘(ℂ, E).tangent 𝓘(ℂ, ℂ) ω
      (fun q : TangentBundle 𝓘(ℂ, E) C ↦ (b4cov_lineEquiv hE).symm (e q).2) p :=
    (b4cov_lineEquiv hE).symm.contDiff.contMDiff.contMDiffAt.comp p
      (contMDiffAt_snd.comp p ht)
  exact (hcoef.mul hv).congr_of_eventuallyEq heq

/-- RiemannRochAna: bounded canonical products have analytic differential
extensions on a neighborhood of each base point. -/
theorem RiemannRochAna_canonicalProduct_local_differential
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (hD : ∀ x, 0 ≤ D x)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤)
    (F : b4c_MeroFun E C) (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hbound : ∀ x, 0 ≤ b4c_ord E F x + (b4c_divForm (hE := hE) w - D) x)
    (x : C) :
    ∃ η : TangentBundle 𝓘(ℂ, E) C → ℂ, HurwitzPrymRR_IsLinear η ∧
      (∀ᶠ y in 𝓝 x, ∀ v : E, ContMDiffAt 𝓘(ℂ, E).tangent 𝓘(ℂ, ℂ) ω η ⟨y, v⟩) ∧
      ∀ᶠ y in 𝓝[≠] x, ∀ v : E, η ⟨y, v⟩ = (F y).elim 0 id * w ⟨y, v⟩ := by
  obtain ⟨g, hg, hfg, -⟩ :=
    RiemannRochAna_canonicalProduct_analytic_extension hE D hD w hw hgw F hFn hbound x
  let θ : TangentBundle 𝓘(ℂ, E) C → ℂ := fun p ↦ (F p.proj).elim 0 id * w p
  have hθ : HurwitzPrymRR_IsLinear θ := by
    intro y a v u
    dsimp only [θ]
    rw [w.property.1 y a v u]
    ring
  change HurwitzPrymRR_loc hE θ x =ᶠ[𝓝[≠] 0] g at hfg
  refine ⟨RiemannRochAna_chartDifferential hE x g,
    RiemannRochAna_chartDifferential_linear hE x g, ?_,
    RiemannRochAna_chartDifferential_germ hE x g θ hθ hfg⟩
  have ht : Tendsto (RiemannRochAna_coordinate hE x) (𝓝 x) (𝓝 0) := by
    simpa only [RiemannRochAna_coordinate_self] using
      (RiemannRochAna_coordinate_analytic hE x x (mem_extChartAt_source x)).continuousAt.tendsto
  filter_upwards [ht hg.eventually_analyticAt,
    extChartAt_source_mem_nhds (I := 𝓘(ℂ, E)) x] with y hgy hy
  intro v
  exact RiemannRochAna_chartDifferential_analyticAt hE x y g hy hgy v

/-- RiemannRochAna: effective complementary divisor bounds give a global
holomorphic extension of the canonical product. -/
theorem RiemannRochAna_canonicalProduct_holForm
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (hD : ∀ x, 0 ≤ D x)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤)
    (F : b4c_MeroFun E C) (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hbound : ∀ x, 0 ≤ b4c_ord E F x + (b4c_divForm (hE := hE) w - D) x) :
    ∃ θ : b3_HolForm E C, ∀ x, ∀ᶠ y in 𝓝[≠] x, ∀ v : E,
      θ.1 ⟨y, v⟩ = (F y).elim 0 id * w ⟨y, v⟩ := by
  exact RiemannRochAna_holForm_of_punctured_extensions hE
    (fun p ↦ (F p.proj).elim 0 id * w p)
    (RiemannRochAna_canonicalProduct_local_differential hE D hD w hw hgw F hFn hbound)

/-- RiemannRochAna: punctured fibre agreement induces punctured agreement
of the scalar coefficients in centered coordinates. -/
theorem RiemannRochAna_loc_eq_of_punctured_fibres
    (hE : Module.finrank ℂ E = 1)
    (η θ : TangentBundle 𝓘(ℂ, E) C → ℂ) (x : C)
    (hg : ∀ᶠ y in 𝓝[≠] x, ∀ v : E, η ⟨y, v⟩ = θ ⟨y, v⟩) :
    HurwitzPrymRR_loc hE η x =ᶠ[𝓝[≠] 0] HurwitzPrymRR_loc hE θ x := by
  filter_upwards [RiemannRochAna_inverse_coordinate_punctured hE x hg] with z hz
  exact hz _

/-- RiemannRochAna: the global extension of a bounded canonical product
lies in the effective principal residue kernel. -/
theorem RiemannRochAna_canonicalProduct_kernel
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (hD : ∀ x, 0 ≤ D x)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤)
    (F : b4c_MeroFun E C) (hFn : ∃ x, F x ≠ (0 : ℂ))
    (hbound : ∀ x, 0 ≤ b4c_ord E F x + (b4c_divForm (hE := hE) w - D) x) :
    ∃ θ : b3_HolForm E C,
      θ ∈ LinearMap.ker (RiemannRochAna_holPrincipalResidueLinear hE D) ∧
      ∀ x, HurwitzPrymRR_loc hE θ x =ᶠ[𝓝[≠] 0]
        fun z ↦ RiemannRochAna_functionLocal hE F x z * HurwitzPrymRR_loc hE w x z := by
  obtain ⟨θ, hθ⟩ := RiemannRochAna_canonicalProduct_holForm hE D hD w hw hgw F hFn hbound
  have hloc (x : C) : HurwitzPrymRR_loc hE θ x =ᶠ[𝓝[≠] 0]
      fun z ↦ RiemannRochAna_functionLocal hE F x z * HurwitzPrymRR_loc hE w x z :=
    RiemannRochAna_loc_eq_of_punctured_fibres hE θ
      (fun p ↦ (F p.proj).elim 0 id * w p) x (hθ x)
  refine ⟨θ, ?_, hloc⟩
  apply (RiemannRochAna_mem_holPrincipalResidueKernel_iff_meromorphicOrder hE D hD θ).mpr
  intro i
  rw [meromorphicOrderAt_congr (hloc i.1)]
  exact RiemannRochAna_canonicalProduct_local_order_bound hE D w hw hgw F hFn hbound i.1

/-- RiemannRochAna: division by a finite-order canonical germ recovers
the scalar factor of a product germ. -/
theorem RiemannRochAna_canonicalProduct_ratio_germ
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (θ : b3_HolForm E C) (F : b4c_MeroFun E C) (x : C)
    (hw : meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤)
    (hg : HurwitzPrymRR_loc hE θ x =ᶠ[𝓝[≠] 0]
      fun z ↦ RiemannRochAna_functionLocal hE F x z * HurwitzPrymRR_loc hE w x z) :
    (fun z ↦ HurwitzPrymRR_loc hE θ x z / HurwitzPrymRR_loc hE w x z)
      =ᶠ[𝓝[≠] 0] RiemannRochAna_functionLocal hE F x := by
  filter_upwards [hg,
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (w.property.2 x)).mp hw] with z hz hn
  rw [hz, mul_div_cancel_right₀ _ hn]

/-- RiemannRochAna: centered scalar representatives are analytic at
points where the meromorphic function is finite. -/
theorem RiemannRochAna_functionLocal_analytic_of_finite
    (hE : Module.finrank ℂ E = 1) (F : b4c_MeroFun E C) (x : C)
    (hx : F x ≠ OnePoint.infty) :
    AnalyticAt ℂ (RiemannRochAna_functionLocal hE F x) 0 := by
  let A : ℂ → C := fun t ↦ (extChartAt 𝓘(ℂ, E) x).symm
    (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE t)
  have hA0 : A 0 = x := by
    simp only [A, map_zero, add_zero]
    exact (extChartAt 𝓘(ℂ, E) x).left_inv (mem_extChartAt_source x)
  have hF : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω
      (fun y ↦ (F y).elim 0 id) (A 0) := by
    rw [hA0]
    exact RiemannRochAna_finiteValue_analytic F F.property.1 x hx
  have hc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (RiemannRochAna_functionLocal hE F x) 0 :=
    hF.comp 0 (RiemannRochAna_centered_symm_analytic hE x)
  exact (contMDiffAt_iff_contDiffAt.mp hc).analyticAt

/-- RiemannRochAna: the linear ratio value of a canonical product
recovers its scalar factor at every finite point. -/
theorem RiemannRochAna_canonicalProduct_ratio_value
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (θ : b3_HolForm E C) (F : b4c_MeroFun E C) (x : C)
    (hw : meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤)
    (hx : F x ≠ OnePoint.infty)
    (hg : HurwitzPrymRR_loc hE θ x =ᶠ[𝓝[≠] 0]
      fun z ↦ RiemannRochAna_functionLocal hE F x z * HurwitzPrymRR_loc hE w x z) :
    RiemannRochAna_holRatioValueLinear hE w θ x = (F x).elim 0 id := by
  have hr := RiemannRochAna_canonicalProduct_ratio_germ hE w θ F x hw hg
  change residue (fun z : ℂ ↦
    (HurwitzPrymRR_loc hE θ x z / HurwitzPrymRR_loc hE w x z) / z) 0 = _
  calc
    _ = residue (fun z ↦ RiemannRochAna_functionLocal hE F x z / z) 0 := by
      apply residue_congr_nhdsNE
      filter_upwards [hr] with z hz
      rw [hz]
    _ = RiemannRochAna_functionLocal hE F x 0 := by
      simpa using residue_div_sub_pow_of_analyticAt
        (RiemannRochAna_functionLocal_analytic_of_finite hE F x hx) 0
    _ = (F x).elim 0 id := by
      simp only [RiemannRochAna_functionLocal, map_zero, add_zero]
      rw [(extChartAt 𝓘(ℂ, E) x).left_inv (mem_extChartAt_source x)]

/-- RiemannRochAna: the canonical ratio map onto the effective
complementary divisor space is surjective. -/
theorem RiemannRochAna_holKernelRatioLinear_surjective
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (hD : ∀ x, 0 ≤ D x)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    Function.Surjective (RiemannRochAna_holKernelRatioLinear hE D hD w hw hgw) := by
  intro g
  let B := b4c_divForm (hE := hE) w - D
  have hg : ((g : {x : C // x ∉ B.support} → ℂ) = 0) ∨
      ∃ F : b4c_MeroFun E C,
        (∃ x, F x ≠ (0 : ℂ)) ∧
        (∀ x, x ∉ B.support → F x ≠ OnePoint.infty) ∧
        (∀ x, 0 ≤ b4c_ord E F x + B x) ∧
        (g : {x : C // x ∉ B.support} → ℂ) = fun x ↦ (F x.1).elim 0 id := by
    have hm : (g : {x : C // x ∉ B.support} → ℂ) ∈
        (b4c_L (E := E) B : Set ({x : C // x ∉ B.support} → ℂ)) := g.property
    rw [b4c_L_eq_restrictions_aux hE B] at hm
    exact hm
  rcases hg with hg0 | ⟨F, hFn, hfin, hbound, hgF⟩
  · refine ⟨0, ?_⟩
    rw [map_zero]
    exact Subtype.ext hg0.symm
  · obtain ⟨θ, hker, hθ⟩ :=
      RiemannRochAna_canonicalProduct_kernel hE D hD w hw hgw F hFn hbound
    refine ⟨⟨θ, hker⟩, ?_⟩
    apply Subtype.ext
    funext x
    change RiemannRochAna_holRatioValueLinear hE w θ x.1 =
      (g : {x : C // x ∉ B.support} → ℂ) x
    rw [hgF]
    exact RiemannRochAna_canonicalProduct_ratio_value hE w θ F x.1
      (RiemannRochAna_meroForm_order_ne_top hE w hw hgw x.1)
      (hfin x.1 x.2) (hθ x.1)

/-- RiemannRochAna: the effective holomorphic residue kernel has the
dimension of the complementary Riemann--Roch space. -/
theorem RiemannRochAna_holPrincipalResidueKernel_finrank
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (hD : ∀ x, 0 ≤ D x)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    Module.finrank ℂ (LinearMap.ker (RiemannRochAna_holPrincipalResidueLinear hE D)) =
      Module.finrank ℂ (b4c_L (E := E) (b4c_divForm (hE := hE) w - D)) := by
  exact (LinearEquiv.ofBijective (RiemannRochAna_holKernelRatioLinear hE D hD w hw hgw)
    ⟨RiemannRochAna_holKernelRatioLinear_injective hE D hD w hw hgw,
      RiemannRochAna_holKernelRatioLinear_surjective hE D hD w hw hgw⟩).finrank_eq

/-- RiemannRochAna: for an effective divisor the principal residue rank
and the complementary space dimension add to the holomorphic dimension. -/
theorem RiemannRochAna_principalResidue_rank_add_complement
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (hD : ∀ x, 0 ≤ D x)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    Module.finrank ℂ (LinearMap.range (RiemannRochAna_principalResidueLinear hE D)) +
      Module.finrank ℂ (b4c_L (E := E) (b4c_divForm (hE := hE) w - D)) =
      Module.finrank ℂ (b3_HolForm E C) := by
  rw [← RiemannRochAna_holPrincipalResidueKernel_finrank hE D hD w hw hgw]
  exact RiemannRochAna_principalResidue_rank_add_holKernel hE D

/-- RiemannRochAna: the effective principal-obstruction cokernel has
the dimension of the complementary Riemann--Roch space. -/
theorem RiemannRochAna_principalClass_cokernel_eq_complement_finrank
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (hD : ∀ x, 0 ≤ D x)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    Module.finrank ℂ (b4c_Dolbeault01 E C ⧸
        LinearMap.range (RiemannRochAna_principalClassLinear hE D)) =
      Module.finrank ℂ (b4c_L (E := E) (b4c_divForm (hE := hE) w - D)) := by
  have hk := congrArg (fun S : Submodule ℂ (RiemannRochAna_PrincipalData D) ↦
      Module.finrank ℂ S)
    (RiemannRochAna_principalClass_kernel_eq_residueKernel_effective
      hE D hD (Classical.choose hgw))
  have hc := (RiemannRochAna_principalClassLinear hE D).finrank_range_add_finrank_ker
  have hr := (RiemannRochAna_principalResidueLinear hE D).finrank_range_add_finrank_ker
  have heq : Module.finrank ℂ (LinearMap.range (RiemannRochAna_principalClassLinear hE D)) =
      Module.finrank ℂ (LinearMap.range (RiemannRochAna_principalResidueLinear hE D)) := by
    omega
  have hco := RiemannRochAna_principalClass_cokernel_finrank hE D
  rw [heq] at hco
  have hs := congrArg (fun n : ℕ ↦ (n : ℤ))
    (RiemannRochAna_principalResidue_rank_add_complement hE D hD w hw hgw)
  push_cast at hs
  omega

/-- RiemannRochAna: the Riemann--Roch dimension identity for effective divisors. -/
theorem RiemannRochAna_riemannRoch_effective
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (hD : ∀ x, 0 ≤ D x)
    (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤) :
    (Module.finrank ℂ (b4c_L (E := E) D) : ℤ) - Module.finrank ℂ
      (b4c_L (E := E) (b4c_divForm (hE := hE) w - D)) =
        b4c_deg D - Module.finrank ℂ (b3_HolForm E C) + 1 := by
  letI : Nonempty C := ⟨Classical.choose hgw⟩
  have hi := RiemannRochAna_effective_L_index hE D hD
  rwa [RiemannRochAna_principalClass_cokernel_eq_complement_finrank hE D hD w hw hgw] at hi

/-- RiemannRochRR: an effective canonical divisor has the expected degree,
by applying the effective identity at it and at zero. -/
theorem RiemannRochRR_degree_of_effective_canonical
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤)
    (hK : ∀ x, 0 ≤ b4c_divForm (hE := hE) w x) :
    b4c_deg (b4c_divForm (hE := hE) w) =
      2 * (Module.finrank ℂ (b3_HolForm E C) : ℤ) - 2 := by
  let K := b4c_divForm (hE := hE) w
  have ha : (Module.finrank ℂ (b4c_L (E := E) K) : ℤ) -
      Module.finrank ℂ (b4c_L (E := E) (K - K)) =
      b4c_deg K - Module.finrank ℂ (b3_HolForm E C) + 1 :=
    RiemannRochAna_riemannRoch_effective hE K hK w hw hgw
  have hb : (Module.finrank ℂ (b4c_L (E := E) (0 : C →₀ ℤ)) : ℤ) -
      Module.finrank ℂ (b4c_L (E := E) (K - 0)) =
      b4c_deg (0 : C →₀ ℤ) - Module.finrank ℂ (b3_HolForm E C) + 1 :=
    RiemannRochAna_riemannRoch_effective hE 0 (by simp) w hw hgw
  rw [sub_self] at ha
  rw [sub_zero] at hb
  have hz : b4c_deg (0 : C →₀ ℤ) = 0 := by simp [b4c_deg]
  rw [hz] at hb
  change b4c_deg K = _
  omega


/-- RiemannRochRR: positive genus supplies an effective canonical representative. -/
theorem RiemannRochRR_canonical_degree_of_genus_pos
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (hw : (w : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0)
    (hgw : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 ≠ ⊤)
    (hg : 0 < Module.finrank ℂ (b3_HolForm E C)) :
    b4c_deg (b4c_divForm (hE := hE) w) =
      2 * (Module.finrank ℂ (b3_HolForm E C) : ℤ) - 2 := by
  letI := Module.finite_of_finrank_pos hg
  obtain ⟨θ, hθ⟩ := (Module.finrank_pos_iff_exists_ne_zero.mp hg)
  let v : b4c_MeroForm E C hE := ⟨θ, RiemannRochAna_hol_isMeroForm hE θ⟩
  have hv : (v : TangentBundle 𝓘(ℂ, E) C → ℂ) ≠ 0 := fun h ↦ hθ (Subtype.ext h)
  obtain ⟨x, hx⟩ := RiemannRochAna_hol_nonzero_germ hE θ hθ
  have hgv : ∃ x, meromorphicOrderAt (HurwitzPrymRR_loc hE v x) 0 ≠ ⊤ :=
    ⟨x, hx.trans_ne (by simp)⟩
  rw [← RiemannRochRR_canonical_degree_eq hE v w hv hw hgv hgw]
  apply RiemannRochRR_degree_of_effective_canonical hE v hv hgv
  intro x
  rw [RiemannRochAna_divForm_apply_of_finite hE v
    (b4c_meroForm_orderSupport_finite_aux hE v)]
  exact RiemannRochAna_hol_ordForm_nonneg hE θ x

/-- RiemannRochRR: the difference of complementary section dimensions. -/
def RiemannRochRR_chi (K D : C →₀ ℤ) : ℤ :=
  (Module.finrank ℂ (b4c_L (E := E) D) : ℤ) -
    Module.finrank ℂ (b4c_L (E := E) (K - D))

/-- RiemannRochRR: a unit point bound sums over any nonnegative point multiplicity. -/
theorem RiemannRochRR_point_multiple (χ : (C →₀ ℤ) → ℤ)
    (hχ : ∀ (D : C →₀ ℤ) (p : C), χ (D + Finsupp.single p 1) ≤ χ D + 1)
    (D : C →₀ ℤ) (p : C) (n : ℕ) :
    χ (D + Finsupp.single p (n : ℤ)) ≤ χ D + n := by
  induction n with
  | zero => simp only [Nat.cast_zero, Finsupp.single_zero, add_zero, le_refl]
  | succ n ih =>
    have hh := hχ (D + Finsupp.single p (n : ℤ)) p
    rw [Nat.cast_add, Nat.cast_one, Finsupp.single_add, ← add_assoc]
    omega


/-- RiemannRochRR: the point bound sums over every effective divisor. -/
theorem RiemannRochRR_effective_increment (χ : (C →₀ ℤ) → ℤ)
    (hχ : ∀ (D : C →₀ ℤ) (p : C), χ (D + Finsupp.single p 1) ≤ χ D + 1)
    (D A : C →₀ ℤ) (hA : ∀ x, 0 ≤ A x) :
    χ (D + A) ≤ χ D + b4c_deg A := by
  classical
  induction A using Finsupp.induction with
  | zero => simp [b4c_deg]
  | @single_add p a A hp ha ih =>
    have hpa : A p = 0 := Finsupp.notMem_support_iff.mp hp
    have ha0 : 0 ≤ a := by simpa [hpa] using hA p
    have hA0 : ∀ x, 0 ≤ A x := by
      intro x
      by_cases hx : p = x
      · subst x; simp [hpa]
      · simpa [Finsupp.single_apply, hx] using hA x
    have h₁ := ih hA0
    have h₂ := RiemannRochRR_point_multiple χ hχ (D + A) p a.toNat
    rw [Int.toNat_of_nonneg ha0] at h₂
    have he : D + (Finsupp.single p a + A) = (D + A) + Finsupp.single p a := by abel
    rw [he, RiemannRochAna_deg_add]
    have hd : b4c_deg (Finsupp.single p a) = a := by simp [b4c_deg]
    rw [hd]
    omega


/-- RiemannRochAna: restrict a section to the complement of a larger
finite marked set. -/
def RiemannRochAna_L_restrictOffFinset (D : C →₀ ℤ) (S : Finset C)
    (hDS : D.support ⊆ S) :
    b4c_L (E := E) D →ₗ[ℂ] ({x : C // x ∉ S} → ℂ) where
  toFun g x := g.1 ⟨x.1, fun hx ↦ x.2 (hDS hx)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- RiemannRochAna: extend section representatives by zero at the
divisor support, preserving their linear operations and punctured germs. -/
noncomputable def RiemannRochAna_L_scalarLinear (D : C →₀ ℤ) :
    b4c_L (E := E) D →ₗ[ℂ] (C → ℂ) where
  toFun g x := if hx : x ∈ D.support then 0 else g.1 ⟨x, hx⟩
  map_add' g h := by
    funext x
    by_cases hx : x ∈ D.support <;>
      simp only [hx, dite_true, dite_false, Submodule.coe_add, Pi.add_apply, zero_add]
  map_smul' a g := by
    funext x
    by_cases hx : x ∈ D.support <;>
      simp only [hx, dite_true, dite_false, Submodule.coe_smul, Pi.smul_apply,
        RingHom.id_apply, smul_zero]

/-- RiemannRochAna: the zero-filled scalar representative has the
same punctured local germ as any meromorphic representative of a section. -/
theorem RiemannRochAna_L_scalar_germ [T1Space C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (g : b4c_L (E := E) D)
    (F : C → OnePoint ℂ)
    (hg : g.1 = fun y ↦ (F y.1).elim 0 id) (x : C) :
    (fun z : ℂ ↦ RiemannRochAna_L_scalarLinear D g
      ((extChartAt 𝓘(ℂ, E) x).symm
        (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE z))) =ᶠ[𝓝[≠] 0]
      RiemannRochAna_functionLocal hE F x := by
  have ht := RiemannRochAna_inverse_coordinate_punctured hE x
    (RiemannRochAna_punctured_eventually_not_mem_finset D.support x)
  filter_upwards [ht] with z hz
  simp only [RiemannRochAna_L_scalarLinear, LinearMap.coe_mk, AddHom.coe_mk,
    dif_neg hz, hg, RiemannRochAna_functionLocal]

/-- RiemannRochAna: zero-filled section representatives are locally
meromorphic in every centered coordinate. -/
theorem RiemannRochAna_L_scalar_meromorphic
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (g : b4c_L (E := E) D) (x : C) :
    MeromorphicAt (fun z : ℂ ↦ RiemannRochAna_L_scalarLinear D g
      ((extChartAt 𝓘(ℂ, E) x).symm
        (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE z))) 0 := by
  have hm : g.1 ∈ (b4c_L (E := E) D : Set _) := g.property
  rw [b4c_L_eq_restrictions_aux hE D] at hm
  rcases hm with hzero | ⟨F, _, _, _, hval⟩
  · have hg : g = 0 := Subtype.ext hzero
    rw [hg, map_zero]
    exact MeromorphicAt.const (0 : ℂ) (0 : ℂ)
  · exact (RiemannRochAna_sphere_map_meromorphic hE F F.property.1 x).congr
      (RiemannRochAna_L_scalar_germ hE D g F hval x).symm

/-- RiemannRochRR: an integral Laurent coefficient is linear on divisor sections. -/
noncomputable def RiemannRochRR_L_coefficientLinear
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (x : C) (m : ℤ) :
    b4c_L (E := E) D →ₗ[ℂ] ℂ where
  toFun g := residue (fun z : ℂ ↦ RiemannRochAna_L_scalarLinear D g
    ((extChartAt 𝓘(ℂ, E) x).symm
      (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE z)) * z ^ (-m - 1)) 0
  map_add' g h := by
    simp only [map_add, Pi.add_apply, add_mul]
    exact residue_add
      ((RiemannRochAna_L_scalar_meromorphic hE D g x).mul
        (analyticAt_id.meromorphicAt.zpow _))
      ((RiemannRochAna_L_scalar_meromorphic hE D h x).mul
        (analyticAt_id.meromorphicAt.zpow _))
  map_smul' a g := by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      mul_assoc, residue_const_mul]


/-- RiemannRochAna: effective section spaces are finite dimensional. -/
theorem RiemannRochAna_effective_L_finite
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (hD : ∀ x, 0 ≤ D x) :
    Module.Finite ℂ (b4c_L (E := E) D) := by
  exact Module.Finite.of_surjective
    (RiemannRochAna_effectiveParameterLinear hE D hD)
    (RiemannRochAna_effectiveParameterLinear_surjective hE D hD)

/-- RiemannRochAna: increasing a divisor increases its section space
after both are restricted to a common finite-set complement. -/
theorem RiemannRochAna_L_restriction_range_mono
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D B : C →₀ ℤ) (hDB : ∀ x, D x ≤ B x)
    (S : Finset C) (hDS : D.support ⊆ S) (hBS : B.support ⊆ S) :
    LinearMap.range (RiemannRochAna_L_restrictOffFinset (E := E) D S hDS) ≤
      LinearMap.range (RiemannRochAna_L_restrictOffFinset (E := E) B S hBS) := by
  rintro g ⟨a, rfl⟩
  have hm : a.1 ∈ (b4c_L (E := E) D : Set _) := a.property
  rw [b4c_L_eq_restrictions_aux hE D] at hm
  rcases hm with hzero | ⟨F, hFn, _, hbound, hval⟩
  · have ha : a = 0 := Subtype.ext hzero
    rw [ha, map_zero]
    exact Submodule.zero_mem _
  · have hboundB : ∀ x, 0 ≤ b4c_ord E F x + B x := by
      intro x
      have hd := hDB x
      have hf := hbound x
      omega
    have hfinB : ∀ x, x ∉ B.support → F x ≠ OnePoint.infty := by
      intro x hx
      apply RiemannRochAna_ne_infty_of_ord_nonneg hE F x
      simpa only [Finsupp.notMem_support_iff.mp hx, add_zero] using hboundB x
    have hb : (fun x : {x : C // x ∉ B.support} ↦ (F x.1).elim 0 id) ∈
        b4c_L (E := E) B := by
      change (fun x : {x : C // x ∉ B.support} ↦ (F x.1).elim 0 id) ∈
        (b4c_L (E := E) B : Set ({x : C // x ∉ B.support} → ℂ))
      rw [b4c_L_eq_restrictions_aux hE B]
      exact Or.inr ⟨F, hFn, hfinB, hboundB, rfl⟩
    refine ⟨⟨_, hb⟩, ?_⟩
    funext x
    change (F x.1).elim 0 id = a.1 ⟨x.1, _⟩
    rw [hval]

/-- RiemannRochAna: continuous maps on a complex curve are determined
by their values away from a finite set. -/
theorem RiemannRochAna_continuous_eq_of_eq_off_finset [T1Space C]
    (hE : Module.finrank ℂ E = 1) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (f g : C → Y) (hf : Continuous f) (hg : Continuous g)
    (S : Finset C) (he : ∀ x, x ∉ S → f x = g x) : f = g := by
  funext x
  letI := RiemannRochAna_punctured_neBot hE x
  have hp : f =ᶠ[𝓝[≠] x] g := by
    filter_upwards [RiemannRochAna_punctured_eventually_not_mem_finset S x] with y hy
    exact he y hy
  exact ((hf.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hg.continuousAt).mp hp).self_of_nhds

/-- RiemannRochAna: removing finitely many more points does not identify
distinct meromorphic sections. -/
theorem RiemannRochAna_L_restrictOffFinset_injective
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) (S : Finset C)
    (hDS : D.support ⊆ S) :
    Function.Injective (RiemannRochAna_L_restrictOffFinset (E := E) D S hDS) := by
  rw [← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro g hg
  have hm : g.1 ∈ (b4c_L (E := E) D : Set _) := g.property
  rw [b4c_L_eq_restrictions_aux hE D] at hm
  rcases hm with hzero | ⟨F, hFn, hfin, _, hval⟩
  · exact Subtype.ext hzero
  · have hFzero : (F : C → OnePoint ℂ) = fun _ ↦ ((0 : ℂ) : OnePoint ℂ) := by
      apply RiemannRochAna_continuous_eq_of_eq_off_finset hE _ _
        F.property.1.continuous continuous_const S
      intro x hx
      have hv := congrFun hg ⟨x, hx⟩
      change g.1 ⟨x, fun hd ↦ hx (hDS hd)⟩ = 0 at hv
      rw [hval] at hv
      change (F x).elim 0 id = 0 at hv
      obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp
        (hfin x (fun hd ↦ hx (hDS hd)))
      rw [← ha] at hv ⊢
      exact congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) hv
    obtain ⟨x, hx⟩ := hFn
    exact (hx (congrFun hFzero x)).elim

/-- RiemannRochAna: the section space of any divisor is finite dimensional. -/
theorem RiemannRochAna_L_finite
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ) :
    Module.Finite ℂ (b4c_L (E := E) D) := by
  classical
  let B : C →₀ ℤ := D ⊔ 0
  have hB : ∀ x, 0 ≤ B x := fun _ ↦ le_sup_right
  have hDB : ∀ x, D x ≤ B x := fun _ ↦ le_sup_left
  let S := D.support ∪ B.support
  have hDS : D.support ⊆ S := Finset.subset_union_left
  have hBS : B.support ⊆ S := Finset.subset_union_right
  let f := RiemannRochAna_L_restrictOffFinset (E := E) D S hDS
  let g := RiemannRochAna_L_restrictOffFinset (E := E) B S hBS
  letI := RiemannRochAna_effective_L_finite hE B hB
  have hfg : LinearMap.range f ≤ LinearMap.range g :=
    RiemannRochAna_L_restriction_range_mono hE D B hDB S hDS hBS
  letI : Module.Finite ℂ (LinearMap.range f) :=
    Module.Finite.of_injective (Submodule.inclusion hfg)
      (Submodule.inclusion_injective hfg)
  let e := LinearEquiv.ofInjective f
    (RiemannRochAna_L_restrictOffFinset_injective hE D S hDS)
  exact Module.Finite.of_injective e.toLinearMap e.injective

/-- RiemannRochAna: scalar section representatives retain their divisor
order bounds, including at the filled support points. -/
theorem RiemannRochAna_L_scalar_order_bound
    [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (D : C →₀ ℤ)
    (g : b4c_L (E := E) D) (x : C) :
    ((-D x : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt
      (fun z : ℂ ↦ RiemannRochAna_L_scalarLinear D g
        ((extChartAt 𝓘(ℂ, E) x).symm
          (extChartAt 𝓘(ℂ, E) x x + b4cov_lineEquiv hE z))) 0 := by
  have hm : g.1 ∈ (b4c_L (E := E) D : Set _) := g.property
  rw [b4c_L_eq_restrictions_aux hE D] at hm
  rcases hm with hzero | ⟨F, hFn, _, hbound, hval⟩
  · have hg : g = 0 := Subtype.ext hzero
    rw [hg, map_zero]
    simp only [Pi.zero_apply, meromorphicOrderAt_const, ite_true, le_top]
  · rw [meromorphicOrderAt_congr (RiemannRochAna_L_scalar_germ hE D g F hval x),
      ← RiemannRochAna_ord_eq_local hE F hFn x]
    have hb : -D x ≤ b4c_ord E F x := by
      have hh := hbound x
      omega
    exact_mod_cast hb

set_option backward.isDefEq.respectTransparency false in
/-- RiemannRochRR: a Laurent coefficient detects the lowest allowed integral order. -/
theorem RiemannRochRR_coefficient_zero_iff (f : ℂ → ℂ) (hf : MeromorphicAt f 0)
    (m : ℤ) (hm : (m : WithTop ℤ) ≤ meromorphicOrderAt f 0) :
    residue (fun z ↦ f z * z ^ (-m - 1)) 0 = 0 ↔
      ((m + 1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f 0 := by
  let g : ℂ → ℂ := fun z ↦ f z * z ^ (-m - 1)
  have hg : MeromorphicAt g 0 := hf.mul (analyticAt_id.meromorphicAt.zpow (-m - 1))
  have horder : meromorphicOrderAt g 0 =
      meromorphicOrderAt f 0 + ((-m - 1 : ℤ) : WithTop ℤ) := by
    have hz : MeromorphicAt (fun z : ℂ ↦ z ^ (-m - 1)) 0 :=
      analyticAt_id.meromorphicAt.zpow (-m - 1)
    change meromorphicOrderAt (f * (fun z : ℂ ↦ z ^ (-m - 1))) 0 = _
    rw [meromorphicOrderAt_mul hf hz]
    congr 1
    simpa only [Pi.pow_apply, sub_zero] using (fun_meromorphicOrderAt_zpow_id_sub_const (𝕜 := ℂ) (x := 0) (n := -m - 1))
  constructor
  · intro hr
    by_contra hn
    have he : meromorphicOrderAt f 0 = (m : WithTop ℤ) := by
      cases ho : meromorphicOrderAt f 0 with
      | top => simp [ho] at hn
      | coe z =>
        rw [ho] at hm hn
        norm_cast at hm hn ⊢
        omega
    have hgo : meromorphicOrderAt g 0 = -1 := by
      rw [horder, he, ← WithTop.coe_add]
      rw [show m + (-m - 1) = (-1 : ℤ) by omega]
      rfl
    change residue g 0 = 0 at hr
    rw [residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one hgo] at hr
    exact hg.meromorphicTrailingCoeffAt_ne_zero (by rw [hgo]; simp) hr
  · intro hn
    apply residue_eq_zero_of_meromorphicOrderAt_nonneg
    change 0 ≤ meromorphicOrderAt g 0
    rw [horder]
    calc
      (0 : WithTop ℤ) = ((m + 1 : ℤ) : WithTop ℤ) + ((-m - 1 : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_add]; simp
      _ ≤ _ := add_le_add hn le_rfl

end RiemannRochAnaMeromorphicDifferential

end HodgeLean.Foundations.Program
