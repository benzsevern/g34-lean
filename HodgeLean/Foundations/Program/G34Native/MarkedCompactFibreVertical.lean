module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedMovingDiscFill

import HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCoverProofs
import HodgeLean.Foundations.Program.HurwitzPrymCovDegree
import HodgeLean.Foundations.Program.HurwitzPrymCovSphere

public section

noncomputable section

open Set Filter Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.MarkedCompactFibreProofs

open MarkedFullBaseChart (position)
open MarkedFullBaseCentredChart (CentredParameters)
open MarkedMovingDiscFill (DiscSheets discModelPoint discModelPoint_projects)

local notation "B" => boundary_punctured 17

open MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre sheetSubgroup)

open Path.Homotopic.Quotient in
private theorem lift_endpoints_eq_iff {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} (cov : IsCoveringMap f) {a s : X} (v : f ⁻¹' {a})
    (p q : Path.Homotopic.Quotient a s) :
    cov.monodromy p v = cov.monodromy q v ↔ cov.monodromy (p.trans q.symm) v = v := by
  have hq : cov.monodromy q.symm (cov.monodromy q v) = v := by
    rw [← cov.monodromy_trans_apply, trans_symm]
    exact congrFun cov.monodromy_refl v
  rw [cov.monodromy_trans_apply]
  exact ⟨fun he ↦ (congrArg (cov.monodromy q.symm) he).trans hq,
    fun he ↦ (cov.monodromy_bijective q.symm).1 (he.trans hq.symm)⟩

open Path.Homotopic.Quotient in
set_option maxHeartbeats 400000 in
/-- Two vertical paths from infinity have equal printed endpoints exactly when
their attached regular sheets agree.
Source: the identity deck label in `PrintedFibreMonodromyAgreement`.
Consumer: `punctured_fibre_path_graph_unique_aux` and vertical stabilizer comparison. -/
theorem printed_fibre_path_endpoints_eq_iff
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B)
    {s : (centreCover b).puncturedBase}
    (p q : Path.Homotopic.Quotient (centreInfinity b) s) :
    let D := centreCover b
    let C := D.puncturedMap_isQuotientCoveringMap.isCoveringMap
    let x₀ := Classical.choose (h b)
    let a := infinityPath b
    let X (r : Path.Homotopic.Quotient (centreInfinity b) s) := (C.monodromy r x₀).val.val
    let Y (r : Path.Homotopic.Quotient (centreInfinity b) s) : CompactFibre b :=
      ⟨attach (.inl (PathSubgroupCover.sheet sheetSubgroup (a.trans (r.map (includeCentre b))))), rfl⟩
    X p = X q ↔ Y p = Y q := by
  let D := centreCover b
  let Q := D.puncturedMap_isQuotientCoveringMap
  let C := Q.isCoveringMap
  let x₀ := Classical.choose (h b)
  let a := infinityPath b
  let X {s : D.puncturedBase} (p : Path.Homotopic.Quotient (centreInfinity b) s) :=
    (C.monodromy p x₀).val.val
  let Y {s : D.puncturedBase} (p : Path.Homotopic.Quotient (centreInfinity b) s) :
      CompactFibre b :=
    ⟨attach (.inl (PathSubgroupCover.sheet sheetSubgroup (a.trans (p.map (includeCentre b))))), rfl⟩
  let l := FundamentalGroup.fromPath (p.trans q.symm)
  have hprinted : X p = X q ↔ Q.fundamentalGroupToMulOpposite x₀ l =
      MulOpposite.op (1 : PrintedReflectionGroup) := by
    rw [Q.fundamentalGroupToMulOpposite_apply_eq_iff, MulOpposite.unop_op, one_smul]
    exact ⟨fun he ↦ (congrArg Subtype.val
      ((lift_endpoints_eq_iff C x₀ p q).mp (Subtype.ext (Subtype.ext he)))).symm,
      fun he ↦ congrArg (fun w ↦ w.val.val)
      ((lift_endpoints_eq_iff C x₀ p q).mpr (Subtype.ext he.symm))⟩
  have hloop : Y l.toPath = Y (refl (centreInfinity b)) ↔
      Q.fundamentalGroupToMulOpposite x₀ l = MulOpposite.op (1 : PrintedReflectionGroup) := by
    have hidentity := (Classical.choose_spec (h b) (1 : FundamentalGroup _ (centreInfinity b)) 1).mpr
      (map_one (Q.fundamentalGroupToMulOpposite x₀))
    exact ⟨fun he ↦ (Classical.choose_spec (h b) l 1).mp
      ((congrArg Subtype.val he).trans hidentity),
      fun he ↦ Subtype.ext (((Classical.choose_spec (h b) l 1).mpr he).trans hidentity.symm)⟩
  let g (t : MarkedFullBaseGlobalSheet.Total) := attach (.inl t)
  have hg : Function.Injective g := fun _ _ he ↦
    Sum.inl_injective (Quotient.exact he : pointLabel (.inl _) = pointLabel (.inl _))
  let v : MarkedFullBaseGlobalSheet.projection ⁻¹' {includeCentre b (centreInfinity b)} :=
    ⟨PathSubgroupCover.sheet sheetSubgroup a, rfl⟩
  have hm {s : D.puncturedBase} (r : Path.Homotopic.Quotient (centreInfinity b) s) :
      (Y r).val = g (hcover.monodromy (r.map (includeCentre b)) v).val :=
    congrArg g (PathSubgroupCover.monodromy_sheet sheetSubgroup hcover a
      (r.map (includeCentre b))).symm
  have hmap : l.toPath.map (includeCentre b) =
      (p.map (includeCentre b)).trans (q.map (includeCentre b)).symm := by
    change (p.trans q.symm).map (includeCentre b) = _
    refine Quotient.inductionOn₂ p q (fun P R ↦ ?_)
    exact congrArg mk (Path.map_trans P R.symm (includeCentre b).continuous)
  have hcancel : Y p = Y q ↔ Y l.toPath = Y (refl (centreInfinity b)) := by
    constructor
    · intro he
      have hs := hg ((hm p).symm.trans ((congrArg Subtype.val he).trans (hm q)))
      have hl := (lift_endpoints_eq_iff hcover v _ _).mp (Subtype.ext hs)
      apply Subtype.ext
      calc
        (Y l.toPath).val = g v.val := by rw [hm, hmap, hl]
        _ = (Y (refl (centreInfinity b))).val :=
          (congrArg (fun w ↦ g w.val) (congrFun hcover.monodromy_refl v).symm).trans
            (hm (refl (centreInfinity b))).symm
    · intro he
      have hs := hg ((hm l.toPath).symm.trans
        ((congrArg Subtype.val he).trans (hm (refl (centreInfinity b)))))
      have hl : hcover.monodromy (l.toPath.map (includeCentre b)) v = v :=
        (Subtype.ext hs).trans (congrFun hcover.monodromy_refl v)
      rw [hmap] at hl
      apply Subtype.ext
      exact (hm p).trans ((congrArg (fun w ↦ g w.val)
        ((lift_endpoints_eq_iff hcover v _ _).mpr hl)).trans (hm q).symm)
  exact hprinted.trans (hcancel.trans hloop).symm

#print axioms printed_fibre_path_endpoints_eq_iff

/-- An analytic germ of order `n` has a local power coordinate for any prescribed
nonzero affine scale.
Source: `b4cov_exists_root` and the inverse function theorem.
Consumer: the affine coordinate for the printed branch in `moving_disc_vertical_stabilizer_aux`. -/
theorem affine_power_coordinate_of_analyticOrder {f : ℂ → ℂ} {a : ℂ}
    {n : ℕ} (hf : AnalyticAt ℂ f 0) (hn : 0 < n)
    (horder : analyticOrderAt f 0 = n) (ha : a ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, 0 ∈ e.source ∧ e 0 = 0 ∧
      ∀ᶠ z in 𝓝 0, f z = a * e z ^ n := by
  obtain ⟨u, hu, hu0, hfu⟩ := hf.analyticOrderAt_eq_natCast.1 horder
  have hunit : AnalyticAt ℂ (fun z ↦ u z / a) 0 := hu.div_const
  have hunit0 : u 0 / a ≠ 0 := div_ne_zero hu0 ha
  obtain ⟨v, hv, hv0, hroot⟩ := b4cov_exists_root hunit hunit0 hn
  let k : ℂ → ℂ := fun z ↦ z * v z
  have hk : AnalyticAt ℂ k 0 := analyticAt_id.mul hv
  have hkd : HasDerivAt k (v 0) 0 := by
    have hmul := (hasDerivAt_id' (0 : ℂ)).mul hv.differentiableAt.hasDerivAt
    simp only [one_mul, zero_mul, add_zero] at hmul
    exact hmul
  have hks : HasStrictDerivAt k (v 0) 0 := by
    have hs := hk.hasStrictDerivAt
    rwa [hkd.deriv] at hs
  let D := hks.hasStrictFDerivAt_equiv hv0
  let e := D.toOpenPartialHomeomorph k
  have he : (e : ℂ → ℂ) = k := D.toOpenPartialHomeomorph_coe
  refine ⟨e, D.mem_toOpenPartialHomeomorph_source, ?_, ?_⟩
  · rw [he]
    exact zero_mul _
  · filter_upwards [hfu, hroot] with z hz hvz
    rw [he, hz, sub_zero, smul_eq_mul]
    change z ^ n * u z = a * (z * v z) ^ n
    rw [mul_pow, hvz]
    rw [← mul_assoc, mul_comm a (z ^ n), mul_assoc, mul_comm a (u z / a),
      div_mul_cancel₀ _ ha]

example {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (horder : analyticOrderAt f 0 = 2)
    {a : ℂ} (ha : a ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, 0 ∈ e.source ∧ e 0 = 0 ∧
      ∀ᶠ z in 𝓝 0, f z = a * e z ^ 2 :=
  affine_power_coordinate_of_analyticOrder hf (by decide) horder ha

#print axioms affine_power_coordinate_of_analyticOrder

open MarkedFullBaseGlobalSheet (centreCover centreIndex) in
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold in
/-- Every printed point over the marked centre has local degree two.
Source: `markedPrintedCover_marking`, `printedGenerator_sq` and `b4_ramIndex_galois`.
Consumer: the printed-disc input to `moving_disc_vertical_stabilizer_aux`. -/
theorem centre_branch_ramIndex_two (b : B) (j : Fin 20) (x : (centreCover b).C)
    (hx : (centreCover b).map x = (centreCover b).branch j) :
    b4_ramIndex ℂ ℂ (centreCover b).map x = 2 := by
  let D := centreCover b
  let s : PrintedCoverIndex := centreIndex b
  have hr : D.root j = printedMonodromy j := congrFun (markedPrintedCover_marking s).1 j
  have hord : orderOf (D.root j) = 2 := by
    apply orderOf_eq_prime _ (D.root_nontrivial j)
    rw [hr]
    exact printedGenerator_sq _
  obtain ⟨x₀, hx₀, hrot⟩ := D.rotation j
  obtain ⟨g, rfl⟩ := D.galois.2 x₀ x (hx₀.trans hx.symm)
  have hcard : Nat.card (MulAction.stabilizer PrintedReflectionGroup (g • x₀)) =
      Nat.card (MulAction.stabilizer PrintedReflectionGroup x₀) :=
    Nat.card_congr (MulAction.stabilizerEquivStabilizer (g := g) rfl).toEquiv.symm
  exact (b4_ramIndex_galois (Module.finrank_self ℂ) (Module.finrank_self ℂ)
    D.holomorphic_action D.map D.holomorphic_map D.galois _).trans
    (hcard.trans (hrot.2.1.symm.trans hord))

#print axioms centre_branch_ramIndex_two

open Manifold in
open MarkedFullBaseGlobalSheet (centreCover centre_branch) in
open scoped ContDiff in
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold in
set_option maxHeartbeats 400000 in
/-- The printed branch has a square coordinate with the prescribed affine scale.
Source: `centre_branch_ramIndex_two` and `affine_power_coordinate_of_analyticOrder`.
Consumer: the printed-side local comparison in `printed_centre_mem_local_graph_closure_aux`. -/
theorem centre_branch_affine_square_coordinate (b : B) (j : Fin 20)
    (x : (centreCover b).C) (hx : (centreCover b).map x = (centreCover b).branch j)
    {a : ℂ} (ha : a ≠ 0) :
    let φ := extChartAt 𝓘(ℂ, ℂ) x
    let L := b4cov_lineEquiv (Module.finrank_self ℂ)
    ∃ e : OpenPartialHomeomorph ℂ ℂ, 0 ∈ e.source ∧ e 0 = 0 ∧
      ∀ᶠ t in 𝓝 0, (centreCover b).map (φ.symm (φ x + L t)) =
        ((position b j + a * e t ^ 2 : ℂ) : OnePoint ℂ) := by
  let D := centreCover b
  let φ := extChartAt 𝓘(ℂ, ℂ) x
  let ψ := extChartAt 𝓘(ℂ, ℂ) (D.map x)
  let L := b4cov_lineEquiv (Module.finrank_self ℂ)
  let g := writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) x D.map
  let z₀ := φ x
  let S : Set ℕ := {n | 1 ≤ n ∧ iteratedFDeriv ℂ n g z₀ ≠ 0}
  have hindex : sInf S = 2 := centre_branch_ramIndex_two b j x hx
  have hs : S.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Nat.sInf_empty] at hindex
    omega
  have htwo : 2 ∈ S := hindex ▸ Nat.sInf_mem hs
  have hlow (n : ℕ) (hn : 1 ≤ n) (hlt : n < 2) : iteratedFDeriv ℂ n g z₀ = 0 := by
    by_contra hne
    exact (Nat.notMem_of_lt_sInf (hindex.symm ▸ hlt)) (show n ∈ S from ⟨hn, hne⟩)
  have hg : AnalyticAt ℂ g z₀ :=
    b4cov_analyticOnNhd D.map D.holomorphic_map x _ (b4cov_mem_good D.map x)
  have horder := b4cov_analyticOrderAt_transport (Module.finrank_self ℂ)
    (Module.finrank_self ℂ) hg (n := 2) (by decide) hlow htwo.2
  have ha' : L.symm a ≠ 0 := (map_ne_zero_iff _ L.symm.injective).2 ha
  obtain ⟨e, hes, he0, he⟩ := affine_power_coordinate_of_analyticOrder
    (b4cov_transport_analyticAt (Module.finrank_self ℂ) (Module.finrank_self ℂ) hg)
    (by decide) horder ha'
  have hcentre : D.map x = (position b j : OnePoint ℂ) :=
    hx.trans (congrFun (centre_branch b) j)
  have hψ : ψ = extChartAt 𝓘(ℂ, ℂ) (position b j : OnePoint ℂ) :=
    congrArg (extChartAt 𝓘(ℂ, ℂ)) hcentre
  have hψsymm (z : ℂ) : ψ.symm z = (z : OnePoint ℂ) := by
    rw [hψ]
    simp only [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id,
      b4cov_chartAt_coe, b4cov_chart0_symm]
  have hg₀ : g z₀ = position b j := by
    change ψ (D.map (φ.symm (φ x))) = _
    rw [φ.left_inv (mem_extChartAt_source x), hcentre, hψ]
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp,
      b4cov_chartAt_coe, b4cov_chart0_coe]
  have hA : Tendsto (fun t : ℂ ↦ z₀ + L t) (𝓝 0) (𝓝 z₀) := by
    have hc : Continuous (fun t : ℂ ↦ z₀ + L t) := continuous_const.add L.continuous
    have ht := hc.continuousAt (x := (0 : ℂ))
    change Tendsto (fun t : ℂ ↦ z₀ + L t) (𝓝 0) (𝓝 (z₀ + L 0)) at ht
    rwa [map_zero, add_zero] at ht
  refine ⟨e, hes, he0, ?_⟩
  have hgood : b4cov_good ℂ ℂ D.map x ∈ 𝓝 z₀ :=
    b4cov_good_nhds (E := ℂ) (E' := ℂ) D.map D.holomorphic_map.continuous x
  filter_upwards [he, hA hgood] with t ht htgood
  change L.symm (g (z₀ + L t)) - L.symm (g z₀) = L.symm a * e t ^ 2 at ht
  have hscaled : L.symm (g (z₀ + L t)) = e t ^ 2 • L.symm a + L.symm (g z₀) := by
    rw [smul_eq_mul, mul_comm (e t ^ 2)]
    exact sub_eq_iff_eq_add.mp ht
  have hvalue : g (z₀ + L t) = position b j + a * e t ^ 2 := by
    calc
      g (z₀ + L t) = L (L.symm (g (z₀ + L t))) := (L.apply_symm_apply _).symm
      _ = e t ^ 2 • a + g z₀ := by
        rw [hscaled, map_add, map_smul, L.apply_symm_apply, L.apply_symm_apply]
      _ = position b j + a * e t ^ 2 := by rw [hg₀, smul_eq_mul, mul_comm, add_comm]
  change D.map (φ.symm (z₀ + L t)) = _
  have hrecover : ψ.symm (g (z₀ + L t)) = D.map (φ.symm (z₀ + L t)) :=
    ψ.left_inv htgood.2
  rw [← hrecover, hvalue, hψsymm]

#print axioms centre_branch_affine_square_coordinate

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.MarkedCompactFibreProofs
