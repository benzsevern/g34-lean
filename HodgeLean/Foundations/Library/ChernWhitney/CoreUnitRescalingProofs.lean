module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Topology.PartitionOfUnity

/-! # Proof target for unit rescalings between nearby rank-one cores -/

public section

open Filter Topology Bundle

namespace HodgeLean.Foundations.Library.ChernWhitney

/-- The scalar by which a coordinate change of a rank-one core acts. -/
private noncomputable def coreScalar {T I : Type} [TopologicalSpace T]
    (Z : VectorBundleCore ℂ T (Fin 1 → ℂ) I) (i j : I) (x : T) : ℂ :=
  Z.coordChange i j x (fun _ ↦ 1) 0

private theorem coordChange_eq_coreScalar_smul {T I : Type} [TopologicalSpace T]
    (Z : VectorBundleCore ℂ T (Fin 1 → ℂ) I) (i j : I) (x : T) (v : Fin 1 → ℂ) :
    Z.coordChange i j x v = coreScalar Z i j x • v := by
  have hv : v = v 0 • (fun _ : Fin 1 ↦ (1 : ℂ)) := by
    funext l
    rw [Subsingleton.elim l 0]
    simp
  funext l
  rw [Subsingleton.elim l 0]
  calc Z.coordChange i j x v 0 = Z.coordChange i j x (v 0 • fun _ ↦ (1 : ℂ)) 0 := by
        rw [← hv]
    _ = v 0 * coreScalar Z i j x := by
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        rfl
    _ = _ := by rw [Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem coreScalar_comp {T I : Type} [TopologicalSpace T]
    (Z : VectorBundleCore ℂ T (Fin 1 → ℂ) I) {i₁ i₂ i₃ : I} {x : T}
    (hx : x ∈ Z.baseSet i₁ ∩ Z.baseSet i₂ ∩ Z.baseSet i₃) :
    coreScalar Z i₂ i₃ x * coreScalar Z i₁ i₂ x = coreScalar Z i₁ i₃ x := by
  have h := congrFun (Z.coordChange_comp i₁ i₂ i₃ x hx (fun _ ↦ 1)) 0
  rw [coordChange_eq_coreScalar_smul Z i₂ i₃ x, Pi.smul_apply, smul_eq_mul] at h
  exact h

private theorem coreScalar_self {T I : Type} [TopologicalSpace T]
    (Z : VectorBundleCore ℂ T (Fin 1 → ℂ) I) {i : I} {x : T} (hx : x ∈ Z.baseSet i) :
    coreScalar Z i i x = 1 := by
  simp only [coreScalar, Z.coordChange_self i x hx]

private theorem coreScalar_ne_zero {T I : Type} [TopologicalSpace T]
    (Z : VectorBundleCore ℂ T (Fin 1 → ℂ) I) {i j : I} {x : T} (hi : x ∈ Z.baseSet i)
    (hj : x ∈ Z.baseSet j) : coreScalar Z i j x ≠ 0 := by
  intro hz
  have h := coreScalar_comp Z (i₁ := i) (i₂ := j) (i₃ := i) ⟨⟨hi, hj⟩, hi⟩
  rw [hz, mul_zero, coreScalar_self Z hi] at h
  exact zero_ne_one h

private theorem continuousOn_coreScalar {T I : Type} [TopologicalSpace T]
    (Z : VectorBundleCore ℂ T (Fin 1 → ℂ) I) (i j : I) :
    ContinuousOn (coreScalar Z i j) (Z.baseSet i ∩ Z.baseSet j) :=
  ((continuous_apply 0).comp (continuous_eval_const (fun _ : Fin 1 ↦ (1 : ℂ)))).comp_continuousOn
    (Z.continuousOn_coordChange i j)

/-- A fibrewise scalar map between two rank-one cores is continuous on the total spaces when,
near each point, it is multiplication by a continuous scalar in a common chart index. -/
private theorem continuous_scalarMap_of_charts {T I : Type} [TopologicalSpace T]
    (Z₁ Z₂ : VectorBundleCore ℂ T (Fin 1 → ℂ) I) (c : T → ℂ)
    (h : ∀ x₀, ∃ j, x₀ ∈ Z₁.baseSet j ∧ x₀ ∈ Z₂.baseSet j ∧ ∃ m : T → ℂ, ContinuousAt m x₀ ∧
      ∀ᶠ x in 𝓝 x₀, ∀ v, Z₂.coordChange (Z₂.indexAt x) j x (c x • v) =
        m x • Z₁.coordChange (Z₁.indexAt x) j x v) :
    @Continuous Z₁.TotalSpace Z₂.TotalSpace Z₁.toTopologicalSpace Z₂.toTopologicalSpace
      (fun z ↦ ⟨z.proj, c z.proj • (z.2 : Fin 1 → ℂ)⟩) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  obtain ⟨j, h₁, h₂, m, hm, hev⟩ := h z₀.proj
  let f : Z₁.TotalSpace → Z₂.TotalSpace := fun z ↦ ⟨z.proj, c z.proj • (z.2 : Fin 1 → ℂ)⟩
  have hsrc : f ⁻¹' (Z₂.localTriv j).toOpenPartialHomeomorph.source ∈ 𝓝 z₀ :=
    Z₁.continuous_proj.continuousAt.preimage_mem_nhds ((Z₂.isOpen_baseSet j).mem_nhds h₂)
  change ContinuousAt f z₀
  rw [(Z₂.localTriv j).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hsrc]
  have hz₀ : z₀ ∈ (Z₁.localTriv j).source := h₁
  have hloc : ContinuousAt (fun z ↦ (Z₁.localTriv j z).2) z₀ :=
    ((Z₁.localTriv j).continuousOn.continuousAt
      ((Z₁.localTriv j).open_source.mem_nhds hz₀)).snd
  refine ContinuousAt.congr (f := fun z : Z₁.TotalSpace ↦ (z.proj, m z.proj • (Z₁.localTriv j z).2))
    ?_ ?_
  · exact Z₁.continuous_proj.continuousAt.prodMk
      ((hm.comp Z₁.continuous_proj.continuousAt).smul hloc)
  · filter_upwards [(Z₁.continuous_proj.tendsto z₀).eventually hev] with z hz
    change (z.proj, m z.proj • Z₁.coordChange (Z₁.indexAt z.proj) j z.proj z.2) =
      (z.proj, Z₂.coordChange (Z₂.indexAt z.proj) j z.proj (c z.proj • (z.2 : Fin 1 → ℂ)))
    have hz' : ∀ v : Fin 1 → ℂ, Z₂.coordChange (Z₂.indexAt z.proj) j z.proj (c z.proj • v) =
        m z.proj • Z₁.coordChange (Z₁.indexAt z.proj) j z.proj v := hz
    exact congrArg (Prod.mk z.proj) (hz' z.2).symm

theorem eventually_exists_unitRescaling_of_continuousCores_aux
    {B T I : Type} [TopologicalSpace B] [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (core : B → VectorBundleCore ℂ T (Fin 1 → ℂ) I)
    (hbase : ∀ i, IsOpen {p : B × T | p.2 ∈ (core p.1).baseSet i})
    (hcoord : ∀ i j, ContinuousOn (fun p : B × T ↦ (core p.1).coordChange i j p.2)
      {p : B × T | p.2 ∈ (core p.1).baseSet i ∩ (core p.1).baseSet j}) (b₀ : B) :
    ∀ᶠ b in nhds b₀, ∃ u : T → ℂˣ,
      @Continuous (core b₀).TotalSpace (core b).TotalSpace
        (core b₀).toTopologicalSpace (core b).toTopologicalSpace
        (fun z ↦ ⟨z.proj, (u z.proj : ℂ) • (z.2 : Fin 1 → ℂ)⟩) ∧
      @Continuous (core b).TotalSpace (core b₀).TotalSpace
        (core b).toTopologicalSpace (core b₀).toTopologicalSpace
        (fun z ↦ ⟨z.proj, ((u z.proj)⁻¹ : ℂˣ) • (z.2 : Fin 1 → ℂ)⟩) := by
  classical
  -- A finite partition of unity subordinate to the base sets at `b₀`.
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ (core b₀).baseSet i)
    (fun i ↦ (core b₀).isOpen_baseSet i)
    (fun x _ ↦ Set.mem_iUnion.2 ⟨_, (core b₀).mem_baseSet_at x⟩)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun k : s ↦ (core b₀).baseSet k) (fun k ↦ (core b₀).isOpen_baseSet k) (by
      intro x _
      obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
      exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩)
  have hsum (x : T) : ∑ k : s, ρ k x = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (Set.mem_univ x)
  have hsumC (x : T) : ∑ k : s, (ρ k x : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, hsum x, Complex.ofReal_one]
  have hKU₀ (k : s) : tsupport (ρ k) ⊆ (core b₀).baseSet k := hρ k
  have hKc (k : s) : IsCompact (tsupport (ρ k)) := (isClosed_tsupport _).isCompact
  -- The tube lemma: base sets and nearly trivial transition quotients near `b₀`.
  have E1 (k : s) : ∀ᶠ b in 𝓝 b₀, ∀ y ∈ tsupport (ρ k), y ∈ (core b).baseSet k :=
    (hKc k).eventually_forall_of_forall_eventually fun y hy ↦
      (hbase k).mem_nhds (hKU₀ k hy)
  have E2 (k j : s) : ∀ᶠ b in 𝓝 b₀, ∀ y ∈ tsupport (ρ k) ∩ tsupport (ρ j),
      ‖coreScalar (core b) k j y * coreScalar (core b₀) j k y - 1‖ < 1 := by
    refine ((hKc k).inter_right (isClosed_tsupport _)).eventually_forall_of_forall_eventually
      fun y hy ↦ ?_
    have hyk := hKU₀ k hy.1
    have hyj := hKU₀ j hy.2
    have hG : ContinuousAt
        (fun p : B × T ↦ coreScalar (core p.1) k j p.2 * coreScalar (core b₀) j k p.2)
        (b₀, y) := by
      refine ContinuousAt.mul ?_ ?_
      · exact ((continuous_apply 0).comp
          (continuous_eval_const (fun _ : Fin 1 ↦ (1 : ℂ)))).continuousAt.comp
          ((hcoord k j).continuousAt (((hbase k).inter (hbase j)).mem_nhds ⟨hyk, hyj⟩))
      · exact ((continuousOn_coreScalar (core b₀) j k).continuousAt
          ((((core b₀).isOpen_baseSet j).inter ((core b₀).isOpen_baseSet k)).mem_nhds
            ⟨hyj, hyk⟩)).comp_of_eq continuous_snd.continuousAt rfl
    have h1 : coreScalar (core b₀) k j y * coreScalar (core b₀) j k y = 1 := by
      rw [mul_comm, coreScalar_comp (core b₀) ⟨⟨hyk, hyj⟩, hyk⟩, coreScalar_self (core b₀) hyk]
    filter_upwards [hG (Metric.ball_mem_nhds _ one_pos)] with p hp
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hp
    simpa only [h1] using hp
  filter_upwards [Filter.eventually_all.2 E1,
    Filter.eventually_all.2 fun k ↦ Filter.eventually_all.2 (E2 k)] with b h1 h2
  have hmem (k : s) {x : T} (hx : ρ k x ≠ 0) :
      x ∈ (core b₀).baseSet k ∧ x ∈ (core b).baseSet k :=
    ⟨hKU₀ k (subset_tsupport _ hx), h1 k x (subset_tsupport _ hx)⟩
  have hex (x : T) : ∃ j : s, ρ j x ≠ 0 := by
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (s := Finset.univ) (f := fun k : s ↦ ρ k x) (by rw [hsum x]; exact one_ne_zero)
    exact ⟨j, hj⟩
  -- The rescaling in home coordinates, and its expression in a chart.
  let w (x : T) : ℂ := ∑ k : s, (ρ k x : ℂ) * coreScalar (core b) k ((core b).indexAt x) x *
    coreScalar (core b₀) ((core b₀).indexAt x) k x
  let m (j : I) (x : T) : ℂ :=
    ∑ k : s, (ρ k x : ℂ) * coreScalar (core b) k j x * coreScalar (core b₀) j k x
  have key (j : I) {x : T} (hx : x ∈ (core b).baseSet j) (hx₀ : x ∈ (core b₀).baseSet j) :
      coreScalar (core b) ((core b).indexAt x) j x * w x =
        m j x * coreScalar (core b₀) ((core b₀).indexAt x) j x := by
    simp only [w, m, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : ρ k x = 0
    · simp [hk]
    obtain ⟨hk₀, hkb⟩ := hmem k hk
    have c1 := coreScalar_comp (core b) (i₁ := k) (i₂ := (core b).indexAt x) (i₃ := j)
      ⟨⟨hkb, (core b).mem_baseSet_at x⟩, hx⟩
    have c2 := coreScalar_comp (core b₀) (i₁ := (core b₀).indexAt x) (i₂ := j) (i₃ := k)
      ⟨⟨(core b₀).mem_baseSet_at x, hx₀⟩, hk₀⟩
    calc _ = (ρ k x : ℂ) * (coreScalar (core b) ((core b).indexAt x) j x *
          coreScalar (core b) k ((core b).indexAt x) x) *
          coreScalar (core b₀) ((core b₀).indexAt x) k x := by ring
      _ = (ρ k x : ℂ) * coreScalar (core b) k j x * (coreScalar (core b₀) j k x *
          coreScalar (core b₀) ((core b₀).indexAt x) j x) := by rw [c1, c2]
      _ = _ := by ring
  have hm_ne (j : s) {x : T} (hx : x ∈ tsupport (ρ j)) : m j x ≠ 0 := by
    have hm1 : m j x - 1 = ∑ k : s, (ρ k x : ℂ) *
        (coreScalar (core b) k j x * coreScalar (core b₀) j k x - 1) := by
      calc m j x - 1 = m j x - ∑ k : s, (ρ k x : ℂ) := by rw [hsumC x]
        _ = _ := by
          simp only [m]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hlt : ‖m j x - 1‖ < 1 := by
      rw [hm1]
      obtain ⟨k₁, hk₁⟩ := hex x
      calc _ ≤ ∑ k : s, ‖(ρ k x : ℂ) *
            (coreScalar (core b) k j x * coreScalar (core b₀) j k x - 1)‖ := norm_sum_le _ _
        _ < ∑ k : s, ρ k x := by
          apply Finset.sum_lt_sum
          · intro k _
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ρ.nonneg k x)]
            by_cases hk : ρ k x = 0
            · simp [hk]
            · exact mul_le_of_le_one_right (ρ.nonneg k x)
                (h2 k j x ⟨subset_tsupport _ hk, hx⟩).le
          · refine ⟨k₁, Finset.mem_univ _, ?_⟩
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ρ.nonneg k₁ x)]
            exact mul_lt_of_lt_one_right (lt_of_le_of_ne (ρ.nonneg k₁ x) (Ne.symm hk₁))
              (h2 k₁ j x ⟨subset_tsupport _ hk₁, hx⟩)
        _ = 1 := hsum x
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hw (x : T) : w x ≠ 0 := by
    obtain ⟨j, hj⟩ := hex x
    obtain ⟨hj₀, hjb⟩ := hmem j hj
    have hk := key j hjb hj₀
    intro h0
    rw [h0, mul_zero] at hk
    exact mul_ne_zero (hm_ne j (subset_tsupport _ hj))
      (coreScalar_ne_zero (core b₀) ((core b₀).mem_baseSet_at x) hj₀) hk.symm
  have hm_cont (j : s) {x₀ : T} (hjb : x₀ ∈ (core b).baseSet j)
      (hj₀ : x₀ ∈ (core b₀).baseSet j) : ContinuousAt (m j) x₀ := by
    have hterm (k : s) : ContinuousAt (fun x ↦ (ρ k x : ℂ) * coreScalar (core b) k j x *
        coreScalar (core b₀) j k x) x₀ := by
      by_cases hk : x₀ ∈ tsupport (ρ k)
      · have hk₀ := hKU₀ k hk
        have hkb := h1 k x₀ hk
        exact ((Complex.continuous_ofReal.comp (ρ k).continuous).continuousAt.mul
          ((continuousOn_coreScalar (core b) k j).continuousAt
            ((((core b).isOpen_baseSet k).inter ((core b).isOpen_baseSet j)).mem_nhds
              ⟨hkb, hjb⟩))).mul
          ((continuousOn_coreScalar (core b₀) j k).continuousAt
            ((((core b₀).isOpen_baseSet j).inter ((core b₀).isOpen_baseSet k)).mem_nhds
              ⟨hj₀, hk₀⟩))
      · have hz : (fun _ : T ↦ (0 : ℂ)) =ᶠ[𝓝 x₀] fun x ↦ (ρ k x : ℂ) *
            coreScalar (core b) k j x * coreScalar (core b₀) j k x := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hk] with x hx
          simp only [Pi.zero_apply] at hx
          simp [hx]
        exact continuousAt_const.congr hz
    exact tendsto_finsetSum Finset.univ fun k _ ↦ hterm k
  refine ⟨fun x ↦ Units.mk0 (w x) (hw x), ?_, ?_⟩
  · refine continuous_scalarMap_of_charts (core b₀) (core b) (fun x ↦ w x) fun x₀ ↦ ?_
    obtain ⟨j, hj⟩ := hex x₀
    obtain ⟨hj₀, hjb⟩ := hmem j hj
    refine ⟨j, hj₀, hjb, m j, hm_cont j hjb hj₀, ?_⟩
    filter_upwards [(((core b).isOpen_baseSet j).inter ((core b₀).isOpen_baseSet j)).mem_nhds
      ⟨hjb, hj₀⟩] with x hx v
    rw [coordChange_eq_coreScalar_smul (core b), coordChange_eq_coreScalar_smul (core b₀),
      smul_smul, smul_smul]
    exact congrArg (· • v) (key j hx.1 hx.2)
  · refine continuous_scalarMap_of_charts (core b) (core b₀) (fun x ↦ (w x)⁻¹) fun x₀ ↦ ?_
    obtain ⟨j, hj⟩ := hex x₀
    obtain ⟨hj₀, hjb⟩ := hmem j hj
    refine ⟨j, hjb, hj₀, fun x ↦ (m j x)⁻¹,
      (hm_cont j hjb hj₀).inv₀ (hm_ne j (subset_tsupport _ hj)), ?_⟩
    filter_upwards [(((core b).isOpen_baseSet j).inter ((core b₀).isOpen_baseSet j)).mem_nhds
      ⟨hjb, hj₀⟩] with x hx v
    have hkey := key j hx.1 hx.2
    have hmx : m j x ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hkey
      exact mul_ne_zero (coreScalar_ne_zero (core b) ((core b).mem_baseSet_at x) hx.1)
        (hw x) hkey
    have hscalar : coreScalar (core b₀) ((core b₀).indexAt x) j x * (w x)⁻¹ =
        (m j x)⁻¹ * coreScalar (core b) ((core b).indexAt x) j x := by
      rw [eq_inv_mul_iff_mul_eq₀ hmx, ← mul_assoc, ← hkey, mul_assoc, mul_inv_cancel₀ (hw x),
        mul_one]
    rw [coordChange_eq_coreScalar_smul (core b₀), coordChange_eq_coreScalar_smul (core b),
      smul_smul, smul_smul]
    exact congrArg (· • v) hscalar

#print axioms eventually_exists_unitRescaling_of_continuousCores_aux

end HodgeLean.Foundations.Library.ChernWhitney
