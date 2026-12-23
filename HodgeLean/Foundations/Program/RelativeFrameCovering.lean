module

public import Mathlib

@[expose] public section

noncomputable section
open Set Topology Polynomial Manifold
namespace HodgeLean.Foundations.Program

set_option backward.isDefEq.respectTransparency false in
theorem rf3_cover_range_iff_monodromy {E B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] {p : E → B} (hp : IsCoveringMap p) (e : E)
    (γ : FundamentalGroup B (p e)) :
    γ ∈ (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range ↔
      hp.monodromy γ.asHom ⟨e, rfl⟩ = ⟨e, rfl⟩ := by
  constructor
  · rintro ⟨δ, rfl⟩
    exact hp.monodromy_map δ.asHom
  · intro hγ
    have hend : (hp.monodromy γ.asHom ⟨e, rfl⟩).val = e := congrArg Subtype.val hγ
    let δ := (hp.liftPathQuotient γ.asHom ⟨e, rfl⟩).cast rfl hend.symm
    refine ⟨.of δ, ?_⟩
    apply CategoryTheory.End.ext
    change δ.map ⟨p, hp.continuous⟩ = γ.asHom
    dsimp only [δ]
    rw [Path.Homotopic.Quotient.map_cast, hp.map_liftPathQuotient]
    simp only [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]

set_option backward.isDefEq.respectTransparency false in
theorem rf3_cover_monodromy_transitive {E B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [PathConnectedSpace E] {p : E → B} (hp : IsCoveringMap p) (x : B) :
    letI := hp.fundamentalGroupMulAction x
    MulAction.IsPretransitive (FundamentalGroup B x) (p ⁻¹' {x}) := by
  letI := hp.fundamentalGroupMulAction x
  constructor
  intro a b
  let δ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a.val b.val)
  let γ : FundamentalGroup B x := .of ((δ.map ⟨p, hp.continuous⟩).cast a.2.symm b.2.symm)
  refine ⟨γ, ?_⟩
  exact hp.monodromy_eq_of_map_eq δ (by simp [γ])

set_option backward.isDefEq.respectTransparency false in
theorem rf3_cover_range_index {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [PathConnectedSpace E] {p : E → B} (hp : IsCoveringMap p) (e : E) :
    (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range.index = Nat.card (p ⁻¹' {p e}) := by
  letI := hp.fundamentalGroupMulAction (p e)
  letI := rf3_cover_monodromy_transitive hp (p e)
  have hh : (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range =
      MulAction.stabilizer (FundamentalGroup B (p e)) (⟨e, rfl⟩ : p ⁻¹' {p e}) := by
    ext γ
    exact rf3_cover_range_iff_monodromy hp e γ
  exact (congrArg Subgroup.index hh).trans
    (MulAction.index_stabilizer_of_transitive (X := p ⁻¹' {p e})
      (FundamentalGroup B (p e)) (⟨e, rfl⟩ : p ⁻¹' {p e}))

set_option backward.isDefEq.respectTransparency false in
theorem rf3_cover_rangeOfEq_index {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [PathConnectedSpace E] {p : E → B} (hp : IsCoveringMap p) (e : E)
    (b : B) (he : p e = b) :
    (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he).range.index = Nat.card (p ⁻¹' {b}) := by
  cases he
  have hh : FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ (rfl : p e = p e) =
      FundamentalGroup.map ⟨p, hp.continuous⟩ e := by
    apply MonoidHom.ext
    intro γ
    exact CategoryTheory.Iso.refl_conj _
  rw [hh]
  exact rf3_cover_range_index hp e

set_option backward.isDefEq.respectTransparency false in
theorem rf3_cover_lift_of_cyclic {E F B : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace B] [PathConnectedSpace E] [PathConnectedSpace F]
    [LocallyPathConnectedSpace E] {p : E → B} {q : F → B}
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (e : E) (f : F) (he : q f = p e)
    [IsCyclic (FundamentalGroup B (p e))]
    (hcard : Nat.card (p ⁻¹' {p e}) = Nat.card (q ⁻¹' {p e})) :
    ∃ L : C(E, F), L e = f ∧ q ∘ L = p := by
  have hi : (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range.index =
      (FundamentalGroup.mapOfEq ⟨q, hq.continuous⟩ he).range.index := by
    rw [rf3_cover_range_index hp e, rf3_cover_rangeOfEq_index hq f (p e) he]
    exact hcard
  have hr := IsCyclic.subgroup_eq_iff_index_eq.mpr hi
  obtain ⟨L, hL, _⟩ := hq.existsUnique_continuousMap_lifts_of_range_le
    (f := ⟨p, hp.continuous⟩) he hr.le
  exact ⟨L, hL⟩

set_option backward.isDefEq.respectTransparency false in
theorem rf3_cover_homeomorph_of_cyclic {E F B : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [TopologicalSpace B] [PathConnectedSpace E] [PathConnectedSpace F]
    [LocallyPathConnectedSpace E] [LocallyPathConnectedSpace F]
    {p : E → B} {q : F → B} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (e : E) (f : F) (he : q f = p e) [IsCyclic (FundamentalGroup B (p e))]
    (hcard : Nat.card (p ⁻¹' {p e}) = Nat.card (q ⁻¹' {p e})) :
    ∃ L : E ≃ₜ F, L e = f ∧ q ∘ L = p := by
  obtain ⟨L, hLe, hL⟩ := rf3_cover_lift_of_cyclic hp hq e f he hcard
  haveI : IsCyclic (FundamentalGroup B (q f)) := by rw [he]; infer_instance
  have hcard' : Nat.card (q ⁻¹' {q f}) = Nat.card (p ⁻¹' {q f}) := by
    rw [he]
    exact hcard.symm
  obtain ⟨R, hRf, hR⟩ := rf3_cover_lift_of_cyclic hq hp f e he.symm hcard'
  have hRL : R ∘ L = id := hp.eq_of_comp_eq (R.continuous.comp L.continuous)
    continuous_id (by funext x; exact (congrFun hR (L x)).trans (congrFun hL x))
    e (by simp only [Function.comp_apply, hLe, hRf, id_eq])
  have hLR : L ∘ R = id := hq.eq_of_comp_eq (L.continuous.comp R.continuous)
    continuous_id (by funext x; exact (congrFun hL (R x)).trans (congrFun hR x))
    f (by simp only [Function.comp_apply, hRf, hLe, id_eq])
  let H : E ≃ₜ F :=
    { toFun := L
      invFun := R
      left_inv := congrFun hRL
      right_inv := congrFun hLR
      continuous_toFun := L.continuous
      continuous_invFun := R.continuous }
  exact ⟨H, hLe, hL⟩

set_option backward.isDefEq.respectTransparency false in
theorem rf3_homeomorph_pi1_cyclic {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (h : E ≃ₜ F) (x : E) [IsCyclic (FundamentalGroup E x)] :
    IsCyclic (FundamentalGroup F (h x)) := by
  apply isCyclic_of_surjective (FundamentalGroup.map ⟨h, h.continuous⟩ x)
  intro γ
  obtain ⟨γ', hγ'⟩ := Path.Homotopic.Quotient.mk_surjective γ.asHom
  let δ : Path x x := (γ'.map h.symm.continuous).cast
    (h.symm_apply_apply x).symm (h.symm_apply_apply x).symm
  refine ⟨.of (.mk δ), ?_⟩
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk (δ.map h.continuous) = γ.asHom
  rw [← hγ']
  congr 1
  ext t
  simp [δ]

theorem rf3_nonzero_pi1_cyclic (x : {z : ℂ // z ≠ 0}) :
    IsCyclic (FundamentalGroup {z : ℂ // z ≠ 0} x) := by
  let e : (fun z : ℂ ↦ (⟨z.exp, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ⁻¹' {x} :=
    ⟨x.val.log, Subtype.ext (Complex.exp_log x.2)⟩
  exact ((Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv e).trans
    MulOpposite.opMulEquiv.symm).isCyclic.mpr inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- Source: Mathlib's radial homeomorphism from a normed space to an open ball. -/
def rf3_puncturedDiscHomeomorph (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) :
    ↥(Metric.ball c ρ \ {c}) ≃ₜ {z : ℂ // z ≠ 0} := by
  let e : ℂ ≃ₜ Metric.ball c ρ :=
    (((Homeomorph.Set.univ ℂ).symm.trans
      (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source c ρ).symm)).trans
      (OpenPartialHomeomorph.univBall c ρ).toHomeomorphSourceTarget).trans
      (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target c hρ))
  have he0 : (e 0 : ℂ) = c := by
    convert! OpenPartialHomeomorph.univBall_apply_zero c ρ using 1
  refine
    { toFun := fun z ↦ ⟨e.symm ⟨z, z.2.1⟩, ?_⟩
      invFun := fun z ↦ ⟨e z, (e z).2, ?_⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro hh
    have hh' := congrArg (fun z ↦ (e z : ℂ)) hh
    exact z.2.2 (by simpa only [e.apply_symm_apply, he0, Set.mem_singleton_iff] using hh')
  · change (e z : ℂ) ≠ c
    intro hh
    have hh' : e z = e 0 := Subtype.ext (hh.trans he0.symm)
    exact z.2 (e.injective hh')
  · intro z
    apply Subtype.ext
    exact congrArg (fun b : Metric.ball c ρ ↦ (b : ℂ)) (e.apply_symm_apply ⟨z.val, z.2.1⟩)
  · intro z
    apply Subtype.ext
    exact e.symm_apply_apply z
  · exact (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  · exact (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _

theorem rf3_puncturedDisc_pi1_cyclic (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (x : ↥(Metric.ball c ρ \ {c})) :
    IsCyclic (FundamentalGroup ↥(Metric.ball c ρ \ {c}) x) := by
  let h := rf3_puncturedDiscHomeomorph c ρ hρ
  letI := rf3_nonzero_pi1_cyclic (h x)
  have hh := rf3_homeomorph_pi1_cyclic h.symm (h x)
  exact (h.symm_apply_apply x) ▸ hh

set_option backward.isDefEq.respectTransparency false in
theorem rf3_power_fibre_card (k : ℕ) (hk : 0 < k) (a : ℂ) (ha : a ≠ 0) :
    Nat.card {w : ℂ // w ^ k = a} = k := by
  classical
  let p : ℂ[X] := Polynomial.X ^ k - Polynomial.C a
  have hp : p ≠ 0 := (Polynomial.monic_X_pow_sub_C a hk.ne').ne_zero
  have hs : p.rootSet ℂ = {w : ℂ | w ^ k = a} := by
    ext w
    simp [Polynomial.mem_rootSet, hp, p, sub_eq_zero]
  have hh := Polynomial.card_rootSet_eq_natDegree
    (K := ℂ) (Polynomial.separable_X_pow_sub_C a (Nat.cast_ne_zero.mpr hk.ne') ha)
    (IsAlgClosed.splits_domain p)
  rw [← Nat.card_eq_fintype_card] at hh
  rw [hs] at hh
  convert! hh using 1
  simp only [p, Polynomial.natDegree_X_pow_sub_C]

set_option backward.isDefEq.respectTransparency false in
theorem rf3_restrict_fibre_card {E B : Type*} (p : E → B) (S : Set B) (b : S) :
    Nat.card ((S.restrictPreimage p) ⁻¹' {b}) = Nat.card (p ⁻¹' {b.val}) := by
  apply Nat.card_congr
  refine
    { toFun := fun x ↦ ⟨x.val.val, congrArg Subtype.val x.2⟩
      invFun := fun x ↦ ⟨⟨x.val, by change p x.val ∈ S; rw [x.2]; exact b.2⟩, Subtype.ext x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem rf3_puncturedDisc_pathConnected (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) :
    PathConnectedSpace ↥(Metric.ball c ρ \ {c}) := by
  have hN : IsPathConnected ({(0 : ℂ)}ᶜ) :=
    isPathConnected_compl_singleton_of_one_lt_rank (by simp) 0
  have hset : ({(0 : ℂ)}ᶜ : Set ℂ) = {z : ℂ | z ≠ 0} := by ext z; simp
  rw [hset] at hN
  have hN' : PathConnectedSpace {z : ℂ // z ≠ 0} :=
    isPathConnected_iff_pathConnectedSpace.mp hN
  letI := hN'
  exact (rf3_puncturedDiscHomeomorph c ρ hρ).symm.pathConnectedSpace

theorem rf3_power_disc_preimage (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (k : ℕ) (hk : 0 < k) :
    (fun w : ℂ ↦ c + w ^ k) ⁻¹' (Metric.ball c ρ \ {c}) =
      Metric.ball (0 : ℂ) (ρ ^ (k : ℝ)⁻¹) \ {0} := by
  have hR : 0 < ρ ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos hρ _
  have hRk : (ρ ^ (k : ℝ)⁻¹) ^ k = ρ := Real.rpow_inv_natCast_pow hρ.le hk.ne'
  ext w
  simp only [Set.mem_preimage, Set.mem_sdiff, Metric.mem_ball, dist_eq_norm,
    add_sub_cancel_left, norm_pow, Set.mem_singleton_iff, sub_zero]
  have hn : c + w ^ k ≠ c ↔ w ≠ 0 := by
    rw [ne_eq, add_eq_left, pow_eq_zero_iff hk.ne']
  have hnorm : (‖w‖ ^ k < ρ) ↔ ‖w‖ < ρ ^ (k : ℝ)⁻¹ := by
    calc
      _ ↔ ‖w‖ ^ k < (ρ ^ (k : ℝ)⁻¹) ^ k := by rw [hRk]
      _ ↔ _ := pow_lt_pow_iff_left₀ (norm_nonneg w) hR.le hk.ne'
  exact and_congr hnorm hn

set_option backward.isDefEq.respectTransparency false in
theorem rf3_cover_codRestrict {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) (S : Set B) (hp : IsCoveringMapOn p S) (hr : ∀ e, p e ∈ S) :
    IsCoveringMap (fun e ↦ (⟨p e, hr e⟩ : S)) := by
  let h : E ≃ₜ p ⁻¹' S :=
    { toFun := fun e ↦ ⟨e, hr e⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  exact hp.isCoveringMap_restrictPreimage.comp_homeomorph h

set_option backward.isDefEq.respectTransparency false in
theorem rf3_codRestrict_fibre_card {E B : Type*} (p : E → B) (S : Set B)
    (hr : ∀ e, p e ∈ S) (b : S) :
    Nat.card ((fun e ↦ (⟨p e, hr e⟩ : S)) ⁻¹' {b}) = Nat.card (p ⁻¹' {b.val}) := by
  apply Nat.card_congr
  refine
    { toFun := fun x ↦ ⟨x.val, congrArg Subtype.val x.2⟩
      invFun := fun x ↦ ⟨x.val, Subtype.ext x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

set_option backward.isDefEq.respectTransparency false in
theorem rf3_mdifferentiable_root {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (n : ℕ) (hn : 0 < n) (w : Y → ℂ) (hw : Continuous w) (h0 : ∀ y, w y ≠ 0)
    (hpw : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y ↦ w y ^ n)) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) w := by
  intro y
  have hp : HasStrictDerivAt (fun z : ℂ ↦ z ^ n) ((n : ℂ) * w y ^ (n - 1)) (w y) := by
    convert! (hasStrictDerivAt_id (w y)).pow n using 1 <;> simp
  have hd : (n : ℂ) * w y ^ (n - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ (h0 y))
  have heq := hw.continuousAt.eventually (hp.eventually_left_inverse hd)
  exact (((hp.to_localInverse hd).hasDerivAt.differentiableAt.mdifferentiableAt).comp y
    (hpw y)).congr_of_eventuallyEq (Filter.EventuallyEq.symm heq)

theorem rf3_shifted_power_card (c : ℂ) (k : ℕ) (hk : 0 < k) (z : ℂ) (hz : z ≠ c) :
    Nat.card ((fun w : ℂ ↦ c + w ^ k) ⁻¹' {z}) = k := by
  have hset : ((fun w : ℂ ↦ c + w ^ k) ⁻¹' {z}) = {w : ℂ | w ^ k = z - c} := by
    ext w
    change c + w ^ k = z ↔ w ^ k = z - c
    constructor <;> intro h <;> linear_combination h
  rw [hset]
  exact rf3_power_fibre_card k hk (z - c) (sub_ne_zero.mpr hz)

set_option backward.isDefEq.respectTransparency false in
theorem rf3_punctured_cover_topological {Y : Type*} [TopologicalSpace Y]
    [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (k : ℕ) (hk : 0 < k)
    (q : Y → ℂ) (hrange : ∀ y, q y ∈ Metric.ball c ρ \ {c})
    (hcov : IsCoveringMapOn q (Metric.ball c ρ \ {c}))
    (hdeg : ∀ z ∈ Metric.ball c ρ \ {c}, Nat.card (q ⁻¹' {z}) = k) :
    ∃ v : Y → ℂ, Continuous v ∧ Function.Injective v ∧
      range v = {w : ℂ | w ≠ 0 ∧ ‖w‖ ^ k < ρ} ∧ ∀ y, q y = c + v y ^ k := by
  classical
  let S := Metric.ball c ρ \ {c}
  let f : ℂ → ℂ := fun w ↦ c + w ^ k
  let U := f ⁻¹' S
  let p : Y → S := fun y ↦ ⟨q y, hrange y⟩
  let r : U → S := S.restrictPreimage f
  have hp : IsCoveringMap p := rf3_cover_codRestrict q S hcov hrange
  have hf : IsCoveringMapOn f S := by
    have hh := (isCoveringMapOn_npow (𝕜 := ℂ) k (Nat.cast_ne_zero.mpr hk.ne')).homeomorph_comp
      (Homeomorph.addLeft c)
    apply hh.mono
    intro z hz
    change -c + z ≠ 0
    intro hh
    apply hz.2
    change z = c
    linear_combination hh
  have hr : IsCoveringMap r := hf.isCoveringMap_restrictPreimage
  have hS : IsOpen S := Metric.isOpen_ball.sdiff isClosed_singleton
  have hU : IsOpen U := hS.preimage (continuous_const.add (continuous_pow k))
  letI : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  letI : PathConnectedSpace U := by
    change PathConnectedSpace ↥((fun w : ℂ ↦ c + w ^ k) ⁻¹' (Metric.ball c ρ \ {c}))
    rw [rf3_power_disc_preimage c ρ hρ k hk]
    exact rf3_puncturedDisc_pathConnected 0 _ (Real.rpow_pos_of_pos hρ _)
  have hpCard (z : S) : Nat.card (p ⁻¹' {z}) = k :=
    (rf3_codRestrict_fibre_card q S hrange z).trans (hdeg z z.2)
  have hrCard (z : S) : Nat.card (r ⁻¹' {z}) = k :=
    (rf3_restrict_fibre_card f S z).trans
      (rf3_shifted_power_card c k hk z (by simpa only [Set.mem_singleton_iff] using z.2.2))
  let y₀ : Y := Classical.arbitrary Y
  have hpos : 0 < Nat.card (r ⁻¹' {p y₀}) := by rw [hrCard]; exact hk
  obtain ⟨u₀, hu₀⟩ := (Nat.card_pos_iff.mp hpos).1
  letI := rf3_puncturedDisc_pi1_cyclic c ρ hρ (p y₀)
  obtain ⟨L, _, hL⟩ := rf3_cover_homeomorph_of_cyclic hp hr y₀ u₀ hu₀
    ((hpCard (p y₀)).trans (hrCard (p y₀)).symm)
  let v : Y → ℂ := fun y ↦ L y
  have hmem (w : ℂ) : w ∈ U ↔ w ≠ 0 ∧ ‖w‖ ^ k < ρ := by
    change (c + w ^ k ∈ Metric.ball c ρ \ {c}) ↔ _
    simp only [Set.mem_sdiff, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_pow,
      Set.mem_singleton_iff, ne_eq, add_eq_left, pow_eq_zero_iff hk.ne']
    exact and_comm
  refine ⟨v, continuous_subtype_val.comp L.continuous,
    Subtype.val_injective.comp L.injective, ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨y, rfl⟩
      exact (hmem _).mp (L y).2
    · intro hw
      obtain ⟨y, hy⟩ := L.surjective ⟨w, (hmem w).mpr hw⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  · intro y
    exact (congrArg (fun z : S ↦ z.val) (congrFun hL y)).symm

end HodgeLean.Foundations.Program
