module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCoverDefs

import Mathlib.Topology.Subpath
import Mathlib.Topology.Order.T5

public section

namespace HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCover

open Set Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X] {o : X}
variable (H : Subgroup (FundamentalGroup X o))

private def pathSetoid : Setoid (BasedPath o) where
  r := related H
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, a⟩
      exact ⟨rfl, 1, H.one_mem, by rw [cast_rfl_rfl]; exact (refl_trans a).symm⟩
    · rintro ⟨x, a⟩ ⟨y, b⟩ ⟨h, l, hl, hab⟩
      change y = x at h
      subst y
      rw [cast_rfl_rfl] at hab
      refine ⟨rfl, l⁻¹, H.inv_mem hl, ?_⟩
      rw [cast_rfl_rfl, hab]
      change a = l.toPath.symm.trans (l.toPath.trans a)
      rw [← trans_assoc, symm_trans, refl_trans]
    · rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ⟨h, l, hl, hab⟩ ⟨k, m, hm, hbc⟩
      change y = x at h
      change z = y at k
      subst z
      subst y
      rw [cast_rfl_rfl] at hab hbc
      refine ⟨rfl, l * m, H.mul_mem hl hm, ?_⟩
      rw [cast_rfl_rfl, hbc, hab]
      exact (trans_assoc m.toPath l.toPath a).symm

private theorem sheet_related {x : X} {a b : Path.Homotopic.Quotient o x}
    (h : sheet H a = sheet H b) :
    ∃ l : FundamentalGroup X o, l ∈ H ∧ b = l.toPath.trans a := by
  let f : Total H → Quotient (pathSetoid H) :=
    Quot.lift (fun p ↦ Quotient.mk _ p) (fun _ _ hp ↦ Quotient.sound hp)
  have hab : related H ⟨x, a⟩ ⟨x, b⟩ := Quotient.exact (congrArg f h)
  obtain ⟨_, l, hl, he⟩ := hab
  exact ⟨l, hl, (cast_rfl_rfl b).symm.trans he⟩

private theorem sheet_append_congr {x y : X} {a b : Path.Homotopic.Quotient o x}
    (h : sheet H a = sheet H b) (p : Path.Homotopic.Quotient x y) :
    sheet H (a.trans p) = sheet H (b.trans p) := by
  obtain ⟨l, hl, he⟩ := sheet_related H h
  apply Quot.sound
  exact ⟨rfl, l, hl, by rw [cast_rfl_rfl, he, trans_assoc]⟩

/-- Equality after going around a loop is membership of the conjugated loop.
Source: the subgroup relation defining `sheet`. -/
theorem sheet_eq_iff {x : X} (a : Path.Homotopic.Quotient o x)
    (l : Path.Homotopic.Quotient x x) :
    sheet H a = sheet H (a.trans l) ↔ FundamentalGroup.fromPath ((a.trans l).trans a.symm) ∈ H := by
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := sheet_related H h
    change FundamentalGroup.fromPath ((a.trans l).trans a.symm) ∈ H
    rw [he, trans_assoc, trans_symm, trans_refl]
    exact hk
  · intro h
    apply Quot.sound
    refine ⟨rfl, FundamentalGroup.fromPath ((a.trans l).trans a.symm), h, ?_⟩
    rw [cast_rfl_rfl]
    change a.trans l = ((a.trans l).trans a.symm).trans a
    rw [trans_assoc, symm_trans, trans_refl]

private theorem continuation_open {x : X} (a : Path.Homotopic.Quotient o x)
    {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    IsOpen (continuation H a U) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨x, a, U, hU, hx, rfl⟩

private theorem continuation_subset_preimage {x : X} (a : Path.Homotopic.Quotient o x)
    {U : Set X} : continuation H a U ⊆ projection H ⁻¹' U := by
  rintro _ ⟨y, γ, hγ, rfl⟩
  change y ∈ U
  exact hγ ⟨1, γ.target⟩

private theorem projection_continuous : Continuous (projection H) := by
  refine continuous_def.2 (fun U hU ↦ isOpen_iff_mem_nhds.2 ?_)
  intro s hs
  induction s using Quot.ind with
  | _ p =>
    obtain ⟨x, a⟩ := p
    change x ∈ U at hs
    change projection H ⁻¹' U ∈ nhds (sheet H a)
    have hmem : sheet H a ∈ continuation H a U := by
      refine ⟨x, Path.refl x, ?_, ?_⟩
      · rintro _ ⟨t, rfl⟩
        exact hs
      · rw [mk_refl, trans_refl]
    exact Filter.mem_of_superset ((continuation_open H a hU hs).mem_nhds hmem)
      (continuation_subset_preimage H a)

private theorem continuation_append {x y z : X} {a : Path.Homotopic.Quotient o x}
    {b : Path.Homotopic.Quotient o y} {U : Set X} (hb : sheet H b ∈ continuation H a U)
    (γ : Path y z) (hγ : range γ ⊆ U) :
    sheet H (b.trans (mk γ)) ∈ continuation H a U := by
  obtain ⟨w, δ, hδ, he⟩ := hb
  have hy : y = w := congrArg (projection H) he
  subst w
  refine ⟨z, δ.trans γ, ?_, ?_⟩
  · rw [Path.trans_range]
    exact union_subset hδ hγ
  · rw [mk_trans, ← trans_assoc]
    exact sheet_append_congr H he (mk γ)

private theorem sheet_cast_target {x y : X} (h : y = x) (a : Path.Homotopic.Quotient o x) :
    sheet H (a.cast rfl h) = sheet H a := by
  subst y
  rw [cast_rfl_rfl]

private theorem cast_trans_pair {x x' y y' z z' : X} (hx : x' = x) (hy : y' = y)
    (hz : z' = z) (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    (p.cast hx hy).trans (q.cast hy hz) = (p.trans q).cast hx hz := by
  subst x'
  subst y'
  subst z'
  simp only [cast_rfl_rfl]

/-- Following a lifted path appends its class to the chosen sheet representative.
Source: the continuation topology and uniqueness of path lifting. -/
theorem monodromy_sheet {X : Type*} [TopologicalSpace X] {o x y : X}
    (H : Subgroup (FundamentalGroup X o))
    (hp : IsCoveringMap (projection H))
    (a : Path.Homotopic.Quotient o x)
    (γ : Path.Homotopic.Quotient x y) :
    (hp.monodromy γ ⟨sheet H a, rfl⟩).val = sheet H (a.trans γ) := by
  induction γ using Quotient.ind with
  | _ γ =>
    let b := a.cast rfl γ.source
    let Γ (t : unitInterval) := sheet H (b.trans (mk (γ.subpath 0 t)))
    have hΓ : Continuous Γ := by
      apply (continuous_generateFrom_iff).2
      rintro _ ⟨w, q, U, hU, _, rfl⟩
      refine isOpen_iff_mem_nhds.2 (fun t ht ↦ ?_)
      have htU : γ t ∈ U := continuation_subset_preimage H q ht
      have hnear : ordConnectedComponent (γ ⁻¹' U) t ∈ nhds t :=
        ordConnectedComponent_mem_nhds.2 ((hU.preimage γ.continuous).mem_nhds htU)
      refine Filter.mem_of_superset hnear (fun u hu ↦ ?_)
      change sheet H (b.trans (mk (γ.subpath 0 u))) ∈ continuation H q U
      rw [← Path.Homotopic.mk_subpath_trans_mk_subpath γ 0 t u, ← trans_assoc]
      apply continuation_append H ht
      rw [Path.range_subpath]
      exact fun _ ⟨v, hv, hv'⟩ ↦ hv' ▸ (mem_ordConnectedComponent.1 hu hv)
    have hzero : Γ 0 = sheet H a := by
      dsimp only [Γ, b]
      rw [Path.subpath_self, mk_refl, trans_refl, sheet_cast_target]
    have hone : Γ 1 = sheet H (a.trans (mk γ)) := by
      dsimp only [Γ, b]
      rw [Path.subpath_zero_one, mk_cast, cast_trans_pair, sheet_cast_target]
    exact (hp.monodromy_eq_apply_one (Γ := ⟨Γ, hΓ⟩) rfl hzero).trans hone

private theorem local_paths_equal {x y : X} (U : TopologicalSpace.Opens X) (hx : x ∈ U)
    (hnull : ∀ l : FundamentalGroup U ⟨x, hx⟩,
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) ⟨x, hx⟩ l = 1)
    (γ δ : Path x y) (hγ : range γ ⊆ U) (hδ : range δ ⊆ U) : mk γ = mk δ := by
  let hy : y ∈ U := hγ ⟨1, γ.target⟩
  let lift (p : Path x y) (hp : range p ⊆ U) : Path (⟨x, hx⟩ : U) ⟨y, hy⟩ :=
    ⟨⟨fun t ↦ ⟨p t, hp ⟨t, rfl⟩⟩, p.continuous.subtype_mk _⟩,
      Subtype.ext p.source, Subtype.ext p.target⟩
  let i : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have h := congrArg (fun l : FundamentalGroup X x ↦ l.toPath)
    (hnull (FundamentalGroup.fromPath ((mk (lift γ hγ)).trans (mk (lift δ hδ)).symm)))
  change ((mk (lift γ hγ)).trans (mk (lift δ hδ)).symm).map i = refl x at h
  rw [← mk_symm, ← mk_trans, ← mk_map, Path.map_trans, ← Path.map_symm, mk_trans, mk_symm] at h
  have projected (p : Path x y) (hp : range p ⊆ U) :
      (lift p hp).map i.continuous = p := by
    ext t
    rfl
  rw [projected γ hγ, projected δ hδ] at h
  have hh := congrArg (fun l ↦ (l : Path.Homotopic.Quotient x x).trans (mk δ)) h
  simpa only [trans_assoc, symm_trans, trans_refl, refl_trans] using hh

private theorem fibre_rep {x : X} (s : projection H ⁻¹' {x}) :
    ∃ a : Path.Homotopic.Quotient o x, s.val = sheet H a := by
  obtain ⟨s, hs⟩ := s
  induction s using Quot.ind with
  | _ p =>
    obtain ⟨y, a⟩ := p
    change y = x at hs
    subst y
    exact ⟨a, rfl⟩

private theorem section_continuous [LocallyPathConnectedSpace X] {x : X}
    {V : Set X} (hV : IsOpen V) (a : Path.Homotopic.Quotient o x)
    (p : ∀ y : V, Path x y.val)
    (whole : ∀ y, range (p y) ⊆ V)
    (unique : ∀ (y : V) (q : Path x y.val), range q ⊆ V → mk q = mk (p y)) :
    Continuous (fun y : V ↦ sheet H (a.trans (mk (p y)))) := by
  apply continuous_generateFrom_iff.2
  rintro _ ⟨w, b, W, hW, _, rfl⟩
  refine isOpen_iff_mem_nhds.2 (fun y hy ↦ ?_)
  have hyW : y.val ∈ W := continuation_subset_preimage H b hy
  let N := pathComponentIn (V ∩ W) y.val
  have hyN : y.val ∈ N := mem_pathComponentIn_self ⟨y.property, hyW⟩
  have hN : IsOpen N := (hV.inter hW).pathComponentIn _
  refine Filter.mem_of_superset ((hN.preimage continuous_subtype_val).mem_nhds hyN) ?_
  intro z hz
  obtain ⟨δ, hδ⟩ := hz
  have hδV : range δ ⊆ V := fun v ⟨t, ht⟩ ↦ ht ▸ (hδ t).1
  have hδW : range δ ⊆ W := fun v ⟨t, ht⟩ ↦ ht ▸ (hδ t).2
  have he := unique z ((p y).trans δ) (by rw [Path.trans_range]; exact union_subset (whole y) hδV)
  change sheet H (a.trans (mk (p z))) ∈ continuation H b W
  rw [← he, mk_trans, ← trans_assoc]
  exact continuation_append H hy δ hδW

theorem projection_isCoveringMap_aux {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {o : X} (H : Subgroup (FundamentalGroup X o))
    (hlocal : ∀ x : X, ∃ U : TopologicalSpace.Opens X, ∃ hx : x ∈ U,
      ∀ l : FundamentalGroup U ⟨x, hx⟩,
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) ⟨x, hx⟩ l = 1) :
    IsCoveringMap (projection H) := by
  classical
  intro x
  obtain ⟨U, hxU, hnull⟩ := hlocal x
  let V : Set X := pathComponentIn (U : Set X) x
  have hxV : x ∈ V := mem_pathComponentIn_self hxU
  have hV : IsOpen V := U.isOpen.pathComponentIn x
  have hpc : IsPathConnected V := isPathConnected_pathComponentIn hxU
  have getPath (y : V) : ∃ p : Path x y.val, range p ⊆ V := by
    obtain ⟨p, hp⟩ := hpc.joinedIn x hxV y.val y.property
    exact ⟨p, fun _ ⟨t, ht⟩ ↦ ht ▸ hp t⟩
  choose p hp using getPath
  have huniq (y : V) (q : Path x y.val) (hq : range q ⊆ V) : mk q = mk (p y) :=
    local_paths_equal U hxU hnull q (p y) (hq.trans pathComponentIn_subset)
      ((hp y).trans pathComponentIn_subset)
  let F := projection H ⁻¹' ({x} : Set X)
  choose a ha using (fibre_rep H : ∀ s : F, ∃ a, s.val = sheet H a)
  let φ (ys : V × F) : projection H ⁻¹' V :=
    ⟨sheet H ((a ys.2).trans (mk (p ys.1))), ys.1.property⟩
  have hb : Function.Bijective φ := by
    constructor
    · intro ⟨y, s⟩ ⟨z, t⟩ h
      have hval := congrArg (fun w : projection H ⁻¹' V ↦ projection H w.val) h
      have hyz : y = z := Subtype.ext hval
      subst z
      refine Prod.ext rfl (Subtype.ext ?_)
      rw [ha s, ha t]
      have he : sheet H ((a s).trans (mk (p y))) =
          sheet H ((a t).trans (mk (p y))) := congrArg Subtype.val h
      have hh := sheet_append_congr H he (mk (p y)).symm
      simpa only [trans_assoc, trans_symm, trans_refl] using hh
    · intro w
      let y : V := ⟨projection H w.val, w.property⟩
      obtain ⟨q, hq⟩ := fibre_rep H
        (⟨w.val, rfl⟩ : projection H ⁻¹' ({y.val} : Set X))
      let s : F := ⟨sheet H (q.trans (mk (p y)).symm), rfl⟩
      refine ⟨(y, s), Subtype.ext ?_⟩
      change sheet H ((a s).trans (mk (p y))) = w.val
      have hh := sheet_append_congr H (ha s).symm (mk (p y))
      exact hh.trans (by rw [trans_assoc, symm_trans, trans_refl]; exact hq.symm)
  have hslice (s : F) :
      φ '' {ys : V × F | ys.2 = s} =
        Subtype.val ⁻¹' continuation H (a s) V := by
    ext w
    constructor
    · rintro ⟨⟨y, t⟩, ht, rfl⟩
      change t = s at ht
      subst t
      exact ⟨y.val, p y, hp y, rfl⟩
    · rintro ⟨y, q, hq, he⟩
      have hy : y ∈ V := hq ⟨1, q.target⟩
      let z : V := ⟨y, hy⟩
      refine ⟨(z, s), rfl, Subtype.ext ?_⟩
      change sheet H ((a s).trans (mk (p z))) = w.val
      rw [← huniq z q hq]
      exact he.symm
  have hsingle (s : F) : IsOpen ({s} : Set F) := by
    have he : ({s} : Set F) = Subtype.val ⁻¹' continuation H (a s) V := by
      ext t
      constructor
      · intro ht
        have ht' : t = s := ht
        subst t
        refine ⟨x, Path.refl x, ?_, ?_⟩
        · rintro _ ⟨i, rfl⟩
          exact hxV
        · rw [mk_refl, trans_refl]
          exact ha s
      · rintro ⟨y, q, hq, he⟩
        have hy : x = y := (t.property : projection H t.val = x).symm.trans
          (congrArg (projection H) he)
        subst y
        have hq' : mk q = mk (Path.refl x) :=
          local_paths_equal U hxU hnull q (Path.refl x) (hq.trans pathComponentIn_subset)
            (by rintro _ ⟨i, rfl⟩; exact hxU)
        rw [hq', mk_refl, trans_refl] at he
        exact Subtype.ext (he.trans (ha s).symm)
    rw [he]
    exact (continuation_open H (a s) hV hxV).preimage continuous_subtype_val
  letI : DiscreteTopology F := discreteTopology_iff_isOpen_singleton.mpr hsingle
  let e := (Equiv.ofBijective φ hb).symm
  have he (w : projection H ⁻¹' V) : (e w).1.val = projection H w.val := by
    have hw := Equiv.apply_symm_apply (Equiv.ofBijective φ hb) w
    change φ (e w) = w at hw
    exact congrArg (fun u : projection H ⁻¹' V ↦ projection H u.val) hw
  refine ⟨inferInstance, V, hxV, hV, hV.preimage (projection_continuous H),
    { toEquiv := e
      continuous_toFun := ?_
      continuous_invFun := ?_ }, he⟩
  · have hp' : Continuous (fun w : projection H ⁻¹' V ↦ projection H w.val) :=
      (projection_continuous H).comp continuous_subtype_val
    have hf' : Continuous
        (fun w : projection H ⁻¹' V ↦ (⟨projection H w.val, w.property⟩ : V)) :=
      hp'.subtype_mk _
    have hfst : Continuous (fun w ↦ (e w).1) :=
      hf'.congr (fun w ↦ Subtype.ext (he w).symm)
    have hsnd : Continuous (fun w : projection H ⁻¹' V ↦ (e w).2) := by
      apply continuous_discrete_rng.2
      intro s
      have hs : (fun w ↦ (e w).2) ⁻¹' {s} = φ '' {ys : V × F | ys.2 = s} := by
        ext w
        constructor
        · intro hw
          exact ⟨e w, hw, Equiv.apply_symm_apply (Equiv.ofBijective φ hb) w⟩
        · rintro ⟨ys, hys, rfl⟩
          change (e (φ ys)).2 = s
          rw [show e (φ ys) = ys from Equiv.symm_apply_apply (Equiv.ofBijective φ hb) ys]
          exact hys
      rw [hs, hslice]
      exact (continuation_open H (a s) hV hxV).preimage continuous_subtype_val
    exact hfst.prodMk hsnd
  · change Continuous φ
    exact continuous_prod_of_discrete_right.2 (fun s ↦
      (section_continuous H hV (a s) p hp huniq).subtype_mk _)

end HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCover
