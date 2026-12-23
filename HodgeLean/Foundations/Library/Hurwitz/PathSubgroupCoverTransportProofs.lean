module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCoverDefs

public section

noncomputable section

namespace HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCover

open Path.Homotopic.Quotient (trans_assoc trans_symm symm_trans refl_trans trans_refl)

private def pathSetoid {X : Type*} [TopologicalSpace X] {o : X}
    (H : Subgroup (FundamentalGroup X o)) : Setoid (BasedPath o) where
  r := related H
  iseqv := by
    constructor
    · rintro ⟨x, p⟩
      refine ⟨rfl, 1, H.one_mem, ?_⟩
      change p.cast rfl rfl = (Path.Homotopic.Quotient.refl o).trans p
      rw [Path.Homotopic.Quotient.cast_rfl_rfl, refl_trans]
    · rintro ⟨x, p⟩ ⟨y, q⟩ ⟨e, l, hl, hq⟩
      change y = x at e
      subst y
      rw [Path.Homotopic.Quotient.cast_rfl_rfl] at hq
      refine ⟨rfl, l⁻¹, H.inv_mem hl, ?_⟩
      rw [Path.Homotopic.Quotient.cast_rfl_rfl]
      change q = l.toPath.trans p at hq
      change p = l.toPath.symm.trans q
      calc
        p = l.toPath.symm.trans (l.toPath.trans p) := by
          rw [← trans_assoc, symm_trans, refl_trans]
        _ = l.toPath.symm.trans q := congrArg l.toPath.symm.trans hq.symm
    · rintro ⟨x, p⟩ ⟨y, q⟩ ⟨z, r⟩ ⟨e, l, hl, hq⟩ ⟨f, m, hm, hr⟩
      change y = x at e
      change z = y at f
      subst y
      subst z
      rw [Path.Homotopic.Quotient.cast_rfl_rfl] at hq
      rw [Path.Homotopic.Quotient.cast_rfl_rfl] at hr
      refine ⟨rfl, l * m, H.mul_mem hl hm, ?_⟩
      rw [Path.Homotopic.Quotient.cast_rfl_rfl]
      change q = l.toPath.trans p at hq
      change r = m.toPath.trans q at hr
      change r = (m.toPath.trans l.toPath).trans p
      exact hr.trans ((congrArg m.toPath.trans hq).trans
        (trans_assoc m.toPath l.toPath p).symm)

private theorem sheet_eq_iff {X : Type*} [TopologicalSpace X] {o z : X}
    (H : Subgroup (FundamentalGroup X o)) (p q : Path.Homotopic.Quotient o z) :
    sheet H q = sheet H p ↔ FundamentalGroup.fromPath (q.trans p.symm) ∈ H := by
  constructor
  · intro h
    have hr : related H ⟨z, p⟩ ⟨z, q⟩ :=
      @Quotient.exact _ (pathSetoid H) _ _ h.symm
    obtain ⟨_, l, hl, hq⟩ := hr
    change q.cast rfl rfl = l.toPath.trans p at hq
    rw [Path.Homotopic.Quotient.cast_rfl_rfl] at hq
    rw [hq, trans_assoc, trans_symm, trans_refl]
    exact hl
  · intro h
    apply Eq.symm
    apply Quot.sound
    refine ⟨rfl, FundamentalGroup.fromPath (q.trans p.symm), h, ?_⟩
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    change q = (q.trans p.symm).trans p
    rw [trans_assoc, symm_trans, trans_refl]

theorem map_subgroup_iff_sheet_fixed_aux {X : Type*} [TopologicalSpace X] {o y : X}
    (H : Subgroup (FundamentalGroup X o)) (a : Path o y)
    (l : FundamentalGroup X y) :
    let A := Path.Homotopic.Quotient.mk a
    (l ∈ H.map (FundamentalGroup.fundamentalGroupMulEquivOfPath a).toMonoidHom ↔
      sheet H (A.trans l.toPath) = sheet H A) ∧
    (sheet H (A.trans l.toPath) = sheet H A ↔
      FundamentalGroup.fromPath ((A.trans l.toPath).trans A.symm) ∈ H) := by
  dsimp only
  let A := Path.Homotopic.Quotient.mk a
  have hs := sheet_eq_iff H A (A.trans l.toPath)
  refine ⟨?_, hs⟩
  rw [hs, Subgroup.mem_map_equiv]
  have hc : (FundamentalGroup.fundamentalGroupMulEquivOfPath a)
      (FundamentalGroup.fromPath ((A.trans l.toPath).trans A.symm)) = l := by
    change FundamentalGroup.fromPath
      (A.symm.trans (((A.trans l.toPath).trans A.symm).trans A)) = l
    rw [trans_assoc (A.trans l.toPath), symm_trans, trans_refl,
      ← trans_assoc, symm_trans, refl_trans]
  have hi := congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath a).symm hc
  rw [MulEquiv.symm_apply_apply] at hi
  rw [← hi]

private def prefixSheet {X : Type*} [TopologicalSpace X] {o : X}
    (H : Subgroup (FundamentalGroup X o)) [hN : H.Normal]
    (k : Path.Homotopic.Quotient o o) : Total H → Total H :=
  Quot.lift (fun p : BasedPath o ↦ sheet H (k.trans p.2)) (by
    rintro ⟨z, p⟩ ⟨w, q⟩ ⟨e, l, hl, hq⟩
    change w = z at e
    subst w
    rw [Path.Homotopic.Quotient.cast_rfl_rfl] at hq
    apply Quot.sound
    let g := FundamentalGroup.fromPath k
    refine ⟨rfl, g⁻¹ * l * g, hN.conj_mem' l hl g, ?_⟩
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    change q = l.toPath.trans p at hq
    change k.trans q = (k.trans (l.toPath.trans k.symm)).trans (k.trans p)
    rw [hq, trans_assoc k, trans_assoc l.toPath, ← trans_assoc k.symm,
      symm_trans, refl_trans])

private theorem prefix_cancel {X : Type*} [TopologicalSpace X] {o : X}
    (H : Subgroup (FundamentalGroup X o)) [H.Normal]
    (k : Path.Homotopic.Quotient o o) (s : Total H) :
    prefixSheet H k.symm (prefixSheet H k s) = s := by
  induction s using Quot.ind with
  | mk p =>
    change sheet H (k.symm.trans (k.trans p.2)) = sheet H p.2
    rw [← trans_assoc, symm_trans, refl_trans]

private theorem continuous_prefix {X : Type*} [TopologicalSpace X] {o : X}
    (H : Subgroup (FundamentalGroup X o)) [H.Normal]
    (k : Path.Homotopic.Quotient o o) : Continuous (prefixSheet H k) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨z, p, U, hU, hz, rfl⟩
  have he : (prefixSheet H k) ⁻¹' continuation H p U = continuation H (k.symm.trans p) U := by
    ext s
    constructor
    · intro hs
      change prefixSheet H k s ∈ continuation H p U at hs
      obtain ⟨w, γ, hγ, hs⟩ := hs
      refine ⟨w, γ, hγ, ?_⟩
      have h := congrArg (prefixSheet H k.symm) hs
      rw [prefix_cancel] at h
      change s = sheet H (k.symm.trans (p.trans _)) at h
      rwa [← trans_assoc] at h
    · intro hs
      obtain ⟨w, γ, hγ, hs⟩ := hs
      change prefixSheet H k s ∈ continuation H p U
      refine ⟨w, γ, hγ, ?_⟩
      rw [hs]
      change sheet H (k.trans ((k.symm.trans p).trans _)) = sheet H (p.trans _)
      rw [trans_assoc k.symm, ← trans_assoc k, trans_symm, refl_trans]
  rw [he]
  exact TopologicalSpace.GenerateOpen.basic _ ⟨z, _, U, hU, hz, rfl⟩

theorem change_path_deck_homeomorph_aux {X : Type*} [TopologicalSpace X] {o y : X}
    (H : Subgroup (FundamentalGroup X o)) [H.Normal]
    (a b : Path.Homotopic.Quotient o y) :
    ∃ e : Total H ≃ₜ Total H,
      (∀ s, projection H (e s) = projection H s) ∧
      ∀ (z : X) (q : Path.Homotopic.Quotient o z),
        e (sheet H q) = sheet H ((b.trans a.symm).trans q) := by
  let k := b.trans a.symm
  let e : Total H ≃ₜ Total H :=
    { toFun := prefixSheet H k
      invFun := prefixSheet H k.symm
      left_inv := prefix_cancel H k
      right_inv := fun s ↦ by
        have h := prefix_cancel H k.symm s
        have hk : k.symm.symm = k := by
          induction k using Path.Homotopic.Quotient.ind with
          | mk p => exact congrArg Path.Homotopic.Quotient.mk (Path.symm_symm p)
        rwa [hk] at h
      continuous_toFun := continuous_prefix H k
      continuous_invFun := continuous_prefix H k.symm }
  refine ⟨e, ?_, fun _ _ ↦ rfl⟩
  intro s
  induction s using Quot.ind with
  | mk p => rfl

#print axioms map_subgroup_iff_sheet_fixed_aux
#print axioms change_path_deck_homeomorph_aux

end HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCover
