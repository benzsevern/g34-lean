module

public import HodgeLean.Foundations.Program.LimitMixedHodgeTateVHS
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty

@[expose] public section

/-!
# The limit Hodge filtration in a Tate frame

Track E1, stage E1-TATE. For an effective weight-one variation over `Δ*` with a Tate frame `e`
at `z₀`, in which the monodromy logarithm is `[[0, 1], [0, 0]]`, the untwisted period map is
constant: `exp(zN)` is `1 + zN` in dimension two and sends `(-z, 1)` to `(0, 1)`, while
`F⁰ = ℂ²` and `F² = 0` at every point. A constant family of subspaces converges to itself and
to nothing else (`LimitMixedHodgeTate.subspaceTendsto_const_unique`), so the limit Hodge
filtration is `e1_tateFiltration` in the frame (`LimitMixedHodgeTate.limitHodge_eq`).
-/

noncomputable section

open CategoryTheory Filter Topology
open scoped TensorProduct UpperHalfPlane

namespace HodgeLean.Foundations.Program

namespace LimitMixedHodgeTate

section Unique

variable {X H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]

/-- A constant family converges to its value. -/
theorem subspaceTendsto_const (l : Filter X) (C : Submodule ℂ H) :
    e1_SubspaceTendsto (fun _ ↦ C) l C := by
  let b := Module.finBasis ℂ C
  have hspan : Submodule.span ℂ (Set.range fun i ↦ (b i : H)) = C := by
    have : (Set.range fun i ↦ (b i : H)) = C.subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  exact ⟨Module.finrank ℂ C, fun i _ ↦ (b i : H), fun i ↦ (b i : H),
    b.linearIndependent.map' C.subtype C.ker_subtype, hspan,
    Eventually.of_forall fun _ ↦ hspan, fun _ ↦ tendsto_const_nhds⟩

/-- A constant family converges only to its value. -/
theorem subspaceTendsto_const_unique {l : Filter X} [l.NeBot] {C G : Submodule ℂ H}
    (h : e1_SubspaceTendsto (fun _ ↦ C) l G) : G = C := by
  obtain ⟨r, σ, σlim, hli, hspan, hev, htend⟩ := h
  simp only at hev
  set Cc : Submodule ℂ (Fin (Module.finrank ℂ H) → ℂ) := C.map (d1_coord H).toLinearMap
  have hCc : IsClosed (Cc : Set (Fin (Module.finrank ℂ H) → ℂ)) :=
    Cc.closed_of_finiteDimensional
  have hmem : ∀ i, σlim i ∈ C := by
    intro i
    have h1 : ∀ᶠ x in l, d1_coord H (σ i x) ∈ (Cc : Set (Fin (Module.finrank ℂ H) → ℂ)) :=
      hev.mono fun x hx ↦ by
        refine ⟨σ i x, ?_, rfl⟩
        rw [← hx]
        exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨y, hy, hyeq⟩ := hCc.mem_of_tendsto (htend i) h1
    rw [← (d1_coord H).injective hyeq]
    exact hy
  have hle : G ≤ C := hspan ▸ Submodule.span_le.2 (Set.range_subset_iff.2 hmem)
  obtain ⟨x, hx⟩ := hev.exists
  have hC : Module.finrank ℂ C ≤ r := by
    rw [← hx]
    exact (finrank_range_le_card _).trans (by simp)
  have hG : Module.finrank ℂ G = r := by
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_le hle (hG ▸ hC)

end Unique

section Frame

variable (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
  (e : V.L.fiber (e1_cover z₀) ≃ₗ[ℚ] (Fin 2 → ℚ))

open scoped Classical in
theorem monodromyLog_of_sq {W : Type*} [AddCommGroup W] [Module ℚ W]
    (hW : Module.finrank ℚ W = 2) {T : Module.End ℚ W} (hT : (T - 1) ^ 2 = 0) :
    e1_monodromyLog T = T - 1 := by
  have hex : ∃ m : ℕ, 0 < m ∧ IsNilpotent (T ^ m - 1) := ⟨1, one_pos, by simpa using ⟨2, hT⟩⟩
  have hfind : Nat.find hex = 1 :=
    (Nat.find_eq_iff hex).2 ⟨⟨one_pos, by simpa using ⟨2, hT⟩⟩, fun n hn ⟨hn0, _⟩ ↦ by omega⟩
  rw [e1_monodromyLog, dite_eq_left hex, hfind, e1_logUnipotent, hW]
  simp [Finset.sum_range_succ, hT]

theorem conj_one' : e.conj (1 : Module.End ℚ (V.L.fiber (e1_cover z₀))) = 1 := by
  ext x
  simp [LinearEquiv.conj_apply]

/-- In a Tate frame the monodromy logarithm is `[[0, 1], [0, 0]]`, computed from
`(T - 1)² = 0` in dimension two. -/
theorem conj_N (h : e1_IsTateFrame V z₀ e) : e.conj (e1_N V z₀) = e1_tateN := by
  have conj_mul (A B : Module.End ℚ (V.L.fiber (e1_cover z₀))) :
      e.conj (A * B) = e.conj A * e.conj B := by
    ext x
    simp [LinearEquiv.conj_apply]
  have hsub : e.conj (e1_T V z₀ - 1) = e1_tateN := by
    rw [map_sub, h.monodromy, conj_one']
    ext x i
    fin_cases i <;> fin_cases x <;>
      simp [e1_tateT, e1_tateN, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsq : e1_tateN * e1_tateN = 0 := by
    ext x i
    fin_cases i <;> fin_cases x <;>
      simp [e1_tateN, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hT : (e1_T V z₀ - 1) ^ 2 = 0 := by
    apply (e.conj).injective
    rw [pow_two, conj_mul, hsub, hsq, map_zero]
  have hW : Module.finrank ℚ (V.L.fiber (e1_cover z₀)) = 2 := by
    rw [e.finrank_eq, Module.finrank_fin_fun]
  rw [e1_N, monodromyLog_of_sq hW hT, hsub]

theorem limitHodge_of_const {p : ℤ} {C : Submodule ℂ (V.L.cFiber (e1_cover z₀))}
    (hc : ∀ z, e1_untwisted V z₀ z p = C) : e1_limitHodge V z₀ p = C := by
  have hfun : (fun z ↦ e1_untwisted V z₀ z p) = fun _ ↦ C := funext hc
  have hex : ∃ G, e1_SubspaceTendsto (fun z ↦ e1_untwisted V z₀ z p)
      UpperHalfPlane.atImInfty G := ⟨C, hfun ▸ subspaceTendsto_const _ C⟩
  rw [e1_limitHodge, dite_eq_left hex]
  have h := hex.choose_spec
  generalize hex.choose = G at h ⊢
  rw [hfun] at h
  exact subspaceTendsto_const_unique h

theorem expNil_two {M : Type*} [AddCommGroup M] [Module ℂ M] (h : Module.finrank ℂ M = 2)
    (A : Module.End ℂ M) : e1_expNil A = 1 + A := by
  rw [e1_expNil, h]
  simp [Finset.sum_range_succ]

include e in
theorem finrank_cFiber : Module.finrank ℂ (V.L.cFiber (e1_cover z₀)) = 2 := by
  rw [Module.finrank_baseChange, e.finrank_eq, Module.finrank_fin_fun]

/-- The twist `exp(zN)` read in a Tate frame is `1 + z [[0, 1], [0, 0]]`. -/
theorem baseChange_comp_twist (hN : e.conj (e1_N V z₀) = e1_tateN) (c : ℂ) :
    (LinearEquiv.baseChange ℚ ℂ _ _ e).toLinearMap ∘ₗ e1_twist (e1_N V z₀) c =
      (1 + c • e1_tateN.baseChange ℂ) ∘ₗ (LinearEquiv.baseChange ℚ ℂ _ _ e).toLinearMap := by
  have hcomm : e.toLinearMap ∘ₗ e1_N V z₀ = e1_tateN ∘ₗ e.toLinearMap := by
    rw [← hN, LinearEquiv.conj_apply]
    ext x
    simp
  have hpt : ∀ x, LinearMap.baseChange ℂ e.toLinearMap ((e1_N V z₀).baseChange ℂ x) =
      e1_tateN.baseChange ℂ (LinearMap.baseChange ℂ e.toLinearMap x) := fun x ↦ by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hcomm, LinearMap.baseChange_comp,
      LinearMap.comp_apply]
  rw [e1_twist, expNil_two (finrank_cFiber V z₀ e)]
  refine LinearMap.ext fun x ↦ ?_
  show LinearMap.baseChange ℂ e.toLinearMap (x + c • (e1_N V z₀).baseChange ℂ x) =
    LinearMap.baseChange ℂ e.toLinearMap x +
      c • e1_tateN.baseChange ℂ (LinearMap.baseChange ℂ e.toLinearMap x)
  rw [map_add, map_smul, hpt]

theorem untwisted_frame (hN : e.conj (e1_N V z₀) = e1_tateN) (z : ℍ) (p : ℤ) :
    (e1_untwisted V z₀ z p).map (LinearEquiv.baseChange ℚ ℂ _ _ e).toLinearMap =
      ((e1_periodMap V z₀ z p).map (LinearEquiv.baseChange ℚ ℂ _ _ e).toLinearMap).map
        (1 + (z : ℂ) • e1_tateN.baseChange ℂ) := by
  rw [e1_untwisted, ← Submodule.map_comp, baseChange_comp_twist V z₀ e hN, Submodule.map_comp]

theorem tateN_baseChange_sq :
    (e1_tateN.baseChange ℂ : Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) *
      e1_tateN.baseChange ℂ = 0 := by
  have h : e1_tateN * e1_tateN = 0 := by
    ext x i
    fin_cases i <;> fin_cases x <;>
      simp [e1_tateN, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [Module.End.mul_eq_comp, ← LinearMap.baseChange_comp, ← Module.End.mul_eq_comp, h,
    LinearMap.baseChange_zero]

theorem one_add_tateN_surjective (c : ℂ) :
    Function.Surjective (1 + c • e1_tateN.baseChange ℂ :
      Module.End ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ))) := by
  intro y
  refine ⟨y - c • e1_tateN.baseChange ℂ y, ?_⟩
  have h2 : e1_tateN.baseChange ℂ (e1_tateN.baseChange ℂ y) = 0 := by
    rw [← Module.End.mul_apply, tateN_baseChange_sq, LinearMap.zero_apply]
  simp [map_sub, map_smul, h2]

theorem tateN_single_zero : e1_tateN (Pi.single 0 1) = 0 := by
  ext i; fin_cases i <;> simp [e1_tateN, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem tateN_single_one : e1_tateN (Pi.single 1 1) = Pi.single 0 1 := by
  ext i; fin_cases i <;> simp [e1_tateN, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem one_add_tateN_vec (c : ℂ) :
    (1 + c • e1_tateN.baseChange ℂ) (vec c) = (1 : ℂ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ) := by
  rw [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply, vec, map_add,
    LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, tateN_single_zero, tateN_single_one,
    TensorProduct.tmul_zero, zero_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    add_comm, ← add_assoc, ← TensorProduct.add_tmul, add_neg_cancel, TensorProduct.zero_tmul,
    zero_add]

theorem F_of_le_zero (h0 : ∀ b, V.F 0 b = ⊤) {p : ℤ} (hp : p ≤ 0) (b : e1_punctured) :
    V.F p b = ⊤ :=
  top_le_iff.mp ((h0 b).symm.le.trans ((V.polarized b).hodge.antitone hp))

theorem F_of_two_le (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤) {p : ℤ} (hp : 2 ≤ p)
    (b : e1_punctured) : V.F p b = ⊥ := by
  have hc := (V.polarized b).hodge.isCompl p
  rw [hw, F_of_le_zero V h0 (p := 1 - p + 1) (by omega), d1_map_sigmaQ_top] at hc
  simpa using hc.inf_eq_bot

theorem untwisted_frame_eq (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    (h : e1_IsTateFrame V z₀ e) (hN : e.conj (e1_N V z₀) = e1_tateN) (z : ℍ) (p : ℤ) :
    (e1_untwisted V z₀ z p).map (LinearEquiv.baseChange ℚ ℂ _ _ e).toLinearMap =
      e1_tateFiltration p := by
  rw [untwisted_frame V z₀ e hN]
  by_cases hp0 : p ≤ 0
  · rw [e1_periodMap, F_of_le_zero V h0 hp0, Submodule.map_top, LinearEquiv.range,
      Submodule.map_top, LinearEquiv.range, Submodule.map_top,
      LinearMap.range_eq_top.mpr (one_add_tateN_surjective _)]
    simp [e1_tateFiltration, hp0]
  by_cases hp1 : p = 1
  · subst hp1
    rw [h.period z, map_span_singleton, show (-(z : ℂ)) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ) +
      (1 : ℂ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ) = vec z from rfl, one_add_tateN_vec]
    simp [e1_tateFiltration]
  · rw [e1_periodMap, F_of_two_le V hw h0 (by omega), Submodule.map_bot, Submodule.map_bot,
      Submodule.map_bot]
    simp [e1_tateFiltration, hp0, hp1]

/-- **The Tate limit filtration**: in a Tate frame, `F⁰_∞ = ℂ²`, `F¹_∞ = ℂ e₂`, `F²_∞ = 0`. -/
theorem limitHodge_eq (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    (h : e1_IsTateFrame V z₀ e) (p : ℤ) :
    (e1_limitHodge V z₀ p).map (LinearEquiv.baseChange ℚ ℂ _ _ e).toLinearMap =
      e1_tateFiltration p := by
  have hc : ∀ z, e1_untwisted V z₀ z p =
      (e1_tateFiltration p).map (LinearEquiv.baseChange ℚ ℂ _ _ e).symm.toLinearMap :=
    fun z ↦ ((Submodule.map_symm_eq_iff _).2
      (untwisted_frame_eq V z₀ e hw h0 h (conj_N V z₀ e h) z p)).symm
  rw [limitHodge_of_const V z₀ hc]
  exact (Submodule.map_symm_eq_iff _).1 rfl

end Frame

end LimitMixedHodgeTate

end HodgeLean.Foundations.Program
