module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.PrintedWindowBranchedChartsDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactCommonWindow
public import Mathlib.Topology.IsLocalHomeomorph

import all HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalHausdorffProofs

public section

noncomputable section

open scoped Manifold ContDiff
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.BranchedFamilyCharts

namespace HodgeLean.Foundations.Program.G34Native.PrintedWindowBranchedCharts

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open PrintedWindowHolomorphicFamily (windowTotal windowProjection)
open PrintedWindowHurwitzFamily (positionPoly)


open Topology HodgeLean.Foundations.Library.Hurwitz

namespace PrintedWindowBranchedChartsProofs

open MarkedFullBaseChart (position)

/-- The global sheet space attaches to the filled total as an open embedding.
Source: `sheetAttachment_open` and `sheetAttachment_injective` (`MarkedCompactTotalHausdorffProofs`). -/
theorem sheetAttach_isOpenEmbedding :
    IsOpenEmbedding (fun x : MarkedFullBaseGlobalSheet.Total ↦ MarkedCompactTotal.attach (.inl x)) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_coinduced_rng.comp continuous_inl)
    MarkedCompactTotal.sheetAttachment_injective MarkedCompactTotal.sheetAttachment_open

/-- The configuration space is open in `B × ℙ¹`.
Source: continuity of the branch positions (`positionPoly_analyticOnNhd`); `isOpen_ne_fun`. -/
theorem isOpen_configuration :
    IsOpen {p : boundary_punctured 17 × OnePoint ℂ |
      p.2 ∉ Set.range (fun j : Fin 20 ↦ (position p.1 j : OnePoint ℂ))} := by
  have hpos : Continuous positionPoly :=
    continuousOn_univ.mp PrintedWindowHurwitzFamily.positionPoly_analyticOnNhd.continuousOn
  have hopen (j : Fin 20) : IsOpen {p : boundary_punctured 17 × OnePoint ℂ |
      p.2 ≠ (position p.1 j : OnePoint ℂ)} :=
    isOpen_ne_fun continuous_snd (OnePoint.continuous_coe.comp
      ((continuous_apply j).comp (hpos.comp (continuous_subtype_val.comp continuous_fst))))
  convert isOpen_iInter_of_finite hopen using 1
  ext p
  constructor
  · intro h
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    intro j hj
    exact h ⟨j, hj.symm⟩
  · intro h
    simp only [Set.mem_iInter, Set.mem_setOf_eq] at h
    rintro ⟨j, hj⟩
    exact h j hj.symm

/-- A point of the filled total whose sphere value is no branch value lies on the global sheets.
Source: the quotient description of `MarkedCompactTotal.Total` (`pointLabel`). -/
theorem mem_range_sheet_of_unbranched (p : MarkedCompactTotal.Total)
    (h : ∀ j, (MarkedCompactTotal.baseMap p).2 ≠
      (position (MarkedCompactTotal.baseMap p).1 j : OnePoint ℂ)) :
    p ∈ Set.range (fun x : MarkedFullBaseGlobalSheet.Total ↦ MarkedCompactTotal.attach (.inl x)) := by
  induction p using Quotient.inductionOn with
  | h q =>
    rcases q with x | ⟨a, u, z⟩
    · exact ⟨x, rfl⟩
    · by_cases hz : z.val = 0
      · exfalso
        apply h a.label
        change (MarkedCompactTotal.baseMap (MarkedCompactTotal.patchMap a (u, z))).2 =
          (position (MarkedCompactTotal.baseMap (MarkedCompactTotal.patchMap a (u, z))).1 a.label :
            OnePoint ℂ)
        rw [MarkedCompactTotal.patch_zero_baseMap a u z hz]
      · exact ⟨MarkedCompactTotal.seam a (u, ⟨z.val, hz, z.property⟩),
          Quotient.sound (show MarkedCompactTotal.pointLabel _ = MarkedCompactTotal.pointLabel _ by
            simp [MarkedCompactTotal.pointLabel, hz])⟩

/-- A point of the filled total over a branch value is the centre of a filled patch with that
label. Source: the quotient description of `MarkedCompactTotal.Total`; `position_injective`. -/
theorem exists_patch_of_branch (p : MarkedCompactTotal.Total) (j : Fin 20)
    (h : (MarkedCompactTotal.baseMap p).2 =
      (position (MarkedCompactTotal.baseMap p).1 j : OnePoint ℂ)) :
    ∃ (a : MarkedCompactTotal.Patch) (u : pathComponent a.parameter) (z : PowerDisc.Disc),
      z.val = 0 ∧ a.label = j ∧ MarkedCompactTotal.patchMap a (u, z) = p := by
  induction p using Quotient.inductionOn with
  | h q =>
    rcases q with x | ⟨a, u, z⟩
    · exact ((MarkedFullBaseGlobalSheet.projection x).property ⟨j, h.symm⟩).elim
    · by_cases hz : z.val = 0
      · refine ⟨a, u, z, hz, ?_, rfl⟩
        change (MarkedCompactTotal.baseMap (MarkedCompactTotal.patchMap a (u, z))).2 =
          (position (MarkedCompactTotal.baseMap (MarkedCompactTotal.patchMap a (u, z))).1 j :
            OnePoint ℂ) at h
        rw [MarkedCompactTotal.patch_zero_baseMap a u z hz] at h
        exact MarkedFullBaseGlobalSheet.position_injective _ h
      · have he : (⟦Sum.inr ⟨a, u, z⟩⟧ : MarkedCompactTotal.Total) =
            MarkedCompactTotal.attach (.inl (MarkedCompactTotal.seam a (u, ⟨z.val, hz, z.property⟩))) :=
          Quotient.sound (show MarkedCompactTotal.pointLabel _ = MarkedCompactTotal.pointLabel _ by
            simp [MarkedCompactTotal.pointLabel, hz])
        rw [he] at h
        exact ((MarkedFullBaseGlobalSheet.projection _).property ⟨j, h.symm⟩).elim

/-- One round of tent pushes near a separated centre: inside the `i`-th tent of radius `R`, the
round moves `c i + s` by `(1 - ‖s‖ / R) • v i` and the other tents act as the identity.
Source: `b65x_tent`, `b65x_tent_of_le`, `b65x_pushList_of_far` (`BraidBridgesThreeIsotopy.lean`). -/
theorem pushList_near {n : ℕ} (c v : Fin n → ℂ) {R : ℝ} (hR : 0 < R) (hv : ∀ k, ‖v k‖ < R)
    (hsep : ∀ i k, i ≠ k → 3 * R ≤ dist (c i) (c k)) (l : List (Fin n)) (hl : l.Nodup)
    (i : Fin n) (s : ℂ) (hs : ‖s‖ < R) :
    b65x_pushList c v R l (c i + s) = c i + s + if i ∈ l then (1 - ‖s‖ / R) • v i else 0 := by
  induction l with
  | nil => simp [b65x_pushList]
  | cons k l ih =>
    change b65x_pushList c v R l (b65x_tent (c k) (v k) R (c i + s)) = _
    have hkl : k ∉ l := (List.nodup_cons.mp hl).1
    have hdist : dist (c i + s) (c i) = ‖s‖ := by
      rw [dist_eq_norm, add_sub_cancel_left]
    by_cases hik : i = k
    · subst hik
      have hcoef : 0 ≤ 1 - ‖s‖ / R := by
        rw [sub_nonneg, div_le_one hR]
        exact hs.le
      have htent : b65x_tent (c i) (v i) R (c i + s) = c i + s + (1 - ‖s‖ / R) • v i := by
        unfold b65x_tent
        rw [hdist, max_eq_right hcoef]
      have hw : ‖(1 - ‖s‖ / R) • v i‖ ≤ ‖v i‖ := by
        rw [norm_smul, Real.norm_of_nonneg hcoef]
        have h1 : 1 - ‖s‖ / R ≤ 1 := by
          have : 0 ≤ ‖s‖ / R := div_nonneg (norm_nonneg _) hR.le
          linarith
        nlinarith [norm_nonneg (v i)]
      rw [htent, b65x_pushList_of_far c v hR l]
      · simp
      · intro m hm
        have him : i ≠ m := fun h ↦ hkl (h ▸ hm)
        have h3 := dist_triangle (c i) (c i + s + (1 - ‖s‖ / R) • v i) (c m)
        have h4 : dist (c i) (c i + s + (1 - ‖s‖ / R) • v i) ≤ ‖s‖ + ‖v i‖ := by
          rw [dist_comm, dist_eq_norm, add_assoc, add_sub_cancel_left]
          exact (norm_add_le _ _).trans (by linarith)
        linarith [hsep i m him, hv i]
    · have hfar : R ≤ dist (c i + s) (c k) := by
        have h3 := dist_triangle (c i) (c i + s) (c k)
        rw [dist_comm (c i) (c i + s), hdist] at h3
        linarith [hsep i k hik]
      rw [b65x_tent_of_le hR hfar, ih (List.nodup_cons.mp hl).2]
      simp [List.mem_cons, hik]

end PrintedWindowBranchedChartsProofs

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)

local notation "F" => printedCommonWindowFamily hcover hmono

theorem printed_window_sheet_localHomeomorph_aux {U : Set (boundary_punctured 17)}
    (hU : IsOpen U) :
    IsLocalHomeomorphOn
      (fun y : windowTotal hcover hmono U ↦ (windowProjection hcover hmono U y, (F).sphere y.val))
      (unbranchedSet (fun b : U ↦ b.val.val) (windowProjection hcover hmono U)
        (fun y ↦ (F).sphere y.val) positionPoly) := by
  have hι := PrintedWindowBranchedChartsProofs.sheetAttach_isOpenEmbedding
  have hconf := PrintedWindowBranchedChartsProofs.isOpen_configuration
  have hP : IsLocalHomeomorph (fun x : MarkedFullBaseGlobalSheet.Total ↦
      MarkedCompactTotal.baseMap (MarkedCompactTotal.attach (.inl x))) :=
    hconf.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp hcover.isLocalHomeomorph
  have hbase : IsLocalHomeomorphOn MarkedCompactTotal.baseMap
      ((fun x : MarkedFullBaseGlobalSheet.Total ↦ MarkedCompactTotal.attach (.inl x)) ''
        Set.univ) :=
    IsLocalHomeomorphOn.of_comp_right hP.isLocalHomeomorphOn
      hι.isLocalHomeomorph.isLocalHomeomorphOn
  have hval : IsOpenEmbedding
      (Subtype.val : windowTotal hcover hmono U → MarkedCompactTotal.Total) :=
    (hU.preimage (F).continuous_projection).isOpenEmbedding_subtypeVal
  have hj : IsOpenEmbedding
      (Prod.map Subtype.val id : U × OnePoint ℂ → boundary_punctured 17 × OnePoint ℂ) :=
    hU.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have hcont : Continuous
      (fun y : windowTotal hcover hmono U ↦ (windowProjection hcover hmono U y, (F).sphere y.val)) := by
    refine Continuous.prodMk ?_ ((F).continuous_sphere.comp continuous_subtype_val)
    exact ((F).continuous_projection.comp continuous_subtype_val).subtype_mk _
  have hsub : Set.MapsTo (Subtype.val : windowTotal hcover hmono U → MarkedCompactTotal.Total)
      (unbranchedSet (fun b : U ↦ b.val.val) (windowProjection hcover hmono U)
        (fun y ↦ (F).sphere y.val) positionPoly)
      ((fun x : MarkedFullBaseGlobalSheet.Total ↦ MarkedCompactTotal.attach (.inl x)) ''
        Set.univ) := by
    intro y hy
    obtain ⟨x, hx⟩ := PrintedWindowBranchedChartsProofs.mem_range_sheet_of_unbranched y.val hy
    exact ⟨x, Set.mem_univ _, hx⟩
  exact IsLocalHomeomorphOn.of_comp_left (g := Prod.map Subtype.val id)
    (hbase.comp (hval.isLocalHomeomorph.isLocalHomeomorphOn.mono (Set.subset_univ _)) hsub)
    (hj.isLocalHomeomorph.isLocalHomeomorphOn.mono (Set.subset_univ _))
    (fun _ _ ↦ hcont.continuousAt)

theorem printed_window_power_patch_aux {U : Set (boundary_punctured 17)} (hU : IsOpen U)
    (y : windowTotal hcover hmono U) (j : Fin 20)
    (hy : (F).sphere y.val =
      (positionPoly (windowProjection hcover hmono U y).val.val j : OnePoint ℂ)) :
    ∃ (Ψ : OpenPartialHomeomorph (windowTotal hcover hmono U) ((Fin 17 → ℂ) × ℂ))
      (g : (Fin 17 → ℂ) → ℂ → ℂ) (T : Set (Fin 17 → ℂ)) (κ : ℝ),
      y ∈ Ψ.source ∧ IsFibredChart (fun b : U ↦ b.val.val) (windowProjection hcover hmono U) Ψ ∧
      IsOpen T ∧ ContinuousOn (fun q : (Fin 17 → ℂ) × ℂ ↦ g q.1 q.2) (T ×ˢ Set.univ) ∧ κ < 1 ∧
      (∀ t ∈ T, ∀ s₁ s₂ : ℂ, ‖g t s₁ - g t s₂‖ ≤ κ * ‖s₁ - s₂‖) ∧ (∀ t ∈ T, g t 0 = 0) ∧
      ∀ x ∈ Ψ.source, (windowProjection hcover hmono U x).val.val ∈ T ∧
        (F).sphere x.val = ((positionPoly (windowProjection hcover hmono U x).val.val j +
          ((Ψ x).2 ^ 2 - g (windowProjection hcover hmono U x).val.val ((Ψ x).2 ^ 2)) : ℂ) :
            OnePoint ℂ) := by
  classical
  obtain ⟨a, u, z, _hz, hlabel, hy0⟩ :=
    PrintedWindowBranchedChartsProofs.exists_patch_of_branch y.val j hy
  subst hlabel
  obtain ⟨hr, hsep⟩ := MarkedFullBaseGlobalSheet.powered_positions_separated a.centre
  have hpos : Continuous positionPoly :=
    continuousOn_univ.mp PrintedWindowHurwitzFamily.positionPoly_analyticOnNhd.continuousOn
  have hposj : Continuous fun t : Fin 17 → ℂ ↦ positionPoly t a.label :=
    (continuous_apply a.label).comp hpos
  have hv0 : ‖positionPoly u.val.val.val a.label - positionPoly a.centre.val a.label‖ <
      MarkedFullBaseGlobalSheet.radius a.centre :=
    u.val.property a.label
  obtain ⟨κ, hκ1, hκv⟩ : ∃ κ : ℝ, κ < 1 ∧
      ‖positionPoly u.val.val.val a.label - positionPoly a.centre.val a.label‖ <
        κ * MarkedFullBaseGlobalSheet.radius a.centre := by
    have hlt := (div_lt_one hr).mpr hv0
    refine ⟨(‖positionPoly u.val.val.val a.label - positionPoly a.centre.val a.label‖ /
      MarkedFullBaseGlobalSheet.radius a.centre + 1) / 2, by linarith, ?_⟩
    rw [← div_lt_iff₀ hr]
    linarith
  obtain ⟨T, hTdef⟩ : ∃ T : Set (Fin 17 → ℂ), T =
      {t | ‖positionPoly t a.label - positionPoly a.centre.val a.label‖ <
        κ * MarkedFullBaseGlobalSheet.radius a.centre} := ⟨_, rfl⟩
  have hT : IsOpen T := by
    rw [hTdef]
    exact isOpen_lt (hposj.sub continuous_const).norm continuous_const
  have hpatch : IsOpenEmbedding (MarkedCompactTotal.patchMap a) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_coinduced_rng.comp (continuous_inr.comp continuous_sigmaMk))
      (MarkedCompactTotal.patchMap_injective a) (MarkedCompactTotal.patchMap_open hcover a)
  letI : LocallyPathConnectedSpace (boundary_punctured 17) :=
    (boundary_punctured 17).isOpen.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace (MarkedFullBaseCentredChart.CentredParameters a.centre
      (MarkedFullBaseGlobalSheet.radius a.centre)) :=
    (MarkedCompactTotal.centredParameters_open a.centre
      (MarkedFullBaseGlobalSheet.radius a.centre)).locallyPathConnectedSpace
  have hparam : IsOpenEmbedding (fun w : pathComponent a.parameter ↦ w.val.val.val) :=
    (boundary_punctured 17).isOpenEmbedding'.comp
      ((MarkedCompactTotal.centredParameters_open a.centre
        (MarkedFullBaseGlobalSheet.radius a.centre)).isOpenEmbedding_subtypeVal.comp
        (IsOpen.pathComponent a.parameter).isOpenEmbedding_subtypeVal)
  have hsq : ((Real.sqrt (MarkedFullBaseGlobalSheet.radius a.centre) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  have hd : IsOpen ({z : ℂ | ‖z‖ < 1} : Set ℂ) := isOpen_lt continuous_norm continuous_const
  have hdisc : IsOpenEmbedding (fun w : PowerDisc.Disc ↦
      ((Real.sqrt (MarkedFullBaseGlobalSheet.radius a.centre) : ℝ) : ℂ) * w.val) :=
    (Homeomorph.mulLeft₀ _ hsq).isOpenEmbedding.comp hd.isOpenEmbedding_subtypeVal
  let K : pathComponent a.parameter × PowerDisc.Disc → (Fin 17 → ℂ) × ℂ := fun q ↦
    (q.1.val.val.val, ((Real.sqrt (MarkedFullBaseGlobalSheet.radius a.centre) : ℝ) : ℂ) * q.2.val)
  have hK : IsOpenEmbedding K := hparam.prodMap hdisc
  have : Nonempty (pathComponent a.parameter × PowerDisc.Disc) := ⟨(u, z)⟩
  have : Nonempty (windowTotal hcover hmono U) := ⟨y⟩
  have hval : IsOpenEmbedding
      (Subtype.val : windowTotal hcover hmono U → MarkedCompactTotal.Total) :=
    (hU.preimage (F).continuous_projection).isOpenEmbedding_subtypeVal
  have hπ : Continuous
      (fun w : windowTotal hcover hmono U ↦ (windowProjection hcover hmono U w).val.val) :=
    continuous_subtype_val.comp ((F).continuous_projection.comp continuous_subtype_val)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : OpenPartialHomeomorph (windowTotal hcover hmono U) ((Fin 17 → ℂ) × ℂ),
      Ψ = (((hval.toOpenPartialHomeomorph _).trans
        (hpatch.toOpenPartialHomeomorph _).symm).trans
          (hK.toOpenPartialHomeomorph K)).restrOpen _ (hT.preimage hπ) := ⟨_, rfl⟩
  have hsrc : ∀ w, w ∈ Ψ.source ↔ w.val ∈ Set.range (MarkedCompactTotal.patchMap a) ∧
      (windowProjection hcover hmono U w).val.val ∈ T := by
    intro w
    simp only [hΨ, OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_univ, and_true]
    constructor
    · rintro ⟨⟨-, x, -, hx⟩, h2⟩
      exact ⟨⟨x, hx⟩, h2⟩
    · rintro ⟨⟨x, hx⟩, h2⟩
      exact ⟨⟨Set.mem_univ _, x, Set.mem_univ _, hx⟩, h2⟩
  have hpt : ∀ w ∈ Ψ.source, ∃ q : pathComponent a.parameter × PowerDisc.Disc,
      MarkedCompactTotal.patchMap a q = w.val ∧ Ψ w = K q := by
    intro w hw
    refine ⟨(hpatch.toOpenPartialHomeomorph _).symm w.val,
      hpatch.toOpenPartialHomeomorph_right_inv _ ((hsrc w).mp hw).1, ?_⟩
    rw [hΨ]
    rfl
  refine ⟨Ψ, fun t s ↦ ((‖s‖ / MarkedFullBaseGlobalSheet.radius a.centre : ℝ) : ℂ) *
      (positionPoly t a.label - positionPoly a.centre.val a.label), T, κ, ?_, ?_, hT, ?_, hκ1,
      ?_, ?_, ?_⟩
  · -- the patch centre lies in the chart
    refine (hsrc y).mpr ⟨⟨(u, z), hy0⟩, ?_⟩
    have hb0 := MarkedCompactTotal.MarkedCompactTotalProofs.baseMap_patchMap a (u, z)
    rw [hy0] at hb0
    show (MarkedCompactTotal.baseMap y.val).1.val ∈ T
    rw [hb0, hTdef]
    exact hκv
  · -- fibred
    intro w hw
    obtain ⟨q, hq, hΨw⟩ := hpt w hw
    have hb := MarkedCompactTotal.MarkedCompactTotalProofs.baseMap_patchMap a q
    rw [hq] at hb
    rw [hΨw]
    show q.1.val.val.val = (MarkedCompactTotal.baseMap w.val).1.val
    rw [hb]
  · -- continuity of the correction
    refine Continuous.continuousOn ?_
    have h1 : Continuous fun q : (Fin 17 → ℂ) × ℂ ↦
        ((‖q.2‖ / MarkedFullBaseGlobalSheet.radius a.centre : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_norm.comp continuous_snd).div_const _)
    have h2 : Continuous fun q : (Fin 17 → ℂ) × ℂ ↦
        positionPoly q.1 a.label - positionPoly a.centre.val a.label :=
      (hposj.comp continuous_fst).sub continuous_const
    exact h1.mul h2
  · -- Lipschitz bound
    intro t ht s₁ s₂
    rw [hTdef] at ht
    have ht' : ‖positionPoly t a.label - positionPoly a.centre.val a.label‖ <
        κ * MarkedFullBaseGlobalSheet.radius a.centre := ht
    show ‖((‖s₁‖ / MarkedFullBaseGlobalSheet.radius a.centre : ℝ) : ℂ) *
        (positionPoly t a.label - positionPoly a.centre.val a.label) -
        ((‖s₂‖ / MarkedFullBaseGlobalSheet.radius a.centre : ℝ) : ℂ) *
        (positionPoly t a.label - positionPoly a.centre.val a.label)‖ ≤ κ * ‖s₁ - s₂‖
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← sub_div,
      abs_div, abs_of_pos hr]
    calc |‖s₁‖ - ‖s₂‖| / MarkedFullBaseGlobalSheet.radius a.centre *
          ‖positionPoly t a.label - positionPoly a.centre.val a.label‖
        ≤ ‖s₁ - s₂‖ / MarkedFullBaseGlobalSheet.radius a.centre *
          (κ * MarkedFullBaseGlobalSheet.radius a.centre) :=
          mul_le_mul (div_le_div_of_nonneg_right (abs_norm_sub_norm_le s₁ s₂) hr.le) ht'.le
            (norm_nonneg _) (div_nonneg (norm_nonneg _) hr.le)
      _ = κ * ‖s₁ - s₂‖ := by
          rw [mul_comm κ, ← mul_assoc, div_mul_cancel₀ _ hr.ne', mul_comm]
  · -- vanishing at zero
    intro t _
    show ((‖(0 : ℂ)‖ / MarkedFullBaseGlobalSheet.radius a.centre : ℝ) : ℂ) *
      (positionPoly t a.label - positionPoly a.centre.val a.label) = 0
    rw [norm_zero, zero_div, Complex.ofReal_zero, zero_mul]
  · -- the tent formula
    intro w hw
    refine ⟨((hsrc w).mp hw).2, ?_⟩
    obtain ⟨q, hq, hΨw⟩ := hpt w hw
    have hb := MarkedCompactTotal.MarkedCompactTotalProofs.baseMap_patchMap a q
    rw [hq] at hb
    rw [hΨw]
    show (MarkedCompactTotal.baseMap w.val).2 =
      ((positionPoly (MarkedCompactTotal.baseMap w.val).1.val a.label +
        ((K q).2 ^ 2 - ((‖(K q).2 ^ 2‖ / MarkedFullBaseGlobalSheet.radius a.centre : ℝ) : ℂ) *
          (positionPoly (MarkedCompactTotal.baseMap w.val).1.val a.label -
            positionPoly a.centre.val a.label)) : ℂ) : OnePoint ℂ)
    rw [hb]
    have hS : (K q).2 ^ 2 = (MarkedFullBaseGlobalSheet.radius a.centre : ℂ) * q.2.val ^ 2 := by
      show (((Real.sqrt (MarkedFullBaseGlobalSheet.radius a.centre) : ℝ) : ℂ) * q.2.val) ^ 2 = _
      rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hr.le]
    rw [hS]
    have hz1 : ‖q.2.val‖ < 1 := q.2.property
    have hs : ‖(MarkedFullBaseGlobalSheet.radius a.centre : ℂ) * q.2.val ^ 2‖ <
        MarkedFullBaseGlobalSheet.radius a.centre := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
      have h2 : ‖q.2.val‖ ^ 2 < 1 := by nlinarith [norm_nonneg q.2.val]
      nlinarith
    show ((b65x_round (MarkedFullBaseChart.position a.centre)
        (fun k ↦ MarkedFullBaseChart.position q.1.val.val k -
          MarkedFullBaseChart.position a.centre k)
        (MarkedFullBaseGlobalSheet.radius a.centre)
        (MarkedFullBaseChart.position a.centre a.label +
          (MarkedFullBaseGlobalSheet.radius a.centre : ℂ) * q.2.val ^ 2) : ℂ) : OnePoint ℂ) =
      ((MarkedFullBaseChart.position q.1.val.val a.label +
        ((MarkedFullBaseGlobalSheet.radius a.centre : ℂ) * q.2.val ^ 2 -
          ((‖(MarkedFullBaseGlobalSheet.radius a.centre : ℂ) * q.2.val ^ 2‖ /
            MarkedFullBaseGlobalSheet.radius a.centre : ℝ) : ℂ) *
          (MarkedFullBaseChart.position q.1.val.val a.label -
            MarkedFullBaseChart.position a.centre a.label)) : ℂ) : OnePoint ℂ)
    refine congrArg (fun x : ℂ ↦ (x : OnePoint ℂ)) ?_
    rw [b65x_round, PrintedWindowBranchedChartsProofs.pushList_near _ _ hr q.1.val.property hsep _
      (List.nodup_finRange 20) a.label _ hs, if_pos (List.mem_finRange _), Complex.real_smul]
    beta_reduce
    push_cast
    ring

end

end HodgeLean.Foundations.Program.G34Native.PrintedWindowBranchedCharts
