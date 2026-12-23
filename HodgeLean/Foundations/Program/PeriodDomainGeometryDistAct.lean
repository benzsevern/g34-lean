module

public import HodgeLean.Foundations.Program.PeriodDomainGeometryDistCurve

@[expose] public section

/-!
# Track D1b: invariance of the Griffiths--Schmid distance under `G_ℝ`

A real isometry `g` conjugates the chart of `Ď` centred at `G₀` into the chart centred at
`g G₀`: `chart_{gG₀}(g H) = g · chart_{G₀}(H) · g⁻¹` whenever `H` lies in the cell of `G₀` and
the cell map at `g G₀` is injective. Hence `g` maps admissible curves to admissible curves with
the same speed, given the invariance of the Griffiths--Schmid norm. The inputs on the charts
(cells are embeddings, and every point of `D` near `G₀` lies in the cell of `G₀`) and on the
norm are hypotheses of the statements below; `PeriodDomainGeometryProofs` supplies them.
-/

noncomputable section

open Module Set Topology Filter
open scoped TensorProduct ComplexConjugate ENNReal Matrix

namespace HodgeLean.Foundations.Program

open HodgeBlocks

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
variable (n : ℤ) (Q : LinearMap.BilinForm ℚ V) (f : ℤ → ℕ)

local notation "MatV" => Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → Fin (finrank ℂ (ℂ ⊗[ℚ] V)) → ℂ

omit [Module.Finite ℚ V] in
theorem PeriodDomainGeometryDist_conj_act {g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)}
    (hg : e1bor_IsRealIsometry Q g) (G : d1b_Flag V) :
    d1b_conj (d1b_act g G) = d1b_act g (d1b_conj G) := by
  funext p
  ext y
  simp only [d1b_conj, d1b_act, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨sigmaQ V z, ⟨z, hz, rfl⟩, hg.sigma z⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, (hg.sigma z).symm⟩

omit [Module.Finite ℚ V] in
theorem PeriodDomainGeometryDist_conj_pow (g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V))
    (X : Module.End ℂ (ℂ ⊗[ℚ] V)) (j : ℕ) : g.conj (X ^ j) = (g.conj X) ^ j := by
  induction j with
  | zero => ext x; simp
  | succ j ih =>
    rw [pow_succ, pow_succ, ← ih, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearEquiv.conj_comp]

omit [Module.Finite ℚ V] in
theorem PeriodDomainGeometryDist_expNil_conj (g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V))
    (X : Module.End ℂ (ℂ ⊗[ℚ] V)) : e1_expNil (g.conj X) = g.conj (e1_expNil X) := by
  simp only [e1_expNil, map_sum, map_smul, PeriodDomainGeometryDist_conj_pow]

omit [Module.Finite ℚ V] in
theorem PeriodDomainGeometryDist_conj_mem_nil {g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)}
    (hg : e1bor_IsRealIsometry Q g) {C : d1b_Flag V} {X : Module.End ℂ (ℂ ⊗[ℚ] V)}
    (hX : X ∈ d1b_nil Q C) : g.conj X ∈ d1b_nil Q (d1b_act g C) := by
  have hg' := hg.symm
  refine ⟨fun x y ↦ ?_, fun q x hx ↦ ?_⟩
  · have h := hX.1 (g.symm x) (g.symm y)
    simp only [LinearEquiv.conj_apply_apply]
    rw [← hg'.isometry (g (X (g.symm x))) y, ← hg'.isometry x (g (X (g.symm y)))]
    simpa using h
  · obtain ⟨c, hc, rfl⟩ := hx
    refine ⟨X c, hX.2 q c hc, ?_⟩
    simp

/-- Conjugation by `g` in matrix coordinates. -/
def PeriodDomainGeometryDist_L (g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)) : MatV →L[ℂ] MatV :=
  LinearMap.toContinuousLinearMap
    ((d1b_endCoord V).toLinearMap ∘ₗ g.conj.toLinearMap ∘ₗ (d1b_endCoord V).symm.toLinearMap)

theorem PeriodDomainGeometryDist_endCoord_symm_L (g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)) (Y : MatV) :
    (d1b_endCoord V).symm (PeriodDomainGeometryDist_L g Y) = g.conj ((d1b_endCoord V).symm Y) := by
  simp [PeriodDomainGeometryDist_L]

theorem PeriodDomainGeometryDist_L_mem {g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)}
    (hg : e1bor_IsRealIsometry Q g) {C : d1b_Flag V} {Y : MatV} (hY : Y ∈ d1b_nilCoord Q C) :
    PeriodDomainGeometryDist_L g Y ∈ d1b_nilCoord Q (d1b_act g C) := by
  obtain ⟨X, hX, rfl⟩ := hY
  refine ⟨g.conj X, PeriodDomainGeometryDist_conj_mem_nil Q hg hX, ?_⟩
  simp [PeriodDomainGeometryDist_L]

theorem PeriodDomainGeometryDist_cell_L (g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)) (G₀ : d1b_Flag V)
    (Y : MatV) :
    d1b_cell (d1b_act g G₀) (PeriodDomainGeometryDist_L g Y) = d1b_act g (d1b_cell G₀ Y) := by
  funext p
  simp only [d1b_cell, d1b_act, PeriodDomainGeometryDist_endCoord_symm_L,
    PeriodDomainGeometryDist_expNil_conj]
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  ext x
  simp

/-- The chart in which a cell of `G₀` is read is carried by `g` to the chart at `g G₀`.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §3 (`G_ℂ`-equivariance of the cells
`exp(𝔫) · F`). -/
theorem PeriodDomainGeometryDist_coordAt_act {g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)}
    (hg : e1bor_IsRealIsometry Q g) {G₀ H : d1b_Flag V}
    (hinj : Function.Injective
      (fun Y : d1b_nilCoord Q (d1b_conj (d1b_act g G₀)) ↦ d1b_cell (d1b_act g G₀) (Y : MatV)))
    (hH : H ∈ range (fun Y : d1b_nilCoord Q (d1b_conj G₀) ↦ d1b_cell G₀ (Y : MatV))) :
    PeriodDomainGeometryDist_coordAt Q (d1b_act g G₀) (d1b_act g H) =
      PeriodDomainGeometryDist_L g (PeriodDomainGeometryDist_coordAt Q G₀ H) := by
  set Y := d1b_chartInv Q G₀ (d1b_conj G₀) H
  have hY : d1b_cell G₀ (Y : MatV) = H := Function.invFun_eq hH
  have hmem : PeriodDomainGeometryDist_L g (Y : MatV) ∈ d1b_nilCoord Q (d1b_conj (d1b_act g G₀)) := by
    rw [PeriodDomainGeometryDist_conj_act Q hg]
    exact PeriodDomainGeometryDist_L_mem Q hg Y.2
  have hcell : d1b_cell (d1b_act g G₀) (PeriodDomainGeometryDist_L g (Y : MatV)) = d1b_act g H := by
    rw [PeriodDomainGeometryDist_cell_L, hY]
  have hex : d1b_act g H ∈ range
      (fun Y : d1b_nilCoord Q (d1b_conj (d1b_act g G₀)) ↦ d1b_cell (d1b_act g G₀) (Y : MatV)) :=
    ⟨⟨_, hmem⟩, hcell⟩
  have h := Function.invFun_eq hex
  have := hinj (h.trans (show d1b_cell (d1b_act g G₀) ((⟨_, hmem⟩ : d1b_nilCoord Q _) : MatV) =
    d1b_act g H from hcell).symm)
  exact congrArg Subtype.val this

/-- A real isometry does not increase the Griffiths--Schmid distance, given that cells are
embeddings, that every point of `D` near `G₀` lies in the cell of `G₀`, and that `g` preserves
`D` and the Griffiths--Schmid norm.
Source: Griffiths--Schmid, Acta Math. 123 (1969), §9 (`G_ℝ` acts by isometries). -/
theorem PeriodDomainGeometryDist_dist_act_le {g : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V)}
    (hg : e1bor_IsRealIsometry Q g)
    (hmem : ∀ G : d1b_Flag V, G ∈ d1_PeriodDomain n Q f → d1b_act g G ∈ d1_PeriodDomain n Q f)
    (hnorm : ∀ G : d1b_Flag V, G ∈ d1_PeriodDomain n Q f → ∀ X,
      d1b_gsNormSq n Q (d1b_act g G) (g.conj X) = d1b_gsNormSq n Q G X)
    (hemb : ∀ G : d1b_Flag V, G ∈ d1_PeriodDomain n Q f →
      IsEmbedding (fun Y : d1b_nilCoord Q (d1b_conj G) ↦ d1b_cell G (Y : MatV)))
    (hrange : ∀ G : d1b_Flag V, G ∈ d1_PeriodDomain n Q f →
      ∀ᶠ H : d1b_Flag V in 𝓝 G, H ∈ d1_PeriodDomain n Q f →
      H ∈ range (fun Y : d1b_nilCoord Q (d1b_conj G) ↦ d1b_cell G (Y : MatV)))
    (G₁ G₂ : d1b_Flag V) :
    d1b_dist n Q f (d1b_act g G₁) (d1b_act g G₂) ≤ d1b_dist n Q f G₁ G₂ := by
  unfold d1b_dist
  refine le_iInf₂ fun γ hγ ↦ ?_
  set δ : ℝ → d1b_Flag V := fun s ↦ d1b_act g (γ s)
  set L := PeriodDomainGeometryDist_L g
  set Lr : MatV →L[ℝ] MatV := L.restrictScalars ℝ
  have hloc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContinuousWithinAt δ (Icc 0 1) t ∧
        ContDiffWithinAt ℝ 1 (PeriodDomainGeometryDist_coord Q δ t) (Icc 0 1) t ∧
        d1b_curveSpeed n Q δ t = d1b_curveSpeed n Q γ t := by
    set G₀ := γ t
    have hG₀ : G₀ ∈ d1_PeriodDomain n Q f := hγ.1.1 t ht
    have hev : ∀ᶠ s in 𝓝[Icc 0 1] t,
        γ s ∈ range (fun Y : d1b_nilCoord Q (d1b_conj G₀) ↦ d1b_cell G₀ (Y : MatV)) := by
      filter_upwards [(hγ.1.2.1 t ht).eventually (hrange G₀ hG₀), self_mem_nhdsWithin]
        with s hs hsI
      exact hs (hγ.1.1 s hsI)
    have hinj := (hemb (d1b_act g G₀) (hmem _ hG₀)).injective
    have hcoord : PeriodDomainGeometryDist_coord Q δ t =ᶠ[𝓝[Icc 0 1] t]
        L ∘ PeriodDomainGeometryDist_coord Q γ t := by
      filter_upwards [hev] with s hs
      exact PeriodDomainGeometryDist_coordAt_act Q hg hinj hs
    have hcoord_t := hcoord.self_of_nhdsWithin ht
    have hc := hγ.1.2.2 t ht
    refine ⟨?_, ?_, ?_⟩
    · -- near `t`, `δ` is the cell map at `g G₀` applied to `L` of the chart coordinates
      have hmemL (s : ℝ) : L (PeriodDomainGeometryDist_coord Q γ t s) ∈
          d1b_nilCoord Q (d1b_conj (d1b_act g G₀)) := by
        rw [PeriodDomainGeometryDist_conj_act Q hg]
        exact PeriodDomainGeometryDist_L_mem Q hg (d1b_chartInv Q G₀ (d1b_conj G₀) (γ s)).2
      set u : ℝ → d1b_nilCoord Q (d1b_conj (d1b_act g G₀)) := fun s ↦ ⟨_, hmemL s⟩
      have hu : ContinuousWithinAt u (Icc 0 1) t := by
        rw [IsInducing.subtypeVal.continuousWithinAt_iff]
        exact L.continuous.continuousAt.comp_continuousWithinAt hc.continuousWithinAt
      have hcomp := (hemb _ (hmem _ hG₀)).continuous.continuousAt.comp_continuousWithinAt hu
      refine hcomp.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hev] with s hs
        change d1b_act g (γ s) = d1b_cell (d1b_act g G₀) (L (PeriodDomainGeometryDist_coordAt Q G₀ (γ s)))
        rw [PeriodDomainGeometryDist_cell_L]
        exact congrArg (d1b_act g) (Function.invFun_eq hs).symm
      · change d1b_act g (γ t) = d1b_cell (d1b_act g G₀) (L (PeriodDomainGeometryDist_coordAt Q G₀ (γ t)))
        rw [PeriodDomainGeometryDist_cell_L]
        exact congrArg (d1b_act g) (Function.invFun_eq (hev.self_of_nhdsWithin ht)).symm
    · exact (Lr.contDiff.comp_contDiffWithinAt hc).congr_of_eventuallyEq hcoord hcoord_t
    · have hd : derivWithin (PeriodDomainGeometryDist_coord Q δ t) (Icc 0 1) t =
          L (derivWithin (PeriodDomainGeometryDist_coord Q γ t) (Icc 0 1) t) := by
        rw [hcoord.derivWithin_eq hcoord_t]
        exact (Lr.hasFDerivAt.comp_hasDerivWithinAt t
          (hc.differentiableWithinAt one_ne_zero).hasDerivWithinAt).derivWithin
          (uniqueDiffOn_Icc zero_lt_one t ht)
      unfold d1b_curveSpeed
      rw [show (fun s ↦ (d1b_chartInv Q (δ t) (d1b_conj (δ t)) (δ s)).1) =
        PeriodDomainGeometryDist_coord Q δ t from rfl, hd, PeriodDomainGeometryDist_endCoord_symm_L,
        hnorm _ hG₀]
      rfl
  have hadm : d1b_IsAdmissible n Q f δ :=
    ⟨fun t ht ↦ hmem _ (hγ.1.1 t ht), fun t ht ↦ (hloc t ht).1, fun t ht ↦ (hloc t ht).2.1⟩
  have h0 : δ 0 = d1b_act g G₁ := congrArg (d1b_act g) hγ.2.1
  have h1 : δ 1 = d1b_act g G₂ := congrArg (d1b_act g) hγ.2.2
  refine (iInf₂_le δ ⟨hadm, h0, h1⟩).trans (le_of_eq ?_)
  refine congrArg ENNReal.ofReal (intervalIntegral.integral_congr fun t ht ↦ ?_)
  rw [uIcc_of_le zero_le_one] at ht
  exact (hloc t ht).2.2

end HodgeLean.Foundations.Program
