module

public import HodgeLean.Foundations.Program.G34Native.Assembly.TwoChartTopFrame
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # FM-0, binders and transversality: two of Top's binders force an invertible head

Two lemmas, each for a single binder of `g34_actual_theoremA_of_premises` (`Assembly.Top`) at a
single point `u`. Write `g := printedUntwist 1 c u` (on `Block × Block`) and
`head(Z) := boundary_graphHead g Z`, the head block of `g` on the graph of `Z`.

* `hψ_compat_graph_false_of_head_singular`: if `head (period u)` is not a unit, the binder
  `hψ_compat_graph` is false at `u`, whatever `ψ u` is.
* `he_compat_chart_false_of_head_singular`: if `head (period u)` is not a unit, the binder
  `he_compat_chart` is false at `u`, whatever the linear equivalence `e u` is. The graph
  transition is not continuous at `period u` along the ray `t • period u`, so its `fderiv` there is
  `0`, which no linear equivalence of `Period` equals.

The generic steps: `graphHead_isUnit_of_graph_eq` (a graph carried onto a graph has a surjective,
hence invertible, head) and `shear_transition_not_continuousAt` (for a shear
`g (a, b) = (a - K b, b)` and a singular head at `X`, the transition `t ↦ g ⋆ (t • X)` is not
continuous at `t = 1`). `printedUntwist_shear` puts `g` in shear form: the printed logarithms are
`[[0, X_j], [0, 0]]`.

Falsifier for the shear step: `shear_head_zero_isUnit` (at `X = 0` the head is `1`, so the
singular-head hypothesis fails at `period u = 0`). -/

@[expose] public section

noncomputable section

open Filter Topology Set
open HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.G34TwoChartTopChecks

local notation "Base" => (Fin 17 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "Block" => (Fin 4 → ℂ)

/-! ### Generic graph-chart steps -/

section Generic

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q]

/-- If `g` carries the graph of `X` onto the graph of a linear map `Y`, the head of `g` at `X` is
invertible: every `p` is the head of the preimage of `(p, Y p)`.
Source: Griffiths–Harris, *Principles of Algebraic Geometry* (1978), ch. 1, §5 (graph charts of
the Grassmannian); citation not checked against the text. -/
theorem graphHead_isUnit_of_graph_eq (g : (P × Q) →L[ℂ] P × Q) (X : P →L[ℂ] Q)
    (Y : P →ₗ[ℂ] Q)
    (h : Y.graph = (X : P →ₗ[ℂ] Q).graph.map (g : (P × Q) →ₗ[ℂ] P × Q)) :
    IsUnit (boundary_graphHead g X) := by
  have hrange : LinearMap.range (boundary_graphHead g X).toLinearMap = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun p ↦ ?_
    have hp : (p, Y p) ∈ Y.graph := (LinearMap.mem_graph_iff Y (p, Y p)).2 rfl
    rw [h] at hp
    obtain ⟨⟨v, w⟩, hvw, hg⟩ := Submodule.mem_map.1 hp
    rw [LinearMap.mem_graph_iff] at hvw
    refine ⟨v, ?_⟩
    have hfst := congrArg Prod.fst hg
    change (g (v, X v)).1 = p
    rw [← show w = X v from hvw]
    exact hfst
  exact ((LinearMap.isUnit_iff_range_eq_top _).mpr hrange).map
    (Module.End.toContinuousLinearMap P)

/-- For a shear `g (a, b) = (a - K b, b)`, the head at `X` is `1 - K X`.
Source: `boundary_graphHead`. -/
theorem graphHead_shear (g : (P × Q) →L[ℂ] P × Q) (K : Q →L[ℂ] P)
    (hg : ∀ a b, g (a, b) = (a - K b, b)) (X : P →L[ℂ] Q) :
    boundary_graphHead g X = 1 - K.comp X := by
  ext v
  change (g (v, X v)).1 = v - K (X v)
  rw [hg]

/-- For a shear, the transition at `X` sends `head v` to `X v` when the head is invertible.
Source: `boundary_graphTransition`, `Ring.inverse_mul_cancel`. -/
theorem graphTransition_shear_apply (g : (P × Q) →L[ℂ] P × Q) (K : Q →L[ℂ] P)
    (hg : ∀ a b, g (a, b) = (a - K b, b)) (X : P →L[ℂ] Q)
    (h : IsUnit (boundary_graphHead g X)) (v : P) :
    boundary_graphTransition g X (boundary_graphHead g X v) = X v := by
  have hi : Ring.inverse (boundary_graphHead g X) (boundary_graphHead g X v) = v := by
    have := congrArg (fun f : P →L[ℂ] P ↦ f v) (Ring.inverse_mul_cancel _ h)
    simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] using this
  change (g (Ring.inverse (boundary_graphHead g X) (boundary_graphHead g X v),
    X (Ring.inverse (boundary_graphHead g X) (boundary_graphHead g X v)))).2 = X v
  rw [hi, hg]

/-- For any endomorphism `A` of a finite-dimensional space, `1 - t • A` is invertible for every
`t ≠ 1` near `1`: the bad `t` are inverses of eigenvalues, a finite set.
Source: `Module.End.finite_hasEigenvalue`. -/
theorem eventually_isUnit_one_sub_smul (A : P →L[ℂ] P) :
    ∀ᶠ t in 𝓝[≠] (1 : ℂ), IsUnit (1 - t • A) := by
  set S : Set ℂ := {t | ¬ IsUnit (1 - t • A)} \ {1} with hS
  have hfin : S.Finite := by
    refine ((Module.End.finite_hasEigenvalue (A : P →ₗ[ℂ] P)).image (fun μ ↦ μ⁻¹)).subset ?_
    rintro t ⟨ht, -⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact ht (by simp)
    have hker : LinearMap.ker ((1 - t • A : P →L[ℂ] P) : P →ₗ[ℂ] P) ≠ ⊥ := by
      intro hker
      exact ht (((LinearMap.isUnit_iff_ker_eq_bot _).2 hker).map
        (Module.End.toContinuousLinearMap P))
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hker
    have hw' : w - t • A w = 0 := by simpa using hw
    have hAw : (A : P →ₗ[ℂ] P) w = t⁻¹ • w := by
      have : t • A w = w := (sub_eq_zero.1 hw').symm
      rw [ContinuousLinearMap.coe_coe]
      conv_rhs => rw [← this]
      rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
    refine ⟨t⁻¹, Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hAw, hw0⟩), inv_inv t⟩
  have hopen : Sᶜ ∈ 𝓝 (1 : ℂ) :=
    hfin.isClosed.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl)
  filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with t h1 h2
  by_contra hu
  exact h1 ⟨hu, h2⟩

/-- **Generic transversality step.** For a shear `g (a, b) = (a - K b, b)` whose head at `X` is not
invertible, the transition `t ↦ boundary_graphTransition g (t • X)` is not continuous at `t = 1`:
with `v ≠ 0` in the kernel of the head, `(1 - t) • (g ⋆ (t • X)) v = t • X v` for `t ≠ 1` near `1`,
so the left side tends both to `0` and to `X v ≠ 0`.
Source: Griffiths–Harris (1978), ch. 1, §5; citation not checked against the text. -/
theorem shear_transition_not_continuousAt (g : (P × Q) →L[ℂ] P × Q) (K : Q →L[ℂ] P)
    (hg : ∀ a b, g (a, b) = (a - K b, b)) (X : P →L[ℂ] Q)
    (hsing : ¬ IsUnit (boundary_graphHead g X)) :
    ¬ ContinuousAt (fun t : ℂ ↦ boundary_graphTransition g (t • X)) 1 := by
  intro hcont
  rw [graphHead_shear g K hg] at hsing
  obtain ⟨v, hv, hv0⟩ : ∃ v : P, K (X v) = v ∧ v ≠ 0 := by
    have hker : LinearMap.ker ((1 - K.comp X : P →L[ℂ] P) : P →ₗ[ℂ] P) ≠ ⊥ := by
      intro hker
      exact hsing (((LinearMap.isUnit_iff_ker_eq_bot _).2 hker).map
        (Module.End.toContinuousLinearMap P))
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hker
    have hv' : v - K (X v) = 0 := by simpa using hv
    exact ⟨v, (sub_eq_zero.1 hv').symm, hv0⟩
  have hXv : X v ≠ 0 := by
    intro h
    apply hv0
    rw [← hv, h, map_zero]
  have hev : ∀ᶠ t in 𝓝[≠] (1 : ℂ),
      (1 - t) • boundary_graphTransition g (t • X) v = t • X v := by
    filter_upwards [eventually_isUnit_one_sub_smul (K.comp X)] with t ht
    have hKX : K.comp (t • X) = t • K.comp X := by
      ext w
      simp
    have hunit : IsUnit (boundary_graphHead g (t • X)) := by
      rw [graphHead_shear g K hg, hKX]
      exact ht
    have hhead : boundary_graphHead g (t • X) v = (1 - t) • v := by
      rw [graphHead_shear g K hg, hKX]
      simp [hv, sub_smul]
    have := graphTransition_shear_apply g K hg (t • X) hunit v
    rw [hhead, map_smul] at this
    simpa using this
  have h1 : Tendsto (fun t : ℂ ↦ boundary_graphTransition g (t • X) v) (𝓝[≠] (1 : ℂ))
      (𝓝 (boundary_graphTransition g ((1 : ℂ) • X) v)) :=
    ((ContinuousLinearMap.apply ℂ Q v).continuous.tendsto _).comp
      (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have h2 : Tendsto (fun t : ℂ ↦ 1 - t) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have : Tendsto (fun t : ℂ ↦ 1 - t) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto (fun t : ℂ ↦ (1 - t) • boundary_graphTransition g (t • X) v)
      (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    simpa using h2.smul h1
  have hlimX : Tendsto (fun t : ℂ ↦ (1 - t) • boundary_graphTransition g (t • X) v)
      (𝓝[≠] (1 : ℂ)) (𝓝 (X v)) := by
    have : Tendsto (fun t : ℂ ↦ t • X v) (𝓝 (1 : ℂ)) (𝓝 ((1 : ℂ) • X v)) :=
      (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at this
    exact (this.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun t ht ↦ ht.symm)
  exact hXv (tendsto_nhds_unique hlimX hlim0)

/-- Falsifier side: at `X = 0` a shear has head `1`, a unit.
Source: `graphHead_shear`. -/
theorem shear_head_zero_isUnit (g : (P × Q) →L[ℂ] P × Q) (K : Q →L[ℂ] P)
    (hg : ∀ a b, g (a, b) = (a - K b, b)) :
    IsUnit (boundary_graphHead g 0) := by
  rw [graphHead_shear g K hg, ContinuousLinearMap.comp_zero, sub_zero]
  exact isUnit_one

end Generic

/-! ### The printed untwist is a shear -/

/-- The printed logarithms vanish on the first block of columns.
Source: `g34b_Mlog`, `g34b_N` (`[[0, X_j], [0, 0]]`). -/
theorem mlog_apply_inl (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (j : Fin 17) (i : Fin 4 ⊕ Fin 4) (k : Fin 4) :
    g34b_Mlog ι ε c j i (Sum.inl k) = 0 := by
  cases i <;> simp [g34b_Mlog, g34b_N]

/-- The printed logarithms vanish on the second block of rows.
Source: `g34b_Mlog`, `g34b_N`. -/
theorem mlog_apply_inr (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (j : Fin 17) (i : Fin 4) (k : Fin 4 ⊕ Fin 4) :
    g34b_Mlog ι ε c j (Sum.inr i) k = 0 := by
  cases k <;> simp [g34b_Mlog, g34b_N]

/-- The shear coefficient of the printed untwist: `K b := -(printedUntwist (0, b)).1`.
Source: `MarkedFullSlitMarking.printedUntwist`. -/
def untwistShear (ε : ℤ) (c : Fin 17 → ℕ) (t : Base) : Block →L[ℂ] Block :=
  -((ContinuousLinearMap.fst ℂ Block Block).comp
    ((LinearMap.toContinuousLinearMap (MarkedFullSlitMarking.printedUntwist ε c t)).comp
      (ContinuousLinearMap.inr ℂ Block Block)))

set_option maxHeartbeats 400000 in
/-- The printed untwist fixes the first block: `printedUntwist (a, 0) = (a, 0)`.
Source: `MarkedFullSlitMarking.printedUntwist`, `marked_limit_untwist`, `mlog_apply_inl`. -/
theorem printedUntwist_inl (ε : ℤ) (c : Fin 17 → ℕ) (t : Base) (a : Block) :
    MarkedFullSlitMarking.printedUntwist ε c t (a, 0) = (a, 0) := by
  have hS : ∀ (i : Fin 4 ⊕ Fin 4) (k : Fin 4),
      (∑ j, (Complex.log (t j) / (2 * Real.pi * Complex.I)) • g34b_Mlog hp_embed ε c j) i
        (Sum.inl k) = 0 := by
    intro i k
    simp [Matrix.sum_apply, mlog_apply_inl]
  simp only [MarkedFullSlitMarking.printedUntwist, marked_limit_untwist,
    G34TwoChartTop.marked_root_limit_chart_true, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.sub_apply, LinearMap.id_apply, Matrix.toLin'_apply]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hS, mlog_apply_inl, mlog_apply_inr]

set_option maxHeartbeats 400000 in
/-- The printed untwist keeps the second coordinate: `(printedUntwist (0, b)).2 = b`.
Source: `MarkedFullSlitMarking.printedUntwist`, `marked_limit_untwist`, `mlog_apply_inr`. -/
theorem printedUntwist_inr_snd (ε : ℤ) (c : Fin 17 → ℕ) (t : Base) (b : Block) :
    (MarkedFullSlitMarking.printedUntwist ε c t (0, b)).2 = b := by
  have hS : ∀ (i : Fin 4) (k : Fin 4 ⊕ Fin 4),
      (∑ j, (Complex.log (t j) / (2 * Real.pi * Complex.I)) • g34b_Mlog hp_embed ε c j)
        (Sum.inr i) k = 0 := by
    intro i k
    simp [Matrix.sum_apply, mlog_apply_inr]
  simp only [MarkedFullSlitMarking.printedUntwist, marked_limit_untwist,
    G34TwoChartTop.marked_root_limit_chart_true, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.sub_apply, LinearMap.id_apply, Matrix.toLin'_apply]
  funext i
  simp [Matrix.mulVec, dotProduct, hS, mlog_apply_inr]

/-- **The printed untwist is a shear**: `printedUntwist (a, b) = (a - K b, b)`.
Source: `printedUntwist_inl`, `printedUntwist_inr_snd`. -/
theorem printedUntwist_shear (ε : ℤ) (c : Fin 17 → ℕ) (t : Base) (a b : Block) :
    LinearMap.toContinuousLinearMap (MarkedFullSlitMarking.printedUntwist ε c t) (a, b) =
      (a - untwistShear ε c t b, b) := by
  have hsplit : ((a, b) : Block × Block) = (a, 0) + (0, b) := by simp
  change MarkedFullSlitMarking.printedUntwist ε c t (a, b) =
    (a - -(MarkedFullSlitMarking.printedUntwist ε c t (0, b)).1, b)
  rw [hsplit, map_add, printedUntwist_inl]
  refine Prod.ext ?_ ?_
  · simp
  · simp [printedUntwist_inr_snd]

/-! ### The graph coordinate as a continuous linear map -/

/-- `z ↦ toLin' (wtr_toMat 4 z)`, as a continuous linear map `Period →L Block →L Block`.
Source: `wtr_toMat`, `Matrix.toLin'`. -/
def periodCLM : Period →L[ℂ] (Block →L[ℂ] Block) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ LinearMap.toContinuousLinearMap (Matrix.toLin' (wtr_toMat 4 z))
      map_add' := fun z w ↦ by
        have h : wtr_toMat 4 (z + w) = wtr_toMat 4 z + wtr_toMat 4 w := by
          ext i j
          rfl
        rw [h, map_add, map_add]
      map_smul' := fun a z ↦ by
        have h : wtr_toMat 4 (a • z) = a • wtr_toMat 4 z := by
          ext i j
          rfl
        rw [h, map_smul, map_smul]
        rfl }

/-- Source: `periodCLM`. -/
theorem periodCLM_apply (z : Period) :
    periodCLM z = LinearMap.toContinuousLinearMap (Matrix.toLin' (wtr_toMat 4 z)) := rfl

/-- `periodCLM` inverts Top's flattening of a block map (the `flattenGraph` macro of `Assembly.Top`).
Source: `wtr_toMat`, `Matrix.toLin'_toMatrix'`. -/
theorem periodCLM_flatten (T : Block →L[ℂ] Block) :
    periodCLM (fun i : Fin (4 ^ 2) ↦
      let ij := finProdFinEquiv.symm (Fin.cast (sq 4) i)
      LinearMap.toMatrix' T.toLinearMap ij.1 ij.2) = T := by
  have hm : wtr_toMat 4 (fun i : Fin (4 ^ 2) ↦
      let ij := finProdFinEquiv.symm (Fin.cast (sq 4) i)
      LinearMap.toMatrix' T.toLinearMap ij.1 ij.2) = LinearMap.toMatrix' T.toLinearMap := by
    ext i j
    simp [wtr_toMat]
  ext1 v
  rw [periodCLM_apply, hm, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_toMatrix']
  rfl

/-! ### The two binders at a single `u` -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The range of the untwisted frame is the printed untwist of the graph of `period u` (any `c`).
Source: `G34RetainedPeriodPin.frame`, `boundary_graphInclusion`, `LinearMap.graph_eq_range_prod`. -/
theorem frame_range_eq_printedUntwist (period : Base → Period) (c : Fin 17 → ℕ) (u : Base) :
    LinearMap.range (G34RetainedPeriodPin.frame period 1 c u).toLinearMap =
      (Matrix.toLin' (wtr_toMat 4 (period u))).graph.map
        (MarkedFullSlitMarking.printedUntwist 1 c u) := by
  rw [LinearMap.graph_eq_range_prod, ← LinearMap.range_comp]
  rfl

/-- **Transversality from `hψ_compat_graph`** (single binder, single `u`). Binder text in
`g34_actual_theoremA_of_premises`:
`hψ_compat_graph : ∀ u ∈ SlitPatch ∩ (germ : Set Base), (Matrix.toLin' (wtr_toMat 4 (ψ u))).graph =
LinearMap.range (G34RetainedPeriodPin.frame period 1 SlitPowers u).toLinearMap`.
If the head of `printedUntwist 1 c u` at `period u` is singular, this equation fails at `u` for
every value `ψ u`.
Source: `frame_range_eq_printedUntwist`, `graphHead_isUnit_of_graph_eq`. -/
theorem hψ_compat_graph_false_of_head_singular (period ψ : Base → Period) (c : Fin 17 → ℕ)
    (u : Base)
    (hsing : ¬ IsUnit (boundary_graphHead
      (LinearMap.toContinuousLinearMap (MarkedFullSlitMarking.printedUntwist 1 c u))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (wtr_toMat 4 (period u)))))) :
    ¬ ((Matrix.toLin' (wtr_toMat 4 (ψ u))).graph =
      LinearMap.range (G34RetainedPeriodPin.frame period 1 c u).toLinearMap) := by
  intro h
  rw [frame_range_eq_printedUntwist] at h
  exact hsing (graphHead_isUnit_of_graph_eq _ _ _ h)

set_option maxHeartbeats 400000 in
/-- **Transversality from `he_compat_chart`** (single binder, single `u`). Binder text in
`g34_actual_theoremA_of_premises`:
`he_compat_chart : ∀ u ∈ SlitPatch ∩ (germ : Set Base), ∀ x,
e u x = fderiv ℂ (retainedGraphTransition u) (period u) x`, where `retainedGraphTransition u` is
`fun z ↦ flattenGraph (boundary_graphTransition (printedUntwist 1 SlitPowers u).toContinuousLinearMap
(Matrix.toLin' (wtr_toMat 4 z)).toContinuousLinearMap)` (expanded below).
If the head of `printedUntwist 1 c u` at `period u` is singular, the transition is not
differentiable at `period u`, so its `fderiv` is `0`, and the equation fails for every linear
equivalence `e u`.
Source: `shear_transition_not_continuousAt`, `printedUntwist_shear`, `periodCLM_flatten`. -/
theorem he_compat_chart_false_of_head_singular (period : Base → Period) (c : Fin 17 → ℕ)
    (u : Base) (e : Period ≃ₗ[ℂ] Period)
    (hsing : ¬ IsUnit (boundary_graphHead
      (LinearMap.toContinuousLinearMap (MarkedFullSlitMarking.printedUntwist 1 c u))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (wtr_toMat 4 (period u)))))) :
    ¬ ∀ x, e x = fderiv ℂ (fun z : Period ↦ fun i : Fin (4 ^ 2) ↦
        let ij := finProdFinEquiv.symm (Fin.cast (sq 4) i)
        (LinearMap.toMatrix' (boundary_graphTransition
          (LinearMap.toContinuousLinearMap (MarkedFullSlitMarking.printedUntwist 1 c u))
          (LinearMap.toContinuousLinearMap (Matrix.toLin' (wtr_toMat 4 z)))).toLinearMap)
          ij.1 ij.2) (period u) x := by
  intro h
  set g := LinearMap.toContinuousLinearMap (MarkedFullSlitMarking.printedUntwist 1 c u)
  set R : Period → Period := fun z i ↦
    let ij := finProdFinEquiv.symm (Fin.cast (sq 4) i)
    (LinearMap.toMatrix' (boundary_graphTransition g
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (wtr_toMat 4 z)))).toLinearMap) ij.1 ij.2
    with hR
  have hnd : ¬ DifferentiableAt ℂ R (period u) := by
    intro hd
    apply shear_transition_not_continuousAt g (untwistShear 1 c u) (printedUntwist_shear 1 c u)
      _ hsing
    have hc : ContinuousAt (fun t : ℂ ↦ periodCLM (R (t • period u))) 1 :=
      periodCLM.continuous.continuousAt.comp
        (ContinuousAt.comp_of_eq hd.continuousAt
          (continuous_id.smul continuous_const).continuousAt (one_smul _ _))
    convert hc using 1
    funext t
    rw [hR]
    dsimp only
    rw [periodCLM_flatten, ← periodCLM_apply (t • period u), map_smul, periodCLM_apply]
  have h0 : ∀ x, e x = 0 := fun x ↦ by
    rw [h x, fderiv_zero_of_not_differentiableAt hnd, ContinuousLinearMap.zero_apply]
  have hx : (Pi.single 0 1 : Period) ≠ 0 := by
    intro h1
    have := congrFun h1 0
    simp at this
  exact hx (e.injective (by rw [h0, map_zero]))

#print axioms graphHead_isUnit_of_graph_eq
#print axioms shear_transition_not_continuousAt
#print axioms shear_head_zero_isUnit
#print axioms printedUntwist_shear
#print axioms periodCLM_flatten
#print axioms hψ_compat_graph_false_of_head_singular
#print axioms he_compat_chart_false_of_head_singular

end HodgeLean.Foundations.Program.G34Native.G34TwoChartTopChecks
