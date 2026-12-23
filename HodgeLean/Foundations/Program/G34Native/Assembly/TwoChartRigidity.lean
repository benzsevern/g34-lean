module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Instances.Matrix

/-! # Two graph charts for one period function

The G34 assembly (`Assembly.Top`) reads one function `period` in two coordinate charts on the period
domain: the model chart of `RespectsFiltration` (the plane is the graph of `period t` over a
definite block of the model form) and the frame chart of `hperiod_compat_vhs` (the plane is the
graph of `period t` over `leftEmbed (Block₁)`, an isotropic block). This file holds the parts of the
comparison that do not depend on the assembly's types.

* `graph_chart_rigid`: a block map `g = [[a, b], [c, d]]` of `ℂⁿ × ℂⁿ` that carries the
  graph of `Z` into itself for every `Z` in a nonempty open set of matrices has `b = 0`, `c = 0`
  and `a = d = μ • 1`. The proof reads the inclusion as `c + d Z = Z a + Z b Z` and compares the
  constant, linear and quadratic terms along the lines `Z₀ ± s E`.
* (generic form) `no_scaled_isometry_isotropic_block`: a block map with `c = 0` cannot
  carry a form whose base block is `κ • 1`, `κ ≠ 0`, into a form whose base block is `0`. The
  Appendix A instance (`cellsForm`, `diagForm`) is in `TwoChartRigidityChecks`.
* (chart-free core) `two_chart_inconsistent` and `top_phi_binders_inconsistent_core`: an
  analytic `P` on an open set, of full rank at one point, whose graph at every point is carried
  into itself by one member of a countable family of block maps, none of them block-scalar, does
  not exist. The proof: the set where the derivative is onto is open (determinant of the
  derivative composed with a fixed right inverse), Baire on it gives one family member on an open
  set, the open mapping of a submersion moves this to an open set of matrices, and FM-0.1 makes
  that member block-scalar.

The instantiation of the core at Top's binders (the countable family is the rational
isomorphisms `f_t`, composed with the fixed charts) is not made here.
-/

@[expose] public section

noncomputable section

open Matrix Filter Topology Set
open scoped Matrix

namespace HodgeLean.Foundations.Program.G34Native.G34TwoChart

variable {n : ℕ}

/-- The block map `(x, y) ↦ (a x + b y, c x + d y)` of `ℂⁿ × ℂⁿ`. Source: the linear-fractional
action on graphs. -/
def blockAct (a b c d : Matrix (Fin n) (Fin n) ℂ) :
    ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)) :=
  ((Matrix.toLin' a).coprod (Matrix.toLin' b)).prod ((Matrix.toLin' c).coprod (Matrix.toLin' d))

theorem blockAct_apply (a b c d : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    blockAct a b c d (x, y) = (a *ᵥ x + b *ᵥ y, c *ᵥ x + d *ᵥ y) := by
  simp [blockAct, Matrix.toLin'_apply]

set_option maxHeartbeats 400000 in
/-- If the block map carries the graph of `Z` into itself, then `c + d Z = Z a + Z b Z`. -/
theorem rel_of_graph_map_le {a b c d Z : Matrix (Fin n) (Fin n) ℂ}
    (h : (Matrix.toLin' Z).graph.map (blockAct a b c d) ≤ (Matrix.toLin' Z).graph) :
    c + d * Z = Z * a + Z * b * Z := by
  have hx : ∀ x : Fin n → ℂ, (c + d * Z) *ᵥ x = (Z * a + Z * b * Z) *ᵥ x := by
    intro x
    have hmem : (x, Matrix.toLin' Z x) ∈ (Matrix.toLin' Z).graph :=
      (LinearMap.mem_graph_iff _ _).2 rfl
    have hm := h (Submodule.mem_map_of_mem hmem)
    rw [LinearMap.mem_graph_iff, blockAct_apply] at hm
    simp only [Matrix.toLin'_apply] at hm
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    rw [hm, Matrix.mulVec_add]
  exact Matrix.toLin'.injective (LinearMap.ext fun x ↦ by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]; exact hx x)

set_option maxHeartbeats 400000 in
/-- Expansion of the defect `c + d Z - Z a - Z b Z` along the line `Z₀ + t E`.
Source: direct computation. -/
theorem defect_line (a b c d Z₀ E : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    c + d * (Z₀ + t • E) - (Z₀ + t • E) * a - (Z₀ + t • E) * b * (Z₀ + t • E) =
      (c + d * Z₀ - Z₀ * a - Z₀ * b * Z₀) +
        t • (d * E - E * a - Z₀ * b * E - E * b * Z₀) - (t * t) • (E * b * E) := by
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
  module

set_option maxHeartbeats 400000 in
/-- If `c + d Z = Z a + Z b Z` near `Z₀`, then for every `E` the quadratic coefficient `E b E`
and the linear coefficient `d E - E a - Z₀ b E - E b Z₀` vanish.
Source: `defect_line`, with `t = ± s`, `s ≠ 0` small. -/
theorem coeffs_of_eventually_rel {a b c d Z₀ : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ᶠ Z in 𝓝 Z₀, c + d * Z = Z * a + Z * b * Z) (E : Matrix (Fin n) (Fin n) ℂ) :
    E * b * E = 0 ∧ d * E - E * a - Z₀ * b * E - E * b * Z₀ = 0 := by
  have hp : Tendsto (fun s : ℂ ↦ Z₀ + s • E) (𝓝 0) (𝓝 Z₀) := by
    have hc : Continuous fun s : ℂ ↦ Z₀ + s • E := by fun_prop
    simpa using hc.tendsto 0
  have hm : Tendsto (fun s : ℂ ↦ Z₀ + (-s) • E) (𝓝 0) (𝓝 Z₀) := by
    have hc : Continuous fun s : ℂ ↦ Z₀ + (-s) • E := by fun_prop
    simpa using hc.tendsto 0
  have h2 := (hp.eventually h).and (hm.eventually h)
  obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ :=
    ((h2.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
  have hs0' : s ≠ 0 := hs0
  have h0 := h.self_of_nhds
  have z0 : c + d * Z₀ - Z₀ * a - Z₀ * b * Z₀ = 0 := by rw [h0]; abel
  have z1 : c + d * (Z₀ + s • E) - (Z₀ + s • E) * a - (Z₀ + s • E) * b * (Z₀ + s • E) = 0 := by
    rw [hs1]; abel
  have z2 : c + d * (Z₀ + (-s) • E) - (Z₀ + (-s) • E) * a -
      (Z₀ + (-s) • E) * b * (Z₀ + (-s) • E) = 0 := by
    rw [hs2]; abel
  have e1 := (defect_line a b c d Z₀ E s).symm.trans z1
  have e2 := (defect_line a b c d Z₀ E (-s)).symm.trans z2
  rw [z0, zero_add] at e1 e2
  set L := d * E - E * a - Z₀ * b * E - E * b * Z₀
  set Q := E * b * E
  have hQ : (2 * (s * s)) • Q = 0 := by
    calc (2 * (s * s)) • Q = -((s • L - (s * s) • Q) + ((-s) • L - (-s * -s) • Q)) := by module
      _ = 0 := by rw [e1, e2]; simp
  have hL : (2 * s) • L = 0 := by
    calc (2 * s) • L = (s • L - (s * s) • Q) - ((-s) • L - (-s * -s) • Q) := by module
      _ = 0 := by rw [e1, e2]; simp
  refine ⟨?_, ?_⟩
  · rcases smul_eq_zero.1 hQ with h' | h'
    · exact absurd h' (mul_ne_zero two_ne_zero (mul_ne_zero hs0' hs0'))
    · exact h'
  · rcases smul_eq_zero.1 hL with h' | h'
    · exact absurd h' (mul_ne_zero two_ne_zero hs0')
    · exact h'

set_option maxHeartbeats 400000 in
/-- If `c + d Z = Z a + Z b Z` for all `Z` near `Z₀`, then `b = 0`, `c = 0` and `a = d = μ • 1`.
Source: `coeffs_of_eventually_rel` at matrix units. -/
theorem rigid_of_eventually_rel {a b c d Z₀ : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ᶠ Z in 𝓝 Z₀, c + d * Z = Z * a + Z * b * Z) :
    b = 0 ∧ c = 0 ∧ ∃ μ : ℂ, a = μ • 1 ∧ d = μ • 1 := by
  have hb : b = 0 := by
    ext i j
    have hq := (coeffs_of_eventually_rel h (Matrix.single j i 1)).1
    rw [Matrix.single_mul_mul_single] at hq
    have := congrFun₂ hq j i
    simpa using this
  subst hb
  have hL : ∀ i j, d * Matrix.single i j 1 = Matrix.single i j 1 * a := by
    intro i j
    have hl := (coeffs_of_eventually_rel h (Matrix.single i j 1)).2
    simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero] at hl
    exact sub_eq_zero.1 hl
  -- entries of `d E = E a` at `E = single i j 1`
  have hd_off : ∀ k i, k ≠ i → d k i = 0 := by
    intro k i hki
    have := congrFun₂ (hL i i) k i
    rw [Matrix.mul_single_apply_same, Matrix.single_mul_apply_of_ne _ _ _ _ _ hki] at this
    simpa using this
  have ha_off : ∀ j l, l ≠ j → a j l = 0 := by
    intro j l hlj
    have := congrFun₂ (hL j j) j l
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hlj, Matrix.single_mul_apply_same] at this
    simpa using this.symm
  have hdiag : ∀ i j, d i i = a j j := by
    intro i j
    have := congrFun₂ (hL i j) i j
    rw [Matrix.mul_single_apply_same, Matrix.single_mul_apply_same] at this
    simpa using this
  have hscal : ∃ μ : ℂ, a = μ • 1 ∧ d = μ • 1 := by
    rcases isEmpty_or_nonempty (Fin n) with hE | ⟨⟨i₀⟩⟩
    · exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · refine ⟨a i₀ i₀, ?_, ?_⟩
      · ext j l
        by_cases hjl : j = l
        · subst hjl
          simp [← hdiag i₀ j, hdiag i₀ i₀]
        · simp [Matrix.one_apply, hjl, ha_off j l (Ne.symm hjl)]
      · ext k l
        by_cases hkl : k = l
        · subst hkl
          simp [hdiag k i₀]
        · simp [Matrix.one_apply, hkl, hd_off k l hkl]
  obtain ⟨μ, ha, hd⟩ := hscal
  refine ⟨rfl, ?_, μ, ha, hd⟩
  have h0 := h.self_of_nhds
  rw [ha, hd] at h0
  simpa using h0

set_option maxHeartbeats 400000 in
/-- **FM-0.1 `graph_chart_rigid`.** A block map `[[a, b], [c, d]]` of `ℂⁿ × ℂⁿ` that carries the
graph of `Z` into itself for every `Z` in a nonempty open set of `n × n` matrices has `b = 0`,
`c = 0` and `a = d = μ • 1`. Source: the linear-fractional action `Z ↦ (c + d Z)(a + b Z)⁻¹` on
graphs. -/
theorem graph_chart_rigid {a b c d : Matrix (Fin n) (Fin n) ℂ}
    (U : Set (Matrix (Fin n) (Fin n) ℂ)) (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ Z ∈ U, (Matrix.toLin' Z).graph.map (blockAct a b c d) ≤ (Matrix.toLin' Z).graph) :
    b = 0 ∧ c = 0 ∧ ∃ μ : ℂ, a = μ • 1 ∧ d = μ • 1 := by
  obtain ⟨Z₀, hZ₀⟩ := hne
  exact rigid_of_eventually_rel
    (Filter.mem_of_superset (hU.mem_nhds hZ₀) fun Z hZ ↦ rel_of_graph_map_le (h Z hZ))

set_option maxHeartbeats 400000 in
/-- **FM-0.2, generic form.** A block map `g = [[A, B], [0, D]]` (it carries the base block into the
base block) cannot be a scaled isometry from a form whose base block is `κ • 1` to a form `H` whose
base block is `0`, unless `κ = 0`. Source: `cellsBlock₁_isotropic` against the definite model block.
-/
theorem no_scaled_isometry_isotropic_block {A B C D : Matrix (Fin n) (Fin n) ℂ}
    (H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (κ : ℂ) (hn : 0 < n)
    (hH : H.toBlocks₁₁ = 0)
    (hiso : ((fromBlocks A B C D)ᴴ * H * fromBlocks A B C D).toBlocks₁₁ = κ • 1)
    (hC : C = 0) : κ = 0 := by
  subst hC
  rw [← fromBlocks_toBlocks H, hH, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply, toBlocks_fromBlocks₁₁] at hiso
  simp only [conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hiso
  have := congrFun₂ hiso ⟨0, hn⟩ ⟨0, hn⟩
  simpa using this.symm

set_option maxHeartbeats 400000 in
/-- If the block map carries the graph of `W` into the graph of `Z`, then `c + d W = Z a + Z b W`.
-/
theorem rel_of_graph_map_le_graph {a b c d W Z : Matrix (Fin n) (Fin n) ℂ}
    (h : (Matrix.toLin' W).graph.map (blockAct a b c d) ≤ (Matrix.toLin' Z).graph) :
    c + d * W = Z * a + Z * b * W := by
  have hx : ∀ x : Fin n → ℂ, (c + d * W) *ᵥ x = (Z * a + Z * b * W) *ᵥ x := by
    intro x
    have hmem : (x, Matrix.toLin' W x) ∈ (Matrix.toLin' W).graph :=
      (LinearMap.mem_graph_iff _ _).2 rfl
    have hm := h (Submodule.mem_map_of_mem hmem)
    rw [LinearMap.mem_graph_iff, blockAct_apply] at hm
    simp only [Matrix.toLin'_apply] at hm
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    rw [hm, Matrix.mulVec_add]
  exact Matrix.toLin'.injective (LinearMap.ext fun x ↦ by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]; exact hx x)

set_option maxHeartbeats 400000 in
/-- Expansion of the transposed defect `c + d Zᵀ - Z a - Z b Zᵀ` along the line `Z₀ + t E`.
Source: direct computation. -/
theorem defect_line_transpose (a b c d Z₀ E : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    c + d * (Z₀ + t • E)ᵀ - (Z₀ + t • E) * a - (Z₀ + t • E) * b * (Z₀ + t • E)ᵀ =
      (c + d * Z₀ᵀ - Z₀ * a - Z₀ * b * Z₀ᵀ) +
        t • (d * Eᵀ - E * a - Z₀ * b * Eᵀ - E * b * Z₀ᵀ) - (t * t) • (E * b * Eᵀ) := by
  simp only [transpose_add, transpose_smul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_smul]
  module

set_option maxHeartbeats 400000 in
/-- Transposed form of `coeffs_of_eventually_rel`.
Source: `defect_line_transpose`, with `t = ± s`, `s ≠ 0` small. -/
theorem coeffs_of_eventually_rel_transpose {a b c d Z₀ : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ᶠ Z in 𝓝 Z₀, c + d * Zᵀ = Z * a + Z * b * Zᵀ) (E : Matrix (Fin n) (Fin n) ℂ) :
    E * b * Eᵀ = 0 ∧ d * Eᵀ - E * a - Z₀ * b * Eᵀ - E * b * Z₀ᵀ = 0 := by
  have hp : Tendsto (fun s : ℂ ↦ Z₀ + s • E) (𝓝 0) (𝓝 Z₀) := by
    have hc : Continuous fun s : ℂ ↦ Z₀ + s • E := by fun_prop
    simpa using hc.tendsto 0
  have hm : Tendsto (fun s : ℂ ↦ Z₀ + (-s) • E) (𝓝 0) (𝓝 Z₀) := by
    have hc : Continuous fun s : ℂ ↦ Z₀ + (-s) • E := by fun_prop
    simpa using hc.tendsto 0
  have h2 := (hp.eventually h).and (hm.eventually h)
  obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ :=
    ((h2.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
  have hs0' : s ≠ 0 := hs0
  have h0 := h.self_of_nhds
  have z0 : c + d * Z₀ᵀ - Z₀ * a - Z₀ * b * Z₀ᵀ = 0 := by rw [h0]; abel
  have z1 : c + d * (Z₀ + s • E)ᵀ - (Z₀ + s • E) * a - (Z₀ + s • E) * b * (Z₀ + s • E)ᵀ = 0 := by
    rw [hs1]; abel
  have z2 : c + d * (Z₀ + (-s) • E)ᵀ - (Z₀ + (-s) • E) * a -
      (Z₀ + (-s) • E) * b * (Z₀ + (-s) • E)ᵀ = 0 := by
    rw [hs2]; abel
  have e1 := (defect_line_transpose a b c d Z₀ E s).symm.trans z1
  have e2 := (defect_line_transpose a b c d Z₀ E (-s)).symm.trans z2
  rw [z0, zero_add] at e1 e2
  set L := d * Eᵀ - E * a - Z₀ * b * Eᵀ - E * b * Z₀ᵀ
  set Q := E * b * Eᵀ
  have hQ : (2 * (s * s)) • Q = 0 := by
    calc (2 * (s * s)) • Q = -((s • L - (s * s) • Q) + ((-s) • L - (-s * -s) • Q)) := by module
      _ = 0 := by rw [e1, e2]; simp
  have hL : (2 * s) • L = 0 := by
    calc (2 * s) • L = (s • L - (s * s) • Q) - ((-s) • L - (-s * -s) • Q) := by module
      _ = 0 := by rw [e1, e2]; simp
  refine ⟨?_, ?_⟩
  · rcases smul_eq_zero.1 hQ with h' | h'
    · exact absurd h' (mul_ne_zero two_ne_zero (mul_ne_zero hs0' hs0'))
    · exact h'
  · rcases smul_eq_zero.1 hL with h' | h'
    · exact absurd h' (mul_ne_zero two_ne_zero hs0')
    · exact h'

set_option maxHeartbeats 400000 in
/-- **FM-0.1, transposed form.** For `n ≥ 2`, if `c + d Zᵀ = Z a + Z b Zᵀ` for all `Z` near `Z₀`
(the block map carries the graph of `Zᵀ` into the graph of `Z`), then `a = b = c = d = 0`. Source:
the second `J`-eigenblock of `weil_period_frame` is a graph of the transpose;
`coeffs_of_eventually_rel_transpose` at matrix units. -/
theorem zero_of_eventually_rel_transpose {a b c d Z₀ : Matrix (Fin n) (Fin n) ℂ} (hn : 2 ≤ n)
    (h : ∀ᶠ Z in 𝓝 Z₀, c + d * Zᵀ = Z * a + Z * b * Zᵀ) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have hb : b = 0 := by
    ext j l
    let k₀ : Fin n := ⟨0, by omega⟩
    obtain ⟨i, hi⟩ := exists_ne k₀
    have hq := (coeffs_of_eventually_rel_transpose h
      (Matrix.single i j 1 + Matrix.single k₀ l 1)).1
    have := congrFun₂ hq i k₀
    simp only [transpose_add, transpose_single, Matrix.add_mul, Matrix.mul_add,
      Matrix.single_mul_mul_single, Matrix.add_apply, Matrix.single_apply] at this
    simpa [hi, hi.symm] using this
  subst hb
  have hL : ∀ i j, d * Matrix.single j i 1 = Matrix.single i j 1 * a := by
    intro i j
    have hl := (coeffs_of_eventually_rel_transpose h (Matrix.single i j 1)).2
    simp only [transpose_single, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at hl
    exact sub_eq_zero.1 hl
  have hd : d = 0 := by
    ext k j
    obtain ⟨i, hi⟩ := exists_ne k
    have := congrFun₂ (hL i j) k i
    rw [Matrix.mul_single_apply_same, Matrix.single_mul_apply_of_ne _ _ _ _ _ hi.symm] at this
    simpa using this
  have ha : a = 0 := by
    ext j l
    obtain ⟨i, hi⟩ := exists_ne l
    have := congrFun₂ (hL i j) i l
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hi.symm, Matrix.single_mul_apply_same] at this
    simpa using this.symm
  subst hd ha
  refine ⟨rfl, rfl, ?_, rfl⟩
  simpa using h.self_of_nhds

set_option maxHeartbeats 400000 in
/-- Baire and open-mapping step of FM-0.3: if `P` is analytic on an open set `U`, of full rank at
`t₀ ∈ U`, and at every `t ∈ U` its matrix value satisfies one relation of a countable family of
closed relations, then one relation holds on a whole neighbourhood of some matrix. Source:
`nonempty_interior_of_iUnion_of_closed`, `HasStrictFDerivAt.map_nhds_eq_of_surj`. -/
theorem exists_eventually_of_countable_closed {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (toMat : F ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    {ι : Type*} [Countable ι] (R : ι → Set (Matrix (Fin n) (Fin n) ℂ)) (hR : ∀ i, IsClosed (R i))
    (P : E → F) (U : Set E) (hU : IsOpen U) (han : AnalyticOnNhd ℂ P U)
    (t₀ : E) (ht₀ : t₀ ∈ U)
    (hrank : Module.finrank ℂ (LinearMap.range (fderiv ℂ P t₀ : E →ₗ[ℂ] F)) =
      Module.finrank ℂ F)
    (hrel : ∀ t ∈ U, ∃ i, toMat (P t) ∈ R i) :
    ∃ i, ∃ Z₀, ∀ᶠ Z in 𝓝 Z₀, Z ∈ R i := by
  haveI := FiniteDimensional.complete ℂ E
  haveI := FiniteDimensional.complete ℂ F
  have hsurj₀ : LinearMap.range (fderiv ℂ P t₀ : E →ₗ[ℂ] F) = ⊤ :=
    Submodule.eq_top_of_finrank_eq hrank
  obtain ⟨Rinv, hR'⟩ := (fderiv ℂ P t₀).exists_rightInverse_of_surjective hsurj₀
  have hcont : ContinuousOn (fun t ↦ ((fderiv ℂ P t).comp Rinv).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (han.fderiv.continuousOn.clm_comp continuousOn_const)
  set W := U ∩ (fun t ↦ ((fderiv ℂ P t).comp Rinv).det) ⁻¹' {0}ᶜ with hWdef
  have hW : IsOpen W := hcont.isOpen_inter_preimage hU isOpen_compl_singleton
  have hsurjW : ∀ t ∈ W, LinearMap.range (fderiv ℂ P t : E →ₗ[ℂ] F) = ⊤ := by
    intro t ht
    have hu : IsUnit (((fderiv ℂ P t).comp Rinv : F →L[ℂ] F) : F →ₗ[ℂ] F) :=
      (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 ht.2)
    have hs := ((Module.End.isUnit_iff _).1 hu).2
    refine LinearMap.range_eq_top.2 fun y ↦ ?_
    obtain ⟨x, hx⟩ := hs y
    exact ⟨Rinv x, hx⟩
  have ht₀W : t₀ ∈ W := by
    refine ⟨ht₀, ?_⟩
    show ((fderiv ℂ P t₀).comp Rinv).det ≠ 0
    rw [hR']
    show LinearMap.det ((ContinuousLinearMap.id ℂ F : F →L[ℂ] F) : F →ₗ[ℂ] F) ≠ 0
    rw [ContinuousLinearMap.coe_id, LinearMap.det_id]
    exact one_ne_zero
  haveI : ProperSpace E := FiniteDimensional.proper ℂ E
  haveI : LocallyCompactSpace W := hW.locallyCompactSpace
  have hPW : ContinuousOn P W := han.continuousOn.mono inter_subset_left
  have hPc : Continuous fun w : W ↦ toMat (P w) :=
    (LinearMap.continuous_of_finiteDimensional (f := toMat.toLinearMap)).comp hPW.restrict
  let K : ι → Set W := fun i ↦ (fun w : W ↦ toMat (P w)) ⁻¹' R i
  have hKc : ∀ i, IsClosed (K i) := fun i ↦ (hR i).preimage hPc
  have hKU : ⋃ i, K i = univ := by
    refine eq_univ_of_forall fun w ↦ ?_
    obtain ⟨i, hi⟩ := hrel w w.2.1
    exact mem_iUnion.2 ⟨i, hi⟩
  haveI : Nonempty W := ⟨⟨t₀, ht₀W⟩⟩
  obtain ⟨i, w, hw⟩ := nonempty_interior_of_iUnion_of_closed hKc hKU
  have hev : ∀ᶠ t in 𝓝 (w : E), toMat (P t) ∈ R i := by
    have hint : interior (K i) ∈ 𝓝 w := isOpen_interior.mem_nhds hw
    rw [← map_nhds_subtype_coe_eq_nhds w.2 (hW.mem_nhds w.2)]
    exact Filter.mem_map.2 (mem_of_superset hint fun x hx ↦ interior_subset hx)
  have hmap := (han w w.2.1).hasStrictFDerivAt.map_nhds_eq_of_surj (hsurjW w w.2)
  have hev2 : ∀ᶠ Y in 𝓝 (P w), toMat Y ∈ R i := by
    rw [← hmap]
    exact hev
  let e : F ≃L[ℂ] Matrix (Fin n) (Fin n) ℂ := toMat.toContinuousLinearEquiv
  refine ⟨i, toMat (P w), ?_⟩
  have he : 𝓝 (toMat (P w)) = Filter.map e (𝓝 (P w)) :=
    (e.toHomeomorph.map_nhds_eq (P w)).symm
  rw [he]
  exact hev2

set_option maxHeartbeats 400000 in
/-- **FM-0.3, chart-free core.** Let `P` be analytic on an open set `U` of a finite-dimensional
space, with derivative of full rank at one point `t₀ ∈ U`, and read its values as matrices through
a linear equivalence `toMat`. If at every `t ∈ U` some member of a countable family of block maps
carries the graph of `toMat (P t)` into itself, then some member is block-scalar.
Equivalently (this statement): if no member is block-scalar, there is no such `P`. -/
theorem two_chart_inconsistent {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (toMat : F ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    {ι : Type*} [Countable ι] (A B C D : ι → Matrix (Fin n) (Fin n) ℂ)
    (hscalar : ∀ i, ¬ (B i = 0 ∧ C i = 0 ∧ ∃ μ : ℂ, A i = μ • 1 ∧ D i = μ • 1))
    (P : E → F) (U : Set E) (hU : IsOpen U) (han : AnalyticOnNhd ℂ P U)
    (t₀ : E) (ht₀ : t₀ ∈ U)
    (hrank : Module.finrank ℂ (LinearMap.range (fderiv ℂ P t₀ : E →ₗ[ℂ] F)) =
      Module.finrank ℂ F)
    (hrel : ∀ t ∈ U, ∃ i, (Matrix.toLin' (toMat (P t))).graph.map
        (blockAct (A i) (B i) (C i) (D i)) ≤ (Matrix.toLin' (toMat (P t))).graph) :
    False := by
  let R : ι → Set (Matrix (Fin n) (Fin n) ℂ) := fun i ↦
    {Z | C i + D i * Z = Z * A i + Z * B i * Z}
  have hR : ∀ i, IsClosed (R i) := fun i ↦ isClosed_eq
    (continuous_const.add (continuous_const.matrix_mul continuous_id))
    ((continuous_id.matrix_mul continuous_const).add
      ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_id))
  obtain ⟨i, Z₀, hZ⟩ := exists_eventually_of_countable_closed toMat R hR P U hU han t₀ ht₀ hrank
    fun t ht ↦ (hrel t ht).imp fun i hi ↦ rel_of_graph_map_le hi
  exact hscalar i (rigid_of_eventually_rel hZ)

set_option maxHeartbeats 400000 in
/-- **FM-0.3, chart-free core, transposed charts.** As `two_chart_inconsistent`, when the family
carries the graph of `(toMat (P t))ᵀ` into the graph of `toMat (P t)` (the model plane of the second
`J`-eigenblock of `weil_period_frame` is a graph of the transpose), for `n ≥ 2`: then some member is
the zero map. So no family of nonzero block maps works. `zero_of_eventually_rel_transpose`. -/
theorem two_chart_inconsistent_transpose {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hn : 2 ≤ n) (toMat : F ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    {ι : Type*} [Countable ι] (A B C D : ι → Matrix (Fin n) (Fin n) ℂ)
    (hnz : ∀ i, ¬ (A i = 0 ∧ B i = 0 ∧ C i = 0 ∧ D i = 0))
    (P : E → F) (U : Set E) (hU : IsOpen U) (han : AnalyticOnNhd ℂ P U)
    (t₀ : E) (ht₀ : t₀ ∈ U)
    (hrank : Module.finrank ℂ (LinearMap.range (fderiv ℂ P t₀ : E →ₗ[ℂ] F)) =
      Module.finrank ℂ F)
    (hrel : ∀ t ∈ U, ∃ i, (Matrix.toLin' (toMat (P t))ᵀ).graph.map
        (blockAct (A i) (B i) (C i) (D i)) ≤ (Matrix.toLin' (toMat (P t))).graph) :
    False := by
  let R : ι → Set (Matrix (Fin n) (Fin n) ℂ) := fun i ↦
    {Z | C i + D i * Zᵀ = Z * A i + Z * B i * Zᵀ}
  have hR : ∀ i, IsClosed (R i) := fun i ↦ isClosed_eq
    (continuous_const.add (continuous_const.matrix_mul continuous_id.matrix_transpose))
    ((continuous_id.matrix_mul continuous_const).add
      ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_transpose))
  obtain ⟨i, Z₀, hZ⟩ := exists_eventually_of_countable_closed toMat R hR P U hU han t₀ ht₀ hrank
    fun t ht ↦ (hrel t ht).imp fun i hi ↦ rel_of_graph_map_le_graph hi
  exact hnz i (zero_of_eventually_rel_transpose hn hZ)
set_option maxHeartbeats 400000 in
/-- **FM-0.3, core with the isometry input.** The core `two_chart_inconsistent` with the
non-scalar condition supplied by FM-0.2: each family member is a block map
`[[A i, B i], [C i, D i]]` that is a scaled isometry (scale `κ i ≠ 0`) from a form whose base block
is `1` (the definite model block) to a form `H i` whose base block is `0` (the isotropic frame
block). Then no analytic `P` of full rank at a point has its graphs related by the family. -/
theorem top_phi_binders_inconsistent_core {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hn : 0 < n) (toMat : F ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    {ι : Type*} [Countable ι] (A B C D : ι → Matrix (Fin n) (Fin n) ℂ)
    (H : ι → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (κ : ι → ℂ)
    (hκ : ∀ i, κ i ≠ 0) (hH : ∀ i, (H i).toBlocks₁₁ = 0)
    (hiso : ∀ i, ((fromBlocks (A i) (B i) (C i) (D i))ᴴ * H i *
      fromBlocks (A i) (B i) (C i) (D i)).toBlocks₁₁ = κ i • 1)
    (P : E → F) (U : Set E) (hU : IsOpen U) (han : AnalyticOnNhd ℂ P U)
    (t₀ : E) (ht₀ : t₀ ∈ U)
    (hrank : Module.finrank ℂ (LinearMap.range (fderiv ℂ P t₀ : E →ₗ[ℂ] F)) =
      Module.finrank ℂ F)
    (hrel : ∀ t ∈ U, ∃ i, (Matrix.toLin' (toMat (P t))).graph.map
        (blockAct (A i) (B i) (C i) (D i)) ≤ (Matrix.toLin' (toMat (P t))).graph) :
    False :=
  two_chart_inconsistent toMat A B C D
    (fun i hi ↦ hκ i (no_scaled_isometry_isotropic_block (H i) (κ i) hn (hH i) (hiso i) hi.2.1))
    P U hU han t₀ ht₀ hrank hrel

set_option maxHeartbeats 400000 in
/-- Swapped transposed form: for `n ≥ 2`, if `a₃ + b₃ Z = Zᵀ a₄ + Zᵀ b₄ Z` for all `Z` near `Z₀`,
then `a₃ = b₃ = a₄ = b₄ = 0`.
Source: `zero_of_eventually_rel_transpose` at `W = Zᵀ` (transpose the identity). -/
theorem zero_of_eventually_rel_transpose_left {a₃ b₃ a₄ b₄ Z₀ : Matrix (Fin n) (Fin n) ℂ}
    (hn : 2 ≤ n) (h : ∀ᶠ Z in 𝓝 Z₀, a₃ + b₃ * Z = Zᵀ * a₄ + Zᵀ * b₄ * Z) :
    a₃ = 0 ∧ b₃ = 0 ∧ a₄ = 0 ∧ b₄ = 0 := by
  have ht : Tendsto (fun W : Matrix (Fin n) (Fin n) ℂ ↦ Wᵀ) (𝓝 Z₀ᵀ) (𝓝 Z₀) := by
    have := (continuous_id.matrix_transpose (R := ℂ) (m := Fin n) (n := Fin n)).tendsto Z₀ᵀ
    simpa using this
  have hW : ∀ᶠ W in 𝓝 Z₀ᵀ, a₃ᵀ + (-a₄ᵀ) * Wᵀ = W * (-b₃ᵀ) + W * b₄ᵀ * Wᵀ := by
    filter_upwards [ht.eventually h] with W hW
    have := congrArg Matrix.transpose hW
    simp only [transpose_add, transpose_mul, transpose_transpose, Matrix.mul_assoc] at this
    rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    rw [← sub_eq_zero] at this ⊢
    rw [← this]
    abel
  obtain ⟨hb3, hb4, ha3, ha4⟩ := zero_of_eventually_rel_transpose hn hW
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using congrArg Matrix.transpose ha3
  · simpa using congrArg Matrix.transpose hb3
  · simpa using congrArg Matrix.transpose ha4
  · simpa using congrArg Matrix.transpose hb4

/-- The model plane `W(Z) = graph Z ⊕ graph Zᵀ` in coordinates `((p, q), (r, s))`: the first
eigenblock is the graph of `Z` over `p`, the second is the graph of `Zᵀ` over `s`
(`weil_period_frame`: `inl` frame vectors over the `inl` coordinates of the `-1` eigenvectors,
`inr` frame vectors over the `inr` coordinates of the `+1` eigenvectors).
Source: `weil_period_frame` (WeilPeriod/WeilPeriodGraph.lean). -/
def modelPlaneRel (Z : Matrix (Fin n) (Fin n) ℂ)
    (w : ((Fin n → ℂ) × (Fin n → ℂ)) × ((Fin n → ℂ) × (Fin n → ℂ))) : Prop :=
  w.1.2 = Z *ᵥ w.1.1 ∧ w.2.1 = Zᵀ *ᵥ w.2.2

set_option maxHeartbeats 400000 in
/-- If the four-block map `x ↦ ((a₁ x + b₁ y, a₂ x + b₂ y), (a₃ x + b₃ y, a₄ x + b₄ y))`,
`y = Z x`, sends the graph of `Z` into the model plane `W(Z)`, the two matrix identities hold.
Source: direct computation (columns `x = eᵢ`). -/
theorem full_rel_of_modelPlane {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ Z : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ x : Fin n → ℂ, modelPlaneRel Z
      ((a₁ *ᵥ x + b₁ *ᵥ (Z *ᵥ x), a₂ *ᵥ x + b₂ *ᵥ (Z *ᵥ x)),
        (a₃ *ᵥ x + b₃ *ᵥ (Z *ᵥ x), a₄ *ᵥ x + b₄ *ᵥ (Z *ᵥ x)))) :
    a₂ + b₂ * Z = Z * a₁ + Z * b₁ * Z ∧ a₃ + b₃ * Z = Zᵀ * a₄ + Zᵀ * b₄ * Z := by
  constructor
  · refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    have hx := (h x).1
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at hx ⊢
    rw [hx, Matrix.mulVec_add]
  · refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    have hx := (h x).2
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at hx ⊢
    rw [hx, Matrix.mulVec_add]

set_option maxHeartbeats 400000 in
/-- **FM-0.3, chart-free core against the full model plane.** Let `P` be analytic on an open
set `U`, of full rank at `t₀ ∈ U`. Suppose at every `t ∈ U` some member of a countable family of
four-block maps `Γ_i : ℂⁿ × ℂⁿ → (ℂⁿ × ℂⁿ) × (ℂⁿ × ℂⁿ)` sends the graph of `Z = toMat (P t)` into
the full model plane `W(Z) = graph Z ⊕ graph Zᵀ` (no choice of eigenblock is made). Then, for
`n ≥ 2`, some member is `μ` times the inclusion of the first eigenblock:
`Γ_i (x, y) = ((μ x, μ y), (0, 0))`.
This is the form the frame plane takes once `⊓ LeftEig` is dropped: it needs neither the
eigenblock that `LeftEig` pulls back to nor `hJ`. Source: `exists_eventually_of_countable_closed`,
`rigid_of_eventually_rel`, `zero_of_eventually_rel_transpose_left`. -/
theorem two_chart_full_plane_scalar {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hn : 2 ≤ n) (toMat : F ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    {ι : Type*} [Countable ι] (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ι → Matrix (Fin n) (Fin n) ℂ)
    (P : E → F) (U : Set E) (hU : IsOpen U) (han : AnalyticOnNhd ℂ P U)
    (t₀ : E) (ht₀ : t₀ ∈ U)
    (hrank : Module.finrank ℂ (LinearMap.range (fderiv ℂ P t₀ : E →ₗ[ℂ] F)) =
      Module.finrank ℂ F)
    (hrel : ∀ t ∈ U, ∃ i, ∀ x : Fin n → ℂ, modelPlaneRel (toMat (P t))
      ((a₁ i *ᵥ x + b₁ i *ᵥ (toMat (P t) *ᵥ x), a₂ i *ᵥ x + b₂ i *ᵥ (toMat (P t) *ᵥ x)),
        (a₃ i *ᵥ x + b₃ i *ᵥ (toMat (P t) *ᵥ x), a₄ i *ᵥ x + b₄ i *ᵥ (toMat (P t) *ᵥ x)))) :
    ∃ i, b₁ i = 0 ∧ a₂ i = 0 ∧ a₃ i = 0 ∧ b₃ i = 0 ∧ a₄ i = 0 ∧ b₄ i = 0 ∧
      ∃ μ : ℂ, a₁ i = μ • 1 ∧ b₂ i = μ • 1 := by
  let R : ι → Set (Matrix (Fin n) (Fin n) ℂ) := fun i ↦
    {Z | a₂ i + b₂ i * Z = Z * a₁ i + Z * b₁ i * Z} ∩
      {Z | a₃ i + b₃ i * Z = Zᵀ * a₄ i + Zᵀ * b₄ i * Z}
  have hR : ∀ i, IsClosed (R i) := fun i ↦
    (isClosed_eq (continuous_const.add (continuous_const.matrix_mul continuous_id))
      ((continuous_id.matrix_mul continuous_const).add
        ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_id))).inter
    (isClosed_eq (continuous_const.add (continuous_const.matrix_mul continuous_id))
      ((continuous_id.matrix_transpose.matrix_mul continuous_const).add
        ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id)))
  obtain ⟨i, Z₀, hZ⟩ := exists_eventually_of_countable_closed toMat R hR P U hU han t₀ ht₀ hrank
    fun t ht ↦ (hrel t ht).imp fun i hi ↦ full_rel_of_modelPlane hi
  obtain ⟨hb₁, hc, μ, ha, hd⟩ := rigid_of_eventually_rel (hZ.mono fun Z hZ ↦ hZ.1)
  obtain ⟨h3, h4, h5, h6⟩ := zero_of_eventually_rel_transpose_left hn (hZ.mono fun Z hZ ↦ hZ.2)
  exact ⟨i, hb₁, hc, h3, h4, h5, h6, μ, ha, hd⟩

#print axioms graph_chart_rigid
#print axioms no_scaled_isometry_isotropic_block
#print axioms two_chart_inconsistent
#print axioms two_chart_inconsistent_transpose
#print axioms top_phi_binders_inconsistent_core
#print axioms two_chart_full_plane_scalar

end HodgeLean.Foundations.Program.G34Native.G34TwoChart
