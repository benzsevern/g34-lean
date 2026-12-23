module
-- shake: keep-all

public import HodgeLean.Foundations.Program.BranchedFamilyChartsProofs

/-! Sheet charts and moving power charts of a family of branched covers of the sphere whose branch
values move with the base, and the implication from those charts to the fibred-chart hypotheses of
`hurwitzFamilyAtlas_of_charts` (analytic transitions, fibrewise holomorphic coordinates). Claimed:
implication from a local homeomorphism `(π, σ)` off the branch locus to sheet charts; implication
from a topological power patch (`σ = a(t) + h_t(sⁿ)` with `h_t` a Lipschitz perturbation of the
identity) to a moving power chart `wⁿ = σ − a(t)`; analytic transitions and holomorphic fibre
coordinates for the whole chart set `branchedChartSet`; restriction of a sheet or power chart into
`branchedChartSet`. Not claimed: the existence of the topological inputs for any particular family
(the G34 instance supplies them in `PrintedWindowBranchedCharts.lean`). -/

public section

noncomputable section

open scoped Manifold ContDiff OnePoint

namespace HodgeLean.Foundations.Program.BranchedFamilyCharts

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B X : Type} [TopologicalSpace X]

/-- **1b, finite sheet charts.** If `(π, σ)` is a local homeomorphism on `S` and the base
coordinate `β` is an open embedding, then every point of `S` with a finite sphere value has, inside
any open neighbourhood, a fibred chart whose fibre coordinate is `σ`.
Source: Forster, *Lectures on Riemann Surfaces*, Springer GTM 81 (1981), §4 (unbranched coverings
are local homeomorphisms; citation not checked against the text); Mathlib `IsLocalHomeomorphOn`,
`OpenPartialHomeomorph.trans`. -/
theorem sheetChart_exists [TopologicalSpace B] {β : B → E} {π : X → B}
    {σ : X → OnePoint ℂ} (hβ : Topology.IsOpenEmbedding β) {S : Set X}
    (hloc : IsLocalHomeomorphOn (fun y ↦ (π y, σ y)) S) {W : Set X} (hW : IsOpen W) {y : X}
    (hyS : y ∈ S) (hyW : y ∈ W) (hfin : σ y ≠ OnePoint.infty) :
    ∃ φ : OpenPartialHomeomorph X (E × ℂ), y ∈ φ.source ∧ φ.source ⊆ W ∧
      IsSheetChart β π σ φ :=
  sheetChart_exists_aux hβ hloc hW hyS hyW hfin

/-- **1b, sheet charts at `∞`.** Same as `sheetChart_exists`, with fibre coordinate `1 / σ` (read
through `b4cov_sphInv`), at every point of `S` whose sphere value is not `0`. Source: Forster,
*Lectures on Riemann Surfaces*, Springer GTM 81 (1981), §§1, 4 (citation not checked against the
text); Mathlib `IsLocalHomeomorphOn`; `b4cov_sphInvHomeo` (`HurwitzPrymCovSphere.lean`). -/
theorem infinitySheetChart_exists [TopologicalSpace B] {β : B → E} {π : X → B}
    {σ : X → OnePoint ℂ} (hβ : Topology.IsOpenEmbedding β) {S : Set X}
    (hloc : IsLocalHomeomorphOn (fun y ↦ (π y, σ y)) S) {W : Set X} (hW : IsOpen W) {y : X}
    (hyS : y ∈ S) (hyW : y ∈ W) (hzero : σ y ≠ ((0 : ℂ) : OnePoint ℂ)) :
    ∃ φ : OpenPartialHomeomorph X (E × ℂ), y ∈ φ.source ∧ φ.source ⊆ W ∧
      IsInfinitySheetChart β π σ φ :=
  infinitySheetChart_exists_aux hβ hloc hW hyS hyW hzero

/-- **1c, moving power charts from a topological power patch.** Let `Ψ` be a fibred topological
chart in which `σ = a(t) + (sⁿ − g_t(sⁿ))`, `s` the fibre coordinate of `Ψ`, where `g_t` is
`κ`-Lipschitz with `g_t(0) = 0`, `κ < 1`, and `g` is continuous in `(t, s)` for `t ∈ T`. Then every
point of `Ψ.source` has, inside any open neighbourhood, a moving power chart: a fibred chart with
fibre coordinate `w`, `wⁿ = σ − a(t)`. (Explicitly `w = s · (1 − g_t(sⁿ)/sⁿ)^{1/n}` with the
principal branch; its inverse goes through the fixed point of the contraction `m ↦ m + g_t(·)`.)
Source: Forster, *Lectures on Riemann Surfaces*, Springer GTM 81 (1981), Thm. 2.1 (local normal
form; citation not checked against the text); Banach's fixed point theorem (Mathlib
`ContractingWith.fixedPoint`); weil-qsqrt3 v1.5, proof of Lemma `lem:gm` (§`sec:boundary`,
subsection `subsec:twists`), TeX l. 472 (near a branch point a tame cover is `z ↦ zᵉ`; checked
against source). -/
theorem movingPowerChart_exists {β : B → E} {π : X → B} {σ : X → OnePoint ℂ}
    (a : E → ℂ) {n : ℕ} (hn : 0 < n) (Ψ : OpenPartialHomeomorph X (E × ℂ))
    (hΨ : IsFibredChart β π Ψ) (g : E → ℂ → ℂ) {T : Set E} (hT : IsOpen T)
    (hg : ContinuousOn (fun q : E × ℂ ↦ g q.1 q.2) (T ×ˢ Set.univ)) {κ : ℝ} (hκ : κ < 1)
    (hlip : ∀ t ∈ T, ∀ s₁ s₂ : ℂ, ‖g t s₁ - g t s₂‖ ≤ κ * ‖s₁ - s₂‖)
    (hg0 : ∀ t ∈ T, g t 0 = 0)
    (hσ : ∀ y ∈ Ψ.source, β (π y) ∈ T ∧
      σ y = ((a (β (π y)) + ((Ψ y).2 ^ n - g (β (π y)) ((Ψ y).2 ^ n)) : ℂ) : OnePoint ℂ))
    {W : Set X} (hW : IsOpen W) {y : X} (hyW : y ∈ W) (hyΨ : y ∈ Ψ.source) :
    ∃ φ : OpenPartialHomeomorph X (E × ℂ), y ∈ φ.source ∧ φ.source ⊆ W ∩ Ψ.source ∧
      IsMovingPowerChart β π σ a n φ :=
  movingPowerChart_exists_aux a hn Ψ hΨ g hT hg hκ hlip hg0 hσ hW hyW hyΨ

/-- **1b + 1c, part (a): transitions that involve a sheet chart.** If one of two charts of
`branchedChartSet` is a sheet chart (finite or at `∞`), their transition is analytic on its source:
it is the identity, `z ↦ z⁻¹`, `p_j(t) + wⁿ` or its inverse, or a continuous `n`-th root of the
nonvanishing analytic function `z − p_j(t)` (or `z⁻¹ − p_j(t)`); sheet sources are unbranched.
Source: Forster, *Lectures on Riemann Surfaces*, Springer GTM 81 (1981), Thm. 2.1 and §4 (citation
not checked against the text); `contDiffOn_of_continuousOn_pow_eq`
(`HurwitzFamilyAnalyticB62bRoot.lean:694`). -/
theorem branchedChartSet_sheet_transition {β : B → E} {π : X → B} {σ : X → OnePoint ℂ}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ}
    (f : ∀ b, C b → OnePoint ℂ) (hf : ∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f b))
    (hσf : ∀ b (x : C b), σ (e b x).val = f b x)
    (p : E → Fin r → ℂ) (hp : AnalyticOnNhd ℂ p (Set.range β)) :
    ∀ φ ∈ branchedChartSet β π σ p, ∀ ψ ∈ branchedChartSet β π σ p,
      (((IsSheetChart β π σ φ ∨ IsInfinitySheetChart β π σ φ) ∧
          φ.source ⊆ unbranchedSet β π σ p) ∨
        ((IsSheetChart β π σ ψ ∨ IsInfinitySheetChart β π σ ψ) ∧
          ψ.source ⊆ unbranchedSet β π σ p)) →
      ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source :=
  branchedChartSet_sheet_transition_aux f hf hσf p hp

/-- **1b + 1c, part (b): transitions between two moving power charts.** Labels `j ≠ k`: a continuous
root of the nonvanishing analytic function `p_j(t) − p_k(t) + wⁿ` (power sources are
`otherBranchFree`). Equal labels: counting preimages of a small value on a fibre slice forces equal
exponents, and the two coordinates differ by a root of unity that is constant on a ball times a
punctured disc (connected). Source: Forster, *Lectures on Riemann Surfaces*, Springer GTM 81 (1981),
Thm. 2.1 (citation not checked against the text); `contDiffOn_of_continuousOn_pow_eq`
(`HurwitzFamilyAnalyticB62bRoot.lean:694`), `b6a_contDiffAt_root_product_monomial`
(`HurwitzFamilyAnalyticB62bBranchRoot.lean:44`). -/
theorem branchedChartSet_power_transition {β : B → E} {π : X → B} {σ : X → OnePoint ℂ}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ}
    (f : ∀ b, C b → OnePoint ℂ) (hf : ∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f b))
    (hσf : ∀ b (x : C b), σ (e b x).val = f b x)
    (p : E → Fin r → ℂ) (hp : AnalyticOnNhd ℂ p (Set.range β)) :
    ∀ φ ψ : OpenPartialHomeomorph X (E × ℂ),
      (∃ j n, 0 < n ∧ IsMovingPowerChart β π σ (fun t ↦ p t j) n φ ∧
          φ.source ⊆ otherBranchFree β π σ p j) →
      (∃ k m, 0 < m ∧ IsMovingPowerChart β π σ (fun t ↦ p t k) m ψ ∧
          ψ.source ⊆ otherBranchFree β π σ p k) →
      ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source :=
  branchedChartSet_power_transition_aux f hf hσf p hp

/-- **1b + 1c, part (c): fibre coordinates.** Every chart of `branchedChartSet` restricts to a
holomorphic coordinate on each fibre: `z ∘ f b`, `1/z ∘ f b`, or a continuous root of
`z ∘ f b − p (β b) j`.
Source: `root_contMDiffOn_of_pow_eq` (`HolomorphicCurveFamily.lean`); Forster, *Lectures on
Riemann Surfaces*, Springer GTM 81 (1981), Thm. 2.1 (citation not checked against the text). -/
theorem branchedChartSet_fibreCoord {β : B → E} {π : X → B} {σ : X → OnePoint ℂ}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ}
    (f : ∀ b, C b → OnePoint ℂ) (hf : ∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f b))
    (hσf : ∀ b (x : C b), σ (e b x).val = f b x)
    (p : E → Fin r → ℂ) (hp : AnalyticOnNhd ℂ p (Set.range β)) :
    ∀ φ ∈ branchedChartSet β π σ p, ∀ b, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : C b ↦ (φ (e b x).val).2) {x | (e b x).val ∈ φ.source} :=
  branchedChartSet_fibreCoord_aux f hf hσf p hp

/-- Part (b) read off for two power charts of the set. -/
example {β : B → E} {π : X → B} {σ : X → OnePoint ℂ}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ}
    (f : ∀ b, C b → OnePoint ℂ) (hf : ∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f b))
    (hσf : ∀ b (x : C b), σ (e b x).val = f b x)
    (p : E → Fin r → ℂ) (hp : AnalyticOnNhd ℂ p (Set.range β))
    {φ ψ : OpenPartialHomeomorph X (E × ℂ)} {j : Fin r} {n : ℕ} (hn : 0 < n)
    (hφ : IsMovingPowerChart β π σ (fun t ↦ p t j) n φ)
    (hφs : φ.source ⊆ otherBranchFree β π σ p j)
    (hψ : IsMovingPowerChart β π σ (fun t ↦ p t j) n ψ)
    (hψs : ψ.source ⊆ otherBranchFree β π σ p j) :
    ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source :=
  branchedChartSet_power_transition f hf hσf p hp φ ψ ⟨j, n, hn, hφ, hφs⟩ ⟨j, n, hn, hψ, hψs⟩

/-- **1b + 1c, transitions and fibre coordinates (the hypotheses of `hurwitzFamilyAtlas_of_charts`
other than covering, sheet and power).** With analytic branch values `p` and a sphere map that
restricts on each fibre to a holomorphic map `f b`, every chart of `branchedChartSet` is fibred,
every transition between two of them is analytic (identity, `z⁻¹`, `p_j(t) + wⁿ`, or a continuous
root of a nonvanishing analytic function; two power charts of the same label differ by a root of
unity), and every chart restricts to a holomorphic coordinate on each fibre. Source: Forster,
*Lectures on Riemann Surfaces*, Springer GTM 81 (1981), Thm. 2.1, §4 (citation not checked against
the text); `contDiffOn_of_continuousOn_pow_eq` (`HurwitzFamilyAnalyticB62bRoot.lean`),
`b6a_contDiffAt_root_product_monomial` (`HurwitzFamilyAnalyticB62bBranchRoot.lean`),
`root_contMDiffOn_of_pow_eq` (`HolomorphicCurveFamily.lean`); Naumann, *Kähler geometry on Hurwitz
spaces*, Doc. Math. 23 (2018), §3.3 (the branch-point map of a Hurwitz space is a finite unbranched
covering, so the branch points are local coordinates; checked against source); Fulton, *Hurwitz
schemes and irreducibility of moduli of algebraic curves*, Ann. of Math. 90 (1969), 542–575
(bibliographic data checked against Naumann's bibliography; content not checked against the text).
-/
theorem branchedChartSet_fibredCharts {β : B → E} {π : X → B} {σ : X → OnePoint ℂ}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ}
    (f : ∀ b, C b → OnePoint ℂ) (hf : ∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f b))
    (hσf : ∀ b (x : C b), σ (e b x).val = f b x)
    (p : E → Fin r → ℂ) (hp : AnalyticOnNhd ℂ p (Set.range β)) :
    (∀ φ ∈ branchedChartSet β π σ p, ∀ y ∈ φ.source, (φ y).1 = β (π y)) ∧
      (∀ φ ∈ branchedChartSet β π σ p, ∀ ψ ∈ branchedChartSet β π σ p,
        ContDiffOn ℂ ω (φ.symm.trans ψ) (φ.symm.trans ψ).source) ∧
      ∀ φ ∈ branchedChartSet β π σ p, ∀ b, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun x : C b ↦ (φ (e b x).val).2) {x | (e b x).val ∈ φ.source} :=
  branchedChartSet_fibredCharts_aux f hf hσf p hp

/-- The unbranched part is open when `σ` and the branch values along the total are continuous.
Source: Mathlib `isOpen_ne_fun` (`OnePoint ℂ` is Hausdorff), `isOpen_iInter_of_finite`. -/
theorem isOpen_unbranchedSet {β : B → E} {π : X → B} {σ : X → OnePoint ℂ} {r : ℕ}
    {p : E → Fin r → ℂ} (hσ : Continuous σ) (hp : ∀ j, Continuous fun y ↦ p (β (π y)) j) :
    IsOpen (unbranchedSet β π σ p) := by
  have h : unbranchedSet β π σ p =
      ⋂ j, {y | σ y ≠ ((p (β (π y)) j : ℂ) : OnePoint ℂ)} := by
    ext y
    simp only [unbranchedSet, Set.mem_setOf_eq, Set.mem_iInter]
  rw [h]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_ne_fun hσ (OnePoint.continuous_coe.comp (hp j))

/-- The set of points over no branch value other than the `j`-th is open under the same
hypotheses.
Source: Mathlib `isOpen_ne_fun`, `isOpen_iInter_of_finite`. -/
theorem isOpen_otherBranchFree {β : B → E} {π : X → B} {σ : X → OnePoint ℂ} {r : ℕ}
    {p : E → Fin r → ℂ} (hσ : Continuous σ) (hp : ∀ j, Continuous fun y ↦ p (β (π y)) j)
    (j : Fin r) : IsOpen (otherBranchFree β π σ p j) := by
  have h : otherBranchFree β π σ p j =
      ⋂ k, ⋂ (_ : k ≠ j), {y | σ y ≠ ((p (β (π y)) k : ℂ) : OnePoint ℂ)} := by
    ext y
    simp only [otherBranchFree, Set.mem_setOf_eq, Set.mem_iInter]
  rw [h]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_ne_fun hσ (OnePoint.continuous_coe.comp (hp k))

/-- **A sheet chart restricts into `branchedChartSet`** at every unbranched point of its source,
keeping its chart equations.
Source: `OpenPartialHomeomorph.restrOpen`, `isOpen_unbranchedSet`. -/
theorem exists_mem_branchedChartSet_of_sheet {β : B → E} {π : X → B} {σ : X → OnePoint ℂ}
    {r : ℕ} {p : E → Fin r → ℂ} (hσ : Continuous σ)
    (hp : ∀ j, Continuous fun y ↦ p (β (π y)) j) {φ : OpenPartialHomeomorph X (E × ℂ)}
    (hφ : IsSheetChart β π σ φ ∨ IsInfinitySheetChart β π σ φ) {y : X} (hy : y ∈ φ.source)
    (hyu : y ∈ unbranchedSet β π σ p) :
    ∃ ψ ∈ branchedChartSet β π σ p, y ∈ ψ.source ∧
      (IsSheetChart β π σ ψ ∨ IsInfinitySheetChart β π σ ψ) := by
  have hs : IsOpen (unbranchedSet β π σ p) := isOpen_unbranchedSet hσ hp
  have hsrc : (φ.restrOpen _ hs).source = φ.source ∩ unbranchedSet β π σ p :=
    φ.restrOpen_source _ hs
  have hψ : IsSheetChart β π σ (φ.restrOpen _ hs) ∨
      IsInfinitySheetChart β π σ (φ.restrOpen _ hs) := by
    rcases hφ with h | h
    · refine Or.inl ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [hsrc] at hx
        exact h.1 x hx.1
      · rw [hsrc] at hx
        exact h.2 x hx.1
    · refine Or.inr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [hsrc] at hx
        exact h.1 x hx.1
      · rw [hsrc] at hx
        exact h.2 x hx.1
  refine ⟨φ.restrOpen _ hs, Or.inl ⟨hψ, fun x hx ↦ ?_⟩, ?_, hψ⟩
  · rw [hsrc] at hx
    exact hx.2
  · rw [hsrc]
    exact ⟨hy, hyu⟩

/-- **A moving power chart about the `j`-th branch value restricts into `branchedChartSet`** at
every point of its source over that branch value, when the branch values are pairwise distinct;
the restriction keeps its chart equations.
Source: `OpenPartialHomeomorph.restrOpen`, `isOpen_otherBranchFree`. -/
theorem exists_mem_branchedChartSet_of_power {β : B → E} {π : X → B} {σ : X → OnePoint ℂ}
    {r : ℕ} {p : E → Fin r → ℂ} (hσ : Continuous σ)
    (hp : ∀ j, Continuous fun y ↦ p (β (π y)) j) (hinj : ∀ b, Function.Injective (p (β b)))
    {j : Fin r} {n : ℕ} (hn : 0 < n) {φ : OpenPartialHomeomorph X (E × ℂ)}
    (hφ : IsMovingPowerChart β π σ (fun t ↦ p t j) n φ) {y : X} (hy : y ∈ φ.source)
    (hyj : σ y = ((p (β (π y)) j : ℂ) : OnePoint ℂ)) :
    ∃ ψ ∈ branchedChartSet β π σ p, y ∈ ψ.source ∧
      IsMovingPowerChart β π σ (fun t ↦ p t j) n ψ := by
  have hs : IsOpen (otherBranchFree β π σ p j) := isOpen_otherBranchFree hσ hp j
  have hsrc : (φ.restrOpen _ hs).source = φ.source ∩ otherBranchFree β π σ p j :=
    φ.restrOpen_source _ hs
  have hψ : IsMovingPowerChart β π σ (fun t ↦ p t j) n (φ.restrOpen _ hs) := by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hsrc] at hx
      exact hφ.1 x hx.1
    · rw [hsrc] at hx
      exact hφ.2 x hx.1
  refine ⟨φ.restrOpen _ hs, Or.inr ⟨j, n, hn, hψ, fun x hx ↦ ?_⟩, ?_, hψ⟩
  · rw [hsrc] at hx
    exact hx.2
  · rw [hsrc]
    refine ⟨hy, fun k hk hyk ↦ hk (hinj (π y) ?_)⟩
    exact OnePoint.coe_injective (hyk.symm.trans hyj)

/-- The fibred clause of the assembly, read off for one chart. -/
example {β : B → E} {π : X → B} {σ : X → OnePoint ℂ}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ}
    (f : ∀ b, C b → OnePoint ℂ) (hf : ∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f b))
    (hσf : ∀ b (x : C b), σ (e b x).val = f b x)
    (p : E → Fin r → ℂ) (hp : AnalyticOnNhd ℂ p (Set.range β))
    {φ : OpenPartialHomeomorph X (E × ℂ)} (hφ : φ ∈ branchedChartSet β π σ p)
    {y : X} (hy : y ∈ φ.source) : (φ y).1 = β (π y) :=
  (branchedChartSet_fibredCharts (C := C) (e := e) f hf hσf p hp).1 φ hφ y hy

/-- A moving power chart is in particular fibred. -/
example {β : B → E} {π : X → B} {σ : X → OnePoint ℂ} {a : E → ℂ} {n : ℕ}
    {φ : OpenPartialHomeomorph X (E × ℂ)} (hφ : IsMovingPowerChart β π σ a n φ) :
    IsFibredChart β π φ :=
  hφ.1

end HodgeLean.Foundations.Program.BranchedFamilyCharts
