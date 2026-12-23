module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HurwitzFamilyTrivialisationProofs

/-! # The stationary trivialisation of a Hurwitz family atlas, split into one-step leaves

Implication from a Hurwitz family atlas (`HurwitzFamilyAtlas`, unit i.1) with compact Hausdorff
fibres, proper projection and an open embedding as base coordinate to the two halves of unit
i.2b, each compiled here from one-step leaves:
* (i.2b-1, `exists_outer_trivialisation_of_leaves`) a ball `V = β⁻¹ B(β c, δ)` on which the
  branch values move by less than `ρ/2` (`exists_base_ball`), contractible
  (`exists_ball_contraction`); over it the map `(π, σ)` from the part of `π⁻¹ V` outside the
  closed `ρ/2`-discs to `V × S` is a local homeomorphism (`outer_isLocalHomeomorph`) and proper
  (`outer_isProperMap`), hence a covering map
  (`isCoveringMap_of_isLocalHomeomorph_of_isProperMap`); a covering of `P × S` with `P`
  contractible is the product of `P` with its fibre over the base point
  (`covering_trivial_of_contraction`), and that fibre is the outer region of `C c`
  (`fibre_outer_homeomorph`);
* (i.2b-2, `trivialisation_of_outer_of_leaves`) moving root coordinates `w_k` on the disc
  components over a smaller `V₁` (`exists_moving_discs`, the `HurwitzFamilyAtlas` form of G32's
  `rf7_moving_root`), the radial (Alexander) extension of the outer trivialisation over the discs,
  a continuous bijection over `V₁` (`radial_extension`), and the closed-map criterion that makes
  it a homeomorphism (`homeomorph_of_continuous_bijective_over`).
Not claimed: anything about a specific family. The closure of this file has no `Papers` module. -/

public section

noncomputable section

open scoped Manifold ContDiff Topology
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
open HodgeLean.Foundations.Program.HurwitzFamilyAtlas

namespace HodgeLean.Foundations.Program.HurwitzFamilyTrivialisation

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ} {f : ∀ b, C b → OnePoint ℂ}
    {σ : X → OnePoint ℂ} {p : E → Fin r → ℂ}

/-! ### i.2b-1 leaves -/

/-- **A base ball with small branch moves.** There is a ball about the base coordinate `β c`
inside the range of `β` on which every branch value moves by less than `ρ/2`.
Source: `HurwitzFamilyAtlas.branch_analytic` (continuity of `p` at `β c`); Mathlib
`Topology.IsOpenEmbedding.isOpen_range`, `Metric.continuousAt_iff`, `norm_le_pi_norm`. -/
theorem HurwitzFamilyAtlas.exists_base_ball [TopologicalSpace B]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (c : B) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball (β c) δ ⊆ Set.range β ∧
      ∀ u ∈ Metric.ball (β c) δ, ∀ j, ‖p u j - p (β c) j‖ < ρ / 2 :=
  HurwitzFamilyTrivialisationProofs.exists_base_ball_aux A hβ c hρ

example [TopologicalSpace B] (A : HurwitzFamilyAtlas E β π C e r f σ p)
    (hβ : Topology.IsOpenEmbedding β) (c : B) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ β c ∈ Set.range β :=
  let ⟨δ, hδ, _⟩ := HurwitzFamilyAtlas.exists_base_ball A hβ c hρ
  ⟨δ, hδ, c, rfl⟩

/-- **The pulled-back ball is contractible.** For a ball about `β c` inside the range of the open
embedding `β`, its preimage `V` is open, contains `c`, is preconnected, and carries the straight
line contraction `K (v, s) = β⁻¹ ((1 - s) β v + s β c)` onto `c`. Source: Mathlib
`Topology.IsOpenEmbedding`, `convex_ball`, `Convex.isPreconnected`; Forster, *Lectures on Riemann
Surfaces*, GTM 81, §4 (homotopy of paths in a simply connected base; citation not checked against
the text). -/
theorem exists_ball_contraction [TopologicalSpace B] (hβ : Topology.IsOpenEmbedding β)
    (c : B) {δ : ℝ} (hδ : 0 < δ) (hball : Metric.ball (β c) δ ⊆ Set.range β) :
    IsOpen (β ⁻¹' Metric.ball (β c) δ) ∧ c ∈ β ⁻¹' Metric.ball (β c) δ ∧
      IsPreconnected (β ⁻¹' Metric.ball (β c) δ) ∧
      ∃ K : ContinuousMap (↥(β ⁻¹' Metric.ball (β c) δ) × unitInterval)
          ↥(β ⁻¹' Metric.ball (β c) δ),
        (∀ v, K (v, 0) = v) ∧ ∀ v, (K (v, 1)).val = c :=
  HurwitzFamilyTrivialisationProofs.exists_ball_contraction_aux hβ c hδ hball

example [TopologicalSpace B] (hβ : Topology.IsOpenEmbedding β) (c : B) {δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball (β c) δ ⊆ Set.range β) : c ∈ β ⁻¹' Metric.ball (β c) δ :=
  (exists_ball_contraction hβ c hδ hball).2.1

/-- **The outer part is a local homeomorphism onto `V × S`.** Over a set `V` of the base on
which the branch values move by less than `ρ/2`, the map `x ↦ (π x, σ x)` from the points of `X`
over `V` outside the closed `ρ/2`-discs about the branch values of `C c` to `V × S`, `S` the part
of the sphere outside those discs, is a local homeomorphism: such a point is not over a branch
value of its own fibre, so the fibre map is locally injective there and the holomorphic inverse
function theorem with parameters applies in a fibred chart.
Source: `HurwitzFamilyAtlas.unramified`, `HurwitzFamilyAtlas.sphere_holomorphic`,
`HolomorphicFamilyAtlas.fibred`; Forster, GTM 81, §2 Thm 2.1 and §4 (unbranched holomorphic maps
are local homeomorphisms; citation not checked against the text). -/
theorem HurwitzFamilyAtlas.outer_isLocalHomeomorph [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (c : B) {ρ : ℝ} (hρ : 0 < ρ) {V : Set B}
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2) :
    IsLocalHomeomorph (fun x : {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ),
        σ x = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)} ↦
      ((⟨π x.val, x.2.1⟩ : ↥V), (⟨σ x.val, x.2.2⟩ : {w : OnePoint ℂ // ∀ (j : Fin r) (z : ℂ),
        w = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)}))) :=
  HurwitzFamilyTrivialisationProofs.outer_isLocalHomeomorph_aux A hβ c hρ hsmall

example [FiniteDimensional ℂ E] [TopologicalSpace B] [T2Space X]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (c : B) {ρ : ℝ} (hρ : 0 < ρ) :
    IsLocalHomeomorph (fun x : {x : X // π x ∈ (∅ : Set B) ∧ ∀ (j : Fin r) (z : ℂ),
        σ x = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)} ↦
      ((⟨π x.val, x.2.1⟩ : ↥(∅ : Set B)), (⟨σ x.val, x.2.2⟩ : {w : OnePoint ℂ //
        ∀ (j : Fin r) (z : ℂ), w = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)}))) :=
  HurwitzFamilyAtlas.outer_isLocalHomeomorph A hβ c hρ fun _ ht ↦
    ((Set.mem_empty_iff_false _).1 ht).elim

/-- **The outer part is proper over `V × S`.** The map `x ↦ (π x, σ x)` is proper on `X`
(`π` is proper and the sphere is compact Hausdorff), so its restriction over `V × S` is proper.
Source: `HurwitzFamilyAtlas.sphere_holomorphic` (continuity of `σ`); Mathlib
`IsProperMap.prodMap`, `IsProperMap.restrictPreimage`. -/
theorem HurwitzFamilyAtlas.outer_isProperMap [TopologicalSpace B]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hπ : IsProperMap π) (c : B) {ρ : ℝ}
    {V : Set B} :
    IsProperMap (fun x : {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ),
        σ x = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)} ↦
      ((⟨π x.val, x.2.1⟩ : ↥V), (⟨σ x.val, x.2.2⟩ : {w : OnePoint ℂ // ∀ (j : Fin r) (z : ℂ),
        w = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)}))) :=
  HurwitzFamilyTrivialisationProofs.outer_isProperMap_aux A hπ c

example [TopologicalSpace B] (A : HurwitzFamilyAtlas E β π C e r f σ p) (hπ : IsProperMap π)
    (c : B) {ρ : ℝ} {V : Set B} :
    Continuous (fun x : {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ),
        σ x = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)} ↦
      ((⟨π x.val, x.2.1⟩ : ↥V), (⟨σ x.val, x.2.2⟩ : {w : OnePoint ℂ // ∀ (j : Fin r) (z : ℂ),
        w = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)}))) :=
  (HurwitzFamilyAtlas.outer_isProperMap A hπ c).continuous

/-- **A proper local homeomorphism is a covering map.** For `Y` Hausdorff, a proper local
homeomorphism `q : Y → Z` has compact discrete, hence finite, fibres, and a closed map with finite
fibres that is a local homeomorphism is a covering map.
Source: Mathlib `IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn`, `IsCompact.finite`,
`IsDiscrete.of_openPartialHomeomorph`; Forster, GTM 81, §4, Thm 4.22 (proper local homeomorphisms
are coverings; citation not checked against the text). -/
theorem isCoveringMap_of_isLocalHomeomorph_of_isProperMap {Y Z : Type} [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Y] {q : Y → Z} (h₁ : IsLocalHomeomorph q)
    (h₂ : IsProperMap q) : IsCoveringMap q :=
  HurwitzFamilyTrivialisationProofs.isCoveringMap_of_isLocalHomeomorph_of_isProperMap_aux h₁ h₂

example {Y : Type} [TopologicalSpace Y] [T2Space Y] : IsCoveringMap (id : Y → Y) :=
  isCoveringMap_of_isLocalHomeomorph_of_isProperMap (Homeomorph.refl Y).isLocalHomeomorph
    isProperMap_id

/-- **A covering of a product with a contractible factor is trivial along that factor.** If
`q : Y → P × S` is a covering map and `K` contracts `P` to `c`, then `Y` is homeomorphic to `P`
times the part of `Y` over `{c} × S`, over `P × S`: a point `(v, y)` goes to the end of the lift
from `y` of the path `s ↦ (K (v, 1 - s), (q y).2)`. Source: Mathlib `IsCoveringMap.liftPath`,
homotopy lifting (`Mathlib/Topology/Homotopy/Lifting`); Hatcher, *Algebraic Topology*, Prop. 1.30
(homotopy lifting property; citation not checked against the text). -/
theorem covering_trivial_of_contraction {P S Y : Type} [TopologicalSpace P]
    [TopologicalSpace S] [TopologicalSpace Y] {q : Y → P × S} (hq : IsCoveringMap q) (c : P)
    (K : ContinuousMap (P × unitInterval) P) (hK0 : ∀ v, K (v, 0) = v)
    (hK1 : ∀ v, K (v, 1) = c) :
    ∃ Ψ : P × {y : Y // (q y).1 = c} ≃ₜ Y, ∀ v y, q (Ψ (v, y)) = (v, (q y.val).2) :=
  HurwitzFamilyTrivialisationProofs.covering_trivial_of_contraction_aux hq c K hK0 hK1

example {P S Y : Type} [TopologicalSpace P] [TopologicalSpace S] [TopologicalSpace Y]
    {q : Y → P × S} (hq : IsCoveringMap q) (c : P) (K : ContinuousMap (P × unitInterval) P)
    (hK0 : ∀ v, K (v, 0) = v) (hK1 : ∀ v, K (v, 1) = c) (y : {y : Y // (q y).1 = c}) :
    ∃ y' : Y, (q y').1 = c :=
  let ⟨Ψ, hΨ⟩ := covering_trivial_of_contraction hq c K hK0 hK1
  ⟨Ψ (c, y), by rw [hΨ]⟩

/-- **The fibre of the outer part over `c` is the outer region of `C c`.** The points of `X` over
`c` outside the closed `ρ/2`-discs are the images under `e c` of the outer region `O_{ρ/2}`.
Source: `HurwitzFamilyAtlas.sphere_fibre`; the fibre homeomorphism `e c`. -/
theorem HurwitzFamilyAtlas.fibre_outer_homeomorph (A : HurwitzFamilyAtlas E β π C e r f σ p)
    (c : B) {ρ : ℝ} {V : Set B} (hcV : c ∈ V) :
    ∃ Θ : ↥(outerRegion f (fun b ↦ p (β b)) c (ρ / 2)) ≃ₜ
        {y : {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
          ρ / 2 < dist z (p (β c) j)} // π y.val = c},
      ∀ o, (Θ o).val.val = (e c o.val).val :=
  HurwitzFamilyTrivialisationProofs.fibre_outer_homeomorph_aux A c hcV

example (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ} {V : Set B} (hcV : c ∈ V)
    (o : ↥(outerRegion f (fun b ↦ p (β b)) c (ρ / 2))) :
    ∃ x : X, π x = c ∧ σ x = f c o.val :=
  let ⟨Θ, hΘ⟩ := HurwitzFamilyAtlas.fibre_outer_homeomorph A c (ρ := ρ) hcV
  ⟨(Θ o).val.val, (Θ o).2, by rw [hΘ, A.sphere_fibre]⟩

/-! ### i.2b-2 leaves -/

/-- Continue the power coordinates across radius-ρ discs with disjoint reference windows.
The branch displacement bound keeps the moving branch values separated from the other windows.
Source: Forster, *Lectures on Riemann Surfaces* (1981), §§4 and 8, and G34 v1.5
§8.1, proof of Lemma 8.1 (local power model). -/
theorem HurwitzFamilyAtlas.exists_moving_discs_of_two_radius_sep [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 2 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2) :
    ∃ V₁ : Set B, IsOpen V₁ ∧ c ∈ V₁ ∧ V₁ ⊆ V ∧
      ∃ (m : ℕ) (idx : Fin m → Fin r) (n : Fin m → ℕ) (W : Fin m → Set X) (w : Fin m → X → ℂ),
        (∀ k, 0 < n k ∧ IsOpen (W k) ∧ ContinuousOn (w k) (W k)) ∧
        Pairwise (fun k k' ↦ Disjoint (W k) (W k')) ∧
        (∀ k, ∀ x ∈ W k, π x ∈ V₁ ∧
          σ x = ((p (β (π x)) (idx k) + w k x ^ n k : ℂ) : OnePoint ℂ)) ∧
        (∀ k, ∀ x ∈ W k, ∀ x' ∈ W k, π x = π x' → w k x = w k x' → x = x') ∧
        (∀ k, ∀ t ∈ V₁, ∀ z : ℂ, ‖p (β t) (idx k) + z ^ n k - p (β c) (idx k)‖ < ρ →
          ∃ x ∈ W k, π x = t ∧ w k x = z) ∧
        ∀ x, π x ∈ V₁ → ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
          dist z (p (β c) j) < ρ → ∃ k, idx k = j ∧ x ∈ W k :=
  HurwitzFamilyTrivialisationProofs.exists_moving_discs_of_two_radius_sep_aux
    A hβ hπ c hρ hsep hV hcV hsmall

#print axioms HurwitzFamilyAtlas.exists_moving_discs_of_two_radius_sep

/-- **Moving root coordinates on the disc components** (the `HurwitzFamilyAtlas` form of G32's
`rf7_moving_root`). Over a smaller open `V₁ ∋ c`, the points of `X` over `V₁` whose sphere value is
within `ρ` of a branch value `p (β c) j` lie in finitely many pairwise disjoint open sets `W k` (one
for each component of the preimage of the disc, with `idx k = j`), each with a continuous root
coordinate `w k`, injective on every fibre, with `σ = p (β (π ·)) (idx k) + (w k) ^ (n k)` and every
value `z` with `|p (β t) (idx k) + z ^ (n k) - p (β c) (idx k)| < ρ` taken on the fibre over `t`. By
`hsep` and `hsmall` the disc of radius `ρ` about `p (β c) j` holds the single branch value
`p (β t) j` of the fibre over `t`, so each component of its preimage is a disc totally ramified over
it. Source: `HurwitzFamilyAtlas.moving_power_chart`, `HurwitzFamilyAtlas.unramified`; G32
`rf7_moving_root` (`RelativeFrameFamilyMoving.lean`); Forster, GTM 81, §2 Thm 2.1 and §8 (citation
not checked against the text); weil-qsqrt3 v1.5, §8.1, proof of Lemma 8.1, TeX l. 472 (checked
against source). -/
theorem HurwitzFamilyAtlas.exists_moving_discs [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2) :
    ∃ V₁ : Set B, IsOpen V₁ ∧ c ∈ V₁ ∧ V₁ ⊆ V ∧
      ∃ (m : ℕ) (idx : Fin m → Fin r) (n : Fin m → ℕ) (W : Fin m → Set X) (w : Fin m → X → ℂ),
        (∀ k, 0 < n k ∧ IsOpen (W k) ∧ ContinuousOn (w k) (W k)) ∧
        Pairwise (fun k k' ↦ Disjoint (W k) (W k')) ∧
        (∀ k, ∀ x ∈ W k, π x ∈ V₁ ∧
          σ x = ((p (β (π x)) (idx k) + w k x ^ n k : ℂ) : OnePoint ℂ)) ∧
        (∀ k, ∀ x ∈ W k, ∀ x' ∈ W k, π x = π x' → w k x = w k x' → x = x') ∧
        (∀ k, ∀ t ∈ V₁, ∀ z : ℂ, ‖p (β t) (idx k) + z ^ n k - p (β c) (idx k)‖ < ρ →
          ∃ x ∈ W k, π x = t ∧ w k x = z) ∧
        ∀ x, π x ∈ V₁ → ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
          dist z (p (β c) j) < ρ → ∃ k, idx k = j ∧ x ∈ W k :=
  HurwitzFamilyTrivialisationProofs.exists_moving_discs_aux A hβ hπ c hρ hsep hV hcV hsmall

example [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2) :
    ∃ V₁ : Set B, IsOpen V₁ ∧ c ∈ V₁ :=
  let ⟨V₁, hV₁, hcV₁, _⟩ := HurwitzFamilyAtlas.exists_moving_discs A hβ hπ c hρ hsep hV hcV hsmall
  ⟨V₁, hV₁, hcV₁⟩

/-- **The radial extension over the discs.** Given the outer trivialisation `Ψ` over `V` and moving
root coordinates over `V₁ ⊆ V`, there is a continuous injective map `h : V₁ × C c → X` over `V₁`
onto `π⁻¹ V₁`, equal in sphere value to `f c` on `O_{ρ/2}`: on `O_{ρ/2}` it is `Ψ`; on the disc of
`C c` with root `u`, `|u ^ n| ≤ ρ/2`, it is the radial extension `s • u₀ ↦ s • Z_t (u₀)` of the
boundary values `Z_t` of `Ψ` in the root coordinate of the target disc, whose region
`{z : |p (β t) j + z ^ n - p (β c) j| ≤ ρ/2}` is star-shaped about `0` because
`|p (β t) j - p (β c) j| < ρ/2` (Alexander's trick). Source: `b6t_sphere`
(`HurwitzTransportDefs.lean`, the radial push of the G32 instance); Forster, GTM 81, §2 Thm 2.1
(citation not checked against the text); weil-qsqrt3 v1.5, §6, proof of Theorem 6.2, TeX l. 369
(checked against source). -/
theorem HurwitzFamilyAtlas.radial_extension [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2)
    (Ψ : ↥V × ↥(outerRegion f (fun b ↦ p (β b)) c (ρ / 2)) ≃ₜ
      {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
        ρ / 2 < dist z (p (β c) j)})
    (hΨπ : ∀ q, π (Ψ q).val = q.1.val) (hΨσ : ∀ q, σ (Ψ q).val = f c q.2.val)
    {V₁ : Set B} (hV₁ : IsOpen V₁) (hcV₁ : c ∈ V₁) (hV₁V : V₁ ⊆ V)
    {m : ℕ} {idx : Fin m → Fin r} {n : Fin m → ℕ} {W : Fin m → Set X} {w : Fin m → X → ℂ}
    (hW : ∀ k, 0 < n k ∧ IsOpen (W k) ∧ ContinuousOn (w k) (W k))
    (hdisj : Pairwise (fun k k' ↦ Disjoint (W k) (W k')))
    (hσW : ∀ k, ∀ x ∈ W k, π x ∈ V₁ ∧
      σ x = ((p (β (π x)) (idx k) + w k x ^ n k : ℂ) : OnePoint ℂ))
    (hinj : ∀ k, ∀ x ∈ W k, ∀ x' ∈ W k, π x = π x' → w k x = w k x' → x = x')
    (hsurj : ∀ k, ∀ t ∈ V₁, ∀ z : ℂ, ‖p (β t) (idx k) + z ^ n k - p (β c) (idx k)‖ < ρ →
      ∃ x ∈ W k, π x = t ∧ w k x = z)
    (hcov : ∀ x, π x ∈ V₁ → ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
      dist z (p (β c) j) < ρ → ∃ k, idx k = j ∧ x ∈ W k) :
    ∃ h : ↥V₁ × C c → X, Continuous h ∧ (∀ q, π (h q) = q.1.val) ∧ Function.Injective h ∧
      (∀ x, π x ∈ V₁ → ∃ q, h q = x) ∧
      ∀ q, q.2 ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) → σ (h q) = f c q.2 :=
  HurwitzFamilyTrivialisationProofs.radial_extension_aux A hβ hπ c hρ hsep hV hcV hsmall Ψ hΨπ
    hΨσ hV₁ hcV₁ hV₁V hW hdisj hσW hinj hsurj hcov

example [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2)
    (Ψ : ↥V × ↥(outerRegion f (fun b ↦ p (β b)) c (ρ / 2)) ≃ₜ
      {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
        ρ / 2 < dist z (p (β c) j)})
    (hΨπ : ∀ q, π (Ψ q).val = q.1.val) (hΨσ : ∀ q, σ (Ψ q).val = f c q.2.val) :
    ∃ V₁ : Set B, c ∈ V₁ ∧ ∃ h : ↥V₁ × C c → X, Continuous h := by
  obtain ⟨V₁, hV₁, hcV₁, hV₁V, m, idx, n, W, w, hW, hdisj, hσW, hinj, hsurj, hcov⟩ :=
    HurwitzFamilyAtlas.exists_moving_discs A hβ hπ c hρ hsep hV hcV hsmall
  obtain ⟨h, hh, -⟩ := HurwitzFamilyAtlas.radial_extension A hβ hπ c hρ hsep hV hcV hsmall
    Ψ hΨπ hΨσ hV₁ hcV₁ hV₁V hW hdisj hσW hinj hsurj hcov
  exact ⟨V₁, hcV₁, h, hh⟩

/-- **A continuous bijection over the base with compact fibre is a homeomorphism.** If
`h : P × K → Y` is a continuous bijection with `K` compact, `Y` Hausdorff and `g ∘ h = Prod.fst`
for a continuous `g`, then `h` is proper (`g ∘ h` is), hence closed, hence a homeomorphism.
Source: Mathlib `isProperMap_fst_of_compactSpace`, `isProperMap_of_comp_of_t2`,
`Equiv.toHomeomorphOfContinuousClosed`. -/
theorem homeomorph_of_continuous_bijective_over {P K Y : Type} [TopologicalSpace P]
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace Y] [T2Space Y]
    {h : P × K → Y} (hc : Continuous h) (hb : Function.Bijective h) {g : Y → P}
    (hg : Continuous g) (hgh : ∀ q, g (h q) = q.1) :
    ∃ Φ : P × K ≃ₜ Y, ⇑Φ = h :=
  HurwitzFamilyTrivialisationProofs.homeomorph_of_continuous_bijective_over_aux hc hb hg hgh

example {P K : Type} [TopologicalSpace P] [TopologicalSpace K] [CompactSpace K] [T2Space P]
    [T2Space K] : ∃ Φ : P × K ≃ₜ P × K, ⇑Φ = id :=
  homeomorph_of_continuous_bijective_over continuous_id Function.bijective_id continuous_fst
    fun _ ↦ rfl

/-! ### The compiled derivations of i.2b-1 and i.2b-2 from the leaves -/

/-- **i.2b-1 from its leaves.** The conclusion of
`HurwitzFamilyPlumbingProofs.exists_outer_trivialisation_aux`, compiled from
`exists_base_ball`, `exists_ball_contraction`, `outer_isLocalHomeomorph`, `outer_isProperMap`,
`isCoveringMap_of_isLocalHomeomorph_of_isProperMap`, `covering_trivial_of_contraction` and
`fibre_outer_homeomorph`.
Source: the leaves above; weil-qsqrt3 v1.5, §6, proof of Theorem 6.2, TeX l. 369 (checked
against source). -/
theorem exists_outer_trivialisation_of_leaves [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖) :
    ∃ V : Set B, IsOpen V ∧ c ∈ V ∧ IsPreconnected V ∧
      (∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2) ∧
      ∃ Ψ : ↥V × ↥(outerRegion f (fun b ↦ p (β b)) c (ρ / 2)) ≃ₜ
          {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
            ρ / 2 < dist z (p (β c) j)},
        (∀ q, π (Ψ q).val = q.1.val) ∧ ∀ q, σ (Ψ q).val = f c q.2.val := by
  obtain ⟨δ, hδ, hball, hmove⟩ := HurwitzFamilyAtlas.exists_base_ball A hβ c hρ
  obtain ⟨hVo, hcV, hVc, K, hK0, hK1⟩ := exists_ball_contraction hβ c hδ hball
  have hsmall : ∀ t ∈ β ⁻¹' Metric.ball (β c) δ, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2 :=
    fun t ht j ↦ hmove (β t) ht j
  have hcov := isCoveringMap_of_isLocalHomeomorph_of_isProperMap
    (HurwitzFamilyAtlas.outer_isLocalHomeomorph A hβ c hρ hsmall)
    (HurwitzFamilyAtlas.outer_isProperMap A hπ c)
  obtain ⟨Ψ₀, hΨ₀⟩ := covering_trivial_of_contraction hcov ⟨c, hcV⟩ K hK0
    (fun v ↦ Subtype.ext (hK1 v))
  obtain ⟨Θ, hΘ⟩ := HurwitzFamilyAtlas.fibre_outer_homeomorph A c (ρ := ρ) hcV
  let Θ' : ↥(outerRegion f (fun b ↦ p (β b)) c (ρ / 2)) ≃ₜ
      {y : {x : X // π x ∈ β ⁻¹' Metric.ball (β c) δ ∧ ∀ (j : Fin r) (z : ℂ),
          σ x = (z : OnePoint ℂ) → ρ / 2 < dist z (p (β c) j)} //
        (⟨π y.val, y.2.1⟩ : ↥(β ⁻¹' Metric.ball (β c) δ)) = ⟨c, hcV⟩} :=
    Θ.trans (Homeomorph.subtype (Homeomorph.refl _)
      (fun y ↦ ⟨fun hy ↦ Subtype.ext hy, fun hy ↦ congrArg Subtype.val hy⟩))
  refine ⟨β ⁻¹' Metric.ball (β c) δ, hVo, hcV, hVc, hsmall,
    (Homeomorph.prodCongr (Homeomorph.refl _) Θ').trans Ψ₀, fun q ↦ ?_, fun q ↦ ?_⟩
  · exact congrArg (fun z ↦ z.1.val) (hΨ₀ q.1 (Θ' q.2))
  · have hq := congrArg (fun z ↦ z.2.val) (hΨ₀ q.1 (Θ' q.2))
    refine hq.trans ?_
    change σ (Θ q.2).val.val = f c q.2.val
    rw [hΘ, A.sphere_fibre]

/-- **i.2b-2 from its leaves.** The conclusion of
`HurwitzFamilyPlumbingProofs.trivialisation_of_outer_aux`, compiled from `exists_moving_discs`,
`radial_extension` and `homeomorph_of_continuous_bijective_over`.
Source: the leaves above; weil-qsqrt3 v1.5, §6, proof of Theorem 6.2, TeX l. 369 (checked
against source). -/
theorem trivialisation_of_outer_of_leaves [FiniteDimensional ℂ E] [TopologicalSpace B]
    [T2Space X] [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (hβ : Topology.IsOpenEmbedding β)
    (hπ : IsProperMap π) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    {V : Set B} (hV : IsOpen V) (hcV : c ∈ V)
    (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2)
    (Ψ : ↥V × ↥(outerRegion f (fun b ↦ p (β b)) c (ρ / 2)) ≃ₜ
      {x : X // π x ∈ V ∧ ∀ (j : Fin r) (z : ℂ), σ x = (z : OnePoint ℂ) →
        ρ / 2 < dist z (p (β c) j)})
    (hΨπ : ∀ q, π (Ψ q).val = q.1.val) (hΨσ : ∀ q, σ (Ψ q).val = f c q.2.val) :
    ∃ V' : Set B, IsOpen V' ∧ c ∈ V' ∧ V' ⊆ V ∧
      ∃ Φ : ↥V' × C c ≃ₜ {x : X // π x ∈ V'},
        (∀ q, π (Φ q).val = q.1.val) ∧
        ∀ q, q.2 ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) →
          σ (Φ q).val = f c q.2 := by
  obtain ⟨V₁, hV₁, hcV₁, hV₁V, m, idx, n, W, w, hW, hdisj, hσW, hinj, hsurj, hcov⟩ :=
    HurwitzFamilyAtlas.exists_moving_discs A hβ hπ c hρ hsep hV hcV hsmall
  obtain ⟨h, hcont, hπh, hinjh, hsurjh, hσh⟩ :=
    HurwitzFamilyAtlas.radial_extension A hβ hπ c hρ hsep hV hcV hsmall
    Ψ hΨπ hΨσ hV₁ hcV₁ hV₁V hW hdisj hσW hinj hsurj hcov
  let h' : ↥V₁ × C c → {x : X // π x ∈ V₁} := fun q ↦ ⟨h q, by rw [hπh]; exact q.1.2⟩
  have hc' : Continuous h' := hcont.subtype_mk _
  have hb' : Function.Bijective h' :=
    ⟨fun q q' hqq ↦ hinjh (congrArg Subtype.val hqq), fun x ↦
      let ⟨q, hq⟩ := hsurjh x.val x.2
      ⟨q, Subtype.ext hq⟩⟩
  have hg : Continuous (fun x : {x : X // π x ∈ V₁} ↦ (⟨π x.val, x.2⟩ : ↥V₁)) :=
    (hπ.continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨Φ, hΦ⟩ := homeomorph_of_continuous_bijective_over hc' hb' hg
    (fun q ↦ Subtype.ext (hπh q))
  refine ⟨V₁, hV₁, hcV₁, hV₁V, Φ, fun q ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hΦ]
    exact hπh q
  · rw [hΦ]
    exact hσh q hq

#print axioms HurwitzFamilyAtlas.exists_base_ball
#print axioms exists_ball_contraction
#print axioms HurwitzFamilyAtlas.outer_isProperMap
#print axioms isCoveringMap_of_isLocalHomeomorph_of_isProperMap
#print axioms HurwitzFamilyAtlas.fibre_outer_homeomorph
#print axioms homeomorph_of_continuous_bijective_over
#print axioms exists_outer_trivialisation_of_leaves
#print axioms trivialisation_of_outer_of_leaves

end HodgeLean.Foundations.Program.HurwitzFamilyTrivialisation
