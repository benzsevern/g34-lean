module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hurwitz.SphereProdDefs
import HodgeLean.Foundations.Library.Hurwitz.SphereProdProofs

/-! A step of `lem:gm` (G34 v1.5: near a branch point a tame cover is `z ↦ zᵉ`), in the topological
form that later steps use, for the map `p = (projection, sphere) : Total → B × ℙ¹` of a
`TopologicalCoverFamily`: `p` is proper; `p` has finite fibres when the deck group is finite; and,
implication from a moving power chart (`IsMovingPowerChart`, read through an open embedding into the
total space), every point over the chart's branch value has arbitrarily small open neighbourhoods
whose part off the branch value is connected; with all branch values removed, every point of the
total space has a basis of such neighbourhoods (`sphereProd_hloc`, the form unit C4 reads), using
local connectedness of the total space. Not claimed: the existence of moving power charts for any
particular family, the sheaf statements of S2/S3 (units C4, C5). -/

public section

noncomputable section

open Filter Topology
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Program.BranchedFamilyCharts

namespace HodgeLean.Foundations.Library.Hurwitz

/-- **`p` is proper.** The map `p = (projection, sphere) : Total → B × ℙ¹` of a topological
family of sphere covers is a proper map: a limit of `p` along an ultrafilter lifts through the
proper projection, and the sphere value is fixed by continuity and uniqueness of limits in `ℙ¹`.
Source: weil-qsqrt3 v1.5, §8.1, proof of Lemma `lem:gm`, TeX l. 472 (the finite map
`p : 𝒞 → B × ℙ¹`; checked against source); Mathlib `isProperMap_iff_ultrafilter`,
`TopologicalCoverFamily.proper`.
PAPER: lem:gm proof l.471. -/
theorem TopologicalCoverFamily.sphereProd_isProperMap {B G : Type} [TopologicalSpace B]
    [Group G] {r : ℕ} {cover : B → GaloisCurveCover G r} (T : TopologicalCoverFamily cover) :
    IsProperMap T.sphereProd :=
  TopologicalCoverFamily.sphereProd_isProperMap_aux T

/-- **`p` has finite fibres.** For a finite deck group, every fibre of `p = (projection, sphere)` is
finite: it is the image of a fibre of the Galois cover map `(cover b).map`, which is one deck orbit.
Source: weil-qsqrt3 v1.5, §8.1, proof of Lemma `lem:gm`, TeX l. 472 (the finite map `p`; checked
against source); Forster, Lectures on Riemann Surfaces, GTM 81 (1981), §4 (Galois covers: the deck
group is transitive on fibres; citation not checked against the text); the field `galois` of
`GaloisCurveCover`. PAPER: lem:gm proof l.471. -/
theorem TopologicalCoverFamily.sphereProd_finite_fibres {B G : Type} [TopologicalSpace B]
    [Group G] [Finite G] {r : ℕ} {cover : B → GaloisCurveCover G r}
    (T : TopologicalCoverFamily cover) (q : B × OnePoint ℂ) :
    (T.sphereProd ⁻¹' {q}).Finite :=
  TopologicalCoverFamily.sphereProd_finite_fibres_aux T q

/-- **Connected punctured neighbourhoods, from moving power charts.** Let `ι : X → Total` be an
open embedding and `φ` a moving power chart on `X` (`σ = a(β(π x)) + wⁿ`, `n > 0`, for the
projection and sphere map read through `ι`). Every point `ι y` with `y` in the chart and
`σ(ι y) = a(β(π(ι y)))` has, inside any neighbourhood, an open neighbourhood `W` whose part
off the branch value, `W ∩ p⁻¹{(b, s) | s ≠ a(β b)}`, is connected (it is a ball times a
punctured disc in the chart).
Source: weil-qsqrt3 v1.5, §8.1, proof of Lemma `lem:gm`, TeX l. 472 (near a branch point a tame
cover is `z ↦ zᵉ`; checked against source); Forster, Lectures on Riemann Surfaces, GTM 81 (1981),
§2, Thm. 2.1 (local normal form; citation not checked against the text); `movingPowerChart_exists`
(`BranchedFamilyCharts.lean`). PAPER: lem:gm proof l.471. -/
theorem TopologicalCoverFamily.sphereProd_punctured_nhds_connected {B G : Type}
    [TopologicalSpace B] [Group G] {r : ℕ} {cover : B → GaloisCurveCover G r}
    (T : TopologicalCoverFamily cover) {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] {ι : X → T.Total} (hι : Topology.IsOpenEmbedding ι) {β : B → E}
    {a : E → ℂ} {n : ℕ} (hn : 0 < n) {φ : OpenPartialHomeomorph X (E × ℂ)}
    (hφ : IsMovingPowerChart β (T.projection ∘ ι) (T.sphere ∘ ι) a n φ) {y : X}
    (hy : y ∈ φ.source)
    (hya : T.sphere (ι y) = ((a (β (T.projection (ι y))) : ℂ) : OnePoint ℂ))
    {U : Set T.Total} (hU : U ∈ 𝓝 (ι y)) :
    ∃ W ⊆ U, IsOpen W ∧ ι y ∈ W ∧
      IsConnected (W ∩ T.sphereProd ⁻¹' {q | q.2 ≠ ((a (β q.1) : ℂ) : OnePoint ℂ)}) :=
  TopologicalCoverFamily.sphereProd_punctured_nhds_connected_aux T hι hn hφ hy hya hU

/-- **The total space is locally connected.** If the base `B` is locally connected, so is the
total space of a topological family of sphere covers: it is covered by open sets homeomorphic to
open subsets of `B × C` with `C` a Riemann surface.
Paper silent on local connectedness of `𝒞`; standard: a space locally homeomorphic to
a product of locally connected spaces is locally connected (Mathlib
`ChartedSpace.locallyConnectedSpace`, `Prod.locallyConnectedSpace`,
`Topology.IsOpenEmbedding.locallyConnectedSpace`).
Source: weil-qsqrt3 v1.5, §8.1, setup of Lemma `lem:gm`, TeX l. 465 (`B` a connected complex
manifold, hence locally connected; checked against source); the field `local_product` of
`TopologicalCoverFamily`. PAPER: lem:gm proof l.471. -/
theorem TopologicalCoverFamily.locallyConnectedSpace_total {B G : Type} [TopologicalSpace B]
    [LocallyConnectedSpace B] [Group G] {r : ℕ} {cover : B → GaloisCurveCover G r}
    (T : TopologicalCoverFamily cover) : LocallyConnectedSpace T.Total :=
  TopologicalCoverFamily.locallyConnectedSpace_total_aux T

/-- **Connected punctured neighbourhood bases at every point (C4's `hloc`).** Let the branch
values be `p (β b) j` (`j : Fin m`), continuous in `b` and distinct for each `b`, let `B` be
locally connected, and let every point over a branch value lie in a moving power chart for that
value, read through an open embedding. Then every point `x` of the total space has a basis of
neighbourhoods `W` whose part over the complement `V` of all branch values,
`W ∩ p⁻¹ V`, is connected. Over a branch value `W` is the one-value neighbourhood of
`sphereProd_punctured_nhds_connected` shrunk inside the set free of the other branch values;
over no branch value `W` is a connected neighbourhood inside `p⁻¹ V`
(`locallyConnectedSpace_total`).
Source: weil-qsqrt3 v1.5, §8.1, proof of Lemma `lem:gm`, TeX l. 465 (`𝒰` the complement of the
branch divisor) and l. 472 (near a branch point a tame cover is `z ↦ zᵉ`; checked against
source); Forster, Lectures on Riemann Surfaces, GTM 81 (1981), §2, Thm. 2.1 (local normal form;
citation not checked against the text). PAPER: lem:gm proof l.471. -/
theorem TopologicalCoverFamily.sphereProd_hloc {B G : Type} [TopologicalSpace B]
    [LocallyConnectedSpace B] [Group G] {r : ℕ} {cover : B → GaloisCurveCover G r}
    (T : TopologicalCoverFamily cover) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {β : B → E} {m : ℕ} {p : E → Fin m → ℂ} (hp : Continuous fun b ↦ p (β b))
    (hinj : ∀ b, Function.Injective (p (β b)))
    (hchart : ∀ (x : T.Total) (j : Fin m),
      T.sphere x = ((p (β (T.projection x)) j : ℂ) : OnePoint ℂ) →
      ∃ (X : Type) (_ : TopologicalSpace X) (ι : X → T.Total) (n : ℕ)
        (φ : OpenPartialHomeomorph X (E × ℂ)) (y : X), Topology.IsOpenEmbedding ι ∧ 0 < n ∧
        IsMovingPowerChart β (T.projection ∘ ι) (T.sphere ∘ ι) (fun t ↦ p t j) n φ ∧
        y ∈ φ.source ∧ ι y = x)
    (x : T.Total) :
    (𝓝 x).HasBasis (fun W ↦ W ∈ 𝓝 x ∧
      IsConnected (W ∩ T.sphereProd ⁻¹' {q | ∀ j, q.2 ≠ ((p (β q.1) j : ℂ) : OnePoint ℂ)})) id :=
  TopologicalCoverFamily.sphereProd_hloc_aux T hp hinj hchart x

/-- The chart can live on the total space itself (`ι = id`). -/
example {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ} {cover : B → GaloisCurveCover G r}
    (T : TopologicalCoverFamily cover) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {β : B → E} {a : E → ℂ} {n : ℕ} (hn : 0 < n) {φ : OpenPartialHomeomorph T.Total (E × ℂ)}
    (hφ : IsMovingPowerChart β T.projection T.sphere a n φ) {y : T.Total} (hy : y ∈ φ.source)
    (hya : T.sphere y = ((a (β (T.projection y)) : ℂ) : OnePoint ℂ)) :
    ∃ W ⊆ (Set.univ : Set T.Total), IsOpen W ∧ y ∈ W ∧
      IsConnected (W ∩ T.sphereProd ⁻¹' {q | q.2 ≠ ((a (β q.1) : ℂ) : OnePoint ℂ)}) :=
  T.sphereProd_punctured_nhds_connected (ι := id) Topology.IsOpenEmbedding.id hn hφ hy hya
    Filter.univ_mem

end HodgeLean.Foundations.Library.Hurwitz
