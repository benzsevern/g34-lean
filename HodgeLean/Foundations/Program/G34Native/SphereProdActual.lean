module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.PrintedWindowActual
public import HodgeLean.Foundations.Library.Hurwitz.SphereProd
public import HodgeLean.Foundations.Library.Hurwitz.SphereProdChecks

/-! The three statements of unit C3 (`SphereProd.lean`) at one family, the actual printed
family `printedCommonWindowFamily actualCover actualMonodromy`: the map `p = (projection, sphere)`
is proper and has finite fibres, and every point of a window total over a printed branch position
has small open neighbourhoods whose part off that branch position is connected (from the
quadratic charts `printed_window_branch_patch_chart_actual`). This is the joint instance of the
hypotheses of C3 at one family, with C4's `hloc` form for the complement of all `20` printed
branch positions (`actual_sphereProd_hloc`). -/

public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.SphereProdActual

open MarkedCompactTotal (printedCommonWindowFamily)
open PrintedWindowHolomorphicFamily (windowTotal)
open PrintedWindowHurwitzFamily (positionPoly)
open HodgeLean.Foundations.Library.Hurwitz

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "F" => printedCommonWindowFamily actualCover actualMonodromy

/-- `p` is proper for the actual printed family.
Source: weil-qsqrt3 v1.5, §8.1, proof of Lemma `lem:gm`, TeX l. 472 (checked against source);
`TopologicalCoverFamily.sphereProd_isProperMap`. PAPER: lem:gm proof l.471. -/
theorem actual_sphereProd_isProperMap : IsProperMap (F).sphereProd :=
  (F).sphereProd_isProperMap

/-- `p` has finite fibres for the actual printed family (the printed reflection group is
finite, `printedReflectionGroup_finite`).
Source: weil-qsqrt3 v1.5, §8.1, proof of Lemma `lem:gm`, TeX l. 472 (checked against source);
`TopologicalCoverFamily.sphereProd_finite_fibres`. PAPER: lem:gm proof l.471. -/
theorem actual_sphereProd_finite_fibres (q : boundary_punctured 17 × OnePoint ℂ) :
    ((F).sphereProd ⁻¹' {q}).Finite :=
  (F).sphereProd_finite_fibres q

/-- Connected punctured neighbourhoods at the actual printed family: a point of a window total
over the open window `U` lying over the `j`-th printed branch position has, inside any
neighbourhood in the total space, an open neighbourhood whose part off that branch position is
connected. The moving power chart is `printed_window_branch_patch_chart_actual` (exponent `2`),
read through the open embedding of the window total.
Source: weil-qsqrt3 v1.5, §8.1, proof of Lemma `lem:gm`, TeX l. 472 (near a branch point a tame
cover is `z ↦ zᵉ`; checked against source); `TopologicalCoverFamily.sphereProd_punctured_nhds_connected`.
PAPER: lem:gm proof l.471. -/
theorem actual_sphereProd_punctured_nhds_connected {U : Set (boundary_punctured 17)}
    (hU : IsOpen U) (y : windowTotal actualCover actualMonodromy U) (j : Fin 20)
    (hy : (F).sphere y.val = ((positionPoly ((F).projection y.val).val j : ℂ) : OnePoint ℂ))
    {N : Set (F).Total} (hN : N ∈ 𝓝 y.val) :
    ∃ W ⊆ N, IsOpen W ∧ y.val ∈ W ∧
      IsConnected (W ∩ (F).sphereProd ⁻¹' {q | q.2 ≠ ((positionPoly q.1.val j : ℂ) : OnePoint ℂ)}) := by
  obtain ⟨φ, -, hyφ, hφ⟩ :=
    PrintedWindowActual.printed_window_branch_patch_chart_actual hU y j hy
  exact (F).sphereProd_punctured_nhds_connected (ι := Subtype.val)
    (β := fun b : boundary_punctured 17 ↦ b.val) (a := fun t ↦ positionPoly t j)
    (hU.preimage (F).continuous_projection).isOpenEmbedding_subtypeVal two_pos
    ⟨fun x hx ↦ hφ.1 x hx, fun x hx ↦ hφ.2 x hx⟩ hyφ hy hN

/-- The punctured polydisc base is locally connected (an open subset of `ℂ¹⁷`).
Source: Mathlib `IsOpen.locallyConnectedSpace`, `LocallyConvexSpace.toLocallyPathConnectedSpace`. -/
theorem actual_base_locallyConnectedSpace : LocallyConnectedSpace (boundary_punctured 17) :=
  (boundary_punctured 17).isOpen.locallyConnectedSpace

/-- Every point over a printed branch position lies in a moving power chart for that position
(exponent `2`), on the window total over the whole base, read through `Subtype.val`.
Source: weil-qsqrt3 v1.5, §8.1, proof of Lemma `lem:gm`, TeX l. 472 (near a branch point a tame
cover is `z ↦ zᵉ`; checked against source); `printed_window_branch_patch_chart_actual`.
PAPER: lem:gm proof l.471. -/
theorem actual_branch_chart (x : (F).Total) (j : Fin 20)
    (hx : (F).sphere x = ((positionPoly ((F).projection x).val j : ℂ) : OnePoint ℂ)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (ι : X → (F).Total) (n : ℕ)
      (φ : OpenPartialHomeomorph X ((Fin 17 → ℂ) × ℂ)) (y : X), Topology.IsOpenEmbedding ι ∧
      0 < n ∧ BranchedFamilyCharts.IsMovingPowerChart (fun b : boundary_punctured 17 ↦ b.val)
        ((F).projection ∘ ι) ((F).sphere ∘ ι) (fun t ↦ positionPoly t j) n φ ∧
      y ∈ φ.source ∧ ι y = x := by
  let y : windowTotal actualCover actualMonodromy Set.univ := ⟨x, Set.mem_univ _⟩
  obtain ⟨φ, -, hyφ, hφ⟩ :=
    PrintedWindowActual.printed_window_branch_patch_chart_actual isOpen_univ y j hx
  exact ⟨windowTotal actualCover actualMonodromy Set.univ, inferInstance, Subtype.val, 2, φ, y,
    (isOpen_univ.preimage (F).continuous_projection).isOpenEmbedding_subtypeVal, two_pos,
    ⟨fun z hz ↦ hφ.1 z hz, fun z hz ↦ hφ.2 z hz⟩, hyφ, rfl⟩

/-- **C4's `hloc` at the actual printed family.** Every point of the total space has a basis of
neighbourhoods `W` whose part off all `20` printed branch positions is connected.
Source: weil-qsqrt3 v1.5, §8.1, proof of Lemma `lem:gm`, TeX l. 465 and l. 472 (checked against
source); `TopologicalCoverFamily.sphereProd_hloc`, `actual_branch_chart`,
`MarkedFullBaseGlobalSheet.position_injective`. PAPER: lem:gm proof l.471. -/
theorem actual_sphereProd_hloc (x : (F).Total) :
    (𝓝 x).HasBasis (fun W ↦ W ∈ 𝓝 x ∧ IsConnected (W ∩ (F).sphereProd ⁻¹'
      {q | ∀ j, q.2 ≠ ((positionPoly q.1.val j : ℂ) : OnePoint ℂ)})) id :=
  haveI := actual_base_locallyConnectedSpace
  (F).sphereProd_hloc (β := fun b : boundary_punctured 17 ↦ b.val) (p := positionPoly)
    (PrintedWindowHurwitzFamily.positionPoly_analyticOnNhd.continuous.comp continuous_subtype_val)
    (fun b _ _ hij ↦ MarkedFullBaseGlobalSheet.position_injective b
      (congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) hij))
    actual_branch_chart x

/-- Joint instance in C4's binder shape: `actual_sphereProd_hloc` feeds the C4 stub, with `V` the
complement of the `20` printed branch positions as an `Opens`.
Source: `actual_sphereProd_hloc`; `SphereProdChecks.chainc_c3_c4_stub`. -/
theorem actual_hloc_feeds_c4 (x : (F).Total) {N : Set (F).Total} (hN : N ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ N ∧ IsConnected (W ∩ (F).sphereProd ⁻¹'
      {q | ∀ j, q.2 ≠ ((positionPoly q.1.val j : ℂ) : OnePoint ℂ)}) :=
  SphereProdChecks.chainc_c3_c4_stub (F).sphereProd
    ⟨{q | ∀ j, q.2 ≠ ((positionPoly q.1.val j : ℂ) : OnePoint ℂ)},
      SphereProdChecks.chainc_c3_branchFree_isOpen (β := fun b : boundary_punctured 17 ↦ b.val)
        (p := positionPoly)
        (PrintedWindowHurwitzFamily.positionPoly_analyticOnNhd.continuous.comp
          continuous_subtype_val)⟩
    actual_sphereProd_hloc x hN

/-- The three instances together. -/
example (q : boundary_punctured 17 × OnePoint ℂ) :
    IsProperMap (F).sphereProd ∧ ((F).sphereProd ⁻¹' {q}).Finite :=
  ⟨actual_sphereProd_isProperMap, actual_sphereProd_finite_fibres q⟩

#print axioms actual_sphereProd_isProperMap
#print axioms actual_sphereProd_finite_fibres
#print axioms actual_sphereProd_punctured_nhds_connected
#print axioms actual_sphereProd_hloc
#print axioms actual_hloc_feeds_c4

end HodgeLean.Foundations.Program.G34Native.SphereProdActual
