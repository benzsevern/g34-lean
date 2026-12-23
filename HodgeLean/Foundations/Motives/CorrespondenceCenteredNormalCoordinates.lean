module

public import HodgeLean.Foundations.Motives.CorrespondenceCenteredNormalChart
public import HodgeLean.Foundations.Motives.CorrespondenceChartNormalSupportPair
public import HodgeLean.Foundations.Motives.CorrespondencePointNormalIntersection

@[expose] public section

/-! # The literal normal and centered tangential coordinate maps
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The original tangential coordinates centered at the marked point.
Source: Bott--Tu, Differential Forms in Algebraic Topology, §6. -/
def chartCenteredTangentialCoordinateMap {M : Type} [TopologicalSpace M] {r p : ℕ}
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin p → ℂ))) (x : M)
    (U : Set M) (hUe : U ⊆ e.source) : C(U, Fin r → ℂ) :=
  ⟨fun y => (e y.val).1 - (e x).1,
    (((e.continuousOn.mono hUe).domRestrict).fst).sub continuous_const⟩

example {M : Type} [TopologicalSpace M] {r p : ℕ}
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin p → ℂ))) (x : M)
    (U : Set M) (hUe : U ⊆ e.source) (hx : x ∈ U) :
    chartCenteredTangentialCoordinateMap e x U hUe ⟨x, hx⟩ = 0 := sub_self _

/-- Appending the original normal and centered tangential coordinates is
exactly the full centered normal chart, with its original coordinate order.
Source: Bott--Tu, §6; the actual complex-linear permutation and translation. -/
theorem centeredNormalChart_coordinates {M : Type} [TopologicalSpace M] {r p : ℕ}
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin p → ℂ))) (x : M)
    (hx : (e x).2 = 0) (U : Set M) (hUe : U ⊆ e.source) (y : U) :
    hc9k_appendCoordinates (chartNormalCoordinateMap e U hUe)
      (chartCenteredTangentialCoordinateMap e x U hUe) y = centeredNormalChart e x y.val := by
  change Fin.append (e y.val).2 ((e y.val).1 - (e x).1) =
    Fin.append (e y.val).2 (e y.val).1 - Fin.append (e x).2 (e x).1
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, Pi.sub_apply, hx, Pi.zero_apply, sub_zero]
  · simp only [Fin.append_right, Pi.sub_apply]

/-- The actual centered coordinate chart gives the point-complement map into
its intersecting normal and tangential supports.
Source: Hatcher, Algebraic Topology, §2.1; Bott--Tu, §6. -/
def centeredNormalPointIntersectionPair {M : Type} [TopologicalSpace M] {r p : ℕ}
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin p → ℂ))) (x : M)
    (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (U : Set M) (hUe : U ⊆ e.source) :
    neighborhoodPointComplementPair U x ⟶
      TopPair.ofSubset (X := TopCat.of U)
        ((ccm17_zeroSupport (TopCat.of U) p (chartNormalCoordinateMap e U hUe) ⊓
          ccm17_zeroSupport (TopCat.of U) r
            (chartCenteredTangentialCoordinateMap e x U hUe) : Closeds U) : Set U)ᶜ :=
  pointNormalIntersectionPair (TopCat.of M) U x p r
    (chartNormalCoordinateMap e U hUe) (chartCenteredTangentialCoordinateMap e x U hUe) (by
      intro y hf hg
      apply e.injOn (hUe y.property) hx
      apply Prod.ext
      · exact sub_eq_zero.mp hg
      · exact hf.trans hx0.symm)

example {M : Type} [TopologicalSpace M] {r p : ℕ}
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin p → ℂ))) (x : M)
    (hx : x ∈ e.source) (hx0 : (e x).2 = 0)
    (U : Set M) (hUe : U ⊆ e.source) (y : U) :
    (centeredNormalPointIntersectionPair e x hx hx0 U hUe).hom.right y = y := rfl

end HodgeLean.Foundations.Motives
