module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLocalSystemPullback
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCommutingLogs
public import HodgeLean.Foundations.Program.VariationHodgePeriod
public import Mathlib.Topology.Homotopy.Product

@[expose] public section


/-! # Coordinate monodromy on a product base -/
noncomputable section
open CategoryTheory
open scoped Classical
namespace HodgeLean.Foundations.Program

variable {ι X : Type*} [TopologicalSpace X]

/-- The coordinate loop class: vary one coordinate and retain all the other coordinates.
Source: Schmid, Invent. Math. 22 (1973), §4 (coordinate monodromy).
-/
def boundary_coordinateLoop (b : ι → X)
    (γ : ∀ i, Path.Homotopic.Quotient (b i) (b i)) (i : ι) :
    Path.Homotopic.Quotient b b :=
  Path.Homotopic.pi (fun k ↦ if k = i then γ k else 𝟙 (FundamentalGroupoid.mk (b k)))

/-- Distinct coordinate loops commute in the fundamental groupoid of the product.
Source: Hatcher, *Algebraic Topology*, Proposition 1.12 (fundamental group of a product).
-/
theorem boundary_coordinateLoop_commute (b : ι → X)
    (γ : ∀ i, Path.Homotopic.Quotient (b i) (b i)) (i j : ι) :
    (boundary_coordinateLoop b γ i).trans (boundary_coordinateLoop b γ j) =
      (boundary_coordinateLoop b γ j).trans (boundary_coordinateLoop b γ i) := by
  classical
  unfold boundary_coordinateLoop
  rw [Path.Homotopic.comp_pi_eq_pi_comp, Path.Homotopic.comp_pi_eq_pi_comp]
  congr 1
  funext k
  split_ifs <;>
    simp only [← FundamentalGroupoid.comp_eq, Category.id_comp, Category.comp_id]


/-- The monodromy on the fixed reference fibre associated to a coordinate loop.
Source: Schmid, Invent. Math. 22 (1973), §4.
-/
def boundary_coordinateT (L : d1_LocalSystem (ι → X)) (b : ι → X)
    (γ : ∀ i, Path.Homotopic.Quotient (b i) (b i)) (i : ι) :
    Module.End ℚ (L.fiber b) :=
  (L.transport (boundary_coordinateLoop b γ i)).toLinearMap

/-- Coordinate monodromy operators commute without an assumption about the local system.
Source: Schmid, Invent. Math. 22 (1973), §4; Hatcher, Proposition 1.12.
-/
theorem boundary_coordinateT_commute (L : d1_LocalSystem (ι → X)) (b : ι → X)
    (γ : ∀ i, Path.Homotopic.Quotient (b i) (b i)) (i j : ι) :
    Commute (boundary_coordinateT L b γ i) (boundary_coordinateT L b γ j) := by
  show _ * _ = _ * _
  ext x
  change L.transport (boundary_coordinateLoop b γ i)
    (L.transport (boundary_coordinateLoop b γ j) x) = _
  rw [← L.d1per_transport_trans, boundary_coordinateLoop_commute,
    L.d1per_transport_trans]
  rfl

/-- Unipotent coordinate monodromies give a commuting nilpotent logarithm family.
Source: Schmid, Invent. Math. 22 (1973), §4.
-/
theorem boundary_product_logs (L : d1_LocalSystem (ι → X)) (b : ι → X)
    (γ : ∀ i, Path.Homotopic.Quotient (b i) (b i))
    (hu : ∀ i, IsNilpotent (boundary_coordinateT L b γ i - 1)) :
    (∀ i, IsNilpotent (e1_logUnipotent (boundary_coordinateT L b γ i))) ∧
      ∀ i j, Commute (e1_logUnipotent (boundary_coordinateT L b γ i))
        (e1_logUnipotent (boundary_coordinateT L b γ j)) := by
  exact ⟨fun i ↦ e1_logUnipotent_isNilpotent_aux (hu i),
    fun i j ↦ boundary_commute_logs (boundary_coordinateT_commute L b γ i j)⟩

end HodgeLean.Foundations.Program
