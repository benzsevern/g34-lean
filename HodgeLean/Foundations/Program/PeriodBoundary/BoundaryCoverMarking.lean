module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLocalSystemPullback
public import HodgeLean.Foundations.Program.VariationHodgePeriod
public import Mathlib.Topology.Homotopy.Product

@[expose] public section


/-! # Flat markings on simply connected product covers -/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Program

/-- Products of simply connected spaces are simply connected.
Source: Hatcher, *Algebraic Topology*, Proposition 1.12.
-/
theorem boundary_simplyConnected_pi {ι : Type*} (X : ι → Type*)
    [∀ i, TopologicalSpace (X i)] [∀ i, SimplyConnectedSpace (X i)] :
    SimplyConnectedSpace (∀ i, X i) := by
  rw [simply_connected_iff_paths_homotopic]
  refine ⟨inferInstance, fun x y ↦ ⟨fun p q ↦ ?_⟩⟩
  rw [← Path.Homotopic.pi_proj p, ← Path.Homotopic.pi_proj q]
  congr 1
  funext i
  exact Subsingleton.elim _ _

variable {B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    [SimplyConnectedSpace C]

/-- The rational flat marking on a simply connected cover, to the specified reference fibre.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
def boundary_coverMarking (L : d1_LocalSystem B) (q : C(C, B)) (c₀ c : C) :
    L.fiber (q c) ≃ₗ[ℚ] L.fiber (q c₀) :=
  L.transport ((Path.Homotopic.Quotient.mk
    (PathConnectedSpace.somePath c c₀)).map q)

/-- Every path in the cover gives the same marking; no new reference fibre is chosen.
Source: Schmid, Invent. Math. 22 (1973), §4; Hatcher, §1.1.
-/
theorem boundary_coverMarking_path (L : d1_LocalSystem B) (q : C(C, B))
    (c₀ c : C) (δ : Path c c₀) :
    boundary_coverMarking L q c₀ c =
      L.transport ((Path.Homotopic.Quotient.mk δ).map q) := by
  unfold boundary_coverMarking
  congr 2
  exact Subsingleton.elim _ _

/-- Comparison along a lifted path, in particular any coordinate deck path.
The marking transports towards the reference fibre, so the loop acts inversely on marked
vectors when solving this equation for the marking at the translated point.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
theorem boundary_coverMarking_transition (L : d1_LocalSystem B) (q : C(C, B))
    (c₀ : C) {c d : C} (δ : Path c d) (x : L.fiber (q c)) :
    boundary_coverMarking L q c₀ d
      (L.transport ((Path.Homotopic.Quotient.mk δ).map q) x) =
        boundary_coverMarking L q c₀ c x := by
  let η := PathConnectedSpace.somePath d c₀
  rw [boundary_coverMarking_path L q c₀ d η,
    boundary_coverMarking_path L q c₀ c (δ.trans η)]
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
    Path.Homotopic.Quotient.mk_trans, L.d1per_transport_trans]

/-- The retained marking at the reference point is the identity.
Source: Schmid, Invent. Math. 22 (1973), §4.
-/
theorem boundary_coverMarking_self (L : d1_LocalSystem B) (q : C(C, B))
    (c₀ : C) (x : L.fiber (q c₀)) : boundary_coverMarking L q c₀ c₀ x = x := by
  rw [boundary_coverMarking_path L q c₀ c₀ (Path.refl c₀),
    ← Path.Homotopic.Quotient.mk_map]
  change L.transport (Path.Homotopic.Quotient.mk (Path.refl (q c₀))) x = x
  exact L.d1per_transport_refl _ x

end HodgeLean.Foundations.Program
