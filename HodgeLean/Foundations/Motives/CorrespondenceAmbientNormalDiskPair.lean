module

public import HodgeLean.Adapters.NormalConeB4aGysinNormalDisk

@[expose] public section

/-! # The actual normal-fibre disk mapped into the original ambient support pair
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original normal-fibre disk maps directly into the original ambient
support complement pair, retaining its literal inverse-chart parametrization.
Source: Bott--Tu, Differential Forms in Algebraic Topology, §6. -/
def ambientNormalDiskPair {M : Type} [TopologicalSpace M] (r c : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) (x : M)
    (V : Set (Fin c → ℂ)) (hV : ∀ v ∈ V, ((e x).1, v) ∈ e.target) :
    neighborhoodPointComplementPair V 0 ⟶ TopPair.ofSubset (X := TopCat.of M) Sᶜ :=
  chartNormalFiberPair c e S hS (e x).1 e.source V
    (fun v hv => ⟨hV v hv, e.map_target (hV v hv)⟩) ≫
      a3b4_neighborhoodPairMap e.source S

/-- Mapping the same actual normal disk through any containing neighbourhood
retains the original ambient disk pair map.
Source: Hatcher, Algebraic Topology, §2.1, maps of pairs. -/
theorem chartNormalFiberPair_to_ambientNormalDiskPair
    {M : Type} [TopologicalSpace M] (r c : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) (x : M)
    (W : Set M) (V : Set (Fin c → ℂ))
    (hV : ∀ v ∈ V, ((e x).1, v) ∈ e.target ∧ e.symm ((e x).1, v) ∈ W) :
    chartNormalFiberPair c e S hS (e x).1 W V hV ≫ a3b4_neighborhoodPairMap W S =
      ambientNormalDiskPair r c e S hS x V (fun v hv => (hV v hv).1) := by
  apply MorphismProperty.Arrow.Hom.ext <;> ext v <;> rfl

end HodgeLean.Foundations.Motives
