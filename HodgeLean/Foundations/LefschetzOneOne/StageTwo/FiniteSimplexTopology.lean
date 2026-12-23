module

public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section

/-! Actual finite singular simplices as convex topological spaces. -/
noncomputable section
set_option maxHeartbeats 200000
open Convexity Topology
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual finite simplex is homeomorphic to its specified convex coordinate simplex.
Source: Mathlib StdSimplex.isEmbedding_toFun_comp_weights and StdSimplex.range_toFun_comp_weights. -/
def finiteSimplexHomeomorph (n : ℕ) :
    StdSimplex ℝ (Fin (n + 1)) ≃ₜ stdSimplex ℝ (Fin (n + 1)) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).toHomeomorph.trans
    (Homeomorph.setCongr (by
      rw [StdSimplex.range_toFun_comp_weights, stdSimplex_eq_inter]))

/-- Every actual finite singular simplex is contractible.
Source: Mathlib Convex.contractibleSpace and convex_stdSimplex. -/
theorem finiteSimplex_contractible (n : ℕ) : ContractibleSpace (StdSimplex ℝ (Fin (n + 1))) :=
  (finiteSimplexHomeomorph n).contractibleSpace_iff.mpr
    ((convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
      ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩)

/-- Every actual finite singular simplex is locally path connected.
Source: Mathlib Convex.locallyPathConnectedSpace and convex_stdSimplex. -/
theorem finiteSimplex_locallyPathConnected (n : ℕ) :
    LocallyPathConnectedSpace (StdSimplex ℝ (Fin (n + 1))) := by
  letI := (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  exact (finiteSimplexHomeomorph n).symm.locallyPathConnectedSpace

#print axioms finiteSimplex_locallyPathConnected
#print axioms finiteSimplexHomeomorph
#print axioms finiteSimplex_contractible
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
