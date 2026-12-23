module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteCrossHomologyZero

@[expose] public section

/-! # Actual tensor cycles in input degree zero
-/
noncomputable section
open CategoryTheory
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Insert a positive-degree cycle and a zero-dimensional cycle in their
original tensor bidegree.
Source: Hatcher, Algebraic Topology, §3.2, cross products of cycles. -/
def fixedLeftTensorCycleZero (X Y : TopCat.{0}) (p : ℕ)
    (c : (rationalChains X).X (p + 1))
    (hc : ((rationalChains X).d (p + 1) p).hom c = 0)
    (v : LinearMap.ker ((rationalChains Y).sc 0).g.hom) :
    LinearMap.ker ((rationalTensorChains X Y).sc ((p + 1) + 0)).g.hom :=
  ⟨tensorChainFixedLeft X Y (p + 1) 0 c v.1, by
    change ((rationalTensorChains X Y).d ((p + 1) + 0)
      ((ComplexShape.down ℕ).next ((p + 1) + 0))).hom _ = 0
    have hn : (ComplexShape.down ℕ).next ((p + 1) + 0) = p := by
      simp only [Nat.add_zero, ChainComplex.next_nat_succ]
    rw [hn]
    exact tensorChainFixedLeft_boundary_zero X Y p c hc v.1⟩

end HodgeLean.Foundations.Motives
