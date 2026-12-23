module

public import HodgeLean.Foundations.Program.SchoenTransferE1
public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTransferDefs
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTransferE1PrimitiveComponents

@[expose] public section

/-! # Supplier-chart retype of `SchoenTransferE1`
Group-generic copy, over `S : SupplierChartData G`, of `s4_e1_primitive_degree_one` from
`HodgeLean.Foundations.Program.SchoenTransferE1` (wrapper) and its body `s4_e1_primitive_degree_one_aux` from
`HodgeLean.Foundations.Program.SchoenTransferE1Proofs`, which are stated over `g32p_Supplier`. The pair is merged under
the wrapper's name; the proof is the original body with the supplier retyped; the originals are unchanged.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped TensorProduct DirectSum BigOperators CategoryTheory.MonObj
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- The primitive invariant subspace lies in the actual all-degree-one image.
Source: Schoen (1988), Hodge classes on self-products of a variety with an automorphism, Lemmas 1.1–1.2, pp. 5–6; Hatcher, Algebraic Topology, §3.2. -/
theorem s4_e1_primitive_degree_one {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hdim : TopologicalSpace.dim Y.left = 1) (h : ℕ) [IsIntegral (g3_power Y h).left] [Smooth (g3_power Y h).hom]
    [IsProjective (g3_power Y h).hom] (hh : 0 < h)
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a u ≫ a v) :
    SupplierTower.s4_invariantPrimitive S Y a e h hh ≤ LinearMap.range (s4_e1_oneCup Y h) := by
  exact SupplierTower.s4_e1_primitive_degree_one_of_kunneth S Y h hh a e
    (s4_e1_power_kunneth_aux Y hdim h h)

#print axioms SupplierTower.s4_e1_primitive_degree_one

end HodgeLean.Foundations.Program.SupplierTower
