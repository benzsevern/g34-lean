module

public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SchoenTransferQ3SchemeOpen
public import HodgeLean.Foundations.Program.SupplierTower.SchoenTransferQ3OrbitTopology
public import HodgeLean.Foundations.Program.SupplierTower.SchoenSumZeroAction

/-! # Supplier-chart retype of `SchoenTransferQ3SchemeOpen`
Group-generic copies, over `S : SupplierChartData G`, of `s4_q3_retained_schemeMap_isOpenMap` (stated over
`g32p_Supplier` in `HodgeLean.Foundations.Program.SchoenTransferQ3SchemeOpen`). The proofs are the originals with the supplier
retyped (G34 Schoen step b, batch RT-6b); the originals are unchanged.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.Adapters
open scoped BigOperators Classical
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- Zariski openness of the specified retained finite map follows from its
original cyclic action identities and orbit fibres. -/
theorem s4_q3_retained_schemeMap_isOpenMap {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    (Y : Over (Spec ↧ℂ)) (N : ℕ)
    [LocallyOfFiniteType (g3_power Y N).hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a u ≫ a v)
    (W : Over (Spec ↧ℂ)) [LocallyOfFiniteType W.hom]
    (q : g3_power Y N ⟶ W) [IsFinite q.left]
    (hqsurj : Function.Surjective (Point.map q))
    (hqinv : ∀ (v : Fin N → ZMod S.m) (σ : Equiv.Perm (Fin N)),
      (∑ i, v i) = 0 → supplierChart_s2_action S Y a e N v σ ≫ q = q)
    (hqfib : ∀ x y : ComplexPoint (g3_power Y N),
      Point.map q x = Point.map q y →
        ∃ (v : Fin N → ZMod S.m) (σ : Equiv.Perm (Fin N)),
          (∑ i, v i) = 0 ∧ Point.map (supplierChart_s2_action S Y a e N v σ) x = y) :
    IsOpenMap q.left := by
  let I := {v : Fin N → ZMod S.m // (∑ i, v i) = 0} × Equiv.Perm (Fin N)
  apply s4_q3_scheme_open_of_point_orbits q hqsurj
    (fun t : I => SupplierTower.s2_coordinateActionIso S Y a e ha1
      (SupplierTower.s4_q3_action_reverse_mul S Y a e hamul) N t.1.1 t.2)
  · intro t
    exact hqinv _ _ t.1.2
  · intro x y hxy
    obtain ⟨v, σ, hv, hxy⟩ := hqfib x y hxy
    exact ⟨(⟨v, hv⟩, σ), hxy⟩

end HodgeLean.Foundations.Program.SupplierTower
