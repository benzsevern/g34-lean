module

public import HodgeLean.Foundations.Program.SchoenCycleGeometryDefs
public import HodgeLean.Foundations.Program.CyclotomicWeilDefs

@[expose] public section

/-! # Supplier chart records, group-generic
The supplier record over an arbitrary finite group, with the coordinate action, the residual
translation and the cyclotomic character value. G32's `g32p_Supplier` maps into it by
`g32p_Supplier.toChart` (`G32SupplierChart`); G34's `OrderedSupplierRank.chart` is a value of it.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Program

/-- Finite-group character and the retained branch tuple for cyclic-cover charts.
Source: G34 v1.5, §4.1 and Lemma 4.4; Schoen (1988), §1.
Example: the group and tuple are parameters, so no reflection group is selected. -/
structure SupplierChartData (G : Type) [Group G] where
  H : Subgroup G
  m : ℕ
  three_le : 3 ≤ m
  χ : H →* Multiplicative (ZMod m)
  surjective : Function.Surjective χ
  classList : List G

instance {G : Type} [Group G] (S : SupplierChartData G) : NeZero S.m :=
  ⟨by have := S.three_le; omega⟩

/-- Coordinate action: output coordinate i is a(v i) of input coordinate σ⁻¹ i.
The supplier equivalence retains the residual generator of the curve interface.
Source: Schoen (1988), §1, p. 5, and §2, p. 12. -/
def supplierChart_s2_action {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (h : ℕ) (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h)) :
    g3_power Y h ⟶ g3_power Y h :=
  s2_lift h (fun i => g3_proj Y h (σ.symm i) ≫ a (e.symm (.ofAdd (v i))))

example {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (v : Fin 0 → ZMod S.m) (σ : Equiv.Perm (Fin 0)) :
    supplierChart_s2_action S Y a e 0 v σ = CartesianMonoidalCategory.toUnit _ := rfl

/-- A residual translation lifts to the first coordinate, requiring positive power.
Source: Schoen (1988), §1, p. 5, the map δ. -/
def supplierChart_s2_delta {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (h : ℕ) (hh : 0 < h) (t : ZMod S.m) :
    Fin h → ZMod S.m := fun i => if i = ⟨0, hh⟩ then t else 0

example {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (t : ZMod S.m) : supplierChart_s2_delta S 1 (by omega) t 0 = t :=
  ite_eq_left rfl

end HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.SupplierDeterminant

/-- Cyclotomic scalar for the character of the retained cyclic quotient.
Source: G34 v1.5, §4.1, the character of the cyclic quotient. -/
def supplier_fieldValue {G : Type} [Group G] (S : SupplierChartData G) (u : S.H) :
    HodgeLean.Foundations.cyc_Field S.m :=
  IsCyclotomicExtension.zeta S.m ℚ (HodgeLean.Foundations.cyc_Field S.m) ^ (S.χ u).toAdd.val

example {G : Type} [Group G] (S : SupplierChartData G) : supplier_fieldValue S 1 = 1 := by
  simp only [supplier_fieldValue, map_one, toAdd_one, ZMod.val_zero, pow_zero]

example {G : Type} [Group G] (S : SupplierChartData G) (u : S.H)
    (hu : (S.χ u).toAdd.val = 1) :
    supplier_fieldValue S u = IsCyclotomicExtension.zeta S.m ℚ (HodgeLean.Foundations.cyc_Field S.m) := by
  rw [supplier_fieldValue, hu, pow_one]

end HodgeLean.Foundations.Program.SupplierDeterminant
