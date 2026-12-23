module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierInductionNat
public import HodgeLean.Foundations.Library.Representation.SupplierCyclotomicIndicators

@[expose] public section

/-! Natural-valued induced section functions and their cyclotomic coefficients. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open HodgeLean.Papers
attribute [local instance] Fintype.ofFinite Classical.propDecidable Classical.decEq

/-- A homomorphism to an abelian group gives a natural-valued class function by selecting
 one fiber and scaling by the order of that group.
Source: Serre, Linear Representations of Finite Groups, §10.3. -/
theorem supplier_scaled_fiber_class_function {G A : Type*} [Group G] [Group A]
    [IsMulCommutative A] (q : G →* A) (s : A) (n : ℕ) (h y : G) :
    (if q (y * h * y⁻¹) = s then n else 0) = (if q h = s then n else 0) := by
  have he : q (y * h * y⁻¹) = q h := by
    simp only [map_mul, map_inv]
    rw [mul_comm' (q y) (q h), mul_assoc, mul_inv_cancel, mul_one]
  rw [he]

/-- Natural coset counts of scaled abelian fibers lie in the cyclotomic induced lattice.
Source: Serre, Linear Representations of Finite Groups, §10.3, section indicator expansion. -/
theorem supplier_sectionNat_coefficient_mem {k G : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Fintype G] (ζ : k) (hζ : IsPrimitiveRoot ζ (Nat.card G))
    (S : Set (Subgroup G)) (H : Subgroup G) (hH : H ∈ S)
    (C : Subgroup G) [IsMulCommutative C] (q : H →* C) (s : C) :
    (fun g => (supplierInductionNat H (fun h => if q h = s then Nat.card C else 0) g : k)) ∈
      Submodule.span (Algebra.adjoin ℤ ({ζ} : Set k)).toSubring
        (supplierInducedCharacterLattice k G S : Set (G → k)) := by
  have hm := supplier_induced_section_coefficient_mem ζ hζ S H hH C q s
  have he : papersIndCF H (fun h => if q h = s then (Nat.card C : k) else 0) =
      fun g => (supplierInductionNat H (fun h => if q h = s then Nat.card C else 0) g : k) := by
    funext g
    have hn := supplier_induction_natCast (k := k) H
      (fun h => if q h = s then Nat.card C else 0)
      (fun h y => by
        convert supplier_scaled_fiber_class_function q s (Nat.card C) h y using 1 <;>
          split_ifs <;> rfl) g
    simpa only [Nat.cast_ite, Nat.cast_zero] using hn
  rw [he] at hm
  exact hm

end HodgeLean.Foundations.Program.G34Native
