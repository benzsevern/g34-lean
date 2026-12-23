module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierCentralizerProjection
public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierCentralizerIndex
public import HodgeLean.Foundations.Library.Representation.SupplierSectionPrimeValues
public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierSectionSupport
public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierInductionNatClass
public import HodgeLean.Foundations.Library.Representation.SupplierElementaryCharacterLattice

@[expose] public section

/-! Natural section functions attached to centralizer Sylow subgroups. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] Fintype.ofFinite Classical.propDecidable Classical.decEq

/-- The scaled cyclic fiber induced from the selected elementary subgroup. -/
def supplierCentralizerSectionNat {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (hp : p.Prime) (s : G) (hs : ¬ p ∣ orderOf s)
    (P : Sylow p (Subgroup.centralizer ({s} : Set G))) : G → ℕ :=
  supplierInductionNat (supplierCentralizerElementary p s P)
    (fun h => if supplierCentralizerProjection p hp s hs P h =
      ⟨s, Subgroup.mem_zpowers s⟩ then Nat.card (Subgroup.zpowers s) else 0)

/-- The scaled section belongs to the cyclotomic span of elementary induced characters.
Source: Serre, Linear Representations of Finite Groups, §10.3, cyclic indicator expansion. -/
theorem supplier_centralizerSectionNat_mem {k G : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Fintype G] (ζ : k) (hζ : IsPrimitiveRoot ζ (Nat.card G))
    (p : ℕ) (hp : p.Prime) (s : G) (hs : ¬ p ∣ orderOf s)
    (P : Sylow p (Subgroup.centralizer ({s} : Set G))) :
    (fun g => (supplierCentralizerSectionNat p hp s hs P g : k)) ∈
      Submodule.span (Algebra.adjoin ℤ ({ζ} : Set k)).toSubring
        (supplierElementaryCharacterLattice k G : Set (G → k)) := by
  unfold supplierElementaryCharacterLattice
  apply supplier_sectionNat_coefficient_mem ζ hζ
  exact ⟨p, hp, supplier_centralizerElementary_presentation p hp s hs P⟩

/-- A section is zero off the conjugacy class of its selected prime-free part.
Source: Serre, Linear Representations of Finite Groups, §10.3, p-sections. -/
theorem supplier_centralizerSectionNat_eq_zero {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (hp : p.Prime) (s : G) (hs : ¬ p ∣ orderOf s)
    (P : Sylow p (Subgroup.centralizer ({s} : Set G))) (x : G)
    (hx : ¬ IsConj (supplierPrimeFreePart p hp x) s) :
    supplierCentralizerSectionNat p hp s hs P x = 0 := by
  exact supplier_sectionNat_eq_zero p hp _ _ _
    (supplier_centralizerProjection_primeFreePart p hp s hs P)
    ⟨s, Subgroup.mem_zpowers s⟩ x hx

/-- On its selected section the value is prime to p.
Source: Serre, Linear Representations of Finite Groups, §10.3, Sylow fixed-coset count. -/
theorem supplier_centralizerSectionNat_not_dvd {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (hp : p.Prime) (s : G) (hs : ¬ p ∣ orderOf s)
    (P : Sylow p (Subgroup.centralizer ({s} : Set G))) (x : G)
    (hx : supplierPrimeFreePart p hp x = s) :
    ¬ p ∣ supplierCentralizerSectionNat p hp s hs P x := by
  apply supplier_sectionNat_not_dvd p hp _ _ _
    (supplier_centralizerProjection_primeFreePart p hp s hs P)
    ⟨s, Subgroup.mem_zpowers s⟩
    (show s ∈ supplierCentralizerElementary p s P from
      ⟨(⟨s, Subgroup.mem_zpowers s⟩, 1), mul_one s⟩)
    (supplier_centralizerElementary_le p s P) P
    (supplier_sylow_le_centralizerElementary p s P) x hx
  simpa only [Nat.card_zpowers] using hs

/-- Conjugating the argument leaves the selected section count unchanged.
Source: Serre, Linear Representations of Finite Groups, §7.2, induced class functions. -/
theorem supplier_centralizerSectionNat_conjugate {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (hp : p.Prime) (s : G) (hs : ¬ p ∣ orderOf s)
    (P : Sylow p (Subgroup.centralizer ({s} : Set G))) (x y : G) :
    supplierCentralizerSectionNat p hp s hs P (y * x * y⁻¹) =
      supplierCentralizerSectionNat p hp s hs P x := by
  apply supplier_inductionNat_conjugate
  intro h z
  convert supplier_scaled_fiber_class_function (supplierCentralizerProjection p hp s hs P)
    (⟨s, Subgroup.mem_zpowers s⟩ : Subgroup.zpowers s)
    (Nat.card (Subgroup.zpowers s)) h z using 1 <;> split_ifs <;> rfl

end HodgeLean.Foundations.Program.G34Native
