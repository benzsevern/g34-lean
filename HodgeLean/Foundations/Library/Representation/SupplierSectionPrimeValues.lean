module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierSectionCentralizer
public import HodgeLean.Foundations.Library.Representation.SupplierSectionNat
public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierSylowFixedCosets

@[expose] public section

/-! Prime-to-p values of the scaled section functions. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open HodgeLean.Papers
attribute [local instance] Fintype.ofFinite Classical.propDecidable Classical.decEq

/-- A scaled section has value prime to p on its own section when its subgroup contains
 a centralizer Sylow subgroup and the scale is prime to p.
Source: Serre, Linear Representations of Finite Groups, §10.3, p-section construction. -/
theorem supplier_sectionNat_not_dvd {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (hp : p.Prime) (H C : Subgroup G) [IsMulCommutative C] (q : H →* C)
    (hq : ∀ h : H, supplierPrimeFreePart p hp (h : G) = (q h : G))
    (s : C) (hsH : (s : G) ∈ H)
    (hHZ : H ≤ Subgroup.centralizer ({(s : G)} : Set G))
    (P : Sylow p (Subgroup.centralizer ({(s : G)} : Set G)))
    (hPH : (P : Subgroup (Subgroup.centralizer ({(s : G)} : Set G))) ≤
      H.subgroupOf (Subgroup.centralizer ({(s : G)} : Set G)))
    (x : G) (hx : supplierPrimeFreePart p hp x = (s : G))
    (n : ℕ) (hn : ¬ p ∣ n) :
    ¬ p ∣ supplierInductionNat H (fun h => if q h = s then n else 0) x := by
  let _ : Fact p.Prime := ⟨hp⟩
  let Z := Subgroup.centralizer ({(s : G)} : Set G)
  have huZ : supplierPrimePowerPart p hp x ∈ Z := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [← hx]
    exact (supplier_primeParts_factorization p hp x).2.symm
  let u : Z := ⟨supplierPrimePowerPart p hp x, huZ⟩
  have hu : u ^ p ^ (orderOf x).factorization p = 1 := by
    apply Subtype.ext
    exact supplier_primePowerPart_annihilator p hp x
  have hxu : x = (s : G) * (u : G) := by
    simpa only [hx] using (supplier_primeParts_factorization p hp x).1.symm
  have hc := supplier_section_centralizer_value p hp H C q hq s hsH hHZ x hx u hxu n
  have he : supplierInductionNat H (fun h => if q h = s then n else 0) x =
      n * Nat.card {t : Z ⧸ H.subgroupOf Z // u • t = t} := by
    apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_mul]
    have hcast := supplier_induction_natCast (k := ℚ) H
      (fun h => if q h = s then n else 0)
      (fun h y => by
        convert supplier_scaled_fiber_class_function q s n h y using 1 <;>
          split_ifs <;> rfl) x
    simp only [Nat.cast_ite, Nat.cast_zero] at hcast
    exact hcast.symm.trans hc
  rw [he]
  exact fun h => (hp.dvd_mul.mp h).elim hn
    (supplier_sylow_fixedCosets_not_dvd p P _ hPH u hu)

end HodgeLean.Foundations.Program.G34Native
