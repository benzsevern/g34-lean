module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierInductionCentralizerSum
public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierPrimePartTransport
public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierFixedCosetCharacter

@[expose] public section

/-! A section indicator induces from the centralizer of its selected prime-free element. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open HodgeLean.Papers
attribute [local instance] Fintype.ofFinite Classical.propDecidable Classical.decEq

/-- The induced section value is its scale times a fixed-coset count in the centralizer.
Source: Serre, Linear Representations of Finite Groups, §10.3, p-section construction. -/
theorem supplier_section_centralizer_value {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (hp : p.Prime) (H C : Subgroup G) (q : H →* C)
    (hq : ∀ h : H, supplierPrimeFreePart p hp (h : G) = (q h : G))
    (s : C) (hsH : (s : G) ∈ H)
    (hHZ : H ≤ Subgroup.centralizer ({(s : G)} : Set G))
    (x : G) (hx : supplierPrimeFreePart p hp x = (s : G))
    (u : Subgroup.centralizer ({(s : G)} : Set G)) (hxu : x = (s : G) * (u : G))
    (n : ℕ) :
    papersIndCF H (fun h => if q h = s then (n : ℚ) else 0) x =
      (n : ℚ) * (Nat.card {t : Subgroup.centralizer ({(s : G)} : Set G) ⧸
        H.subgroupOf (Subgroup.centralizer ({(s : G)} : Set G)) // u • t = t} : ℚ) := by
  let Z := Subgroup.centralizer ({(s : G)} : Set G)
  let K := H.subgroupOf Z
  have hf (y : G) (hm : y * x * y⁻¹ ∈ H) :
      q ⟨_, hm⟩ = s ↔ y ∈ Z := by
    have he := (hq ⟨_, hm⟩).symm.trans (supplier_primeParts_conjugate p hp y x).1
    rw [hx] at he
    constructor
    · intro h
      have hh : y * (s : G) * y⁻¹ = (s : G) := by
        rw [← he, h]
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      exact mul_inv_eq_iff_eq_mul.mp hh
    · intro h
      apply Subtype.ext
      rw [he]
      have hc := Subgroup.mem_centralizer_singleton_iff.mp h
      rw [hc, mul_inv_cancel_right]
  have hi (y : Z) :
      (y : G) * x * (y : G)⁻¹ ∈ H ↔ y * u * y⁻¹ ∈ K := by
    change (y : G) * x * (y : G)⁻¹ ∈ H ↔ (y : G) * (u : G) * (y : G)⁻¹ ∈ H
    have hc := Subgroup.mem_centralizer_singleton_iff.mp y.property
    rw [hxu]
    have he : (y : G) * ((s : G) * (u : G)) * (y : G)⁻¹ =
        (s : G) * ((y : G) * (u : G) * (y : G)⁻¹) := by
      rw [← mul_assoc, ← mul_assoc, hc]
      group
    rw [he, H.mul_mem_cancel_left hsH]
  have he : papersIndCF H (fun h => if q h = s then (n : ℚ) else 0) x =
      papersIndCF K (fun _ => (n : ℚ)) u := by
    apply supplier_induction_supporting_subgroup H Z hHZ
    · intro y hy
      by_cases hm : y * x * y⁻¹ ∈ H
      · rw [dif_pos hm, if_neg (fun h => hy ((hf y hm).mp h))]
      · rw [dif_neg hm]
    · intro y
      by_cases hm : (y : G) * x * (y : G)⁻¹ ∈ H
      · rw [dif_pos hm, if_pos ((hf y hm).mpr y.property), dif_pos ((hi y).mp hm)]
      · rw [dif_neg hm, dif_neg (fun h => hm ((hi y).mpr h))]
  rw [he]
  rw [← supplier_induction_trivial_fixedCosets (k := ℚ) K u]
  unfold papersIndCF
  have he : (∑ y : Z, if y * u * y⁻¹ ∈ K then (n : ℚ) else 0) =
      (n : ℚ) * ∑ y : Z, if y * u * y⁻¹ ∈ K then (1 : ℚ) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> simp
  change (Fintype.card K : ℚ)⁻¹ * (∑ y : Z, if y * u * y⁻¹ ∈ K then (n : ℚ) else 0) = _
  rw [he]
  simp only [dite_eq_ite]
  ring

end HodgeLean.Foundations.Program.G34Native
