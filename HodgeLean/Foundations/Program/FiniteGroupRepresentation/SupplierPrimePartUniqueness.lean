module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierPrimePartElements

@[expose] public section

/-! Uniqueness of the commuting prime-free and prime-power factors. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- In a commuting product, a factor of order prime to p is the prime-free factor whenever
 the other factor is annihilated by a power of p.
Source: Serre, Linear Representations of Finite Groups, §10.3; Nat.chineseRemainder. -/
theorem supplier_primeFreePart_of_commuting {G : Type*} [Group G] [Finite G]
    (p : ℕ) (hp : p.Prime) {s u : G} (hc : Commute s u)
    (hs : ¬ p ∣ orderOf s) {a : ℕ} (hu : u ^ p ^ a = 1) :
    supplierPrimeFreePart p hp (s * u) = s := by
  let n := orderOf (s * u)
  have hn : n ≠ 0 := (orderOf_pos (s * u)).ne'
  have hcop : Nat.Coprime (orderOf s) (orderOf u) :=
    (((Nat.Prime.coprime_iff_not_dvd hp).mpr hs).symm.pow_right a).of_dvd_right
      (orderOf_dvd_of_pow_eq_one hu)
  have hord : n = orderOf s * orderOf u := hc.orderOf_mul_eq_mul_orderOf_of_coprime hcop
  have hsd : orderOf s ∣ n := by rw [hord]; exact dvd_mul_right _ _
  have hud : orderOf u ∣ n := by rw [hord]; exact dvd_mul_left _ _
  have hsQ : Nat.Coprime (orderOf s) (ordProj[p] n) :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hs).symm.pow_right (n.factorization p)
  have huR : Nat.Coprime (orderOf u) (ordCompl[p] n) :=
    ((Nat.coprime_ordCompl hp hn).pow_left a).of_dvd_left (orderOf_dvd_of_pow_eq_one hu)
  have hsR : orderOf s ∣ ordCompl[p] n := hsQ.dvd_of_dvd_mul_left (by
    rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hsd)
  have huQ : orderOf u ∣ ordProj[p] n := huR.dvd_of_dvd_mul_right (by
    rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hud)
  have heS : s ^ supplierPrimeFreeExponent p n hp hn = s := by
    simpa only [pow_one] using pow_eq_pow_of_modEq
      (supplier_primeFreeExponent_residues p n hp hn).1 (orderOf_dvd_iff_pow_eq_one.mp hsR)
  have heU : u ^ supplierPrimeFreeExponent p n hp hn = 1 := by
    simpa only [pow_zero] using pow_eq_pow_of_modEq
      (supplier_primeFreeExponent_residues p n hp hn).2 (orderOf_dvd_iff_pow_eq_one.mp huQ)
  change (s * u) ^ supplierPrimeFreeExponent p n hp hn = s
  rw [hc.mul_pow, heS, heU, mul_one]

end HodgeLean.Foundations.Program.G34Native
