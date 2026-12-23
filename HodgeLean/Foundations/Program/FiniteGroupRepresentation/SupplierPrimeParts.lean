module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierCoprimeSubgroups

@[expose] public section

/-! Prime-free and prime-power factors from Chinese remainder exponents. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The exponent selecting the prime-free factor is one modulo the prime-free order and
 zero modulo the prime-power order.
Source: Nat.chineseRemainder; Serre, Linear Representations of Finite Groups, §10.3. -/
def supplierPrimeFreeExponent (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) : ℕ :=
  (Nat.chineseRemainder (((Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)).symm)
    1 0).val

/-- The projection exponent has its two prescribed residues on the coprime factors.
Source: Nat.chineseRemainder. -/
theorem supplier_primeFreeExponent_residues (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    supplierPrimeFreeExponent p n hp hn ≡ 1 [MOD ordCompl[p] n] ∧
      supplierPrimeFreeExponent p n hp hn ≡ 0 [MOD ordProj[p] n] :=
  (Nat.chineseRemainder (((Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)).symm)
    1 0).property

/-- The residue equations yield the two exponent relations needed to annihilate the factors.
Source: Nat.chineseRemainder and Nat.ordProj_mul_ordCompl_eq_self. -/
theorem supplier_primeFreeExponent_power_relations (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    n ∣ supplierPrimeFreeExponent p n hp hn * ordCompl[p] n ∧
      supplierPrimeFreeExponent p n hp hn * ordProj[p] n ≡ ordProj[p] n [MOD n] := by
  have hs := supplier_primeFreeExponent_residues p n hp hn
  constructor
  · obtain ⟨d, hd⟩ := Nat.modEq_zero_iff_dvd.mp hs.2
    refine ⟨d, ?_⟩
    rw [hd]
    calc
      (ordProj[p] n * d) * ordCompl[p] n = (ordProj[p] n * ordCompl[p] n) * d := by ring
      _ = n * d := by rw [Nat.ordProj_mul_ordCompl_eq_self]
  · have he := Nat.ModEq.mul_right' (ordProj[p] n) hs.1
    simpa only [one_mul, Nat.mul_comm (ordCompl[p] n) (ordProj[p] n),
      Nat.ordProj_mul_ordCompl_eq_self] using he

end HodgeLean.Foundations.Program.G34Native
