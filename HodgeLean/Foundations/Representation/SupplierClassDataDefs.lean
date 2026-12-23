module

public import HodgeLean.Papers.PapersSupplyDefs

@[expose] public section

/-! # Finite supplier numerical data

The orbit quotients and exponent definitions are the existing project definitions.
The rational genus expression records numerical cover data only.
-/

namespace HodgeLean.SupplierClassData

open HodgeLean.Papers

/-- The reduced inertia orders attached to the nonzero exponent multiset.
Source: TT v0.16, §3.1; QI, Lemma 4.5 (reduced orders). -/
def reducedOrders (m : ℕ) (α : Multiset (ZMod m)) : Multiset ℕ :=
  α.map fun a => m / Nat.gcd m a.val

example : reducedOrders 6 {2, 3} = {3, 2} := by decide

/-- Riemann–Hurwitz numerical expression for the genus of the intermediate quotient.
Here `b` is the base genus and the index is the degree of the intermediate cover.
No geometric genus identification is included.
Source: TT v0.16, Lemma 3.3, proof; G34 v1.5, Lemma 4.2. -/
noncomputable def quotientGenus {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (b : ℕ) (gs : List G) : ℚ :=
  1 + ((H.index : ℚ) * (2 * (b : ℚ) - 2) +
    (gs.map fun g => (H.index : ℚ) -
      Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H)))).sum) / 2

example : quotientGenus (⊤ : Subgroup Unit) 2 [] = 2 := by
  norm_num [quotientGenus]

/-- The integer `h = 2q − 2 + s` used in supplier admissibility.
Source: TT v0.16, §3.1, Definition 3.1; G34 v1.5, §4. -/
def supplierH (q s : ℕ) : ℤ := 2 * (q : ℤ) - 2 + s

example : supplierH 0 1 = -1 := by norm_num [supplierH]

end HodgeLean.SupplierClassData
