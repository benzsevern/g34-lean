module

public import HodgeLean.Foundations.Library.Representation.SupplierZeroRank

/-! Integral character bookkeeping before the geometric centralizer comparison. -/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

open CategoryTheory HodgeLean.Papers

variable {k G ι κ : Type*} [Field k] [CharZero k] [Group G] [Fintype G]

/-- Multiplicity coordinates of an actual representation in the full integral/mod-two lattice.
Source: G34 v1.5, §5, proof of Theorem 5.1, “A homomorphism”. -/
def supplierIntegralCharacter
    (τ τbar : ι → FDRep k G) (η : κ → FDRep k G) (V : FDRep k G) :
    (ι → ℤ) × (κ → ZMod 2) :=
  (fun i => (Module.finrank k (τ i ⟶ V) : ℤ) - Module.finrank k (τbar i ⟶ V),
   fun j => (Module.finrank k (η j ⟶ V) : ZMod 2))

/-- The field-valued pairing remembers the integer multiplicities before reduction modulo two.
Source: Serre, Linear Representations of Finite Groups, §2.3, Theorem 3. -/
theorem supplier_inner_eq_hom (V W : FDRep k G) :
    papersInner V.character W.character = (Module.finrank k (W ⟶ V) : k) := by
  simpa only [papersInner, Fintype.card_eq_nat_card] using
    FDRep.scalar_product_char_eq_finrank_equivariant W V

/-- A character decomposition yields an equality in the integer/mod-two lattice.
No reduction of the torsion coordinates to complex numbers occurs.
Source: G34 v1.5, Theorem 5.1, proof, “A homomorphism” and “Brauer induction”. -/
theorem supplier_integral_brauer
    (τ τbar : ι → FDRep k G) (η : κ → FDRep k G) (σ : FDRep k G)
    {N : ℕ} (Hs : Fin N → Subgroup G) [∀ i, Fintype (Hs i)]
    (lam : (i : Fin N) → Hs i →* kˣ) (n : Fin N → ℤ)
    (hbrauer : ∀ g, σ.character g =
      ∑ i, (n i : k) * papersIndCF (Hs i) (papersLinChar (lam i)) g) :
    supplierIntegralCharacter τ τbar η σ =
      ∑ i, n i • papersA τ τbar η (Hs i) (lam i) := by
  have hb := papers_g34_a_brauer τ τbar η σ Hs lam n hbrauer
  apply Prod.ext
  · funext j
    have hf := congrArg (fun a => a.1 j) hb
    simp only [papersACF, supplier_inner_eq_hom, Prod.fst_sum,
      Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul] at hf
    simp only [supplierIntegralCharacter, Prod.fst_sum, Finset.sum_apply,
      Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast hf
  · funext j
    have ht := congrArg (fun a => a.2 j) hb
    simp only [papersACF, supplier_inner_eq_hom, Prod.snd_sum,
      Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at ht
    have hz : (Module.finrank k (η j ⟶ σ) : ℤ) =
        ∑ i, n i * (papersMult (Hs i) (η j) (lam i) : ℤ) := by
      exact_mod_cast ht
    have hm := congrArg (fun z : ℤ => (z : ZMod 2)) hz
    simp only [supplierIntegralCharacter, Prod.snd_sum, Finset.sum_apply,
      Prod.smul_snd, Pi.smul_apply]
    change (Module.finrank k (η j ⟶ σ) : ZMod 2) =
      ∑ i, n i • (papersMult (Hs i) (η j) (lam i) : ZMod 2)
    simpa only [zsmul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hm

#print axioms supplier_inner_eq_hom
#print axioms supplier_integral_brauer

end HodgeLean.Foundations.Program.G34Native
