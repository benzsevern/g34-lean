module

public import HodgeLean.Foundations.Library.Representation.SupplierSimpleCharacterLattice

/-! Coordinates detecting the distinct simple characters. -/
@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory HodgeLean.Papers
attribute [local instance] Classical.decEq

/-- The character pairing with a fixed right argument, bundled as a linear functional.
Source: Serre, Linear Representations of Finite Groups, §2.3, character orthogonality. -/
def supplierCharacterCoordinate {k G : Type*} [Field k] [Group G] [Fintype G]
    (ψ : G → k) : (G → k) →ₗ[k] k :=
  (Fintype.card G : k)⁻¹ • ∑ g : G, ψ g⁻¹ • (LinearMap.proj g)

/-- The coordinate functional retains the original normalized character pairing.
Source: Serre, Linear Representations of Finite Groups, §2.3. -/
theorem supplier_characterCoordinate_apply {k G : Type*} [Field k] [Group G] [Fintype G]
    (ψ f : G → k) : supplierCharacterCoordinate ψ f = papersInner f ψ := by
  simp only [supplierCharacterCoordinate, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.proj_apply, smul_eq_mul, papersInner]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact mul_comm _ _

/-- Distinct simple characters are linearly independent, indexed by their actual functions
 so that isomorphic copies are not counted twice.
Source: Serre, Linear Representations of Finite Groups, §2.3, character orthogonality. -/
theorem supplier_simple_characters_independent {k G : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Fintype G] :
    LinearIndependent k (fun f : {f : G → k // ∃ V : FDRep k G, Simple V ∧ f = V.character} =>
      (f : G → k)) := by
  classical
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  apply linearIndependent_iff'.mpr
  intro s c hsum i hi
  obtain ⟨V, hV, hiV⟩ := i.property
  let _ : Simple V := hV
  have hdelta (j : {f : G → k // ∃ W : FDRep k G, Simple W ∧ f = W.character}) :
      supplierCharacterCoordinate V.character (j : G → k) = if j = i then 1 else 0 := by
    by_cases hj : j = i
    · subst j
      rw [if_pos rfl, hiV, supplier_characterCoordinate_apply, papersInner,
        Fintype.card_eq_nat_card, FDRep.char_orthonormal,
        if_pos (show Nonempty (V ≅ V) from ⟨Iso.refl V⟩)]
    · obtain ⟨W, hW, hjW⟩ := j.property
      let _ : Simple W := hW
      have hno : ¬ Nonempty (W ≅ V) := by
        rintro ⟨e⟩
        exact hj (Subtype.ext (hjW.trans ((FDRep.char_iso e).trans hiV.symm)))
      rw [if_neg hj, hjW, supplier_characterCoordinate_apply, papersInner,
        Fintype.card_eq_nat_card, FDRep.char_orthonormal, if_neg hno]
  have he := congrArg (supplierCharacterCoordinate V.character) hsum
  simpa [hdelta, hi] using he

end HodgeLean.Foundations.Program.G34Native
