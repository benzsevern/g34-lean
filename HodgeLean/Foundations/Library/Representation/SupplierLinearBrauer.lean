module

public import HodgeLean.Foundations.Library.Representation.SupplierIntegralBrauer

/-! The one-dimensional case of the character decomposition, without an induction premise. -/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

open CategoryTheory HodgeLean.Papers

variable {k G : Type*} [Field k] [CharZero k] [Group G] [Fintype G]

local instance : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _

/-- A representation's determinant as a units-valued linear character.
Source: Serre, Linear Representations of Finite Groups, §1.1 (one-dimensional characters). -/
def supplierRepresentationDeterminant (σ : FDRep k G) : G →* kˣ :=
  (LinearMap.det.comp σ.ρ).toHomUnits

/-- In dimension one the determinant character is the representation's ordinary character.
Source: Serre, Linear Representations of Finite Groups, §§1.1, 2.1. -/
theorem supplier_linear_character (σ : FDRep k G) (hd : Module.finrank k σ = 1) (g : G) :
    (supplierRepresentationDeterminant σ g : k) = σ.character g := by
  obtain ⟨c, hc, _⟩ := (σ.ρ g).existsUnique_eq_smul_id_of_finrank_eq_one hd
  change LinearMap.det (σ.ρ g) = LinearMap.trace k σ (σ.ρ g)
  rw [hc, LinearMap.det_smul, LinearMap.det_id, map_smul,
    LinearMap.trace_id, hd]
  simp

/-- Inducing a class function from the whole group changes no value.
Source: Serre, Linear Representations of Finite Groups, §7.2, induced character formula. -/
theorem supplier_induce_top (f : G → k) (hf : ∀ g x, f (x * g * x⁻¹) = f g) (g : G) :
    papersIndCF (⊤ : Subgroup G) (papersRes ⊤ f) g = f g := by
  classical
  have hc : Fintype.card (⊤ : Subgroup G) = Fintype.card G :=
    Fintype.card_congr (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toEquiv
  unfold papersIndCF papersRes
  rw [hc]
  have hs : (∑ x : G, if hx : x * g * x⁻¹ ∈ (⊤ : Subgroup G) then
      f ((⟨x * g * x⁻¹, hx⟩ : (⊤ : Subgroup G)) : G) else 0) =
      (Fintype.card G : k) * f g := by
    calc
      _ = ∑ _ : G, f g := Finset.sum_congr rfl (fun x _ => by
        rw [dif_pos (Subgroup.mem_top _)]
        exact hf g x)
      _ = _ := by simp
  rw [hs, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- A rank-one representation has a one-term integral decomposition, supplied without hbrauer.
The general elementary-subgroup induction is separate from this initial case.
Source: Serre, Linear Representations of Finite Groups, §§1.1, 7.2 (induction from G itself). -/
theorem supplier_linear_brauer_decomposition (σ : FDRep k G) (hd : Module.finrank k σ = 1) :
    ∃ χ : (⊤ : Subgroup G) →* kˣ,
      (∀ g, σ.character g = papersIndCF ⊤ (papersLinChar χ) g) ∧
      0 < orderOf χ := by
  let χ := (supplierRepresentationDeterminant σ).comp (⊤ : Subgroup G).subtype
  refine ⟨χ, ?_, ?_⟩
  · intro g
    have hχ : papersLinChar χ = papersRes ⊤ σ.character := by
      funext h
      exact supplier_linear_character σ hd h
    rw [hχ, supplier_induce_top σ.character (fun g x => FDRep.char_conj σ g x)]
  · have hp : χ ^ Fintype.card (⊤ : Subgroup G) = 1 := by
      ext h
      simp only [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow, pow_card_eq_one,
        map_one]
    exact orderOf_pos_iff.mpr
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Fintype.card_pos, hp⟩)

#print axioms supplier_linear_character
#print axioms supplier_induce_top
#print axioms supplier_linear_brauer_decomposition

end HodgeLean.Foundations.Program.G34Native
