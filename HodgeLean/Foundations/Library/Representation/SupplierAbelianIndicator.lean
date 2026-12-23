module

public import HodgeLean.Foundations.Program.FiniteGroupRepresentation.SupplierRegularCharacter
public import HodgeLean.Foundations.Library.Representation.SupplierSimpleCharacterLattice

@[expose] public section

/-! Scaled point indicators in cyclotomic spans of abelian group characters. -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory
attribute [local instance] Fintype.ofFinite Classical.propDecidable

/-- Scaling a point indicator by the order of a finite abelian group puts it in the span
 of actual virtual characters over any subring containing the required roots of unity.
Source: Serre, Linear Representations of Finite Groups, §2.5 and §10.3. -/
theorem supplier_abelian_scaled_indicator_mem {k G : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [Group G] [Fintype G] [IsMulCommutative G] (A : Subring k)
    (hA : ∀ z : k, z ^ Nat.card G = 1 → z ∈ A) (s : G) :
    (fun x : G => if x = s then (Nat.card G : k) else 0) ∈
      Submodule.span A (supplierVirtualCharacterRing k G : Set (G → k)) := by
  classical
  let M := Submodule.span A (supplierVirtualCharacterRing k G : Set (G → k))
  let L : (G → k) →ₗ[ℤ] (G → k) :=
    { toFun := fun f x => f (s⁻¹ * x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : supplierSimpleCharacterLattice k G ≤ (M.restrictScalars ℤ).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨V, hV, rfl⟩
    let _ : Simple V := hV
    have hd := supplier_simple_rank_one_of_commutative V
    let χ := supplierRepresentationDeterminant V
    have hlin (g : G) : (χ g : k) = V.character g := supplier_linear_character V hd g
    have hroot : (χ s⁻¹ : k) ^ Nat.card G = 1 := by
      have he : χ s⁻¹ ^ Nat.card G = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
      exact congrArg (fun u : kˣ => (u : k)) he
    let c : A := ⟨(χ s⁻¹ : k), hA _ hroot⟩
    have he : L V.character = c • V.character := by
      funext x
      change V.character (s⁻¹ * x) = (χ s⁻¹ : k) * V.character x
      rw [← hlin (s⁻¹ * x), ← hlin x]
      exact congrArg (fun u : kˣ => (u : k)) (map_mul χ s⁻¹ x)
    change L V.character ∈ M
    rw [he]
    apply M.smul_mem
    exact Submodule.subset_span (Submodule.subset_span ⟨V, rfl⟩)
  let V := supplierCoinducedFDRep (⊥ : Subgroup G)
    (FDRep.of (Representation.trivial k (⊥ : Subgroup G) k))
  have hm : L V.character ∈ M := hle (supplier_character_mem_simple_lattice V)
  have he : L V.character = (fun x : G => if x = s then (Nat.card G : k) else 0) := by
    funext x
    change V.character (s⁻¹ * x) = _
    simpa only [inv_mul_eq_one, eq_comm, Nat.card_eq_fintype_card] using
      supplier_regular_character (k := k) (s⁻¹ * x)
  rw [he] at hm
  exact hm

end HodgeLean.Foundations.Program.G34Native
