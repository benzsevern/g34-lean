module

public import HodgeLean.Foundations.Library.Representation.SupplierInductionOperations

/-! The integer character lattice with its actual pointwise ring operations. -/
@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
open CategoryTheory
open scoped MonoidalCategory

/-- The virtual-character ring has underlying additive lattice the integer span of actual
 finite-dimensional characters.
Source: Serre, Linear Representations of Finite Groups, §9.1, the character ring. -/
def supplierVirtualCharacterRing (k G : Type*) [Field k] [Monoid G] : Subring (G → k) where
  carrier := Submodule.span ℤ (Set.range (FDRep.character (k := k) (G := G)))
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  neg_mem' := Submodule.neg_mem _
  one_mem' := by
    let V := FDRep.of (Representation.trivial k G k)
    have hv : V.character = (1 : G → k) := by
      funext g
      change LinearMap.trace k k LinearMap.id = 1
      simp
    rw [← hv]
    exact Submodule.subset_span ⟨V, rfl⟩
  mul_mem' := by
    intro f g hf hg
    induction hf, hg using Submodule.span_induction₂ with
    | mem_mem f g hf hg =>
      obtain ⟨V, rfl⟩ := hf
      obtain ⟨W, rfl⟩ := hg
      rw [← FDRep.char_tensor]
      exact Submodule.subset_span ⟨V ⊗ W, rfl⟩
    | zero_left g hg => rw [zero_mul]; exact Submodule.zero_mem _
    | zero_right f hf => rw [mul_zero]; exact Submodule.zero_mem _
    | add_left f g h hf hg hh ihf ihg =>
      rw [add_mul]; exact Submodule.add_mem _ ihf ihg
    | add_right f g h hf hg hh ihg ihh =>
      rw [mul_add]; exact Submodule.add_mem _ ihg ihh
    | smul_left n f g hf hg ih =>
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ n ih
    | smul_right n f g hf hg ih =>
      rw [mul_smul_comm]; exact Submodule.smul_mem _ n ih

/-- Pullback along a monoid homomorphism preserves the integer character lattice.
Source: Serre, Linear Representations of Finite Groups, §9.1, restriction of characters. -/
theorem supplier_virtual_character_pullback {k G H : Type*} [Field k] [Monoid G] [Monoid H]
    (f : H →* G) (a : G → k) (ha : a ∈ supplierVirtualCharacterRing k G) :
    (fun h => a (f h)) ∈ supplierVirtualCharacterRing k H := by
  let L : (G → k) →ₗ[ℤ] (H → k) :=
    { toFun := fun a h => a (f h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : Submodule.span ℤ (Set.range (FDRep.character (k := k) (G := G))) ≤
      (Submodule.span ℤ (Set.range (FDRep.character (k := k) (G := H)))).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨V, rfl⟩
    change (fun h => V.character (f h)) ∈
      Submodule.span ℤ (Set.range (FDRep.character (k := k) (G := H)))
    have he : (FDRep.of (V.ρ.comp f)).character = (fun h => V.character (f h)) := rfl
    rw [← he]
    exact Submodule.subset_span ⟨_, rfl⟩
  exact hle ha

/-- Pullback is a ring homomorphism on the actual virtual-character rings.
Source: Serre, Linear Representations of Finite Groups, §9.1. -/
def supplierVirtualCharacterPullback {k G H : Type*} [Field k] [Monoid G] [Monoid H]
    (f : H →* G) : supplierVirtualCharacterRing k G →+* supplierVirtualCharacterRing k H where
  toFun a := ⟨fun h => (a : G → k) (f h), supplier_virtual_character_pullback (k := k) f (a : G → k) a.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl

/-- A virtual character has integer degree at the identity element.
Source: Serre, Linear Representations of Finite Groups, §9.1. -/
theorem supplier_virtual_character_degree {k G : Type*} [Field k] [Monoid G]
    (f : G → k) (hf : f ∈ supplierVirtualCharacterRing k G) :
    ∃ n : ℤ, f 1 = (n : k) := by
  change f ∈ Submodule.span ℤ (Set.range (FDRep.character (k := k) (G := G))) at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨V, rfl⟩ := hf
    exact ⟨Module.finrank k V, by simp only [FDRep.char_one, Int.cast_natCast]⟩
  | zero => exact ⟨0, by simp⟩
  | add f g hf hg ihf ihg =>
    obtain ⟨n, hn⟩ := ihf
    obtain ⟨m, hm⟩ := ihg
    exact ⟨n + m, by simp only [Pi.add_apply, hn, hm, Int.cast_add]⟩
  | smul r f hf ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨r * n, by simp only [Pi.smul_apply, hn, zsmul_eq_mul, Int.cast_mul]⟩

/-- Every virtual character is constant on conjugacy classes.
Source: Serre, Linear Representations of Finite Groups, §9.1. -/
theorem supplier_virtual_character_conj {k G : Type*} [Field k] [Group G]
    (f : G → k) (hf : f ∈ supplierVirtualCharacterRing k G) (g x : G) :
    f (x * g * x⁻¹) = f g := by
  change f ∈ Submodule.span ℤ (Set.range (FDRep.character (k := k) (G := G))) at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨V, rfl⟩ := hf
    exact V.char_conj g x
  | zero => rfl
  | add f h hf hh ihf ihh => simp only [Pi.add_apply, ihf, ihh]
  | smul r f hf ih => simp only [Pi.smul_apply, ih]

end HodgeLean.Foundations.Program.G34Native
