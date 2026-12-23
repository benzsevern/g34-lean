module

public import HodgeLean.Foundations.Program.G34Native.PeripheralPresentationEquiv
public import Mathlib.Algebra.Group.Subgroup.Lattice

@[expose] public section

/-! # Generation by a peripheral presentation -/

set_option maxHeartbeats 400000

namespace HodgeLean.Foundations.Program.G34Native

/-- The universal presentation forces the named tuple to generate the whole group. -/
theorem peripheral_presentation_generates {A : Type} [Group A] {r : ℕ}
    (a : Fin r → A) (ha : (List.ofFn a).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* H, ∀ j, φ (a j) = v j) :
    Subgroup.closure (Set.range a) = ⊤ := by
  let S := Subgroup.closure (Set.range a)
  let v : Fin r → S := fun j => ⟨a j, Subgroup.subset_closure ⟨j, rfl⟩⟩
  have hv : (List.ofFn v).reverse.prod = 1 := by
    apply Subtype.ext
    change S.subtype ((List.ofFn v).reverse.prod) = (1 : A)
    rw [map_list_prod, List.map_reverse, List.map_ofFn]
    exact ha
  obtain ⟨f, hf, _⟩ := hu S v hv
  have he : S.subtype.comp f = MonoidHom.id A :=
    peripheral_presentation_hom_ext a ha hu _ _ (fun j => by
      change (f (a j) : A) = a j
      exact congrArg Subtype.val (hf j))
  apply top_unique
  intro x _
  have hx := (f x).property
  have hex : (f x : A) = x := DFunLike.congr_fun he x
  rwa [hex] at hx

#print axioms peripheral_presentation_generates

end HodgeLean.Foundations.Program.G34Native
