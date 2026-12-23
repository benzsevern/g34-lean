module

public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

@[expose] public section

/-! # Gluing over two opens for concrete sheaves -/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v w

namespace TopCat.Sheaf

variable {C : Type v} [Category.{w} C]
  {FC : C → C → Type*} {CC : C → Type*}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
  [HasLimitsOfSize.{u, u} C] [(CategoryTheory.forget C).ReflectsIsomorphisms]
  [PreservesLimitsOfSize.{u, u} (CategoryTheory.forget C)]
  {T : TopCat.{u}} (F : Sheaf C T)

/-- Compatible sections on two covering opens glue to a section of the given open. -/
theorem exists_gluing_pair {U₀ U₁ V : Opens T}
    (h₀ : U₀ ≤ V) (h₁ : U₁ ≤ V) (hc : V ≤ U₀ ⊔ U₁)
    (s₀ : ToType (F.1.obj (op U₀))) (s₁ : ToType (F.1.obj (op U₁)))
    (hs : F.1.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op s₀ =
      F.1.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op s₁) :
    ∃ s : ToType (F.1.obj (op V)),
      F.1.map (homOfLE h₀).op s = s₀ ∧ F.1.map (homOfLE h₁).op s = s₁ := by
  let U : Bool → Opens T := fun b => if b then U₀ else U₁
  let s : ∀ b, ToType (F.1.obj (op (U b))) := fun b => by
    cases b
    · exact s₁
    · exact s₀
  have hcompat : TopCat.Presheaf.IsCompatible F.1 U s := by
    intro i j
    cases i <;> cases j
    · rfl
    · have he := congrArg (fun x => F.1.map
          (eqToHom (inf_comm U₁ U₀)).op x) hs.symm
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp] at he
      exact he
    · exact hs
    · rfl
  have hUV : ∀ b, U b ≤ V := by
    intro b
    cases b
    · exact h₁
    · exact h₀
  obtain ⟨g, hg, _⟩ := F.existsUnique_gluing' U V
    (fun b => homOfLE (hUV b)) (by
      simpa only [U, iSup_bool_eq, Bool.false_eq_true, ↓reduceIte] using hc) s hcompat
  exact ⟨g, hg true, hg false⟩

end TopCat.Sheaf
