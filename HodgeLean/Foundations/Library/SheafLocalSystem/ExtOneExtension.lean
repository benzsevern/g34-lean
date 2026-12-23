module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.ShortComplex.Pullback
public import Mathlib.CategoryTheory.Abelian.Exact

@[expose] public section

/-!
# The Yoneda description of `Ext¹` (piece (1) of the inflation map of unit C9)

In an abelian category `C` with `Ext` groups and enough injectives:

* `ExtOneExtension.exists_shortExact_extClass_eq`: every class `α : Ext¹(X, Y)` is the extension
  class `hS.extClass` of a short exact sequence `0 → Y → M → X → 0`;
* `ExtOneExtension.extClass_eq_zero_iff`: the extension class of a short exact sequence vanishes
  exactly when the sequence splits.

Route for the first statement: embed `Y` into an injective `I` with cokernel `Q`; the covariant
`Ext` sequence of `0 → Y → I → Q → 0` and `Ext¹(X, I) = 0` write `α` as `b ∘ δ` for a morphism
`b : X → Q`; the pullback of `0 → Y → I → Q → 0` along `b` (`ShortComplex.pull`) has class `α`
by `extClass_naturality`. Route for the second: a section of `S.g` exists exactly when
`𝟙 S.X₃` lies in the image of `Hom(S.X₃, S.X₂) → Hom(S.X₃, S.X₃)`, i.e. (covariant sequence)
when `δ(𝟙) = extClass` vanishes; `ShortComplex.Splitting.ofExactOfSection` builds the splitting.

These are two Yoneda facts about `Ext¹`. General homological algebra only; no G34 term.
-/

noncomputable section

open CategoryTheory Limits Abelian

namespace HodgeLean.Foundations.Library.SheafLocalSystem.ExtOneExtension

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- **The extension class of a short exact sequence vanishes exactly when it splits.** Source: Mac
Lane, *Homology*, Grundlehren 114 (1963), ch. III, §2, Thm. 2.4 and §3 (Yoneda `Ext¹` as classes of
extensions, the split extension as zero; citation not checked against the text); Mathlib
`ShortComplex.ShortExact.extClass`, `Abelian.Ext.covariant_sequence_exact₃`. -/
theorem extClass_eq_zero_iff {S : ShortComplex C} (hS : S.ShortExact) :
    hS.extClass = 0 ↔ Nonempty S.Splitting := by
  constructor
  · intro h0
    have hx : (Ext.mk₀ (𝟙 S.X₃)).comp hS.extClass (zero_add 1) = 0 := by
      rw [Ext.mk₀_id_comp, h0]
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ S.X₃ hS (Ext.mk₀ (𝟙 S.X₃)) (zero_add 1) hx
    have hsg : Ext.homEquiv₀ x₂ ≫ S.g = 𝟙 S.X₃ := by
      apply (Ext.mk₀_bijective S.X₃ S.X₃).1
      rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply, hx₂]
    have := hS.mono_f
    exact ⟨ShortComplex.Splitting.ofExactOfSection S hS.exact _ hsg inferInstance⟩
  · rintro ⟨σ⟩
    calc hS.extClass = (Ext.mk₀ (σ.s ≫ S.g)).comp hS.extClass (zero_add 1) := by
          rw [σ.s_g, Ext.mk₀_id_comp]
      _ = (Ext.mk₀ σ.s).comp ((Ext.mk₀ S.g).comp hS.extClass (zero_add 1)) (zero_add 1) :=
          (Ext.mk₀_comp_mk₀_assoc σ.s S.g hS.extClass).symm
      _ = 0 := by rw [ShortComplex.ShortExact.comp_extClass, Ext.comp_zero]

/-- **A pushout of an extension class vanishes exactly when the map extends.** For a short exact
sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0` and `u : S.X₁ → Y`, the class `u_* [S] ∈ Ext¹(S.X₃, Y)`
vanishes exactly when `u` extends along `S.f` to a morphism `S.X₂ → Y`. Source: Mac Lane,
*Homology*, Grundlehren 114 (1963), ch. III, §3, Thm. 3.4 (the exact sequence
`Hom(B, G) → Hom(A, G) → Ext¹(C, G)` of `0 → A → B → C → 0`; citation not checked against the text);
Mathlib `Abelian.Ext.contravariant_sequence_exact₁`. -/
theorem extClass_comp_mk₀_eq_zero_iff {S : ShortComplex C} (hS : S.ShortExact) {Y : C}
    (u : S.X₁ ⟶ Y) :
    hS.extClass.comp (Ext.mk₀ u) (add_zero 1) = 0 ↔ ∃ r : S.X₂ ⟶ Y, S.f ≫ r = u := by
  constructor
  · intro h
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS Y (Ext.mk₀ u) (add_zero 1) h
    refine ⟨Ext.homEquiv₀ x₂, ?_⟩
    apply (Ext.mk₀_bijective S.X₁ Y).1
    rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply, hx₂]
  · rintro ⟨r, rfl⟩
    rw [← Ext.mk₀_comp_mk₀]
    exact hS.extClass_comp_assoc (Ext.mk₀ r)

/-- **Every class in `Ext¹` is the class of an extension.** For `α : Ext¹(X, Y)` there are an object
`M` and a short exact sequence `0 → Y → M → X → 0` whose extension class is `α`. Source: Mac Lane,
*Homology*, Grundlehren 114 (1963), ch. III, §2, Thm. 2.4 (citation not checked against the text);
Weibel, *An Introduction to Homological Algebra*, CUP (1994), §3.4, Thm. 3.4.3 (citation not checked
against the text); Mathlib `Abelian.Ext.covariant_sequence_exact₁`, `ShortComplex.ShortExact.pull`,
`ShortComplex.ShortExact.extClass_naturality`. -/
theorem exists_shortExact_extClass_eq [EnoughInjectives C] {X Y : C} (α : Ext.{w} X Y 1) :
    ∃ (M : C) (i : Y ⟶ M) (q : M ⟶ X) (w : i ≫ q = 0)
      (hS : (ShortComplex.mk i q w).ShortExact), hS.extClass = α := by
  let S₀ : ShortComplex C := ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y))
    (cokernel.condition _)
  have hS₀ : S₀.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have hα : α.comp (Ext.mk₀ S₀.f) (add_zero 1) = 0 :=
    Ext.eq_zero_of_injective (I := Injective.under Y) (n := 0) _
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ X hS₀ α hα (zero_add 1)
  let b : X ⟶ S₀.X₃ := Ext.homEquiv₀ x₃
  have hb : x₃ = Ext.mk₀ b := (Ext.mk₀_homEquiv₀_apply x₃).symm
  have hP := hS₀.pull b
  let φ : S₀.pull b ⟶ S₀ :=
    { τ₁ := 𝟙 _
      τ₂ := pullback.snd _ _
      τ₃ := b
      comm₁₂ := by simp [S₀]
      comm₂₃ := by simp [S₀, pullback.condition] }
  refine ⟨_, (S₀.pull b).f, (S₀.pull b).g, (S₀.pull b).zero, hP, ?_⟩
  have hnat := ShortComplex.ShortExact.extClass_naturality hP hS₀ φ
  rw [show φ.τ₁ = 𝟙 _ from rfl, Ext.comp_mk₀_id, show φ.τ₃ = b from rfl, ← hb, hx₃] at hnat
  exact hnat

end HodgeLean.Foundations.Library.SheafLocalSystem.ExtOneExtension
