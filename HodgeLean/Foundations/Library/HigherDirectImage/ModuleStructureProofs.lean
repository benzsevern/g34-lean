module
-- shake: keep-all

public import HodgeLean.Foundations.Library.HigherDirectImage.ModuleStructureDefs

/-! Proofs for unit C8b of the Leray chain C (the group and module laws of the deck
action on `f_* M_X`); the statements are in `ModuleStructure`. -/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace HodgeLean.Foundations.Library.HigherDirectImage

namespace ModuleStructureProofs

/-- The adjunction `constantSheaf ⊣ Γ(X, –)` used by `constantPushforwardMap`.
Source: Mathlib `CategoryTheory.constantSheafAdj`. -/
abbrev constAdj (X : TopCat.{0}) :=
  constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{0}
    (isTerminalTop : IsTerminal (⊤ : Opens X))

/-- Morphisms out of a constant sheaf agree once they agree on global sections after the unit.
Source: Mathlib `Adjunction.homEquiv_unit`. -/
theorem constantSheaf_hom_ext {X : TopCat.{0}} {M : AddCommGrpCat.{0}}
    {S : TopCat.Sheaf AddCommGrpCat.{0} X}
    {g g' : (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M ⟶ S}
    (h : (constAdj X).unit.app M ≫ g.hom.app (op ⊤) =
      (constAdj X).unit.app M ≫ g'.hom.app (op ⊤)) : g = g' := by
  apply ((constAdj X).homEquiv M S).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h

/-- The defining property of `constantPushforwardMap` on global sections.
Source: Mathlib `Adjunction.homEquiv_unit`, `Equiv.apply_symm_apply`. -/
theorem constantPushforwardMap_unit {X : TopCat.{0}} (d : X ⟶ X) (M : AddCommGrpCat.{0}) :
    (constAdj X).unit.app M ≫ (constantPushforwardMap d M).hom.app (op ⊤) =
      (constAdj X).unit.app M ≫
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M).obj.map
          (homOfLE (le_top : (Opens.map d).obj ⊤ ≤ ⊤)).op := by
  have h := ((constAdj X).homEquiv M ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} d).obj
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))).apply_symm_apply
    ((constAdj X).unit.app M ≫
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M).obj.map
        (homOfLE (le_top : (Opens.map d).obj ⊤ ≤ ⊤)).op)
  rw [Adjunction.homEquiv_unit] at h
  exact h

/-- `constantPushforwardMap_unit` followed by any morphism.
Source: `constantPushforwardMap_unit`. -/
theorem constantPushforwardMap_unit_assoc {X : TopCat.{0}} (d : X ⟶ X) (M : AddCommGrpCat.{0})
    {Z : AddCommGrpCat.{0}}
    (k : ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M).obj.obj
      (op ((Opens.map d).obj ⊤)) ⟶ Z) :
    (constAdj X).unit.app M ≫ (constantPushforwardMap d M).hom.app (op ⊤) ≫ k =
      (constAdj X).unit.app M ≫
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M).obj.map
          (homOfLE (le_top : (Opens.map d).obj ⊤ ≤ ⊤)).op ≫ k :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ k) (constantPushforwardMap_unit d M)).trans (Category.assoc _ _ _))

/-- `constantPushforwardMap_unit` followed by a morphism out of the pushforward's sections.
Source: `constantPushforwardMap_unit`. -/
theorem constantPushforwardMap_unit_assoc' {X : TopCat.{0}} (d : X ⟶ X) (M : AddCommGrpCat.{0})
    {Z : AddCommGrpCat.{0}}
    (k : ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} d).obj
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)).obj.obj (op ⊤) ⟶ Z) :
    (constAdj X).unit.app M ≫ (constantPushforwardMap d M).hom.app (op ⊤) ≫ k =
      (constAdj X).unit.app M ≫
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M).obj.map
          (homOfLE (le_top : (Opens.map d).obj ⊤ ≤ ⊤)).op ≫ k :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ k) (constantPushforwardMap_unit d M)).trans (Category.assoc _ _ _))

/-- For the identity, `constantPushforwardMap` is the identity.
Source: `constantSheaf_hom_ext`, `constantPushforwardMap_unit`, `Prefunctor.map_id`. -/
theorem constantPushforwardMap_id (X : TopCat.{0}) (M : AddCommGrpCat.{0}) :
    constantPushforwardMap (𝟙 X) M =
      𝟙 ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M) := by
  apply constantSheaf_hom_ext
  rw [constantPushforwardMap_unit]
  exact congrArg (fun t => (constAdj X).unit.app M ≫ t)
    (((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M).obj.map_id (op ⊤))

/-- `constantPushforwardMap` of a composite: `s ↦ s ∘ (d₂ ∘ d₁)` is `s ↦ s ∘ d₂` followed by
`t ↦ t ∘ d₁`.
Source: `constantSheaf_hom_ext`, `constantPushforwardMap_unit`, naturality. -/
theorem constantPushforwardMap_comp {X : TopCat.{0}} (d₁ d₂ : X ⟶ X) (M : AddCommGrpCat.{0}) :
    constantPushforwardMap (d₁ ≫ d₂) M =
      constantPushforwardMap d₂ M ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} d₂).map (constantPushforwardMap d₁ M) := by
  apply constantSheaf_hom_ext
  show _ = (constAdj X).unit.app M ≫ ((constantPushforwardMap d₂ M).hom.app (op ⊤) ≫
    (constantPushforwardMap d₁ M).hom.app (op ((Opens.map d₂).obj ⊤)))
  rw [constantPushforwardMap_unit, constantPushforwardMap_unit_assoc,
    (constantPushforwardMap d₁ M).hom.naturality, constantPushforwardMap_unit_assoc']
  have hc : ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M).obj.map
      (homOfLE (le_top : (Opens.map (d₁ ≫ d₂)).obj ⊤ ≤ ⊤)).op =
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M).obj.map
        (homOfLE (le_top : (Opens.map d₁).obj ⊤ ≤ ⊤)).op ≫
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M).obj.map
        ((Opens.map d₁).op.map (homOfLE (le_top : (Opens.map d₂).obj ⊤ ≤ ⊤)).op) := by
    rw [← Functor.map_comp]
    rfl
  rw [hc]
  all_goals rfl

/-- `constantPushforwardMap` is natural in the coefficient group (for endomorphisms).
Source: `constantSheaf_hom_ext`, naturality of the adjunction unit. -/
theorem constantPushforwardMap_naturality {X : TopCat.{0}} (d : X ⟶ X) {M : AddCommGrpCat.{0}}
    (σ : M ⟶ M) :
    constantPushforwardMap d M ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} d).map
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map σ) =
      (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map σ ≫
        constantPushforwardMap d M := by
  apply constantSheaf_hom_ext
  have hu : (constAdj X).unit.app M ≫
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map σ).hom.app (op ⊤) =
      σ ≫ (constAdj X).unit.app M :=
    ((constAdj X).unit.naturality σ).symm
  have hu' : ∀ {Z : AddCommGrpCat.{0}}
      (k : ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M).obj.obj
        (op ⊤) ⟶ Z),
      (constAdj X).unit.app M ≫
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map σ).hom.app (op ⊤) ≫ k =
      σ ≫ (constAdj X).unit.app M ≫ k := fun k => by
    rw [← Category.assoc, hu, Category.assoc]
  show (constAdj X).unit.app M ≫ ((constantPushforwardMap d M).hom.app (op ⊤) ≫
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map σ).hom.app
        (op ((Opens.map d).obj ⊤))) =
    (constAdj X).unit.app M ≫
      (((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map σ).hom.app (op ⊤) ≫
        (constantPushforwardMap d M).hom.app (op ⊤))
  rw [constantPushforwardMap_unit_assoc,
    ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map σ).hom.naturality,
    hu', hu', constantPushforwardMap_unit]
  rfl

end ModuleStructureProofs

open ModuleStructureProofs

theorem pushforwardConstEnd_eq_one_aux {X Y : TopCat.{0}} (f : X ⟶ Y) (d : X ⟶ X)
    (hd : d ≫ f = f) (M : AddCommGrpCat.{0}) (h : ∀ x, d x = x) :
    pushforwardConstEnd f d hd M = 1 := by
  have e : d = 𝟙 X := by
    ext x
    exact h x
  subst e
  apply End.ext
  show (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map (constantPushforwardMap (𝟙 X) M) ≫
    eqToHom _ = 𝟙 _
  have main : ∀ e : (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M) =
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M),
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map
          (𝟙 ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)) ≫
        eqToHom e = 𝟙 _ := fun e => by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_refl]
  rw [constantPushforwardMap_id]
  exact main _

theorem pushforwardConstEnd_mul_aux {X Y : TopCat.{0}} (f : X ⟶ Y) (d₁ d₂ d₃ : X ⟶ X)
    (h₁ : d₁ ≫ f = f) (h₂ : d₂ ≫ f = f) (h₃ : d₃ ≫ f = f) (M : AddCommGrpCat.{0})
    (h : ∀ x, d₃ x = d₂ (d₁ x)) :
    pushforwardConstEnd f d₃ h₃ M = pushforwardConstEnd f d₁ h₁ M * pushforwardConstEnd f d₂ h₂ M := by
  have e : d₃ = d₁ ≫ d₂ := by
    ext x
    exact h x
  subst e
  have key : (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} d₂).map (constantPushforwardMap d₁ M)) ≫
      eqToHom (show (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
          ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} d₂).obj
            ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} d₁).obj
              ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))) =
          (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
            ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} d₁).obj
              ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)) by
        change (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (d₂ ≫ f)).obj
            ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} d₁).obj
              ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)) =
          (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
            ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} d₁).obj
              ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))
        rw [h₂]) =
      eqToHom (show (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
          ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} d₂).obj
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)) =
          (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M) by
        change (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (d₂ ≫ f)).obj _ = _
        rw [h₂]) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map (constantPushforwardMap d₁ M) :=
    eqToHom_naturality
      (fun t : X ⟶ Y => (TopCat.Sheaf.pushforward AddCommGrpCat.{0} t).map
        (constantPushforwardMap d₁ M)) h₂
  apply End.ext
  show (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map (constantPushforwardMap (d₁ ≫ d₂) M) ≫
      eqToHom _ =
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map (constantPushforwardMap d₂ M) ≫
      eqToHom _) ≫
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map (constantPushforwardMap d₁ M) ≫
      eqToHom _)
  have main : ∀ (e₃ : (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} d₂).obj
          ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} d₁).obj
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))) =
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))
      (e₂ : (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} d₂).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)) =
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))
      (e₁ : (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} d₁).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)) =
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)),
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map
          (constantPushforwardMap d₂ M ≫
            (TopCat.Sheaf.pushforward AddCommGrpCat.{0} d₂).map (constantPushforwardMap d₁ M)) ≫
        eqToHom e₃ =
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map (constantPushforwardMap d₂ M) ≫
          eqToHom e₂) ≫
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map (constantPushforwardMap d₁ M) ≫
          eqToHom e₁) := fun e₃ e₂ e₁ => by
    rw [Functor.map_comp, Category.assoc, Category.assoc,
      ← Category.assoc (eqToHom e₂) ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map
        (constantPushforwardMap d₁ M)), ← key, Category.assoc, eqToHom_trans]
  rw [constantPushforwardMap_comp]
  exact main _ _ _

theorem pushforwardConstEnd_commute_scalar_aux {X Y : TopCat.{0}} (f : X ⟶ Y) (d : X ⟶ X)
    (hd : d ≫ f = f) (K : Type) [Ring K] (c : K) :
    Commute (pushforwardConstScalar f K c) (pushforwardConstEnd f d hd (AddCommGrpCat.of K)) := by
  let σ : AddCommGrpCat.of K ⟶ AddCommGrpCat.of K := (ModuleCat.smul (ModuleCat.of K K) c).asHom
  have key : (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} d).map
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map σ)) ≫
      eqToHom (show (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
          ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} d).obj
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
              (AddCommGrpCat.of K))) =
          (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
              (AddCommGrpCat.of K)) by
        change (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (d ≫ f)).obj _ = _
        rw [hd]) =
      eqToHom (show (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
          ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} d).obj
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
              (AddCommGrpCat.of K))) =
          (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
              (AddCommGrpCat.of K)) by
        change (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (d ≫ f)).obj _ = _
        rw [hd]) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map σ) :=
    eqToHom_naturality
      (fun t : X ⟶ Y => (TopCat.Sheaf.pushforward AddCommGrpCat.{0} t).map
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map σ)) hd
  apply End.ext
  show ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map
        (constantPushforwardMap d (AddCommGrpCat.of K)) ≫ eqToHom _) ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map σ) =
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map σ) ≫
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map
        (constantPushforwardMap d (AddCommGrpCat.of K)) ≫ eqToHom _)
  rw [Category.assoc, ← key, ← Category.assoc, ← Functor.map_comp,
    constantPushforwardMap_naturality, Functor.map_comp, Category.assoc]

end HodgeLean.Foundations.Library.HigherDirectImage
