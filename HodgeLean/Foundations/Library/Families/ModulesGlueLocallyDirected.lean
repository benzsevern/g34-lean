module

public import HodgeLean.Foundations.Library.Families.ModulesGlueLocallyDirectedProofs
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_of_forall_pullback_iso_of_isOpenImmersion

@[expose] public section

/-! # Gluing sheaves of modules along a thin locally directed diagram

Two statements (proofs in `ModulesGlueLocallyDirectedProofs.lean`) and their consequence:
* `exists_glue_of_descentDatum`: modules `N i` on the members of a thin locally directed diagram `F` of open
  immersions, with transition isomorphisms `θ h : (F.map h)^* N j ≅ N i` that compose, glue to a module on
  `colimit F` restricting to each `N i`;
* `exists_descentDatum_of_rigidified`: if each `N i` is invertible and trivial along a section `e i` of a retraction
  `p i : F.obj i ⟶ Spec (R i)`, the sections are compatible with the transitions, the `N j` restrict to the `N i`
  up to isomorphism, and isomorphisms of invertible modules on `F.obj i` are determined by their pullback along `e i`, then
  transition isomorphisms that compose exist;
* `exists_glue_of_rigidified` (from the two): such `N i` glue to an invertible module on `colimit F`.
Claimed: these three statements. Not claimed: uniqueness of the glued module, or any statement for diagrams that are
not thin and locally directed.
-/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Families.ModulesGlueLocallyDirected

/-- **Gluing along a descent datum.** On the colimit of a thin locally directed diagram `F` of open immersions,
modules `N i` on the members with transition isomorphisms `θ h : (F.map h)^* N j ≅ N i` satisfying the composition
condition glue: some module on `colimit F` restricts to each `N i`. Source: Stacks Project (2024), Section 6.33
(glueing sheaves from a descent datum on an open covering; citation not checked against the text); Hartshorne,
*Algebraic Geometry* (1977), Ex. II.1.22 (glueing sheaves; citation not checked against the text); Mathlib
`AlgebraicGeometry.Scheme.IsLocallyDirected.openCover` (the colimit of a locally directed diagram of open immersions
is covered by its members; checked against Mathlib source). -/
theorem exists_glue_of_descentDatum {J : Type w} [Category.{v} J] [Quiver.IsThin J] [Small.{u} J]
    (F : J ⥤ Scheme.{u}) [∀ {i j : J} (h : i ⟶ j), IsOpenImmersion (F.map h)]
    [(F ⋙ Scheme.forget).IsLocallyDirected] (N : ∀ i, (F.obj i).Modules)
    (θ : ∀ {i j : J} (h : i ⟶ j), (Scheme.Modules.pullback (F.map h)).obj (N j) ≅ N i)
    (hθ : ∀ {i j k : J} (h₁ : i ⟶ j) (h₂ : j ⟶ k),
      θ (h₁ ≫ h₂) = (Scheme.Modules.pullbackCongr (F.map_comp h₁ h₂)).app (N k) ≪≫
        ((Scheme.Modules.pullbackComp (F.map h₁) (F.map h₂)).app (N k)).symm ≪≫
        (Scheme.Modules.pullback (F.map h₁)).mapIso (θ h₂) ≪≫ θ h₁) :
    ∃ Ng : (colimit F).Modules, ∀ i, Nonempty ((Scheme.Modules.pullback (colimit.ι F i)).obj Ng ≅ N i) :=
  exists_glue_of_descentDatum_aux F N θ hθ

/-- **Rigidified invertible modules carry a descent datum.** Let `F` be a thin diagram of schemes with retractions
`p i : F.obj i ⟶ Spec (R i)` onto affine bases, sections `e i`, and base maps `β h` with `e i ≫ F.map h = β h ≫ e j`;
suppose an isomorphism of invertible modules on `F.obj i` is determined by its pullback along `e i`. Invertible modules
`N i`, trivial along `e i`, with `(F.map h)^* N j ≅ N i` for every `h`, then carry transition isomorphisms satisfying
the composition condition: correct each isomorphism by a unit pulled back along `p i` to match the trivializations along
`e i`; uniqueness gives the composition condition. Source: Mumford, *Geometric Invariant Theory*, 3rd ed. (1994),
§0.5(d) (rigidified line bundles have no automorphisms, so locally given isomorphisms glue; citation not checked against
the text); FLT port of anthropics/fermats-last-theorem at 6e837e75,
`Scheme.Modules.exists_iso_pullback_map_eq_of_nonempty_iso` (an isomorphism can be corrected to match a given
isomorphism along a section; checked against source). -/
theorem exists_descentDatum_of_rigidified {J : Type w} [Category.{v} J] [Quiver.IsThin J]
    (F : J ⥤ Scheme.{u}) (R : J → Type u) [∀ i, CommRing (R i)]
    (e : ∀ i, Spec (CommRingCat.of (R i)) ⟶ F.obj i) (p : ∀ i, F.obj i ⟶ Spec (CommRingCat.of (R i)))
    (hep : ∀ i, e i ≫ p i = 𝟙 _)
    (β : ∀ {i j : J}, (i ⟶ j) → (Spec (CommRingCat.of (R i)) ⟶ Spec (CommRingCat.of (R j))))
    (hβ : ∀ {i j : J} (h : i ⟶ j), e i ≫ F.map h = β h ≫ e j)
    (hrig : ∀ (i : J) (L L' : (F.obj i).Modules), Scheme.Modules.IsInvertible L → ∀ φ ψ : L ≅ L',
      (Scheme.Modules.pullback (e i)).map φ.hom = (Scheme.Modules.pullback (e i)).map ψ.hom → φ = ψ)
    (N : ∀ i, (F.obj i).Modules) (hN : ∀ i, Scheme.Modules.IsInvertible (N i))
    (hNe : ∀ i, Nonempty ((Scheme.Modules.pullback (e i)).obj (N i) ≅
      SheafOfModules.unit (Spec (CommRingCat.of (R i))).ringCatSheaf))
    (hNh : ∀ {i j : J} (h : i ⟶ j), Nonempty ((Scheme.Modules.pullback (F.map h)).obj (N j) ≅ N i)) :
    ∃ θ : ∀ {i j : J} (h : i ⟶ j), (Scheme.Modules.pullback (F.map h)).obj (N j) ≅ N i,
      ∀ {i j k : J} (h₁ : i ⟶ j) (h₂ : j ⟶ k),
        θ (h₁ ≫ h₂) = (Scheme.Modules.pullbackCongr (F.map_comp h₁ h₂)).app (N k) ≪≫
          ((Scheme.Modules.pullbackComp (F.map h₁) (F.map h₂)).app (N k)).symm ≪≫
          (Scheme.Modules.pullback (F.map h₁)).mapIso (θ h₂) ≪≫ θ h₁ :=
  exists_descentDatum_of_rigidified_aux F R e p hep β hβ hrig N hN hNe hNh

/-- **Rigidified invertible modules glue.** Under the hypotheses of `exists_descentDatum_of_rigidified` on a thin
locally directed diagram of open immersions, the `N i` glue to an invertible module on `colimit F` restricting to
each `N i`.
Source: `exists_descentDatum_of_rigidified` and `exists_glue_of_descentDatum` (above); FLT port of
anthropics/fermats-last-theorem at 6e837e75, `Scheme.Modules.IsInvertible.of_forall_pullback_iso_of_isOpenImmersion`
(checked against source). -/
theorem exists_glue_of_rigidified {J : Type w} [Category.{v} J] [Quiver.IsThin J] [Small.{u} J]
    (F : J ⥤ Scheme.{u}) [∀ {i j : J} (h : i ⟶ j), IsOpenImmersion (F.map h)]
    [(F ⋙ Scheme.forget).IsLocallyDirected]
    (R : J → Type u) [∀ i, CommRing (R i)]
    (e : ∀ i, Spec (CommRingCat.of (R i)) ⟶ F.obj i) (p : ∀ i, F.obj i ⟶ Spec (CommRingCat.of (R i)))
    (hep : ∀ i, e i ≫ p i = 𝟙 _)
    (β : ∀ {i j : J}, (i ⟶ j) → (Spec (CommRingCat.of (R i)) ⟶ Spec (CommRingCat.of (R j))))
    (hβ : ∀ {i j : J} (h : i ⟶ j), e i ≫ F.map h = β h ≫ e j)
    (hrig : ∀ (i : J) (L L' : (F.obj i).Modules), Scheme.Modules.IsInvertible L → ∀ φ ψ : L ≅ L',
      (Scheme.Modules.pullback (e i)).map φ.hom = (Scheme.Modules.pullback (e i)).map ψ.hom → φ = ψ)
    (N : ∀ i, (F.obj i).Modules) (hN : ∀ i, Scheme.Modules.IsInvertible (N i))
    (hNe : ∀ i, Nonempty ((Scheme.Modules.pullback (e i)).obj (N i) ≅
      SheafOfModules.unit (Spec (CommRingCat.of (R i))).ringCatSheaf))
    (hNh : ∀ {i j : J} (h : i ⟶ j), Nonempty ((Scheme.Modules.pullback (F.map h)).obj (N j) ≅ N i)) :
    ∃ Ng : (colimit F).Modules, Scheme.Modules.IsInvertible Ng ∧
      ∀ i, Nonempty ((Scheme.Modules.pullback (colimit.ι F i)).obj Ng ≅ N i) := by
  obtain ⟨θ, hθ⟩ := exists_descentDatum_of_rigidified F R e p hep β hβ hrig N hN hNe hNh
  obtain ⟨Ng, hNg⟩ := exists_glue_of_descentDatum F N θ hθ
  refine ⟨Ng, ?_, hNg⟩
  exact Scheme.Modules.IsInvertible.of_forall_pullback_iso_of_isOpenImmersion (colimit.ι F)
    (fun y ↦ Scheme.IsLocallyDirected.ι_jointly_surjective F y) N hN Ng (fun i ↦ (hNg i).some)

end HodgeLean.Foundations.Library.Families.ModulesGlueLocallyDirected
