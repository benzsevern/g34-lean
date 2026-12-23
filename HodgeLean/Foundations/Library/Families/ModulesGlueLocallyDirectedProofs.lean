module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible
public import HodgeLean.Foundations.Library.Families.ModulesPullbackTriv
public import HodgeLean.Foundations.Library.Families.ModulesGlueLocallyDirectedTools
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_iso_pullback_map_eq_of_nonempty_iso

@[expose] public section

/-! # Statement: gluing sheaves of modules along a thin locally directed diagram (HM-A2P-pol, step P)

Bodies of the two statements of `ModulesGlueLocallyDirected.lean`:
* `exists_glue_of_descentDatum_aux`: modules on the members of a thin locally directed diagram of open immersions,
  with transition isomorphisms that compose, glue to a module on the colimit;
* `exists_descentDatum_of_rigidified_aux`: invertible modules rigidified along sections, with rigid isomorphisms
  unique, carry transition isomorphisms that compose.
-/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Families.ModulesGlueLocallyDirected

/-- Proof of `ModulesGlueLocallyDirected.exists_glue_of_descentDatum`. Source: Stacks Project (2024), Section 6.33
(glueing sheaves from a descent datum on an open covering; citation not checked against the text); Hartshorne,
*Algebraic Geometry* (1977), Ex. II.1.22 (glueing sheaves; citation not checked against the text); Mathlib
`AlgebraicGeometry.Scheme.IsLocallyDirected.openCover` (the colimit of a locally directed diagram of open immersions
is covered by its members; checked against Mathlib source). -/
theorem exists_glue_of_descentDatum_aux {J : Type w} [Category.{v} J] [Quiver.IsThin J] [Small.{u} J]
    (F : J ⥤ Scheme.{u}) [∀ {i j : J} (h : i ⟶ j), IsOpenImmersion (F.map h)]
    [(F ⋙ Scheme.forget).IsLocallyDirected] (N : ∀ i, (F.obj i).Modules)
    (θ : ∀ {i j : J} (h : i ⟶ j), (Scheme.Modules.pullback (F.map h)).obj (N j) ≅ N i)
    (hθ : ∀ {i j k : J} (h₁ : i ⟶ j) (h₂ : j ⟶ k),
      θ (h₁ ≫ h₂) = (Scheme.Modules.pullbackCongr (F.map_comp h₁ h₂)).app (N k) ≪≫
        ((Scheme.Modules.pullbackComp (F.map h₁) (F.map h₂)).app (N k)).symm ≪≫
        (Scheme.Modules.pullback (F.map h₁)).mapIso (θ h₂) ≪≫ θ h₁) :
    ∃ Ng : (colimit F).Modules, ∀ i, Nonempty ((Scheme.Modules.pullback (colimit.ι F i)).obj Ng ≅ N i) := by
  exact ModulesGlueLocallyDirectedTools.exists_glue N θ hθ

/-- Proof of `ModulesGlueLocallyDirected.exists_descentDatum_of_rigidified`. Source: Mumford, *Geometric
Invariant Theory*, 3rd ed. (1994), §0.5(d) (rigidified line bundles have no automorphisms, so locally given
isomorphisms glue; citation not checked against the text); FLT port of anthropics/fermats-last-theorem at
6e837e75, `Scheme.Modules.exists_iso_pullback_map_eq_of_nonempty_iso` (an isomorphism can be corrected to match a
given isomorphism along a section; checked against source). -/
theorem exists_descentDatum_of_rigidified_aux {J : Type w} [Category.{v} J] [Quiver.IsThin J]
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
          (Scheme.Modules.pullback (F.map h₁)).mapIso (θ h₂) ≪≫ θ h₁ := by
  have τ : ∀ i, (Scheme.Modules.pullback (e i)).obj (N i) ≅
      ModulesPullbackTriv.unitM (Spec (CommRingCat.of (R i))) := fun i ↦ (hNe i).some
  -- each transition isomorphism, corrected to match the trivializations along the sections
  have hθex : ∀ (i j : J) (h : i ⟶ j), ∃ θ : (Scheme.Modules.pullback (F.map h)).obj (N j) ≅ N i,
      (Scheme.Modules.pullback (e i)).map θ.hom =
        (ModulesPullbackTriv.triv (e j) (e i) (F.map h) (β h) (hβ h) (N j) (τ j) ≪≫ (τ i).symm).hom :=
    fun i j h ↦ Scheme.Modules.exists_iso_pullback_map_eq_of_nonempty_iso (p i) (e i) (hep i) _ (N i) (hNe i)
      (hNh h).some _
  choose θ hθ using hθex
  -- the base maps compose, since the sections are split monomorphisms
  have hβc : ∀ {i j k : J} (h₁ : i ⟶ j) (h₂ : j ⟶ k), β (h₁ ≫ h₂) = β h₁ ≫ β h₂ := by
    intro i j k h₁ h₂
    have h1 : β (h₁ ≫ h₂) ≫ e k = (β h₁ ≫ β h₂) ≫ e k := by
      calc β (h₁ ≫ h₂) ≫ e k = e i ≫ F.map (h₁ ≫ h₂) := (hβ _).symm
        _ = (e i ≫ F.map h₁) ≫ F.map h₂ := by rw [F.map_comp, Category.assoc]
        _ = β h₁ ≫ (e j ≫ F.map h₂) := by rw [hβ h₁, Category.assoc]
        _ = (β h₁ ≫ β h₂) ≫ e k := by rw [hβ h₂, Category.assoc]
    have h2 := congrArg (· ≫ p k) h1
    simpa only [Category.assoc, hep, Category.comp_id] using h2
  refine ⟨fun {i j} h ↦ θ i j h, fun {i j k} h₁ h₂ ↦ ?_⟩
  show θ i k (h₁ ≫ h₂) = _
  have hT₂ : ModulesPullbackTriv.triv (e k) (e j) (F.map h₂) (β h₂) (hβ h₂) (N k) (τ k) =
      (Scheme.Modules.pullback (e j)).mapIso (θ j k h₂) ≪≫ τ j := by
    ext : 1
    rw [Iso.trans_hom, Functor.mapIso_hom, hθ j k h₂, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hcomp : e i ≫ F.map h₁ ≫ F.map h₂ = (β h₁ ≫ β h₂) ≫ e k := by
    rw [← hβc, ← hβ, F.map_comp]
  have hT : ModulesPullbackTriv.triv (e k) (e i) (F.map (h₁ ≫ h₂)) (β (h₁ ≫ h₂)) (hβ (h₁ ≫ h₂)) (N k) (τ k) =
      (Scheme.Modules.pullback (e i)).mapIso ((Scheme.Modules.pullbackCongr (F.map_comp h₁ h₂)).app (N k)) ≪≫
        (Scheme.Modules.pullback (e i)).mapIso
          ((Scheme.Modules.pullbackComp (F.map h₁) (F.map h₂)).app (N k)).symm ≪≫
        (Scheme.Modules.pullback (e i)).mapIso ((Scheme.Modules.pullback (F.map h₁)).mapIso (θ j k h₂)) ≪≫
        ModulesPullbackTriv.triv (e j) (e i) (F.map h₁) (β h₁) (hβ h₁) (N j) (τ j) := by
    rw [ModulesPullbackTriv.triv_congr (e k) (e i) (F.map_comp h₁ h₂) (hβc h₁ h₂) (hβ _) hcomp,
      ModulesPullbackTriv.triv_comp (e i) (e j) (e k) (F.map h₁) (F.map h₂) (β h₁) (β h₂) (hβ h₁) (hβ h₂)
        hcomp, hT₂, ModulesPullbackTriv.triv_mapIso]
  -- both sides agree after pullback along the section `e i`
  have key : (Scheme.Modules.pullback (e i)).mapIso (θ i k (h₁ ≫ h₂)) =
      (Scheme.Modules.pullback (e i)).mapIso
        ((Scheme.Modules.pullbackCongr (F.map_comp h₁ h₂)).app (N k) ≪≫
          ((Scheme.Modules.pullbackComp (F.map h₁) (F.map h₂)).app (N k)).symm ≪≫
          (Scheme.Modules.pullback (F.map h₁)).mapIso (θ j k h₂) ≪≫ θ i j h₁) := by
    ext : 1
    simp only [Functor.mapIso_hom]
    rw [hθ i k (h₁ ≫ h₂), hT]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, CategoryTheory.Functor.map_comp, Category.assoc]
    rw [hθ i j h₁, Iso.trans_hom, Iso.symm_hom]
  have hsymm := hrig i (N i) _ (hN i) (θ i k (h₁ ≫ h₂)).symm
    (((Scheme.Modules.pullbackCongr (F.map_comp h₁ h₂)).app (N k) ≪≫
          ((Scheme.Modules.pullbackComp (F.map h₁) (F.map h₂)).app (N k)).symm ≪≫
          (Scheme.Modules.pullback (F.map h₁)).mapIso (θ j k h₂) ≪≫ θ i j h₁).symm)
    (congrArg Iso.inv key)
  exact Iso.symm_eq_iff.mp hsymm

end HodgeLean.Foundations.Library.Families.ModulesGlueLocallyDirected
