module

public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.PullbackMap

@[expose] public section

/-!
# Sheaf cohomology is invariant under homeomorphisms

For an isomorphism `e : X ≅ Y` of topological spaces and an abelian sheaf `G` on `Y`, F1's pullback map
`cohomologyPullback e.hom G n : Hⁿ(Y, G) → Hⁿ(X, e⁻¹ G)` is a bijection
(`cohomologyPullback_bijective_of_iso`); with an isomorphism `e⁻¹ G ≅ F` this gives
`Hⁿ(X, F) ≃+ Hⁿ(Y, G)` (`sheafHEquivOfPullbackIso`). The proof uses only the functoriality of the pullback map
in the map (`cohomologyPullback_comp`, `cohomologyPullback_id`): the two composites of `e.hom^*` and `e.inv^*`
are pullbacks along identities, up to isomorphisms of sheaves.

General sheaf theory, no family or paper object.
-/

noncomputable section

open CategoryTheory TopologicalSpace
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open TopCat.SheafCohomology

namespace HodgeLean.Foundations.Library.SheafLocalSystem.HomeomorphCohomology

/-- The map on cohomology induced by an isomorphism of abelian sheaves is bijective.
Source: Mathlib `CategoryTheory.Sheaf.H.map_comp_apply`, `CategoryTheory.Sheaf.H.map_id_apply`. -/
theorem H_map_bijective_of_iso {X : TopCat.{0}}
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}} (e : F ≅ G) (n : ℕ) :
    Function.Bijective (CategoryTheory.Sheaf.H.map e.hom n) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨CategoryTheory.Sheaf.H.map e.inv n, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← CategoryTheory.Sheaf.H.map_comp_apply, e.hom_inv_id, CategoryTheory.Sheaf.H.map_id_apply]
  · rw [← CategoryTheory.Sheaf.H.map_comp_apply, e.inv_hom_id, CategoryTheory.Sheaf.H.map_id_apply]

/-- The pullback map on cohomology along a continuous map equal to the identity is bijective.
Source: F1 `TopCat.SheafCohomology.cohomologyPullback_id` (The Stacks Project, Tag 01FF). -/
theorem cohomologyPullback_bijective_of_eq_id {Y : TopCat.{0}} (k : Y ⟶ Y) (hk : k = 𝟙 Y)
    (F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) (n : ℕ) :
    Function.Bijective (cohomologyPullback k F n) := by
  subst hk
  have h : ⇑(cohomologyPullback (𝟙 Y) F n) =
      ⇑(CategoryTheory.Sheaf.H.map ((pullbackIdIso Y).app F).inv n) :=
    funext fun x ↦ cohomologyPullback_id F n x
  rw [h]
  exact H_map_bijective_of_iso ((pullbackIdIso Y).app F).symm n

/-- If `g ≫ f = 𝟙`, the composite `g^* ∘ f^*` of pullback maps on cohomology is bijective.
Source: F1 `TopCat.SheafCohomology.cohomologyPullback_comp` (The Stacks Project, Tag 01FF). -/
theorem cohomologyPullback_comp_bijective {X Y : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ X)
    (hgf : g ≫ f = 𝟙 Y) (F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) (n : ℕ) :
    Function.Bijective (cohomologyPullback g _ n ∘ cohomologyPullback f F n) := by
  have h : cohomologyPullback g _ n ∘ cohomologyPullback f F n =
      CategoryTheory.Sheaf.H.map ((pullbackCompIso f g).hom.app F) n ∘
        cohomologyPullback (g ≫ f) F n := by
    funext x
    simp only [Function.comp_apply]
    rw [cohomologyPullback_comp, ← CategoryTheory.Sheaf.H.map_comp_apply, ← NatTrans.comp_app,
      Iso.inv_hom_id, NatTrans.id_app, CategoryTheory.Sheaf.H.map_id_apply]
  rw [h]
  exact (H_map_bijective_of_iso ((pullbackCompIso f g).app F) n).comp
    (cohomologyPullback_bijective_of_eq_id _ hgf F n)

/-- **Sheaf cohomology is invariant under homeomorphisms.** For an isomorphism `e : X ≅ Y` of topological
spaces, the pullback map `Hⁿ(Y, G) → Hⁿ(X, e⁻¹ G)` is bijective.
Source: The Stacks Project, Tag 01FF (pullback on cohomology and its functoriality; F1
`TopCat.SheafCohomology.cohomologyPullback_comp`, `cohomologyPullback_id`). -/
theorem cohomologyPullback_bijective_of_iso {X Y : TopCat.{0}} (e : X ≅ Y)
    (F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) (n : ℕ) :
    Function.Bijective (cohomologyPullback e.hom F n) := by
  have h₁ := cohomologyPullback_comp_bijective e.hom e.inv e.inv_hom_id F n
  have h₂ : Function.Injective (cohomologyPullback e.inv ((sheafPullback e.hom).obj F) n) :=
    (cohomologyPullback_comp_bijective e.inv e.hom e.hom_inv_id _ n).1.of_comp
  refine ⟨h₁.1.of_comp, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := h₁.2 (cohomologyPullback e.inv _ n y)
  exact ⟨x, h₂ hx⟩

/-- Cohomology along a homeomorphism `e : X ≅ Y` and an isomorphism `e⁻¹ G ≅ F` of sheaves on `X`:
`Hⁿ(X, F) ≃+ Hⁿ(Y, G)`.
Source: `cohomologyPullback_bijective_of_iso`, `H_map_bijective_of_iso`. -/
def sheafHEquivOfPullbackIso {X Y : TopCat.{0}} (e : X ≅ Y)
    (G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (α : (sheafPullback e.hom).obj G ≅ F)
    (n : ℕ) : CategoryTheory.Sheaf.H.{0} F n ≃+ CategoryTheory.Sheaf.H.{0} G n :=
  (AddEquiv.ofBijective _ (H_map_bijective_of_iso α.symm n)).trans
    (AddEquiv.ofBijective _ (cohomologyPullback_bijective_of_iso e G n)).symm

end HodgeLean.Foundations.Library.SheafLocalSystem.HomeomorphCohomology
