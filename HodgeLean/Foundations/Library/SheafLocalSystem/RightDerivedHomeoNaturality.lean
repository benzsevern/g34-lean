module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicFibreDerived
public import HodgeLean.Foundations.Library.SheafLocalSystem.ProperBaseChangeNaturality

@[expose] public section

/-!
# The transport of derived global sections along a homeomorphism is natural in the sheaf (natcomp unit N5)

PAPER: weil-qsqrt3-v1.5.tex lem:gm l.466-473 (the stalk of `R^1 a_* K` at `b` is `H^1(C_b; K)`, compatibly with
transport and the deck action).
`RightDerivedSectionsIsoOfHomeoNaturality`.

Main's choice-free transport `ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e M N α q :
R^qΓ(T, M) ≅ R^qΓ(Z, N)` (for `e : T ≅ Z` and `α : e⁻¹^* M ≅ N`) is a composite of a component of the natural
isomorphism `rightDerivedIsoOfIso (sectionsIsoPullbackInv e) q`, the ported degreewise Leray comparison
`LerayDegreewise.rightDerivedCompObjIso` and `R^qΓ_Z(α)`. This file shows that it is natural in the sheaf:

* `rightDerivedSectionsIsoOfHomeo_hom_naturality`: for `u : M ⟶ M'`, `v : N ⟶ N'` with `e⁻¹^*(u) ≫ α' = α ≫ v`, the
  square `R^qΓ_T(u) ≫ transport(α') = transport(α) ≫ R^qΓ_Z(v)` commutes (the first factor by naturality of
  `NatTrans.rightDerived`, the second by main's `ProperBaseChangeNaturality.rightDerivedCompObjIso_hom_naturality`);
* `RightDerivedSectionsIsoOfHomeoNaturality` and its body `rightDerivedSectionsIsoOfHomeo_naturality`: an
  isomorphism `γ : M ≅ M'` may be moved out of the coefficient isomorphism,
  `transport(e⁻¹^*(γ) ≪≫ α) = R^qΓ_T(γ) ≪≫ transport(α)`.

No choice is introduced: the file defines one `Prop` and proves theorems.
Scope: general sheaf theory on topological spaces, abelian-group coefficients; no G34 term.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedHomeoNaturality

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- **The transport along a homeomorphism is natural in the sheaf** (square form). For `e : T ≅ Z`, coefficient
isomorphisms `α : e⁻¹^* M ≅ N`, `α' : e⁻¹^* M' ≅ N'` and maps `u : M ⟶ M'`, `v : N ⟶ N'` with
`e⁻¹^*(u) ≫ α' = α ≫ v`, the transports intertwine `R^qΓ_T(u)` and `R^qΓ_Z(v)`.
Source: `ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo`; Mathlib `NatTrans.naturality`;
`ProperBaseChangeNaturality.rightDerivedCompObjIso_hom_naturality` (The Stacks Project (2026 online edition),
Tag 015M, citation not checked against the text). -/
theorem rightDerivedSectionsIsoOfHomeo_hom_naturality {T Z : TopCat.{0}} (e : T ≅ Z)
    {M M' : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    {N N' : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}} (u : M ⟶ M') (v : N ⟶ N')
    (α : (Stacks.Cohomology.AbelianColimit.sheafPullback e.inv).obj M ≅ N)
    (α' : (Stacks.Cohomology.AbelianColimit.sheafPullback e.inv).obj M' ≅ N')
    (h : (Stacks.Cohomology.AbelianColimit.sheafPullback e.inv).map u ≫ α'.hom = α.hom ≫ v) (q : ℕ) :
    ((Stacks.Topology.sectionsFunctor T).rightDerived q).map u ≫
        (ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e M' N' α' q).hom =
      (ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e M N α q).hom ≫
        ((Stacks.Topology.sectionsFunctor Z).rightDerived q).map v := by
  have := Stacks.Cohomology.AbelianColimit.sheafPullback_additive e.inv
  have := Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteLimits e.inv
  have := Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteColimits e.inv
  have h₃ : ((Stacks.Topology.sectionsFunctor Z).rightDerived q).map
        ((Stacks.Cohomology.AbelianColimit.sheafPullback e.inv).map u) ≫
          ((Stacks.Topology.sectionsFunctor Z).rightDerived q).map α'.hom =
        ((Stacks.Topology.sectionsFunctor Z).rightDerived q).map α.hom ≫
          ((Stacks.Topology.sectionsFunctor Z).rightDerived q).map v := by
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  unfold ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo
  exact ProperBaseChangeNaturality.trans_hom_naturality
    ((Stacks.Cohomology.CechDelta.rightDerivedIsoOfIso
      (ParabolicFibreDerived.sectionsIsoPullbackInv e) q).hom.naturality u)
    (ProperBaseChangeNaturality.trans_hom_naturality
      (ProperBaseChangeNaturality.rightDerivedCompObjIso_hom_naturality
        (Stacks.Cohomology.AbelianColimit.sheafPullback e.inv) (Stacks.Topology.sectionsFunctor Z)
        (fun I _ ↦ ParabolicFibreDerived.rightAcyclic_sections_pullback_inv e I) u
        (Functor.rightAcyclic_of_exact _ M) (Functor.rightAcyclic_of_exact _ M') q)
      h₃)

/-- **Unit N5 (statement).** The transport of derived global sections along a homeomorphism is natural in the sheaf:
an isomorphism `γ : M ≅ M'` may be moved out of the coefficient isomorphism.
`ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo`. -/
def RightDerivedSectionsIsoOfHomeoNaturality : Prop :=
  ∀ (T Z : TopCat.{0}) (e : T ≅ Z) (M M' : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
    (N : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}) (γ : M ≅ M')
    (α : (Stacks.Cohomology.AbelianColimit.sheafPullback e.inv).obj M' ≅ N) (q : ℕ),
    ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e M N
        ((Stacks.Cohomology.AbelianColimit.sheafPullback e.inv).mapIso γ ≪≫ α) q =
      ((Stacks.Topology.sectionsFunctor T).rightDerived q).mapIso γ ≪≫
        ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e M' N α q

/-- **Unit N5.** `RightDerivedSectionsIsoOfHomeoNaturality` holds: the square form at `u := γ.hom`, `v := 𝟙 N`.
Source: `rightDerivedSectionsIsoOfHomeo_hom_naturality`; Mathlib `CategoryTheory.Iso.ext`. -/
theorem rightDerivedSectionsIsoOfHomeo_naturality : RightDerivedSectionsIsoOfHomeoNaturality := by
  intro T Z e M M' N γ α q
  refine Iso.ext ?_
  rw [Iso.trans_hom, Functor.mapIso_hom]
  refine Eq.trans ?_ (rightDerivedSectionsIsoOfHomeo_hom_naturality e γ.hom (𝟙 N)
    ((Stacks.Cohomology.AbelianColimit.sheafPullback e.inv).mapIso γ ≪≫ α) α
    (by rw [Iso.trans_hom, Functor.mapIso_hom, Category.comp_id]) q).symm
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

end HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedHomeoNaturality
