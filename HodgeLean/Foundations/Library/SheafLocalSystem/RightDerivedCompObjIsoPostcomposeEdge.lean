module

public import HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedCompObjIsoCoherence
public import HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedCompEdge
public import HodgeLean.Ported.Stacks.StacksFrontier.Homology.DerivedIndexing.Composite
import all HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.SheafifiedCohomologyPresheaf

@[expose] public section

/-!
# The degreewise comparison commutes with an exact functor, when the inner functor preserves injectives

PAPER: weil-qsqrt3-v1.5.tex lem:gm l.466-473 (the deck action on `(R¹a_*K)_b = H¹(C_b; K)`, read through proper base
change and Leray for a composite).
`RightDerivedCompObjIsoCoherence.RightDerivedCompObjIsoPostcompose`.

For an exact functor `S`, the ported `rightDerivedPostcomposeIso (F := G) S n : R^nG ⋙ S ≅ R^n(G ⋙ S)` is Mathlib's
`mapHomologyIso` on the chosen injective resolution, and, when `F` preserves injective objects, the inverse of the
degreewise comparison `rightDerivedCompObjIso F G` is the ported edge morphism (natcomp N3a,
`RightDerivedCompEdge.edge_app_eq_rightDerivedCompObjIso_inv`), which is the homology of `G` applied to one comparison of
injective resolutions. So both are read on resolutions, where the compatibility is the naturality of `mapHomologyIso`:

* `edge_app_eq_homologyFunctor_map`: the edge morphism at `M` is the homotopy-category homology of `Q` applied to the
  chosen comparison of resolutions;
* `rightDerivedPostcomposeIso_hom_naturality_homotopy`: `rightDerivedPostcomposeIso` is natural along any chain map
  between the chosen resolutions after `G`;
* `rightDerivedPostcomposeIso_hom_comp_edge`: the edge form of the compatibility;
* `rightDerivedCompObjIsoPostcompose_of_preservesInjectiveObjects`: g3b1b's `RightDerivedCompObjIsoPostcompose` for
  every `F` that preserves injective objects (for instance the direct image along a homeomorphism);
* `rightDerivedCompObjIso_hom_innerNaturality`: the inner naturality of the comparison along a natural transformation
  `β : F ⟶ F'` (main's `rightDerivedCompObjIsoInnerNaturality_of_iso` uses only `β.hom`).

Scope: general homological algebra (abelian categories with enough injectives); no topology and no G34 term.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedCompObjIsoPostcomposeEdge

section Resolutions

variable {C D E A : Type*} [Category* C] [Category* D] [Category* E] [Category* A]
  [Abelian C] [Abelian D] [Abelian E] [Abelian A] [EnoughInjectives C] [EnoughInjectives D]

/-- **The edge morphism on the chosen resolutions.** For `P` preserving injective objects, the ported edge morphism at
`X` is the homology, in the homotopy category, of `Q` applied to the chosen comparison of injective resolutions
`resolutionComparison P X`: the two `isoRightDerivedObj` factors of its definition are, at the chosen resolutions, the
components of `HomotopyCategory.homologyFunctorFactors`, which cancel by naturality (`NatIso.naturality_2`).
Source: ported `Stacks.Cohomology.RightDerivedEdge.edge`,
`Stacks.DerivedIndexing.isoRightDerivedObj_injectiveResolution`; Mathlib
`HomotopyCategory.homologyFunctorFactors`. -/
theorem edge_app_eq_homologyFunctor_map (P : C ⥤ D) [P.Additive] [P.PreservesInjectiveObjects] (Q : D ⥤ E)
    [Q.Additive] (n : ℕ) (X : C) :
    (Stacks.Cohomology.RightDerivedEdge.edge P Q n).app X =
      (HomotopyCategory.homologyFunctor E (ComplexShape.up ℕ) n).map
        ((HomotopyCategory.quotient E (ComplexShape.up ℕ)).map
          ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map
            (Stacks.Cohomology.RightDerivedEdge.resolutionComparison P X))) := by
  have hJ := Stacks.DerivedIndexing.isoRightDerivedObj_injectiveResolution Q (P.obj X) n
  have hI : (Stacks.Cohomology.RightDerivedEdge.isoRightDerivedObjComp P Q (injectiveResolution X) n).inv =
      (HomotopyCategory.homologyFunctorFactors E (ComplexShape.up ℕ) n).inv.app
        ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj (injectiveResolution X).cocomplex)) :=
    Stacks.DerivedIndexing.isoRightDerivedObj_injectiveResolution_inv (P ⋙ Q) X n
  change ((injectiveResolution (P.obj X)).isoRightDerivedObj Q n).hom ≫
      (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n).map
        ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (Stacks.Cohomology.RightDerivedEdge.resolutionComparison P X)) ≫
      (Stacks.Cohomology.RightDerivedEdge.isoRightDerivedObjComp P Q (injectiveResolution X) n).inv = _
  rw [hJ, hI]
  exact NatIso.naturality_2 (HomotopyCategory.homologyFunctorFactors E (ComplexShape.up ℕ) n)
    ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (Stacks.Cohomology.RightDerivedEdge.resolutionComparison P X))

/-- **`rightDerivedPostcomposeIso` is natural along chain maps between the chosen resolutions.** For additive `F`, `G`,
an exact `S`, objects `N` of `D` and `M` of `C`, and a chain map `φ` from the chosen injective resolution of `N` to `F`
applied to the chosen injective resolution of `M`, `rightDerivedPostcomposeIso` for `G` at `N` and for `F ⋙ G` at `M`
intertwine the homotopy-category homology of `(G ⋙ S) φ` and `S` of that of `G φ`. On complexes this is
`ShortComplex.mapHomologyIso_inv_naturality`.
Source: ported `Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso` (its naturality proof);
Mathlib `ShortComplex.mapHomologyIso_inv_naturality`. -/
theorem rightDerivedPostcomposeIso_hom_naturality_homotopy (F : C ⥤ D) [F.Additive] (G : D ⥤ E) (S : E ⥤ A)
    [G.Additive] [S.Additive] [S.PreservesHomology] (N : D) (M : C) (n : ℕ)
    (φ : (injectiveResolution N).cocomplex ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (injectiveResolution M).cocomplex) :
    ((Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso (F := G) S n).app N).hom ≫
        (HomotopyCategory.homologyFunctor A (ComplexShape.up ℕ) n).map
          ((HomotopyCategory.quotient A (ComplexShape.up ℕ)).map
            (((G ⋙ S).mapHomologicalComplex (ComplexShape.up ℕ)).map φ)) =
      S.map ((HomotopyCategory.homologyFunctor E (ComplexShape.up ℕ) n).map
          ((HomotopyCategory.quotient E (ComplexShape.up ℕ)).map
            ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ))) ≫
        ((Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso (F := F ⋙ G) S n).app M).hom := by
  unfold Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso
  simp only [Iso.app_hom, NatIso.ofComponents_hom_app]
  unfold Functor.rightDerived Functor.rightDerivedToHomotopyCategory
  simp only [Functor.comp_obj]
  unfold HomotopyCategory.homologyFunctor
  dsimp [Functor.comp_map, Functor.mapHomotopyCategory, HomologicalComplex.homologyFunctor]
  exact (ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor E (ComplexShape.up ℕ) n).map
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ)) S).symm

/-- **The edge form of the compatibility of the degreewise comparison with an exact functor.** For `F` preserving
injective objects and `S` exact, `rightDerivedPostcomposeIso` for `G` at `F M` followed by the edge morphism of
`(F, G ⋙ S)` is `S` of the edge morphism of `(F, G)` followed by `rightDerivedPostcomposeIso` for `F ⋙ G` at `M`.
Source: `edge_app_eq_homologyFunctor_map`, `rightDerivedPostcomposeIso_hom_naturality_homotopy`. -/
theorem rightDerivedPostcomposeIso_hom_comp_edge (F : C ⥤ D) (G : D ⥤ E) (S : E ⥤ A) [F.Additive] [G.Additive]
    [S.Additive] [S.PreservesHomology] [F.PreservesInjectiveObjects] (M : C) (n : ℕ) :
    ((Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso (F := G) S n).app (F.obj M)).hom ≫
        (Stacks.Cohomology.RightDerivedEdge.edge F (G ⋙ S) n).app M =
      S.map ((Stacks.Cohomology.RightDerivedEdge.edge F G n).app M) ≫
        ((Stacks.Cohomology.HigherDirectImagePresheaf.rightDerivedPostcomposeIso (F := F ⋙ G) S n).app M).hom := by
  rw [edge_app_eq_homologyFunctor_map F (G ⋙ S) n M, edge_app_eq_homologyFunctor_map F G n M]
  exact rightDerivedPostcomposeIso_hom_naturality_homotopy F G S (F.obj M) M n
    (Stacks.Cohomology.RightDerivedEdge.resolutionComparison F M)

end Resolutions

section Comparison

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe w w' w'' v v' v'' v''' u u' u'' u'''

variable {C : Type u} {D : Type u'} {E : Type u''} {A : Type u'''}
  [Category.{v} C] [Category.{v'} D] [Category.{v''} E] [Category.{v'''} A]
  [Abelian C] [Abelian D] [Abelian E] [Abelian A]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w} D] [HasDerivedCategory.{w'} E] [HasDerivedCategory.{w''} A]
  [EnoughInjectives C] [EnoughInjectives D]

/-- **g3b1b's `RightDerivedCompObjIsoPostcompose` when the inner functor preserves injective objects.** The
degreewise comparison is inverse to the edge morphism (natcomp N3a), and the edge form holds
(`rightDerivedPostcomposeIso_hom_comp_edge`).
Source: The Stacks Project (2026 online edition), Tag 015M (citation not checked against the text);
`RightDerivedCompEdge.edge_app_eq_rightDerivedCompObjIso_inv`; `rightDerivedPostcomposeIso_hom_comp_edge`. -/
theorem rightDerivedCompObjIsoPostcompose_of_preservesInjectiveObjects (F : C ⥤ D) (G : D ⥤ E) (S : E ⥤ A)
    [F.Additive] [G.Additive] [S.Additive] [S.PreservesHomology] [F.PreservesInjectiveObjects]
    (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I))
    (hFGS : ∀ I : C, Injective I → (G ⋙ S).rightAcyclic (F.obj I)) (M : C) (hM : F.rightAcyclic M) (n : ℕ) :
    RightDerivedCompObjIsoCoherence.RightDerivedCompObjIsoPostcompose F G S hFG hFGS M hM n := by
  have hE := rightDerivedPostcomposeIso_hom_comp_edge F G S M n
  rw [RightDerivedCompEdge.edge_app_eq_rightDerivedCompObjIso_inv F (G ⋙ S) hFGS M hM n,
    RightDerivedCompEdge.edge_app_eq_rightDerivedCompObjIso_inv F G hFG M hM n] at hE
  simp only [Iso.app_hom] at hE
  unfold RightDerivedCompObjIsoCoherence.RightDerivedCompObjIsoPostcompose
  refine (Iso.comp_inv_eq _).1 ?_
  rw [Category.assoc, hE, ← S.map_comp_assoc, Iso.hom_inv_id, S.map_id, Category.id_comp]

end Comparison

section Inner

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives C] [EnoughInjectives D]

/-- **Inner naturality of the degreewise comparison along a natural transformation.** For `β : F ⟶ F'`,
`R^n(β ▷ G)` followed by the comparison for `F'` is the comparison for `F` followed by `R^nG(β_M)`. This is main's
`RightDerivedCompObjIsoCoherence.rightDerivedCompObjIsoInnerNaturality_of_iso` with `β` not assumed invertible (its
proof uses only `β.hom`).
Source: The Stacks Project (2026 online edition), Tag 015M (citation not checked against the text);
`RightDerivedCompObjIsoCoherence.rightDerivedFunctorPlusComp_naturality_left`,
`RightDerivedCompObjIsoCoherence.rightDerivedFunctorPlusSingleObjIso_naturality`. -/
theorem rightDerivedCompObjIso_hom_innerNaturality (F F' : C ⥤ D) (G : D ⥤ E) [F.Additive] [F'.Additive]
    [G.Additive] (β : F ⟶ F') (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I))
    (hF'G : ∀ I : C, Injective I → G.rightAcyclic (F'.obj I)) (M : C) (hM : F.rightAcyclic M)
    (hM' : F'.rightAcyclic M) (n : ℕ) :
    (NatTrans.rightDerived (Functor.whiskerRight β G) n).app M ≫
        (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F' G hF'G M hM' n).hom =
      (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F G hFG M hM n).hom ≫
        (G.rightDerived n).map (β.app M) := by
  have h₁ := NatTrans.congr_app
    (Stacks.DerivedIndexing.rightDerivedIso_hom_naturality (Functor.whiskerRight β G) n) M
  have h₂ := NatTrans.congr_app (RightDerivedCompObjIsoCoherence.rightDerivedFunctorPlusComp_naturality_left G β)
    ((DerivedCategory.Plus.singleFunctor C 0).obj M)
  have h₃ := RightDerivedCompObjIsoCoherence.rightDerivedFunctorPlusSingleObjIso_naturality β M hM hM'
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at h₁ h₂
  unfold Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso
  exact ProperBaseChangeNaturality.trans_hom_naturality h₁
    (ProperBaseChangeNaturality.trans_hom_naturality
      (ProperBaseChangeNaturality.mapIso_hom_naturality (DerivedCategory.Plus.homologyFunctor E (n : ℤ)) h₂)
      (ProperBaseChangeNaturality.trans_hom_naturality
        (ProperBaseChangeNaturality.mapIso_hom_naturality (DerivedCategory.Plus.homologyFunctor E (n : ℤ))
          (ProperBaseChangeNaturality.mapIso_hom_naturality G.rightDerivedFunctorPlus h₃))
        (ProperBaseChangeNaturality.symm_hom_naturality
          ((Stacks.DerivedIndexing.rightDerivedIso G n).hom.naturality (β.app M)))))

end Inner

end HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedCompObjIsoPostcomposeEdge

end
