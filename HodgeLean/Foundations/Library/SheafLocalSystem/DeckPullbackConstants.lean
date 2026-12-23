module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ProperBaseChangeDeck
public import HodgeLean.Foundations.Library.SheafLocalSystem.DerivedChartMoveEmpty
public import HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedSectionsDerivedMap
public import HodgeLean.Foundations.Library.HigherDirectImage.ModuleStructureProofs
public import HodgeLean.Foundations.Library.SheafSingular.ManifoldComparison
public import HodgeLean.Foundations.Library.Topology.RationalSheafDerivedComparison
public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.HomotopyInvariance

/-!
# The deck pullback on fibre classes is the ported pullback map

PAPER: weil-qsqrt3-v1.5.tex lem:gm l.466-473 (the deck action on `(R¹a_*K)_b = H¹(C_b; K)`).
`fibreDerivedPullback d hd M y …` (built from `derivedConstantPullback`)
equals `derivedCohomologyMap (fibreSelfMap d hd y) (constantsFMap _)` up to `pullbackConstantsIso`.

The deck form of proper base change at a point is stated through `derivedConstantPullback e M`: the map
on `R^qΓ(Z, M_Z)` induced by the canonical `M_Z ⟶ e_* M_Z` (`constantPushforwardMap`), followed by the inverse of
the degenerate Leray isomorphism along `e`. Natcomp's κ and its naturality N2 speak about the ported pullback map
`derivedCohomologyMap e (constantsFMap e)` instead. This file identifies the two:

* `derivedCohomologyMap_precomp`, `derivedCohomologyMap_precomp_top`: the pullback map at `ψ ≫ φ` is `R^pΓ(ψ)` followed
  by the pullback map at `φ` (the companion of n4's `derivedCohomologyMap_comp_map`);
* `constantPushforwardMap_eq_constantSheafToPushforward`, `constantsFMap_eq_constantSheafToPushforward`,
  `constantPushforwardMap_eq_constantsFMap`: C8's canonical map, F1's adjunct comparison and natcomp's `f`-map of the
  constants are one map;
* `derivedConstantPullback_eq`, `derivedConstantPullback_rat_eq`: g3b1b's pullback is the ported pullback map (N3c);
* `fibreDerivedPullback_eq`: g3b1b's fibre pullback `fibreDerivedPullback d hd ℚ y` is
  `derivedCohomologyMap (fibreSelfMap d hd y) (constantsFMap _)` read through `M_X|_{f⁻¹(y)} ≅ M_{f⁻¹(y)}`;
* `higherDirectImageStalkDeckDerived_iff`: g3b1b's derived deck form at `M = ℚ`, restated with the ported pullback map
  on the fibre, the form that natcomp's N2 turns into `cohomologyMap ℚ q (fibreSelfMap d hd y)`;
* `stalkDeck_manifoldSingularEquiv`: g3b1b's derived deck form at `ℚ` in degree `1`, read through F1's stalk
  isomorphism, `ℚ_X|_{f⁻¹(y)} ≅ ℚ_{f⁻¹(y)}`, the transport along a homeomorphism `e` of the fibre onto a manifold `C`
  and κ⁻¹: the deck action on the stalk is singular pullback along any self-map of `C` matching `d_y` under `e`.

No `Sheaf.H` and no per-space choice: the only choices are the structural ones of the ported constructions.
Used in `actualStalkSingular_deck`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open HodgeLean.Topology.RationalSheafDerivedComparison

namespace HodgeLean.Foundations.Library.SheafLocalSystem.DeckPullbackConstants

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

/-! ### Precomposition with a map of source sheaves -/

/-- **Precomposition with a map of source sheaves.** The pullback map on right derived sections at `ψ ≫ φ` is
`R^pΓ(V, ψ)` followed by the pullback map at `φ`.
Source: ported `Stacks.Cohomology.SpectralLimit.IsDerivedCohomologyMap.eq_derivedCohomologyMap`,
`Stacks.Cohomology.SpectralLimit.sectionsComplexMap_comp_left`; Mathlib
`CategoryTheory.InjectiveResolution.isoRightDerivedObj_hom_naturality`. -/
theorem derivedCohomologyMap_precomp {X Y : TopCat.{u}} (f : X ⟶ Y)
    {F : X.Sheaf AddCommGrpCat.{u}} {G G' : Y.Sheaf AddCommGrpCat.{u}}
    (ψ : G' ⟶ G) (φ : G ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F)
    (V : Opens Y) (U : Opens X) (h : U ≤ (Opens.map f).obj V) (p : ℕ) :
    Stacks.Cohomology.SpectralLimit.derivedCohomologyMap f (ψ ≫ φ) V U h p =
      ((Stacks.Cohomology.SpectralLimit.sections.{u, u} Y V).rightDerived p).map ψ ≫
        Stacks.Cohomology.SpectralLimit.derivedCohomologyMap f φ V U h p := by
  obtain ⟨ψ₁, hψ₁⟩ := Stacks.Cohomology.SpectralLimit.exists_lift f φ (InjectiveResolution.of G)
    (InjectiveResolution.of F)
  have hβ := InjectiveResolution.desc_commutes_zero ψ (InjectiveResolution.of G) (InjectiveResolution.of G')
  have hlift : (InjectiveResolution.of G').ι.f 0 ≫
      (InjectiveResolution.desc ψ (InjectiveResolution.of G) (InjectiveResolution.of G') ≫ ψ₁).f 0 =
      (ψ ≫ φ) ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map ((InjectiveResolution.of F).ι.f 0) := by
    rw [HomologicalComplex.comp_f, ← Category.assoc, hβ]
    simp only [Category.assoc]
    exact (Category.assoc _ _ _).trans (congrArg (fun t ↦ ψ ≫ t) hψ₁)
  rw [← Stacks.Cohomology.SpectralLimit.IsDerivedCohomologyMap.eq_derivedCohomologyMap f
      (⟨InjectiveResolution.of G', InjectiveResolution.of F, _, hlift, rfl⟩ :
        Stacks.Cohomology.SpectralLimit.IsDerivedCohomologyMap f _ V U h p _),
    ← Stacks.Cohomology.SpectralLimit.IsDerivedCohomologyMap.eq_derivedCohomologyMap f
      (⟨InjectiveResolution.of G, InjectiveResolution.of F, ψ₁, hψ₁, rfl⟩ :
        Stacks.Cohomology.SpectralLimit.IsDerivedCohomologyMap f φ V U h p _),
    Stacks.Cohomology.SpectralLimit.sectionsComplexMap_comp_left, HomologicalComplex.homologyMap_comp,
    InjectiveResolution.isoRightDerivedObj_hom_naturality_assoc ψ (InjectiveResolution.of G')
      (InjectiveResolution.of G) _ hβ (Stacks.Cohomology.SpectralLimit.sections.{u, u} Y V) p]
  simp only [Category.assoc]
  rfl

/-- `derivedCohomologyMap_precomp` at the top opens, in the `Stacks.Topology.sectionsFunctor` spelling of global
sections.
Source: `derivedCohomologyMap_precomp`. -/
theorem derivedCohomologyMap_precomp_top {X Y : TopCat.{0}} (f : X ⟶ Y)
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    {G G' : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}}
    (ψ : G' ⟶ G) (φ : G ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj F) (p : ℕ) :
    Stacks.Cohomology.SpectralLimit.derivedCohomologyMap f (ψ ≫ φ) ⊤ ⊤ le_top p =
      ((Stacks.Topology.sectionsFunctor Y).rightDerived p).map ψ ≫
        Stacks.Cohomology.SpectralLimit.derivedCohomologyMap f φ ⊤ ⊤ le_top p :=
  derivedCohomologyMap_precomp f ψ φ ⊤ ⊤ le_top p

/-! ### The three constant maps agree -/

/-- **C8's canonical map is F1's adjunct comparison.** For a self-map `e` of `Z`, `constantPushforwardMap e M` (the
unit `M → Γ(Z, M_Z)` restricted to `e⁻¹ Z`) is `constantSheafToPushforward e M` (the adjunct of `e⁻¹ M_Z ≅ M_Z`): both
send the constant global section `a` to the constant global section `a`. Source: Kashiwara–Schapira, *Sheaves on
Manifolds*, Grundlehren 292 (1990), §2.3 (the constant sheaf functor is left adjoint to global sections; citation not
checked against the text); C8 `ModuleStructureProofs.constantPushforwardMap_unit`; ported
`TopCat.SheafCohomology.constantSheafToPushforward_unit`, `Weil.ConstantSheafSections.constSection_res`. -/
theorem constantPushforwardMap_eq_constantSheafToPushforward {Z : TopCat.{0}} (e : Z ⟶ Z) (M : AddCommGrpCat.{0}) :
    HodgeLean.Foundations.Library.HigherDirectImage.constantPushforwardMap e M =
      TopCat.SheafCohomology.constantSheafToPushforward e M := by
  apply ((TopCat.SheafCohomology.constantSheafAdjunction Z).homEquiv M _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext a
  have h := ConcreteCategory.congr_hom
    (HodgeLean.Foundations.Library.HigherDirectImage.ModuleStructureProofs.constantPushforwardMap_unit e M) a
  exact h.trans ((Weil.ConstantSheafSections.constSection_res (X := Z) M
    (le_top : (Opens.map e).obj ⊤ ≤ ⊤) a).trans (TopCat.SheafCohomology.constantSheafToPushforward_unit e M a).symm)

/-- **Natcomp's `f`-map of the constants is F1's adjunct comparison** at `M = ℚ`.
Source: `constantsFMap` (definition); `SheafSingular.pullbackConstantsIso_eq`; Mathlib
`CategoryTheory.Adjunction.homEquiv_unit`. -/
theorem constantsFMap_eq_constantSheafToPushforward {X Y : TopCat.{0}} (f : X ⟶ Y) :
    constantsFMap f = TopCat.SheafCohomology.constantSheafToPushforward f (AddCommGrpCat.of ℚ) := by
  refine ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} f).homEquiv_unit _ _ _).trans ?_
  rw [HodgeLean.Foundations.Library.SheafSingular.pullbackConstantsIso_eq]
  rfl

/-- **C8's canonical map at `ℚ` is natcomp's `f`-map of the constants.**
Source: `constantPushforwardMap_eq_constantSheafToPushforward`, `constantsFMap_eq_constantSheafToPushforward`. -/
theorem constantPushforwardMap_eq_constantsFMap {Z : TopCat.{0}} (e : Z ⟶ Z) :
    HodgeLean.Foundations.Library.HigherDirectImage.constantPushforwardMap e (AddCommGrpCat.of ℚ) =
      constantsFMap e :=
  (constantPushforwardMap_eq_constantSheafToPushforward e _).trans
    (constantsFMap_eq_constantSheafToPushforward e).symm

/-! ### g3b1b's pullbacks are the ported pullback map -/

/-- **g3b1b's derived pullback is the ported pullback map** at C8's canonical map: the inverse of F1's degenerate
Leray isomorphism is the pullback map at the identity (N3c), and precomposition absorbs `R^qΓ(constantPushforwardMap)`.
Source: `RightDerivedSectionsDerivedMap.rightDerivedSectionsIsoOfIsZeroEq` (natcomp N3c);
`derivedCohomologyMap_precomp_top`. -/
theorem derivedConstantPullback_eq {Z : TopCat.{0}} (e : Z ⟶ Z) (M : AddCommGrpCat.{0})
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor e).rightDerived p).obj
      ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj M))) (q : ℕ) :
    ProperBaseChangeDeck.derivedConstantPullback e M hacyc q =
      Stacks.Cohomology.SpectralLimit.derivedCohomologyMap e
        (HodgeLean.Foundations.Library.HigherDirectImage.constantPushforwardMap e M) ⊤ ⊤ le_top q := by
  refine (congrArg (fun m ↦ ((Stacks.Topology.sectionsFunctor Z).rightDerived q).map
      (HodgeLean.Foundations.Library.HigherDirectImage.constantPushforwardMap e M) ≫ m)
    (RightDerivedSectionsDerivedMap.rightDerivedSectionsIsoOfIsZeroEq Z Z e _ hacyc q)).trans ?_
  refine (derivedCohomologyMap_precomp_top e
    (HodgeLean.Foundations.Library.HigherDirectImage.constantPushforwardMap e M) (𝟙 _) q).symm.trans ?_
  exact congrArg (fun φ ↦ Stacks.Cohomology.SpectralLimit.derivedCohomologyMap e φ ⊤ ⊤ le_top q)
    (Category.comp_id _)

/-- **g3b1b's derived pullback at `ℚ` is natcomp's pullback map at the constants.**
Source: `derivedConstantPullback_eq`, `constantPushforwardMap_eq_constantsFMap`. -/
theorem derivedConstantPullback_rat_eq {Z : TopCat.{0}} (e : Z ⟶ Z)
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor e).rightDerived p).obj
      ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℚ)))) (q : ℕ) :
    ProperBaseChangeDeck.derivedConstantPullback e (AddCommGrpCat.of ℚ) hacyc q =
      Stacks.Cohomology.SpectralLimit.derivedCohomologyMap e (constantsFMap e) ⊤ ⊤ le_top q :=
  (derivedConstantPullback_eq e _ hacyc q).trans
    (congrArg (fun φ ↦ Stacks.Cohomology.SpectralLimit.derivedCohomologyMap e φ ⊤ ⊤ le_top q)
      (constantPushforwardMap_eq_constantsFMap e))

/-- **g3b1b's fibre pullback is natcomp's pullback map along `d_y`** at `ℚ`, read through F1's
`M_X|_{f⁻¹(y)} ≅ M_{f⁻¹(y)}` at both ends. Source: `ProperBaseChangeDeck.fibreDerivedPullback`
(definition); `derivedConstantPullback_rat_eq`. -/
theorem fibreDerivedPullback_eq {X Y : TopCat.{0}} {f : X ⟶ Y} (d : X ⟶ X) (hd : d ≫ f = f) (y : Y)
    (hacycy : ∀ p : ℕ, 0 < p → IsZero
      (((Stacks.Topology.pushforwardSheafFunctor (ProperBaseChangeDeck.fibreSelfMap d hd y)).rightDerived p).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y))) AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of ℚ)))) (q : ℕ) :
    ProperBaseChangeDeck.fibreDerivedPullback d hd (AddCommGrpCat.of ℚ) y hacycy q =
      ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).map
          ((TopCat.SheafCohomology.constantSheafIsoPullback
            (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).inv.app (AddCommGrpCat.of ℚ)) ≫
        Stacks.Cohomology.SpectralLimit.derivedCohomologyMap (ProperBaseChangeDeck.fibreSelfMap d hd y)
          (constantsFMap (ProperBaseChangeDeck.fibreSelfMap d hd y)) ⊤ ⊤ le_top q ≫
        ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).map
          ((TopCat.SheafCohomology.constantSheafIsoPullback
            (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).hom.app (AddCommGrpCat.of ℚ)) := by
  unfold ProperBaseChangeDeck.fibreDerivedPullback
  rw [derivedConstantPullback_rat_eq]
  rfl

/-- **g3b1b's derived deck form at `ℚ` with the ported pullback map on the fibre.** The stalk at `y` of the deck
endomorphism `deckEnd` of `R^q f_* ℚ_X` is, through F1's stalk isomorphism, natcomp's pullback map along `d_y`
conjugated by `ℚ_X|_{f⁻¹(y)} ≅ ℚ_{f⁻¹(y)}`; the form in which natcomp's N2 reads it as `cohomologyMap ℚ q d_y`.
Source: `ProperBaseChangeDeck.HigherDirectImageStalkDeckDerived` (definition); `fibreDerivedPullback_eq`. -/
theorem higherDirectImageStalkDeckDerived_iff {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y))
    (d : X ≅ X) (hd : d.hom ≫ f = f)
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived p).obj
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℚ)))) (y : Y)
    (hacycy : ∀ p : ℕ, 0 < p → IsZero
      (((Stacks.Topology.pushforwardSheafFunctor (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)).rightDerived p).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y))) AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of ℚ)))) (q : ℕ) :
    ProperBaseChangeDeck.HigherDirectImageStalkDeckDerived hf hsep d hd (AddCommGrpCat.of ℚ) hacyc y hacycy q ↔
      (Stacks.Topology.sheafStalkFunctor y).map
          (ProperBaseChangeDeck.deckEnd f d hd (AddCommGrpCat.of ℚ) hacyc q) ≫
          (ProperBaseChange.higherDirectImageStalkIso y hf.isClosedMap
            (hf.isCompact_preimage isCompact_singleton) hsep q
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℚ))).hom =
        (ProperBaseChange.higherDirectImageStalkIso y hf.isClosedMap
            (hf.isCompact_preimage isCompact_singleton) hsep q
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℚ))).hom ≫
          ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).map
            ((TopCat.SheafCohomology.constantSheafIsoPullback
              (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).inv.app (AddCommGrpCat.of ℚ)) ≫
          Stacks.Cohomology.SpectralLimit.derivedCohomologyMap (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)
            (constantsFMap (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)) ⊤ ⊤ le_top q ≫
          ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).map
            ((TopCat.SheafCohomology.constantSheafIsoPullback
              (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).hom.app (AddCommGrpCat.of ℚ)) := by
  unfold ProperBaseChangeDeck.HigherDirectImageStalkDeckDerived
  rw [fibreDerivedPullback_eq]

/-! ### The deck form in singular cohomology -/

/-- **The deck form of proper base change in singular cohomology**. If
g3b1b's derived deck form holds for `d` at `y` in degree `1` with coefficients `ℚ`, then for a homeomorphism `e` of
the fibre `f⁻¹(y)` onto a manifold `C` and a self-map `dC` of `C` with `dC ≫ e⁻¹ = e⁻¹ ≫ d_y`, the stalk of the deck
endomorphism `deckEnd`, read through F1's stalk isomorphism, `ℚ_X|_{f⁻¹(y)} ≅ ℚ_{f⁻¹(y)}`, the transport along `e` at
the constants and κ⁻¹, is singular pullback along `dC`.
Source: weil-qsqrt3-v1.5.tex lem:gm l.466-473 (the deck action on `(R¹a_*K)_b = H¹(C_b; K)`);
`higherDirectImageStalkDeckDerived_iff`; `DerivedChartMoveEmpty.manifoldSingularEquiv_transport_deck` (natcomp N2,
N4's constants form). -/
theorem stalkDeck_manifoldSingularEquiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : IsProperMap (f.hom : X → Y)) (hsep : IsSeparatedMap (f.hom : X → Y))
    (d : X ≅ X) (hd : d.hom ≫ f = f)
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived p).obj
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℚ)))) (y : Y)
    (hacycy : ∀ p : ℕ, 0 < p → IsZero
      (((Stacks.Topology.pushforwardSheafFunctor (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)).rightDerived p).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (ProperBaseChange.fiber f y))) AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of ℚ))))
    (hdeck : ProperBaseChangeDeck.HigherDirectImageStalkDeckDerived hf hsep d hd (AddCommGrpCat.of ℚ) hacyc y hacycy 1)
    {C : TopCat.{0}} [ChartedSpace E C] [SigmaCompactSpace C] [T2Space C]
    (e : TopCat.of (ProperBaseChange.fiber f y) ≅ C) (dC : C ⟶ C)
    (h : dC ≫ e.inv = e.inv ≫ ProperBaseChangeDeck.fibreSelfMap d.hom hd y)
    (s : ToType ((Stacks.Topology.sheafStalkFunctor y).obj
      (((Stacks.Topology.pushforwardSheafFunctor f).rightDerived 1).obj
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℚ))))) :
    DerivedChartMoveEmpty.manifoldSingularEquiv (E := E) C 1
        ((ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e
          (HodgeLean.Topology.RationalSheafComparison.constants (TopCat.of (ProperBaseChange.fiber f y)))
          (HodgeLean.Topology.RationalSheafComparison.constants C)
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.inv (AddCommGrpCat.of ℚ)) 1).hom
          (((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived 1).map
            ((TopCat.SheafCohomology.constantSheafIsoPullback
              (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).inv.app (AddCommGrpCat.of ℚ))
            ((ProperBaseChange.higherDirectImageStalkIso y hf.isClosedMap
              (hf.isCompact_preimage isCompact_singleton) hsep 1
              ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℚ))).hom
              ((Stacks.Topology.sheafStalkFunctor y).map
                (ProperBaseChangeDeck.deckEnd f d hd (AddCommGrpCat.of ℚ) hacyc 1) s)))) =
      AlgebraicTopology.Singular.cohomologyMap ℚ 1 dC (DerivedChartMoveEmpty.manifoldSingularEquiv (E := E) C 1
        ((ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e
          (HodgeLean.Topology.RationalSheafComparison.constants (TopCat.of (ProperBaseChange.fiber f y)))
          (HodgeLean.Topology.RationalSheafComparison.constants C)
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.inv (AddCommGrpCat.of ℚ)) 1).hom
          (((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived 1).map
            ((TopCat.SheafCohomology.constantSheafIsoPullback
              (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).inv.app (AddCommGrpCat.of ℚ))
            ((ProperBaseChange.higherDirectImageStalkIso y hf.isClosedMap
              (hf.isCompact_preimage isCompact_singleton) hsep 1
              ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℚ))).hom
              s)))) := by
  have h1 := (higherDirectImageStalkDeckDerived_iff hf hsep d hd hacyc y hacycy 1).1 hdeck
  have hs := ConcreteCategory.congr_hom h1 s
  have key : ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived 1).map
        ((TopCat.SheafCohomology.constantSheafIsoPullback
          (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).inv.app (AddCommGrpCat.of ℚ))
        ((ProperBaseChange.higherDirectImageStalkIso y hf.isClosedMap
          (hf.isCompact_preimage isCompact_singleton) hsep 1
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℚ))).hom
          ((Stacks.Topology.sheafStalkFunctor y).map
            (ProperBaseChangeDeck.deckEnd f d hd (AddCommGrpCat.of ℚ) hacyc 1) s)) =
      Stacks.Cohomology.SpectralLimit.derivedCohomologyMap (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)
        (constantsFMap (ProperBaseChangeDeck.fibreSelfMap d.hom hd y)) ⊤ ⊤ le_top 1
        (((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived 1).map
          ((TopCat.SheafCohomology.constantSheafIsoPullback
            (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).inv.app (AddCommGrpCat.of ℚ))
          ((ProperBaseChange.higherDirectImageStalkIso y hf.isClosedMap
            (hf.isCompact_preimage isCompact_singleton) hsep 1
            ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℚ))).hom s)) :=
    (congrArg (((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived 1).map
        ((TopCat.SheafCohomology.constantSheafIsoPullback
          (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).inv.app (AddCommGrpCat.of ℚ))) hs).trans
      ((((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived 1).mapIso
        ((TopCat.SheafCohomology.constantSheafIsoPullback
          (Stacks.subsetInclusion X (ProperBaseChange.fiber f y))).app (AddCommGrpCat.of ℚ))).hom_inv_id_apply _)
  exact (congrArg (fun w ↦ DerivedChartMoveEmpty.manifoldSingularEquiv (E := E) C 1
      ((ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e
        (HodgeLean.Topology.RationalSheafComparison.constants (TopCat.of (ProperBaseChange.fiber f y)))
        (HodgeLean.Topology.RationalSheafComparison.constants C)
        (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.inv (AddCommGrpCat.of ℚ)) 1).hom w))
      key).trans
    (DerivedChartMoveEmpty.manifoldSingularEquiv_transport_deck e
      (ProperBaseChangeDeck.fibreSelfMap d.hom hd y) dC h _)

end HodgeLean.Foundations.Library.SheafLocalSystem.DeckPullbackConstants
