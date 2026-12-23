module

public import HodgeLean.Foundations.Program.G34Native.LemGm.StalkSingularDeckEnd
public import HodgeLean.Foundations.Library.SheafLocalSystem.DeckEndLeray

@[expose] public section

/-!
# Unit G3b-B at the compact `ParabolicFamily` hinge: `ActualDeckEndStalkAt`

PHI-1 (the last step under A-2): the deck action of `g` on the stalk `𝓡_b` of `𝓡 = R¹π̄_*(p_*ℚ)` (C8's
`pushforwardConstDeckRingHom`, `g` acting on `p_*ℚ` by `s ↦ s ∘ (deck g)⁻¹`), read in `R¹a_*ℚ_𝒞` through G2a and G3's
`stalkR1Equiv` (`StalkSingularDeckEnd.stalkConstEquiv`), is the stalk at `b` of g3b1b's `deckEnd` for the deck
homeomorphism of `g⁻¹`.
* `isotypicHomSheafSelfIso_inv_smul`: on `Hom_R(R, M)`, the scalar `x` is precomposition with `r ↦ r x`;
* `actualDeckRingHom_of_compact`: C8's action of `g` is `pushforwardConstEnd p` of `compactDeckIso g⁻¹`;
* `deckR1Underlying_square`: through C7 (`isotypicHomHigherDirectImageIso`), the underlying isomorphism and C6,
  precomposition with `r ↦ r g` on `Hom_R(R, 𝓡)` is `deckEnd (p ≫ π̄)`;
* `compactR1_deckEnd_square`: the same through `actualCompactR1Iso` and G0's `j_*ℚ ≅ ℚ_𝒞`;
* `actualDeckEndStalkAt`: the named statement `StalkSingularDeckEnd.ActualDeckEndStalkAt b g`, for every `b`, `g`;
* `actualFibreClassDeck_of_fibreDeckIdentity`, `isotypicR1_fibreIdentification_of_fibreDeckIdentity`: a2's reductions
  with (2) supplied here and (3) `ActualFibreDeckIdentityAt` supplied by `StalkSingularFibreDeck.actualFibreDeckIdentityAt`.
Scope: G3b-B at the hinge and its use in the fibre class and C17 comparisons.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.SheafLocalSystem
open HodgeLean.Foundations.Library.HigherDirectImage
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open HodgeLean.Topology.RationalSheafDerivedComparison

namespace HodgeLean.Foundations.Program.G34Native.LemGm

open MarkedCompactTotal (printedCommonWindowFamily)
open ConnectedPuncturedActual (actualSphereProdHom)

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "F" => printedCommonWindowFamily actualCover actualMonodromy

set_option quotPrecheck false in
local notation "𝓡" => ((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup))
  actualBaseProjHom).rightDerived 1).obj (actualDeckStructure ℚ).sheaf

set_option quotPrecheck false in
local notation "𝐑¹a" => ((Stacks.Topology.pushforwardSheafFunctor (TopCat.ofHom actualCompactFamily.π)).rightDerived 1)

attribute [local instance] CompactParabolicFamily.curve_locallyPathConnectedSpace
attribute [local instance] StalkSingularChart.base_locallyPathConnectedSpace

namespace ActualDeckEndStalk

open StalkSingularDeckEnd

/-- On `Hom_R(R, M) ≅ M` (evaluation at `1`), the scalar `x` on sections of `M` is precomposition with `r ↦ r x`:
`toSpanSingleton (x • s) = toSpanSingleton s ∘ toSpanSingleton x`.
Source: `HigherDirectImage.isotypicHomSheafSelfIso`, `HigherDirectImage.selfHomAddEquiv`; Mathlib
`LinearMap.toSpanSingleton_apply`, `LinearMap.ext_ring`. -/
theorem isotypicHomSheafSelfIso_inv_smul {Y : TopCat.{0}} {R : Type} [Ring R] (M : TopCat.Sheaf (ModuleCat.{0} R) Y)
    (U : (Opens Y)ᵒᵖ) (x : R) (s : ToType (M.presheaf.obj U)) :
    (isotypicHomSheafSelfIso R Y M).inv.hom.app U (x • s) =
      ((sheafCompose_map (Opens.grothendieckTopology Y)
        (preadditiveCoyoneda.map (ModuleCat.ofHom (LinearMap.toSpanSingleton R R x)).op)).app M).hom.app U
          ((isotypicHomSheafSelfIso R Y M).inv.hom.app U s) := by
  change ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (x • s)) =
    ModuleCat.ofHom (LinearMap.toSpanSingleton R R x) ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton R _ s)
  ext
  simp only [ModuleCat.hom_ofHom, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
    one_smul]

/-- The deck homeomorphism of `g⁻¹`, as a morphism of `TopCat`, is the inverse of the deck homeomorphism of `g`.
Source: `coverFamily_deck_mul`, `coverFamily_deck_one`; Mathlib `Homeomorph.symm_apply_eq`. -/
theorem ofHom_deck_symm (g : PrintedReflectionGroup) :
    TopCat.ofHom (((F).deck g).symm : C((F).Total, (F).Total)) = (compactDeckIso g⁻¹).hom :=
  ConcreteCategory.hom_ext _ _ fun y ↦ (Homeomorph.symm_apply_eq _).2 (by
    show y = (F).deck g ((F).deck g⁻¹ y)
    rw [← coverFamily_deck_mul, mul_inv_cancel, coverFamily_deck_one])

/-- The deck homeomorphism of `g⁻¹` lies over `p = (a, sphere)`.
Source: `actualSphereProdHom_deck`. -/
theorem compactDeckIso_hom_sphereProd (g : PrintedReflectionGroup) :
    (compactDeckIso g⁻¹).hom ≫ actualSphereProdHom = actualSphereProdHom :=
  ConcreteCategory.hom_ext _ _ fun y ↦ actualSphereProdHom_deck g⁻¹ y

/-- The deck homeomorphism of `g⁻¹` lies over `a = p ≫ π̄`.
Source: `compactDeckIso_hom_sphereProd`. -/
theorem compactDeckIso_hom_projection (g : PrintedReflectionGroup) :
    (compactDeckIso g⁻¹).hom ≫ actualSphereProdHom ≫ actualBaseProjHom = actualSphereProdHom ≫ actualBaseProjHom :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ actualBaseProjHom) (compactDeckIso_hom_sphereProd g))

/-- `pushforwardConstEnd` depends only on the self-map.
Source: `HigherDirectImage.pushforwardConstEnd`. -/
theorem pushforwardConstEnd_congr {X Y : TopCat.{0}} (f : X ⟶ Y) {d d' : X ⟶ X} (h : d = d') (hd : d ≫ f = f)
    (hd' : d' ≫ f = f) (M : AddCommGrpCat.{0}) : pushforwardConstEnd f d hd M = pushforwardConstEnd f d' hd' M := by
  subst h
  rfl

/-- **C8's action of `g` on `p_*ℚ`** is `pushforwardConstEnd p` of the deck homeomorphism of `g⁻¹`.
Source: `HigherDirectImage.pushforwardConstDeckRingHom_single`, `ofHom_deck_symm`; Mathlib `MonoidAlgebra.of_apply`,
`map_one`. -/
theorem actualDeckRingHom_of_compact (g : PrintedReflectionGroup) :
    actualDeckRingHom ℚ (MonoidAlgebra.of ℚ PrintedReflectionGroup g) =
      pushforwardConstEnd actualSphereProdHom (compactDeckIso g⁻¹).hom (compactDeckIso_hom_sphereProd g)
        (AddCommGrpCat.of ℚ) := by
  have h : actualDeckRingHom ℚ (MonoidAlgebra.of ℚ PrintedReflectionGroup g) =
      pushforwardConstEnd actualSphereProdHom (TopCat.ofHom (((F).deck g).symm : C((F).Total, (F).Total)))
        (homeomorph_symm_comp_eq actualSphereProdHom ((F).deck g) (actualSphereProdHom_deck g))
        (AddCommGrpCat.of ℚ) := by
    rw [MonoidAlgebra.of_apply]
    unfold actualDeckRingHom
    rw [pushforwardConstDeckRingHom_single, map_one, one_mul]
    rfl
  exact h.trans (pushforwardConstEnd_congr _ (ofHom_deck_symm g) _ _ _)

/-- **G3b-B before the compact identifications**: through `deckR1UnderlyingIso` (C7, the underlying isomorphism of
`endModuleSheaf`, C6), precomposition with `r ↦ r g` on `Hom_R(R, 𝓡)` is g3b1b's `deckEnd` for `p ≫ π̄` and the deck
homeomorphism of `g⁻¹`.
Source: weil-qsqrt3-v1.5.tex §8.1, lem:gm proof l.472 (Leray `R¹a_*K = R¹π̄_*(p_*K)` with `G` acting through the
deck maps; checked against source); `DeckEndLeray.isotypicHomHigherDirectImageIso_hom_naturality`,
`DeckEndLeray.endModuleSheafIso_hom_toSpanSingleton`, `DeckEndLeray.deckEnd_comp_hom_comm`,
`DeckEndLeray.conj_chain`. -/
theorem deckR1Underlying_square (g : PrintedReflectionGroup) :
    (sheafCompose_map (Opens.grothendieckTopology (TopCat.of (boundary_punctured 17)))
        (preadditiveCoyoneda.map (ModuleCat.ofHom (LinearMap.toSpanSingleton (MonoidAlgebra ℚ PrintedReflectionGroup)
          (MonoidAlgebra ℚ PrintedReflectionGroup) (MonoidAlgebra.of ℚ PrintedReflectionGroup g))).op)).app (𝓡) ≫
        (CompactParabolicBridge.deckR1UnderlyingIso 1).hom =
      (CompactParabolicBridge.deckR1UnderlyingIso 1).hom ≫
        ProperBaseChangeDeck.deckEnd (actualSphereProdHom ≫ actualBaseProjHom) (compactDeckIso g⁻¹)
          (compactDeckIso_hom_projection g) (AddCommGrpCat.of ℚ) (compactDeck_hacyc g⁻¹) 1 := by
  have h1 := DeckEndLeray.isotypicHomHigherDirectImageIso_hom_naturality actualBaseProjHom
    (MonoidAlgebra ℚ PrintedReflectionGroup)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton (MonoidAlgebra ℚ PrintedReflectionGroup)
      (MonoidAlgebra ℚ PrintedReflectionGroup) (MonoidAlgebra.of ℚ PrintedReflectionGroup g)))
    (actualDeckStructure ℚ).sheaf 1
  have h2 := DeckEndLeray.endModuleSheafIso_hom_toSpanSingleton (MonoidAlgebra ℚ PrintedReflectionGroup) _
    (actualDeckRingHom ℚ) (MonoidAlgebra.of ℚ PrintedReflectionGroup g)
  rw [actualDeckRingHom_of_compact g] at h2
  have h3 := DeckEndLeray.deckEnd_comp_hom_comm actualSphereProdHom actualBaseProjHom (compactDeckIso g⁻¹)
    (compactDeckIso_hom_sphereProd g) (compactDeckIso_hom_projection g) (AddCommGrpCat.of ℚ) (compactDeck_hacyc g⁻¹)
    (CompactParabolicBridge.sphereProd_higherDirectImage_isZero _) 1
  unfold CompactParabolicBridge.deckR1UnderlyingIso
  exact DeckEndLeray.conj_chain _ h1 h2 h3

/-- The inverse of a threefold composite `E ≪≫ M ≪≫ D⁻¹`, followed by `N`.
Source: Mathlib `CategoryTheory.Iso.trans_hom`, `CategoryTheory.Iso.symm_hom`. -/
theorem symm_trans_hom_eq {C : Type*} [Category C] {P A B Q Q' : C} (E : P ≅ A) (M : A ≅ B) (D : Q ≅ B)
    (N : P ≅ Q') : ((E ≪≫ M ≪≫ D.symm).symm ≪≫ N).hom = D.hom ≫ M.inv ≫ E.inv ≫ N.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc]

/-- A square `β ≫ D = D ≫ δ'` and an intertwining `δ' ≫ e = e ≫ δ` give the square for `X = D ≫ e`.
Source: Mathlib `CategoryTheory.Category.assoc`. -/
theorem square_of_factor {C : Type*} [Category C] {A B B' : C} (β : A ⟶ A) (X : A ⟶ B') (D : A ⟶ B) (e : B ⟶ B')
    (δ' : B ⟶ B) (δ : B' ⟶ B') (hX : X = D ≫ e) (hK : β ≫ D = D ≫ δ') (hE : δ' ≫ e = e ≫ δ) :
    β ≫ X = X ≫ δ := by
  subst hX
  rw [reassoc_of% hK, hE, Category.assoc]

/-- `(S⁻¹ ≪≫ T⁻¹) ≫ N = S⁻¹ ≫ (T⁻¹ ≪≫ N)`.
Source: Mathlib `CategoryTheory.Iso.trans_hom`, `CategoryTheory.Category.assoc`. -/
theorem symm_trans_symm_hom_comp {C : Type*} [Category C] {P A B Q : C} (S : A ≅ P) (T : B ≅ A) (N : B ≅ Q) :
    (S.symm ≪≫ T.symm).hom ≫ N.hom = S.inv ≫ (T.symm ≪≫ N).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]

/-- Sections of a composite of morphisms of abelian sheaves.
Source: Mathlib `CategoryTheory.NatTrans.comp_app`. -/
theorem sheaf_comp_app_apply {Y : TopCat.{0}} {A B C : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}}
    (f : A ⟶ B) (g : B ⟶ C) (U : (Opens Y)ᵒᵖ) (x : ToType (A.obj.obj U)) :
    (f ≫ g).hom.app U x = g.hom.app U (f.hom.app U x) :=
  rfl

/-- A square `β ≫ X = X ≫ δ` of abelian sheaves, read on sections through `σ`: if `σ s' = β (σ s)`, then
`(σ ≫ X) s' = δ ((σ ≫ X) s)`.
Source: `sheaf_comp_app_apply`; Mathlib `CategoryTheory.ConcreteCategory.congr_hom`. -/
theorem section_square {Y : TopCat.{0}} {S A B : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}}
    (σ : S ⟶ A) (β : A ⟶ A) (X : A ⟶ B) (δ : B ⟶ B) (h : β ≫ X = X ≫ δ) (U : (Opens Y)ᵒᵖ)
    (s s' : ToType (S.obj.obj U)) (hs : σ.hom.app U s' = β.hom.app U (σ.hom.app U s)) :
    (σ ≫ X).hom.app U s' = δ.hom.app U ((σ ≫ X).hom.app U s) :=
  (sheaf_comp_app_apply σ X U s').trans ((congrArg (X.hom.app U) hs).trans
    ((sheaf_comp_app_apply β X U (σ.hom.app U s)).symm.trans
      (ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.app U) h) (σ.hom.app U s))))

/-- `section_square` through a factorization `u ≫ m = σ ≫ X`: if `σ s' = β (σ s)`, then
`m (u s') = δ (m (u s))`.
Source: `section_square`, `sheaf_comp_app_apply`. -/
theorem section_square_of_factor {Y : TopCat.{0}} {S A A' B : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}}
    (σ : S ⟶ A) (β : A ⟶ A) (X : A ⟶ B) (δ : B ⟶ B) (u : S ⟶ A') (m : A' ⟶ B) (hΦ : u ≫ m = σ ≫ X)
    (h : β ≫ X = X ≫ δ) (U : (Opens Y)ᵒᵖ) (s s' : ToType (S.obj.obj U))
    (hs : σ.hom.app U s' = β.hom.app U (σ.hom.app U s)) :
    m.hom.app U (u.hom.app U s') = δ.hom.app U (m.hom.app U (u.hom.app U s)) := by
  have h1 := congrArg (fun φ ↦ φ.hom.app U s') hΦ
  have h2 := congrArg (fun φ ↦ φ.hom.app U s) hΦ
  simp only [sheaf_comp_app_apply] at h1 h2
  rw [h1, h2]
  exact (sheaf_comp_app_apply σ X U s').symm.trans ((section_square σ β X δ h U s s' hs).trans
    (congrArg (δ.hom.app U) (sheaf_comp_app_apply σ X U s)))

/-- `R^n f'_* u⁻¹`, the identification `R^n f'_* = R^n f_*` along `f = f'`, then `R^n f_* u` is the identification.
Source: Mathlib `eqToHom_refl`, `CategoryTheory.Functor.map_comp`. -/
theorem rightDerived_map_eqToHom {X Y : TopCat.{0}} {f f' : X ⟶ Y} (h : f = f')
    {K K' : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}} (u : K ≅ K') (n : ℕ) :
    ((Stacks.Topology.pushforwardSheafFunctor f').rightDerived n).map u.inv ≫
        eqToHom (congrArg (fun φ ↦ ((Stacks.Topology.pushforwardSheafFunctor φ).rightDerived n).obj K) h.symm) ≫
        ((Stacks.Topology.pushforwardSheafFunctor f).rightDerived n).map u.hom =
      eqToHom (congrArg (fun φ ↦ ((Stacks.Topology.pushforwardSheafFunctor φ).rightDerived n).obj K') h.symm) := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id]

/-- g3b1b's `deckEnd` is compatible with the identification `R^n f_* = R^n f'_*` along `f = f'`.
Source: `ProperBaseChangeDeck.deckEnd`; Mathlib `eqToHom_refl`. -/
theorem deckEnd_eqToHom {X Y : TopCat.{0}} {f f' : X ⟶ Y} (h : f = f') (d : X ≅ X) (hd : d.hom ≫ f = f)
    (hd' : d.hom ≫ f' = f') (M : AddCommGrpCat.{0})
    (hacyc : ∀ p : ℕ, 0 < p → IsZero (((Stacks.Topology.pushforwardSheafFunctor d.hom).rightDerived p).obj
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M))) (n : ℕ) :
    ProperBaseChangeDeck.deckEnd f d hd M hacyc n ≫
        eqToHom (congrArg (fun φ ↦ ((Stacks.Topology.pushforwardSheafFunctor φ).rightDerived n).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)) h) =
      eqToHom (congrArg (fun φ ↦ ((Stacks.Topology.pushforwardSheafFunctor φ).rightDerived n).obj
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M)) h) ≫
        ProperBaseChangeDeck.deckEnd f' d hd' M hacyc n := by
  subst h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- `actualCompactR1Iso⁻¹`, then `R¹a_*` of G0's `j_*ℚ ≅ ℚ_𝒞`, is `deckR1UnderlyingIso` followed by the
identification `R¹(p ≫ π̄)_* = R¹a_*` (`actualCompactFamily_π`).
Source: `actualCompactR1Iso`; `rightDerived_map_eqToHom`. -/
theorem compactR1Iso_hom_eq :
    haveI := CompactParabolicBridge.total_locallyPathConnectedSpace
    (actualCompactR1Iso.symm ≪≫
        𝐑¹a.mapIso
          (complementPushforwardEmptyIso (F).Total)).hom =
      (CompactParabolicBridge.deckR1UnderlyingIso 1).hom ≫
        eqToHom (congrArg (fun φ ↦ ((Stacks.Topology.pushforwardSheafFunctor φ).rightDerived 1).obj totalConstants)
          actualCompactFamily_π.symm) := by
  have := CompactParabolicBridge.total_locallyPathConnectedSpace
  unfold actualCompactR1Iso
  exact (symm_trans_hom_eq _ _ _ _).trans (congrArg (_ ≫ ·)
    (rightDerived_map_eqToHom actualCompactFamily_π (complementPushforwardEmptyIso (F).Total) 1))

/-- **G3b-B as a square of sheaves**: through `actualCompactR1Iso⁻¹` and G0's `j_*ℚ ≅ ℚ_𝒞`, precomposition with
`r ↦ r g` on `Hom_R(R, 𝓡)` is g3b1b's `deckEnd` for `a` and the deck homeomorphism of `g⁻¹`.
Source: `deckR1Underlying_square`, `compactR1Iso_hom_eq`, `deckEnd_eqToHom`. -/
theorem compactR1_deckEnd_square (g : PrintedReflectionGroup) :
    haveI := CompactParabolicBridge.total_locallyPathConnectedSpace
    (sheafCompose_map (Opens.grothendieckTopology (TopCat.of (boundary_punctured 17)))
        (preadditiveCoyoneda.map (ModuleCat.ofHom (LinearMap.toSpanSingleton (MonoidAlgebra ℚ PrintedReflectionGroup)
          (MonoidAlgebra ℚ PrintedReflectionGroup) (MonoidAlgebra.of ℚ PrintedReflectionGroup g))).op)).app (𝓡) ≫
        (actualCompactR1Iso.symm ≪≫
          𝐑¹a.mapIso
            (complementPushforwardEmptyIso (F).Total)).hom =
      (actualCompactR1Iso.symm ≪≫
          𝐑¹a.mapIso
            (complementPushforwardEmptyIso (F).Total)).hom ≫
        ProperBaseChangeDeck.deckEnd (TopCat.ofHom actualCompactFamily.π) (compactDeckIso g⁻¹)
          (compactDeckIso_hom_comp g⁻¹) (AddCommGrpCat.of ℚ) (compactDeck_hacyc g⁻¹) 1 := by
  have := CompactParabolicBridge.total_locallyPathConnectedSpace
  exact square_of_factor _ _ _ _ _ _ compactR1Iso_hom_eq (deckR1Underlying_square g)
    (deckEnd_eqToHom (actualCompactFamily_π.symm : actualSphereProdHom ≫ actualBaseProjHom = _) (compactDeckIso g⁻¹)
      (compactDeckIso_hom_projection g) (compactDeckIso_hom_comp g⁻¹) (AddCommGrpCat.of ℚ) (compactDeck_hacyc g⁻¹) 1)

/-- `stalkConstEquiv` on germs: the germ of a section `s` of `𝓡` goes to the germ of its image under G2a's
`underlyingIso` and `R¹a_*` of G0's `j_*ℚ ≅ ℚ_𝒞`.
Source: `StalkSingularFlat.stalkR1Equiv_germ`; Mathlib `TopCat.Presheaf.stalkFunctor_map_germ_apply`. -/
theorem stalkConstEquiv_germ (b : boundary_punctured 17) (U : Opens (boundary_punctured 17)) (hb : b ∈ U)
    (s : ToType ((𝓡).presheaf.obj (op U))) :
    haveI := CompactParabolicBridge.total_locallyPathConnectedSpace
    stalkConstEquiv b ((𝓡).presheaf.germ U b hb s) =
      TopCat.Presheaf.germ (𝐑¹a.obj totalConstants).obj U b hb
        ((𝐑¹a.mapIso (complementPushforwardEmptyIso (F).Total)).hom.hom.app (op U)
          (StalkSingularFlat.underlyingIso.hom.hom.app (op U) s)) :=
  have := CompactParabolicBridge.total_locallyPathConnectedSpace
  (congrArg (((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) b).mapIso
      (𝐑¹a.mapIso (complementPushforwardEmptyIso (F).Total))).addCommGroupIsoToAddEquiv)
      (StalkSingularFlat.stalkR1Equiv_germ b U hb s)).trans
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U b hb
      (𝐑¹a.mapIso (complementPushforwardEmptyIso (F).Total)).hom.hom _)

set_option maxRecDepth 8000 in
/-- **Unit G3b-B at the hinge** (`ActualDeckEndStalkAt b g`, for every `b` and `g`): the deck action of `g` on the
stalk `𝓡_b`, read in `R¹a_*ℚ_𝒞` by `stalkConstEquiv`, is the stalk at `b` of g3b1b's `deckEnd` for the deck
homeomorphism of `g⁻¹`.
Source: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-473 and proof l.472 (checked against source);
`compactR1_deckEnd_square`, `isotypicHomSheafSelfIso_inv_smul`, `stalkConstEquiv_germ`; Mathlib
`TopCat.Presheaf.exists_germ_eq`, `map_smul`. -/
theorem actualDeckEndStalkAt (b : boundary_punctured 17) (g : PrintedReflectionGroup) : ActualDeckEndStalkAt b g := by
  have := CompactParabolicBridge.total_locallyPathConnectedSpace
  intro r
  obtain ⟨U, hb, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (𝓡).presheaf r
  have hs : MonoidAlgebra.of ℚ PrintedReflectionGroup g • (𝓡).presheaf.germ U b hb s =
      (𝓡).presheaf.germ U b hb (MonoidAlgebra.of ℚ PrintedReflectionGroup g • s) :=
    (map_smul ((𝓡).presheaf.germ U b hb).hom _ _).symm
  have hi := isotypicHomSheafSelfIso_inv_smul (𝓡) (op U) (MonoidAlgebra.of ℚ PrintedReflectionGroup g) s
  have hU : StalkSingularFlat.underlyingIso.hom ≫ (𝐑¹a.mapIso (complementPushforwardEmptyIso (F).Total)).hom =
      (isotypicHomSheafSelfIso (MonoidAlgebra ℚ PrintedReflectionGroup) _ (𝓡)).inv ≫
        (actualCompactR1Iso.symm ≪≫ 𝐑¹a.mapIso (complementPushforwardEmptyIso (F).Total)).hom :=
    symm_trans_symm_hom_comp _ _ _
  have hsec := section_square_of_factor
    (isotypicHomSheafSelfIso (MonoidAlgebra ℚ PrintedReflectionGroup) _ (𝓡)).inv _ _ _ _ _ hU
    (compactR1_deckEnd_square g) (op U) s _ hi
  have h1 := stalkConstEquiv_germ b U hb (MonoidAlgebra.of ℚ PrintedReflectionGroup g • s)
  have h2 := stalkConstEquiv_germ b U hb s
  have h3 := TopCat.Presheaf.stalkFunctor_map_germ_apply U b hb
    (ProperBaseChangeDeck.deckEnd (TopCat.ofHom actualCompactFamily.π) (compactDeckIso g⁻¹)
      (compactDeckIso_hom_comp g⁻¹) (AddCommGrpCat.of ℚ) (compactDeck_hacyc g⁻¹) 1).hom
    ((𝐑¹a.mapIso (complementPushforwardEmptyIso (F).Total)).hom.hom.app (op U)
      (StalkSingularFlat.underlyingIso.hom.hom.app (op U) s))
  have e1 := (congrArg (stalkConstEquiv b) hs).trans h1
  have e2 := e1.trans (congrArg (ConcreteCategory.hom
    (TopCat.Presheaf.germ (𝐑¹a.obj totalConstants).obj U b hb)) hsec)
  have e3 := e2.trans h3.symm
  exact e3.trans (congrArg _ h2.symm)

/-- **a2's reduction with G3b-B supplied**: `ActualFibreClassDeck` from (3) `ActualFibreDeckIdentityAt` alone.
Source: `StalkSingularDeckEnd.actualFibreClassDeck_of_deckEnd`, `actualDeckEndStalkAt`. -/
theorem actualFibreClassDeck_of_fibreDeckIdentity (hF : ∀ b g, ActualFibreDeckIdentityAt b g) :
    ActualFibreClassDeck :=
  actualFibreClassDeck_of_deckEnd actualDeckEndStalkAt hF

/-- **C17's conclusion from (3) alone**: the conclusion of `IsotypicPrymProofs.isotypicR1_fibreIdentification_aux`
from g3b1b's fibre identity at the hinge.
Source: `StalkSingularDeckEnd.isotypicR1_fibreIdentification_of_deckEnd`, `actualDeckEndStalkAt`. -/
theorem isotypicR1_fibreIdentification_of_fibreDeckIdentity (hF : ∀ b g, ActualFibreDeckIdentityAt b g)
    (walks : HasWalks (compactDeck (F))) (V : Type) [AddCommGroup V]
    [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V] (hV : RationalSigmaModule V)
    (𝓐 : SheafModuleStructure ℚ
      ((isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) V
        (TopCat.of (boundary_punctured 17))).obj (𝓡))) :
    Nonempty (FibreIdentification 𝓐.sheaf
      (PrymCohomology.prymCohomology actualCover actualMonodromy walks)) :=
  isotypicR1_fibreIdentification_of_deckEnd actualDeckEndStalkAt hF walks V hV 𝓐

end ActualDeckEndStalk

end HodgeLean.Foundations.Program.G34Native.LemGm
