module

public import HodgeLean.Foundations.Program.G34Native.LemGm.CompactParabolicFamily
public import HodgeLean.Foundations.Program.G34Native.LemGm.Deck
public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicLocalSystem
public import HodgeLean.Foundations.Library.SheafLocalSystem.HigherDirectImageOpen
import all HodgeLean.Foundations.Program.G34Native.ConnectedPuncturedActual

@[expose] public section

/-!
# The hinge and C8's sheaf `𝓡 = R¹π̄_*(p_*ℚ)`

PAPER: weil-qsqrt3-v1.5.tex, §8.1, Lemma `lem:gm`, l.466-473, proof l.472 (the finite map `p` has no higher direct
images, so Leray gives `R¹a_*K = R¹π̄_*(p_*K)`; the paper reads `R¹a_*K` as a local system). Paper
silent on the comparison of the two spellings of `R¹a_*ℚ`; standard source: Dettweiler–Wewers, arXiv:math/0310139v2,
§2.1, p. 7 (local triviality of the family makes `R¹a_*ℚ` a local system; as cited in C11).

For `F = printedCommonWindowFamily actualCover actualMonodromy`, `G = PrintedReflectionGroup` and
`𝓡 = R¹π̄_*(p_*ℚ)` with the deck `ℚ[G]`-structure of unit C8b (`actualDeckStructure ℚ`):

* `actualCompactR1Iso`: the higher direct image `R¹a_*(j_*ℚ)` of the hinge `actualCompactFamily` (unit G1) is the
  underlying abelian sheaf `Hom_{ℚ[G]}(ℚ[G], 𝓡)` of `𝓡`, as data: `actualCompactFamily_π`, unit G0's
  `complementPushforwardEmptyIso` on the total space, and the inverse of the composite behind C8's
  `gm_underlying_iso` (`CompactParabolicBridge.deckR1UnderlyingIso`, written as a definition);
* `actualDeckR1_germ_bijective`: every point of `B` has a neighbourhood on which the germ maps of `𝓡` are bijective
  (C11's `parabolicHigherDirectImage_germ_bijective` at the hinge, carried over by `actualCompactR1Iso`).

Helpers (namespace `CompactParabolicBridge`): the total space `𝒞` is locally path-connected (it is covered by the
product charts of `local_product`); stalks and germs of a sheaf of `R`-modules and of its underlying abelian sheaf
agree, for any ring `R` (the forgetful functor preserves the filtered colimits defining stalks).

The scope is the implication from the actual compact family's local product charts, the empty-divisor comparison
and the finite sphere projection with its deck sheaf to the abelian comparison isomorphism and local bijectivity
of the germ maps of `𝓡`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.SheafLocalSystem
open HodgeLean.Foundations.Library.HigherDirectImage
open HodgeLean.Foundations.Program.G34Native.ConnectedPuncturedActual

namespace HodgeLean.Foundations.Program.G34Native.LemGm

open MarkedCompactTotal (printedCommonWindowFamily)

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "F" => printedCommonWindowFamily actualCover actualMonodromy

attribute [local instance] CompactParabolicFamily.curve_locallyPathConnectedSpace

namespace CompactParabolicBridge

/-- A space covered by open subspaces that are locally path-connected is locally path-connected: it is a quotient of
the disjoint union of the cover by an open map.
Source: Mathlib `Topology.IsQuotientMap.locallyPathConnectedSpace`, `Sigma.locallyPathConnectedSpace`,
`IsOpenMap.isQuotientMap`. -/
theorem locallyPathConnectedSpace_of_isOpen_cover {X : Type} [TopologicalSpace X]
    (h : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ LocallyPathConnectedSpace W) :
    LocallyPathConnectedSpace X := by
  choose W hW hxW hloc using h
  have : ∀ x, LocallyPathConnectedSpace (W x) := hloc
  have hq : Topology.IsQuotientMap (fun p : (Σ x, W x) ↦ (p.2 : X)) :=
    IsOpenMap.isQuotientMap (isOpenMap_sigma.2 fun x ↦ (hW x).isOpenMap_subtype_val)
      (continuous_sigma fun x ↦ continuous_subtype_val) (fun y ↦ ⟨⟨y, ⟨y, hxW y⟩⟩, rfl⟩)
  exact hq.locallyPathConnectedSpace

/-- The total space `𝒞` of the actual printed family is locally path-connected: near every point it is an open of
`B × C_b` (`local_product`), and `B` (open in `ℂ¹⁷`) and the curve `C_b` (a complex atlas) are locally
path-connected.
Source: `TopologicalCoverFamily.local_product` of `printedCommonWindowFamily` (main); Mathlib
`Prod.locallyPathConnectedSpace`, `IsOpen.locallyPathConnectedSpace`, `Homeomorph.locallyPathConnectedSpace`. -/
theorem total_locallyPathConnectedSpace : LocallyPathConnectedSpace (F).Total := by
  have : LocallyPathConnectedSpace (boundary_punctured 17) :=
    (boundary_punctured 17).isOpen.locallyPathConnectedSpace
  refine locallyPathConnectedSpace_of_isOpen_cover fun x ↦ ?_
  obtain ⟨U, e, -, hbU, hs, -, -⟩ := (F).local_product ((F).projection x)
  have hx : x ∈ e.source := by
    rw [hs]
    exact hbU
  have : LocallyPathConnectedSpace e.target := e.open_target.locallyPathConnectedSpace
  exact ⟨e.source, e.open_source, hx, e.toHomeomorphSourceTarget.symm.locallyPathConnectedSpace⟩

/-- The stalk of a sheaf of `R`-modules, as an abelian group, is the stalk of its underlying abelian sheaf: the
forgetful functor `ModuleCat R ⥤ AddCommGrpCat` preserves the filtered colimits defining stalks (any ring `R`; the
case `R = ℚ` is C11's `ParabolicLocalSystemProofs.stalk_forget₂_addEquiv`).
Source: Mathlib `CategoryTheory.Limits.isColimitOfPreserves`,
`ModuleCat.FilteredColimits.forget₂AddCommGroup_preservesFilteredColimits`. -/
def stalkForget₂AddEquiv {R : Type} [Ring R] {S : Type} [TopologicalSpace S]
    (M : TopCat.Sheaf (ModuleCat.{0} R) (TopCat.of S)) (b : S) :
    ToType (M.presheaf.stalk b) ≃+
      ToType (TopCat.Presheaf.stalk
        ((sheafCompose _ (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).obj M).obj b) :=
  Iso.addCommGroupIsoToAddEquiv (X := (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).obj (M.presheaf.stalk b))
    (Y := TopCat.Presheaf.stalk ((sheafCompose _ (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).obj M).obj b)
    (IsColimit.coconePointUniqueUpToIso
      (isColimitOfPreserves (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) (colimit.isColimit _))
      (colimit.isColimit _))

/-- `stalkForget₂AddEquiv` sends the germ of a section to its germ in the underlying abelian sheaf.
Source: Mathlib `CategoryTheory.Limits.IsColimit.comp_coconePointUniqueUpToIso_hom`. -/
theorem stalkForget₂AddEquiv_germ {R : Type} [Ring R] {S : Type} [TopologicalSpace S]
    (M : TopCat.Sheaf (ModuleCat.{0} R) (TopCat.of S)) (U : Opens S) (b : S) (hb : b ∈ U)
    (x : ToType (M.presheaf.obj (op U))) :
    stalkForget₂AddEquiv M b (M.presheaf.germ U b hb x) =
      TopCat.Presheaf.germ ((sheafCompose _ (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).obj M).obj
        U b hb x := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitOfPreserves (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})
      (colimit.isColimit ((OpenNhds.inclusion b).op ⋙ M.presheaf)))
    (colimit.isColimit ((OpenNhds.inclusion b).op ⋙
      ((sheafCompose _ (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).obj M).obj))
    (op ⟨U, hb⟩)
  exact ConcreteCategory.congr_hom h x

/-- A sheaf of `R`-modules and its underlying abelian sheaf have bijective germ maps at the same opens and points.
Source: `stalkForget₂AddEquiv_germ`; Mathlib `Equiv.comp_bijective`. -/
theorem germ_bijective_iff_forget₂ {R : Type} [Ring R] {S : Type} [TopologicalSpace S]
    (M : TopCat.Sheaf (ModuleCat.{0} R) (TopCat.of S)) (U : Opens S) (y : S) (hy : y ∈ U) :
    Function.Bijective (M.presheaf.germ U y hy) ↔
      Function.Bijective (TopCat.Presheaf.germ
        ((sheafCompose _ (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).obj M).obj U y hy) := by
  have h : ⇑(TopCat.Presheaf.germ ((sheafCompose _ (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).obj M).obj
      U y hy) = ⇑(stalkForget₂AddEquiv M y).toEquiv ∘ ⇑(M.presheaf.germ U y hy) :=
    funext fun x ↦ (stalkForget₂AddEquiv_germ M U y hy x).symm
  rw [h]
  exact (Equiv.comp_bijective _ (stalkForget₂AddEquiv M y).toEquiv).symm

/-- `p_*` on abelian sheaves is additive (the ported instance `pushforwardSheafFunctor_additive`, named at
`p = actualSphereProdHom`, where instance search does not find it; as `actualBaseProjHom_additive` for `π̄`).
Source: ported `Stacks.Topology.pushforwardSheafFunctor_additive`. -/
theorem sphereProdPushforward_additive :
    (Stacks.Topology.pushforwardSheafFunctor actualSphereProdHom).Additive :=
  Stacks.Topology.pushforwardSheafFunctor_additive _

attribute [local instance] sphereProdPushforward_additive

/-- The finite map `p = (a, sphere) : 𝒞 → B × ℙ¹` has no higher direct images (unit C5 at the actual family).
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, proof, TeX l.472 ("the finite map `p` has no
higher direct images"; checked against source); `isZero_higherDirectImage_of_finite_fibres`. -/
theorem sphereProd_higherDirectImage_isZero
    (A : Sheaf (Opens.grothendieckTopology (TopCat.of (F).Total)) AddCommGrpCat.{0}) (n : ℕ) (hn : 0 < n) :
    IsZero (((Stacks.Topology.pushforwardSheafFunctor actualSphereProdHom).rightDerived n).obj A) := by
  have hp : IsProperMap (actualSphereProdHom.hom : TopCat.of (F).Total → _) :=
    SphereProdActual.actual_sphereProd_isProperMap
  have hfin : ∀ y, ((actualSphereProdHom.hom : TopCat.of (F).Total → _) ⁻¹' {y}).Finite :=
    SphereProdActual.actual_sphereProd_finite_fibres
  exact isZero_higherDirectImage_of_finite_fibres actualSphereProdHom hp (T2Space.isSeparatedMap _) hfin A n hn

/-- **The composite behind C8's `gm_underlying_iso` at the deck structure, as data.** The underlying abelian sheaf
`Hom_{ℚ[G]}(ℚ[G], R^q π̄_*(p_*ℚ))` of `R^q π̄_*` of the deck structure is `R^q a_*ℚ`: unit C7
(`isotypicHomHigherDirectImageIso`), the underlying iso of the deck structure, and Leray for `a = p ≫ π̄` with `p`
finite (units C5, C6). This is the term of `gm_underlying_iso_aux` at `R = ℚ[G]`, `M = ℚ`,
`𝓜 = actualDeckStructure ℚ`.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, proof, TeX l.472 (checked against
source); `gm_underlying_iso_aux`. -/
def deckR1UnderlyingIso (q : ℕ) :
    (isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) (MonoidAlgebra ℚ PrintedReflectionGroup)
        (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup))
          actualBaseProjHom).rightDerived q).obj (actualDeckStructure ℚ).sheaf) ≅
      ((Stacks.Topology.pushforwardSheafFunctor actualProjectionHom).rightDerived q).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (F).Total)) AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of ℚ)) :=
  isotypicHomHigherDirectImageIso actualBaseProjHom (MonoidAlgebra ℚ PrintedReflectionGroup)
      (MonoidAlgebra ℚ PrintedReflectionGroup) (actualDeckStructure ℚ).sheaf q ≪≫
    ((Stacks.Topology.pushforwardSheafFunctor actualBaseProjHom).rightDerived q).mapIso
      (actualDeckStructure ℚ).underlyingIso ≪≫
    (higherDirectImage_comp_iso_of_acyclic actualSphereProdHom actualBaseProjHom _
      (sphereProd_higherDirectImage_isZero _) q).symm

end CompactParabolicBridge

/-- **`R¹a_*ℚ` of the hinge is the underlying abelian sheaf of C8's `𝓡`, as data** (unit G2a). The higher direct
image `R¹a_*(j_*ℚ)` of `actualCompactFamily` (empty divisor, constant system `ℚ`) is
`Hom_{ℚ[G]}(ℚ[G], 𝓡)` for `𝓡 = R¹π̄_*(p_*ℚ)` with the deck `ℚ[G]`-structure: the projection of the hinge is `a`
(`actualCompactFamily_π`), `j_*ℚ` with empty divisor is the constant sheaf (`complementPushforwardEmptyIso`), and
C8's composite (`CompactParabolicBridge.deckR1UnderlyingIso`) is inverted.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, proof, TeX l.472 ("Leray gives
`R¹a_*K = R¹π̄_*(p_*K)`"; checked against source); `actualCompactFamily_π`, `complementPushforwardEmptyIso`,
`gm_underlying_iso_aux`. -/
def actualCompactR1Iso :
    parabolicHigherDirectImage actualCompactFamily 1 ≅
      (isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) (MonoidAlgebra ℚ PrintedReflectionGroup)
        (TopCat.of (boundary_punctured 17))).obj
        (((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup))
          actualBaseProjHom).rightDerived 1).obj (actualDeckStructure ℚ).sheaf) :=
  haveI := CompactParabolicBridge.total_locallyPathConnectedSpace
  eqToIso (congrArg (fun f : TopCat.of (F).Total ⟶ TopCat.of (boundary_punctured 17) ↦
      have := Stacks.Topology.pushforwardSheafFunctor_additive f
      ((Stacks.Topology.pushforwardSheafFunctor f).rightDerived 1).obj
        (complementPushforward (∅ : Set (F).Total) (d1_constLocalSystem _ ℚ))) actualCompactFamily_π) ≪≫
    ((Stacks.Topology.pushforwardSheafFunctor actualProjectionHom).rightDerived 1).mapIso
      (complementPushforwardEmptyIso (F).Total) ≪≫
    (CompactParabolicBridge.deckR1UnderlyingIso 1).symm

/-- **Germ maps of `𝓡 = R¹π̄_*(p_*ℚ)` are locally bijective** (unit G2a). Every point `b` of `B` has an open
neighbourhood on which every germ map of the sheaf of `ℚ[G]`-modules `𝓡` is bijective: C11's
`parabolicHigherDirectImage_germ_bijective` at the hinge, carried to `𝓡` by `actualCompactR1Iso`.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (local triviality makes the
higher direct image a local system; as cited in C11); `parabolicHigherDirectImage_germ_bijective`,
`actualCompactR1Iso`. -/
theorem actualDeckR1_germ_bijective (b : boundary_punctured 17) :
    ∃ U : Opens (boundary_punctured 17), b ∈ U ∧
      ∀ (y : boundary_punctured 17) (hy : y ∈ U),
        Function.Bijective
          ((((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup))
            actualBaseProjHom).rightDerived 1).obj (actualDeckStructure ℚ).sheaf).presheaf.germ U y hy) := by
  have : LocallyPathConnectedSpace (boundary_punctured 17) :=
    (boundary_punctured 17).isOpen.locallyPathConnectedSpace
  have hloc := parabolicHigherDirectImage_germ_bijective actualCompactFamily 1 b
  obtain ⟨U, hb, hU⟩ := hloc
  refine ⟨U, hb, fun y hy ↦ ?_⟩
  have h := HigherDirectImageOpen.germ_bijective_of_iso
    (actualCompactR1Iso ≪≫ isotypicHomSheafSelfIso (MonoidAlgebra ℚ PrintedReflectionGroup) _ _) U y hy
    (hU y hy)
  exact (CompactParabolicBridge.germ_bijective_iff_forget₂ _ U y hy).2 h

end HodgeLean.Foundations.Program.G34Native.LemGm
