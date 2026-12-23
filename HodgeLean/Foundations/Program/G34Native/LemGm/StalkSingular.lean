module

public import HodgeLean.Foundations.Program.G34Native.LemGm.CompactParabolicBridge
public import HodgeLean.Foundations.Library.SheafLocalSystem.HomeomorphCohomology
public import HodgeLean.Foundations.Library.SheafSingular.ManifoldComparisonDefs
public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.ProperBaseChangeAbelian

@[expose] public section

/-!
# The stalk comparison `c_b : 𝓡_b ≃+ H¹(C_b; ℚ)`

PAPER: weil-qsqrt3-v1.5.tex, §8.1, Lemma `lem:gm`, l.467-473 (the stalk of `R¹a_*K` at `b` is `H¹(C_b; K)`, with `G`
acting through the deck maps; the paper takes this as standard, proof l.472). Paper silent on the identification of
the stalk; standard sources: proper base change at a point (The Stacks Project, Tag 09V5; checked against source in
F1's port, `higherDirectImageStalkIsoSheafH`), and sheaf cohomology of the constant sheaf on a manifold is singular
cohomology (Bredon, *Sheaf Theory*, 2nd ed., GTM 170 (1997), §III.1; citation not checked against the text, through
unit C18).

For `F = printedCommonWindowFamily actualCover actualMonodromy`, `G = PrintedReflectionGroup`,
`𝓡 = R¹π̄_*(p_*ℚ)` with the deck `ℚ[G]`-structure (unit C8b) and `C_b = (centreCover b).C`:

* `actualStalkSingular b : 𝓡_b ≃+ H¹(C_b; ℚ)` (singular cohomology), the composite of
  - `StalkSingular.stalkR1Equiv b`: the stalk of `𝓡` is the stalk of `R¹a_*(j_*ℚ)` of the hinge `actualCompactFamily`
    (stalks of a sheaf of modules and of its underlying abelian sheaf, `isotypicHomSheafSelfIso`, unit G2a's
    `actualCompactR1Iso`);
  - proper base change at `b` for the hinge's projection `a` (F1's `higherDirectImageStalkIsoSheafH`);
  - `StalkSingular.fibreSheafHEquiv b`: `H¹` of the restriction of `j_*ℚ = ℚ` (unit G0's
    `complementPushforwardEmptyIso`) to the actual fibre `a⁻¹(b)` is `H¹` of the constant sheaf on `C_b`, through the
    fibre homeomorphism `(F).fibre b` (`HomeomorphCohomology.sheafHEquivOfPullbackIso`), and then singular `H¹` by
    unit C18 (`sheafH_constant_equiv_singular`).
  The target is definitionally the fibre at `b` of `PrymCohomology.geoCohomology` (`PrymCohomologyDefs`).
* `curveDeckHom b g : C_b ⟶ C_b`, the deck map `x ↦ g • x` as a morphism of `TopCat`, with
  `curveDeckHom_one` and `curveDeckHom_mul` (the action laws, for the deck statement G3b and the `H¹` action of unit
  R-e-1).

DECIDED: `actualStalkSingular` uses the actual fibre `{x // a x = b}` through `(F).fibre b`, not a chart.

Not claimed: deck equivariance of `actualStalkSingular` (unit G3b), its flatness into `geoCohomology` (unit G4b), or
any statement on the σ-multiplicities.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.SheafLocalSystem
open HodgeLean.Foundations.Library.HigherDirectImage

namespace HodgeLean.Foundations.Program.G34Native.LemGm

open MarkedCompactTotal (printedCommonWindowFamily)

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "F" => printedCommonWindowFamily actualCover actualMonodromy

set_option quotPrecheck false in
local notation "𝓡" => ((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup))
  actualBaseProjHom).rightDerived 1).obj (actualDeckStructure ℚ).sheaf

namespace StalkSingular

/-- The fibre `a⁻¹(b)` of the hinge's projection, as the set F1's proper base change restricts to.
Source: F1 `TopologicalSpace.ProperBaseChange.fiber`; `actualCompactFamily`. -/
abbrev actualFibre (b : boundary_punctured 17) : Set (TopCat.of actualCompactFamily.X) :=
  TopologicalSpace.ProperBaseChange.fiber (TopCat.ofHom actualCompactFamily.π) b

/-- **The fibre homeomorphism** `C_b ≃ₜ a⁻¹(b)`: the family field `(F).fibre b`, read in F1's spelling of the fibre
of `a` (the same subtype).
Source: `TopologicalCoverFamily.fibre` of `printedCommonWindowFamily` (main). -/
def fibreHomeomorph (b : boundary_punctured 17) :
    (MarkedFullBaseGlobalSheet.centreCover b).C ≃ₜ ↥(actualFibre b) :=
  ((F).fibre b).trans
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }

/-- The fibre homeomorphism as an isomorphism of `TopCat`.
Source: `fibreHomeomorph`; Mathlib `TopCat.isoOfHomeo`. -/
def fibreIso (b : boundary_punctured 17) :
    TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C ≅ TopCat.of ↥(actualFibre b) :=
  TopCat.isoOfHomeo (fibreHomeomorph b)

/-- The pullback of the constant sheaf `ℚ` along the fibre homeomorphism is the constant sheaf `ℚ` on `C_b`.
Source: `HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso`. -/
def fibrePullbackConstantsIso (b : boundary_punctured 17) :
    (TopCat.Sheaf.pullback AddCommGrpCat.{0} (fibreIso b).hom).obj
        (HodgeLean.Topology.RationalSheafComparison.constants (TopCat.of ↥(actualFibre b))) ≅
      HodgeLean.Topology.RationalSheafComparison.constants
        (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) :=
  HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso (fibreIso b).hom (AddCommGrpCat.of ℚ)

/-- `H¹` of the constant sheaf `ℚ` on `C_b` is `H¹` of the constant sheaf `ℚ` on the fibre `a⁻¹(b)`, along the fibre
homeomorphism.
Source: The Stacks Project, Tag 01FF (pullback on cohomology; through
`HomeomorphCohomology.sheafHEquivOfPullbackIso`). -/
def curveFibreH1Equiv (b : boundary_punctured 17) :
    Sheaf.H.{0} (HodgeLean.Topology.RationalSheafComparison.constants
        (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C)) 1 ≃+
      Sheaf.H.{0} (HodgeLean.Topology.RationalSheafComparison.constants (TopCat.of ↥(actualFibre b))) 1 :=
  HomeomorphCohomology.sheafHEquivOfPullbackIso (fibreIso b)
    (HodgeLean.Topology.RationalSheafComparison.constants (TopCat.of ↥(actualFibre b)))
    (HodgeLean.Topology.RationalSheafComparison.constants
      (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C))
    (fibrePullbackConstantsIso b) 1

/-- **The stalk of `𝓡` is the stalk of `R¹a_*(j_*ℚ)` of the hinge.** Stalks of the sheaf of `ℚ[G]`-modules `𝓡` and
of its underlying abelian sheaf agree (`CompactParabolicBridge.stalkForget₂AddEquiv`); the underlying abelian sheaf
is `Hom_{ℚ[G]}(ℚ[G], 𝓡)` (`isotypicHomSheafSelfIso`), which is `R¹a_*(j_*ℚ)` of `actualCompactFamily` (unit G2a's
`actualCompactR1Iso`).
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, proof, TeX l.472 (Leray gives
`R¹a_*K = R¹π̄_*(p_*K)`; checked against source); `actualCompactR1Iso`, `isotypicHomSheafSelfIso`,
`CompactParabolicBridge.stalkForget₂AddEquiv`. -/
def stalkR1Equiv (b : boundary_punctured 17) :
    ToType ((𝓡).presheaf.stalk b) ≃+
      ToType ((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) b).obj
        (parabolicHigherDirectImage actualCompactFamily 1)) :=
  (CompactParabolicBridge.stalkForget₂AddEquiv (𝓡) b).trans
    ((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) b).mapIso
      ((isotypicHomSheafSelfIso (MonoidAlgebra ℚ PrintedReflectionGroup) _ (𝓡)).symm ≪≫
        actualCompactR1Iso.symm)).addCommGroupIsoToAddEquiv

/-- **Proper base change for the hinge at `b`** (F1 at `a`): the stalk of `R¹a_*(j_*ℚ)` at `b` is `H¹` of the
restriction of `j_*ℚ` to the fibre `a⁻¹(b)`.
Source: The Stacks Project (2026 online edition), Tag 09V5 (F1's `ProperBaseChange.higherDirectImageStalkIsoSheafH`;
checked against source in F1's port); `actualCompactFamily` (proper and separated projection). -/
def properBaseChangeEquiv (b : boundary_punctured 17) :
    ToType ((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) b).obj
        (parabolicHigherDirectImage actualCompactFamily 1)) ≃+
      Sheaf.H.{0} ((Stacks.Topology.restrictionFunctor (TopCat.of actualCompactFamily.X)
        (actualFibre b)).obj (complementPushforward actualCompactFamily.D actualCompactFamily.𝒱)) 1 :=
  (ProperBaseChange.higherDirectImageStalkIsoSheafH (f := TopCat.ofHom actualCompactFamily.π)
    actualCompactFamily.isProperMap actualCompactFamily.isSeparatedMap b 1
    (complementPushforward actualCompactFamily.D actualCompactFamily.𝒱)).addCommGroupIsoToAddEquiv

/-- On the fibre `a⁻¹(b)`, the restriction of `j_*ℚ` (empty divisor) is the constant sheaf `ℚ`: unit G0's
`complementPushforwardEmptyIso` and `constantSheafIsoConstants`, restricted, and the pullback of a constant sheaf.
Source: `complementPushforwardEmptyIso`, `constantSheafIsoConstants`,
`HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso`. -/
def fibreConstantsIso (b : boundary_punctured 17) :
    (Stacks.Topology.restrictionFunctor (TopCat.of actualCompactFamily.X) (actualFibre b)).obj
        (complementPushforward actualCompactFamily.D actualCompactFamily.𝒱) ≅
      HodgeLean.Topology.RationalSheafComparison.constants (TopCat.of ↥(actualFibre b)) :=
  haveI := CompactParabolicBridge.total_locallyPathConnectedSpace
  (Stacks.Topology.restrictionFunctor (TopCat.of actualCompactFamily.X) (actualFibre b)).mapIso
      (complementPushforwardEmptyIso (F).Total ≪≫ constantSheafIsoConstants (TopCat.of (F).Total)) ≪≫
    HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
      (Stacks.subsetInclusion (TopCat.of actualCompactFamily.X) (actualFibre b)) (AddCommGrpCat.of ℚ)

/-- **`H¹` of the fibre is singular `H¹(C_b; ℚ)`.** `H¹` of the restriction of `j_*ℚ` to `a⁻¹(b)` is `H¹` of the
constant sheaf there (`fibreConstantsIso`), which is `H¹` of the constant sheaf on `C_b` through the fibre
homeomorphism (`fibreHomeomorph`, `HomeomorphCohomology.sheafHEquivOfPullbackIso`), which is singular `H¹(C_b; ℚ)`
(unit C18).
Source: Bredon, *Sheaf Theory*, 2nd ed. (GTM 170, 1997), §III.1 (citation not checked against the text), through
`SheafSingular.sheafH_constant_equiv_singular`; The Stacks Project, Tag 01FF (pullback on cohomology, through
`HomeomorphCohomology.sheafHEquivOfPullbackIso`). -/
def fibreSheafHEquiv (b : boundary_punctured 17) :
    Sheaf.H.{0} ((Stacks.Topology.restrictionFunctor (TopCat.of actualCompactFamily.X)
        (actualFibre b)).obj (complementPushforward actualCompactFamily.D actualCompactFamily.𝒱)) 1 ≃+
      AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1 :=
  letI := HodgeLean.Topology.RationalSheafComparison.cohomologyModule
    (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1
  (AddEquiv.ofBijective (Sheaf.H.map (fibreConstantsIso b).hom 1)
      (HomeomorphCohomology.H_map_bijective_of_iso (fibreConstantsIso b) 1)).trans
    ((curveFibreH1Equiv b).symm.trans
      (HodgeLean.Foundations.Library.SheafSingular.sheafH_constant_equiv_singular (E := ℂ)
        (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1).toAddEquiv)

end StalkSingular

/-- **The stalk comparison `c_b`** (unit G3). The stalk at `b` of the sheaf of `ℚ[G]`-modules
`𝓡 = R¹π̄_*(p_*ℚ)` is, as an abelian group, the rational singular cohomology `H¹(C_b; ℚ)` of the curve
`C_b = (centreCover b).C`: the stalk of `𝓡` is the stalk of `R¹a_*(j_*ℚ)` of the hinge (`stalkR1Equiv`), which is `H¹`
of the fibre `a⁻¹(b)` by proper base change (`properBaseChangeEquiv`), which is `H¹(C_b; ℚ)` through the fibre
homeomorphism `(F).fibre b` and unit C18 (`fibreSheafHEquiv`). The target is definitionally the fibre of
`PrymCohomology.geoCohomology` at `b`.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, TeX l.465-468 (the family `a : 𝒞 → B` and the local system
`R¹a_*K` of Lemma `lem:gm`, whose stalk at `b` the paper reads as `H¹(C_b; K)` without argument; checked against
source); The Stacks Project (2026 online edition), Tag 09V5 (proper base change;
checked against source in F1's port); `StalkSingular.stalkR1Equiv`, `StalkSingular.properBaseChangeEquiv`,
`StalkSingular.fibreSheafHEquiv`. -/
def actualStalkSingular (b : boundary_punctured 17) :
    ToType ((𝓡).presheaf.stalk b) ≃+
      AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) 1 :=
  ((StalkSingular.stalkR1Equiv b).trans (StalkSingular.properBaseChangeEquiv b)).trans
    (StalkSingular.fibreSheafHEquiv b)

/-- `actualStalkSingular` is the composite of its three steps.
Source: `actualStalkSingular` (definition); Mathlib `AddEquiv.trans_apply`. -/
theorem actualStalkSingular_apply (b : boundary_punctured 17) (r : ToType ((𝓡).presheaf.stalk b)) :
    actualStalkSingular b r =
      StalkSingular.fibreSheafHEquiv b (StalkSingular.properBaseChangeEquiv b (StalkSingular.stalkR1Equiv b r)) :=
  (AddEquiv.trans_apply ((StalkSingular.stalkR1Equiv b).trans (StalkSingular.properBaseChangeEquiv b))
      (StalkSingular.fibreSheafHEquiv b) r).trans
    (congrArg (StalkSingular.fibreSheafHEquiv b)
      (AddEquiv.trans_apply (StalkSingular.stalkR1Equiv b) (StalkSingular.properBaseChangeEquiv b) r))

/-- **The deck map of `C_b`** for `g ∈ G`, `x ↦ g • x`, as a morphism of `TopCat` (continuous since the deck action
is holomorphic).
Source: `GaloisCurveCover.holomorphic_action` of `MarkedFullBaseGlobalSheet.centreCover b` (main). -/
def curveDeckHom (b : boundary_punctured 17) (g : PrintedReflectionGroup) :
    TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C ⟶
      TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C :=
  TopCat.ofHom ⟨fun x ↦ g • x, ((MarkedFullBaseGlobalSheet.centreCover b).holomorphic_action g).continuous⟩

/-- `curveDeckHom b g` acts by `g`.
Source: `curveDeckHom` (definition). -/
theorem curveDeckHom_apply (b : boundary_punctured 17) (g : PrintedReflectionGroup)
    (x : (MarkedFullBaseGlobalSheet.centreCover b).C) : curveDeckHom b g x = g • x :=
  rfl

/-- The deck map of the identity is the identity.
Source: Mathlib `one_smul`, `ConcreteCategory.hom_ext`. -/
theorem curveDeckHom_one (b : boundary_punctured 17) :
    curveDeckHom b 1 = 𝟙 (TopCat.of (MarkedFullBaseGlobalSheet.centreCover b).C) :=
  ConcreteCategory.hom_ext _ _ fun x ↦ one_smul PrintedReflectionGroup x

/-- Deck maps compose as the action: `x ↦ (g h) • x` is `x ↦ h • x` followed by `y ↦ g • y`.
Source: Mathlib `mul_smul`, `ConcreteCategory.hom_ext`. -/
theorem curveDeckHom_mul (b : boundary_punctured 17) (g h : PrintedReflectionGroup) :
    curveDeckHom b (g * h) = curveDeckHom b h ≫ curveDeckHom b g :=
  ConcreteCategory.hom_ext _ _ fun x ↦ mul_smul g h x

end HodgeLean.Foundations.Program.G34Native.LemGm
