module

public import HodgeLean.Foundations.Library.SheafLocalSystem.SingularDerivedTransport
public import HodgeLean.Foundations.Library.SheafLocalSystem.RightDerivedHomeoNaturality
public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonNaturality

/-!
# The derived chart move

PAPER: weil-qsqrt3-v1.5.tex lem:gm l.466-473 (the stalk of `R^1 a_* K` at `b` is `H^1(C_b; K)`, compatibly with
transport and the deck action). `fiberEquivDerivedVia` and `ChartMoveDerived`; units N3b
(`RightDerivedSectionsDerivedMap`), N4 (`SingularToRightDerivedHomeo`), N5 (`RightDerivedHomeoNaturality`); C18
(`constants`, `pullbackConstantsIso`).

The chart-independence step of the flatness unit G4b′: for a parabolic family `P`, a chart at `a` and a point `x` of
its neighbourhood, the choice-free fibre identification `fiberEquivDerivedVia` through any homeomorphism
`e : π⁻¹(x) ≅ C` (with `ι⁻¹(j_*𝒱) ≅ ℚ` on the fibre) is the chart identification `chartFiberEquivDerived` followed by
`R¹Γ(Z_a, β)` and the pullback map along `e⁻¹ ≫ (fibre chart)`:

* `fiberEquivDerivedVia`: stalk, F1's proper base change, then main's transport
  `ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo` along `e`;
* `constantsFMap_comp`, `derivedCohomologyMap_constantsFMap_comp`: the `f`-maps of the constants compose (from
  `TopCat.Sheaf.constantRestriction_comp`), so the pullback maps at the constants compose;
* `rightDerivedSectionsIsoOfHomeo_constants_move`: the morphism form of the chart move, for any two homeomorphisms out
  of one space (units N5 and N4's constants form, then the composite rule above);
* `chartMoveDerived`: the statement `ChartMoveDerived P H` for every family and every rational form `H`.

No `Sheaf.H` and no per-space choice: the only choices are the structural ones of the ported constructions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HodgeLean.Foundations.Program
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open HodgeLean.Foundations.Library.SheafLocalSystem.FlatSectionPaths
open HodgeLean.Topology.RationalSheafDerivedComparison

namespace HodgeLean.Foundations.Library.SheafLocalSystem.DerivedChartMove

/-! ### The `f`-maps of the constants compose -/

/-- The `f`-map of the constants is the constant restriction of the Hodge Conjecture library.
Source: C18 `RationalSheafComparison.pullbackConstantsIso_hom_adjunct`. -/
theorem constantsFMap_eq_constantRestriction {X Y : TopCat.{0}} (f : X ⟶ Y) :
    constantsFMap f = TopCat.Sheaf.constantRestriction f (AddCommGrpCat.of ℚ) :=
  HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso_hom_adjunct f _

/-- **The `f`-maps of the constants compose**: `ℚ_W ⟶ (f ≫ g)_* ℚ_X` is `ℚ_W ⟶ g_* ℚ_Y ⟶ g_* f_* ℚ_X`.
Source: Bredon, Sheaf Theory, second edition (1997), §I.4 (composition of `f`-maps), citation not
checked against the text; `TopCat.Sheaf.constantRestriction_comp`. -/
theorem constantsFMap_comp {X Y W : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ W) :
    constantsFMap (f ≫ g) =
      constantsFMap g ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} g).map (constantsFMap f) := by
  rw [constantsFMap_eq_constantRestriction, constantsFMap_eq_constantRestriction,
    constantsFMap_eq_constantRestriction]
  exact TopCat.Sheaf.constantRestriction_comp f g _

/-- **The pullback maps at the constants compose** on right derived global sections.
Source: ported `Stacks.Cohomology.SpectralLimit.derivedCohomologyMap_comp`; `constantsFMap_comp`. -/
theorem derivedCohomologyMap_constantsFMap_comp {X Y W : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ W) (q : ℕ) :
    Stacks.Cohomology.SpectralLimit.derivedCohomologyMap (f ≫ g) (constantsFMap (f ≫ g)) ⊤ ⊤ le_top q =
      Stacks.Cohomology.SpectralLimit.derivedCohomologyMap g (constantsFMap g) ⊤ ⊤ le_top q ≫
        Stacks.Cohomology.SpectralLimit.derivedCohomologyMap f (constantsFMap f) ⊤ ⊤ le_top q := by
  rw [constantsFMap_comp f g]
  exact Stacks.Cohomology.SpectralLimit.derivedCohomologyMap_comp f g (constantsFMap f) (constantsFMap g)
    ⊤ ⊤ ⊤ le_top le_top le_top q

/-- The pullback map at the constants depends only on the map.
Source: definition of `constantsFMap`. -/
theorem derivedCohomologyMap_constantsFMap_congr {X Y : TopCat.{0}} {f f' : X ⟶ Y} (h : f = f') (q : ℕ) :
    Stacks.Cohomology.SpectralLimit.derivedCohomologyMap f (constantsFMap f) ⊤ ⊤ le_top q =
      Stacks.Cohomology.SpectralLimit.derivedCohomologyMap f' (constantsFMap f') ⊤ ⊤ le_top q := by
  subst h
  rfl

/-! ### The chart move, morphism form -/

/-- **The chart move, morphism form.** For homeomorphisms `e : T ≅ C` and `u : T ≅ Z` out of one space, a sheaf `K`
on `T` with `γ : K ≅ ℚ_T`, and `m : u⁻¹^* K ≅ N`, `β : N ≅ ℚ_Z` agreeing with `γ` (`m ≪≫ β = u⁻¹^*(γ) ≪≫ C18`), the
transport along `e` at `e⁻¹^*(γ) ≪≫ C18` is the transport along `u` at `m`, then `R^qΓ(Z, β)`, then the pullback map
along `e⁻¹ ≫ u`.
Source: `RightDerivedHomeoNaturality.rightDerivedSectionsIsoOfHomeo_naturality` (unit N5);
`SingularDerivedTransport.rightDerivedSectionsIsoOfHomeo_constants_hom`,
`SingularDerivedTransport.rightDerivedSectionsIsoOfHomeo_trans_hom`; `derivedCohomologyMap_constantsFMap_comp`. -/
theorem rightDerivedSectionsIsoOfHomeo_constants_move {T Z C : TopCat.{0}} (e : T ≅ C) (u : T ≅ Z)
    (K : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
    (γ : K ≅ HodgeLean.Topology.RationalSheafComparison.constants T)
    (N : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}) (m : (sheafPullback u.inv).obj K ≅ N)
    (β : N ≅ HodgeLean.Topology.RationalSheafComparison.constants Z)
    (hβ : m ≪≫ β = (sheafPullback u.inv).mapIso γ ≪≫
      HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso u.inv (AddCommGrpCat.of ℚ)) (q : ℕ) :
    (ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e K
        (HodgeLean.Topology.RationalSheafComparison.constants C)
        ((sheafPullback e.inv).mapIso γ ≪≫
          HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.inv (AddCommGrpCat.of ℚ)) q).hom =
      (ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo u K N m q).hom ≫
        ((Stacks.Topology.sectionsFunctor Z).rightDerived q).map β.hom ≫
          Stacks.Cohomology.SpectralLimit.derivedCohomologyMap (e.inv ≫ u.hom) (constantsFMap (e.inv ≫ u.hom))
            ⊤ ⊤ le_top q := by
  have hN5e := congrArg Iso.hom
    (RightDerivedHomeoNaturality.rightDerivedSectionsIsoOfHomeo_naturality T C e K
      (HodgeLean.Topology.RationalSheafComparison.constants T)
      (HodgeLean.Topology.RationalSheafComparison.constants C) γ
      (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.inv (AddCommGrpCat.of ℚ)) q)
  have hN5u := congrArg Iso.hom
    (RightDerivedHomeoNaturality.rightDerivedSectionsIsoOfHomeo_naturality T Z u K
      (HodgeLean.Topology.RationalSheafComparison.constants T)
      (HodgeLean.Topology.RationalSheafComparison.constants Z) γ
      (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso u.inv (AddCommGrpCat.of ℚ)) q)
  rw [Iso.trans_hom, Functor.mapIso_hom,
    SingularDerivedTransport.rightDerivedSectionsIsoOfHomeo_constants_hom] at hN5e hN5u
  have hmove : (ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo u K N m q).hom ≫
      ((Stacks.Topology.sectionsFunctor Z).rightDerived q).map β.hom =
      ((Stacks.Topology.sectionsFunctor T).rightDerived q).map γ.hom ≫
        Stacks.Cohomology.SpectralLimit.derivedCohomologyMap u.inv (constantsFMap u.inv) ⊤ ⊤ le_top q := by
    rw [← SingularDerivedTransport.rightDerivedSectionsIsoOfHomeo_trans_hom, hβ]
    exact hN5u
  have hinv : (e.inv ≫ u.hom) ≫ u.inv = e.inv := by
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine hN5e.trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  rw [hmove]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (fun t => ((Stacks.Topology.sectionsFunctor T).rightDerived q).map γ.hom ≫ t) ?_
  exact (derivedCohomologyMap_constantsFMap_congr hinv q).symm.trans
    (derivedCohomologyMap_constantsFMap_comp (e.inv ≫ u.hom) u.inv q)

/-! ### The chart move at a parabolic family -/

variable {S : Type} [TopologicalSpace S] [LocallyPathConnectedSpace S]

/-- **G3′, generic library form**: the fibre at `x` of the local system of `H` is `R¹Γ(C, ℚ_C)` for any
homeomorphism `e : π⁻¹(x) ≅ C` and any identification `e⁻¹^*(ι⁻¹(j_*𝒱)) ≅ ℚ_C`: the stalk of `H`, F1's choice-free
proper base change at `x`, then main's derived transport along `e`.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (checked against source in
`ParabolicFibreDerived`); The Stacks Project (2026 online edition), Tag 09V5 (F1's
`ProperBaseChange.higherDirectImageStalkIso`); `ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo`. -/
def fiberEquivDerivedVia (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1) (x : S)
    (C : TopCat.{0}) (e : TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom P.π) x) ≅ C)
    (α : (Stacks.Cohomology.AbelianColimit.sheafPullback e.inv).obj
        ((Stacks.Topology.restrictionFunctor (TopCat.of P.X) (ProperBaseChange.fiber (TopCat.ofHom P.π) x)).obj
          (complementPushforward P.D P.𝒱)) ≅ HodgeLean.Topology.RationalSheafComparison.constants C) :
    (d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber x ≃+
      ToType (((Stacks.Topology.sectionsFunctor C).rightDerived 1).obj
        (HodgeLean.Topology.RationalSheafComparison.constants C)) :=
  (ParabolicLocalSystemProofs.stalk_forget₂_addEquiv H.sheaf x).trans
    (((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of S) x).mapIso H.iso ≪≫
      ProperBaseChange.higherDirectImageStalkIso (f := TopCat.ofHom P.π) x P.isProperMap.isClosedMap
        (P.isProperMap.isCompact_preimage isCompact_singleton) P.isSeparatedMap 1 (complementPushforward P.D P.𝒱) ≪≫
      ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e _ _ α 1).addCommGroupIsoToAddEquiv)

set_option maxRecDepth 8000 in
omit [LocallyPathConnectedSpace S] in
/-- `fiberEquivDerivedVia` is the transport along `e` applied to the stalk class at `x` (definitional).
Source: definition of `fiberEquivDerivedVia`. -/
theorem fiberEquivDerivedVia_apply (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1) (x : S)
    (C : TopCat.{0}) (e : TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom P.π) x) ≅ C)
    (α : (Stacks.Cohomology.AbelianColimit.sheafPullback e.inv).obj
        ((Stacks.Topology.restrictionFunctor (TopCat.of P.X) (ProperBaseChange.fiber (TopCat.ofHom P.π) x)).obj
          (complementPushforward P.D P.𝒱)) ≅ HodgeLean.Topology.RationalSheafComparison.constants C)
    (r : (d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber x) :
    fiberEquivDerivedVia P H x C e α r =
      (ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e _ _ α 1).hom
        (((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of S) x).mapIso H.iso ≪≫
          ProperBaseChange.higherDirectImageStalkIso (f := TopCat.ofHom P.π) x P.isProperMap.isClosedMap
            (P.isProperMap.isCompact_preimage isCompact_singleton) P.isSeparatedMap 1
            (complementPushforward P.D P.𝒱)).hom
          (ParabolicLocalSystemProofs.stalk_forget₂_addEquiv H.sheaf x r)) :=
  rfl

set_option maxRecDepth 8000 in
/-- `chartFiberEquivDerived` is the transport along the re-centred fibre chart applied to the same stalk class
(definitional).
Source: definitions of `ParabolicFibreDerived.chartFiberEquivDerived`, `ParabolicFibreDerived.fiberEquivDerivedAt`,
`ParabolicFibreDerived.ParabolicChartDerived.fiberDerivedModelIso`. -/
theorem chartFiberEquivDerived_apply (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1) (a x : S)
    (hx : x ∈ (P.chart a).V) (r : (d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber x) :
    ParabolicFibreDerived.chartFiberEquivDerived P H a x hx r =
      (ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo ((P.chart a).recenter x hx).fiberIso _ _
          (ParabolicFibreDerived.ParabolicChartDerived.modelPullbackIso ((P.chart a).recenter x hx)) 1).hom
        (((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of S) x).mapIso H.iso ≪≫
          ProperBaseChange.higherDirectImageStalkIso (f := TopCat.ofHom P.π) x P.isProperMap.isClosedMap
            (P.isProperMap.isCompact_preimage isCompact_singleton) P.isSeparatedMap 1
            (complementPushforward P.D P.𝒱)).hom
          (ParabolicLocalSystemProofs.stalk_forget₂_addEquiv H.sheaf x r)) :=
  rfl

/-- **The derived chart move.** For the chart at `a`, a point `x ∈ V_a`, a homeomorphism `e : π⁻¹(x) ≅ C`,
`γ : ι⁻¹(j_*𝒱) ≅ ℚ` on the fibre and `β : j_*𝒱_{Z_a} ≅ ℚ` agreeing with `γ` through the fibre chart (`_hβ`), the
fibre identification through `e` is the chart identification followed by `R¹Γ(Z_a, β)` and the pullback map along
`e⁻¹ ≫ (fibre chart)`. Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, proof of Lemma 2.2, p. 7 (the
fibre identifications through a trivialization; checked against source in `ParabolicFibreDerived`); The Stacks
Project (2026 online edition), Lemma 20.11.1 (Tag 01E3, functoriality of cohomology in the space; citation not
checked against the text). -/
def ChartMoveDerived (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1) : Prop :=
  ∀ (a x : S) (hx : x ∈ (P.chart a).V) (C : TopCat.{0})
    (e : TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom P.π) x) ≅ C)
    (γ : (Stacks.Topology.restrictionFunctor (TopCat.of P.X) (ProperBaseChange.fiber (TopCat.ofHom P.π) x)).obj
          (complementPushforward P.D P.𝒱) ≅
        HodgeLean.Topology.RationalSheafComparison.constants
          (TopCat.of ↥(ProperBaseChange.fiber (TopCat.ofHom P.π) x)))
    (β : complementPushforward (P.chart a).DZ (P.chart a).𝒱Z ≅
        HodgeLean.Topology.RationalSheafComparison.constants (TopCat.of (P.chart a).Z))
    (_hβ : ParabolicFibreDerived.ParabolicChartDerived.modelPullbackIso ((P.chart a).recenter x hx) ≪≫ β =
      (Stacks.Cohomology.AbelianColimit.sheafPullback ((P.chart a).recenter x hx).fiberIso.inv).mapIso γ ≪≫
        HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso ((P.chart a).recenter x hx).fiberIso.inv
          (AddCommGrpCat.of ℚ))
    (r : (d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber x),
    fiberEquivDerivedVia P H x C e
        ((Stacks.Cohomology.AbelianColimit.sheafPullback e.inv).mapIso γ ≪≫
          HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.inv (AddCommGrpCat.of ℚ)) r =
      Stacks.Cohomology.SpectralLimit.derivedCohomologyMap (e.inv ≫ ((P.chart a).recenter x hx).fiberIso.hom)
        (constantsFMap (e.inv ≫ ((P.chart a).recenter x hx).fiberIso.hom)) ⊤ ⊤ le_top 1
        ((((Stacks.Topology.sectionsFunctor (TopCat.of (P.chart a).Z)).rightDerived 1).map β.hom)
          (ParabolicFibreDerived.chartFiberEquivDerived P H a x hx r))

/-- **The derived chart move holds** for every parabolic family and every rational form of `R¹π_*(j_*𝒱)`.
Source: `rightDerivedSectionsIsoOfHomeo_constants_move`, `fiberEquivDerivedVia_apply`,
`chartFiberEquivDerived_apply`. -/
theorem chartMoveDerived (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1) :
    ChartMoveDerived P H := by
  intro a x hx C e γ β hβ r
  rw [fiberEquivDerivedVia_apply, chartFiberEquivDerived_apply]
  refine (ConcreteCategory.congr_hom (rightDerivedSectionsIsoOfHomeo_constants_move e
    ((P.chart a).recenter x hx).fiberIso _ γ _
    (ParabolicFibreDerived.ParabolicChartDerived.modelPullbackIso ((P.chart a).recenter x hx)) β hβ 1) _).trans ?_
  rfl

end HodgeLean.Foundations.Library.SheafLocalSystem.DerivedChartMove

end
