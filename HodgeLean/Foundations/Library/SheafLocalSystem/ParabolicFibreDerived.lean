module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicFibreBaseChange
public import HodgeLean.Foundations.Library.SheafLocalSystem.ProperBaseChangeTube
public import HodgeLean.Foundations.Library.SheafLocalSystem.ProductPushforwardPullback

@[expose] public section

/-!
# A choice-free fibre identification of `R¹π_*(j_*𝒱)` through a chart, and sections from a compact chart factor, derived form

PAPER: weil-qsqrt3-v1.5.tex lem:gm l.466-473 (the stalk of `R¹a_*K` is the cohomology of the fibre, with the local
system structure of `R¹π̄_*(j_*L′)` taken as standard). Contents: over a chart `V × Z` with `Z` compact, classes pulled
back from `Z` give sections over `V` whose germ at every `x ∈ V` goes to the class under the chart identification, and
local constancy on charts. Sources: Dettweiler–Wewers, arXiv:math/0310139v2, §2.1, proof of Lemma 2.2, p. 7 (checked
against source); The Stacks Project (2026 online edition), Tag 09V5 (checked against source).

**Why a derived form.** Main's `ParabolicFibreBaseChange.fiberEquiv` reads the stalk of `R¹π_*(j_*𝒱)` at `x` through
F1's `ProperBaseChange.higherDirectImageStalkIsoSheafH`, which ends with `sheafHIsoRightDerivedSections` of the fibre
`π⁻¹(x)`. That isomorphism is the ported
`FreeYonedaUnivLE.cohomologyPresheafObjIsoRightDerivedSectionsOfEnoughInjectives`, defined as
`(nonempty_… J U p).some.app F`: a separate `Classical.choice` for each fibre space (its docstring says so). Replacing
the choice at one fibre `π⁻¹(x₀)` by its negative is again a valid choice and negates `chartFiberEquiv` at `x₀` only, so
`LocallyConstantOnCharts` cannot be derived from the axioms when `H¹(Z_a, j_*𝒱_{Z_a}) ≠ 0` and `x₀` is not isolated
(`not_isLocallyConstant_update_neg` is the pointwise half of this argument). This module reads the stalk choice-free:

* `rightDerivedSectionsIsoOfHomeo`: derived global sections along a homeomorphism `e : T ≅ Z`, through the inverse
  image along `e⁻¹` (no choice: the unit of the inverse image along a homeomorphism, `ProductPushforwardPullback`, and
  the ported `LerayDegreewise.rightDerivedCompObjIso`);
* `ParabolicChartDerived.fiberDerivedModelIso C q`: `R^qΓ(π⁻¹(s), ι⁻¹(j_*𝒱)) ≅ R^qΓ(Z, j_*𝒱_Z)` for a chart `C` at
  `s`, through `C.fiberMor`;
* `fiberEquivDerived P H x C`: the fibre at `x` of the local system of `H` is `R¹Γ(Z_C, j_*𝒱_{Z_C})` (F1's
  choice-free `higherDirectImageStalkIso`, then `fiberDerivedModelIso`); `fiberEquivDerivedSheafH` composes it with
  the one choice `sheafHIsoRightDerivedSections` at the model fibre `Z_C`, which re-centring does not move (the
  corrected form of main's `fiberEquiv`);
* `chartFiberEquivDerived`, `LocallyConstantOnChartsDerived`, `chartFiberEquivDerived_transport`: main's
  `chartFiberEquiv`, `LocallyConstantOnCharts`, `chartFiberEquiv_transport` over `fiberEquivDerived`;
* `ChartFactorSections P H` (unit F-PBC-2, statement): over the chart at `a`, every class `c` of `R¹Γ(Z_a, j_*𝒱_{Z_a})`
  is the identified germ of one section of `H` over `V_a` at every point of `V_a`;
* `locallyConstantOnChartsDerived_of_chartFactorSections` (unit F-PBC-3 from F-PBC-2): no germ bijectivity is needed,
  only injectivity of the identifications and `TopCat.Presheaf.germ_eq`;
* `tubeFibreDerived P a x hx` and `TubeFibreClasses P`: the restriction from the tube `π⁻¹(V_a)` to the fibre over `x`
  read in `R¹Γ(Z_a, j_*𝒱_{Z_a})`, and the statement that every class of the model fibre is the restriction of one tube
  class to every fibre (the pullback `pr_Z^*c`, in derived form);
* `chartFactorSections_of_tubeFibreClasses` (unit F-PBC-2 from the tube statement): the section is the tube map
  (unit F-PBC-1) of that tube class, and its germ law `ProperBaseChangeTube.tubeMap_germ` computes the identified germs.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HodgeLean.Foundations.Program
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open HodgeLean.Foundations.Library.SheafLocalSystem.FlatSectionPaths

namespace HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicFibreDerived

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Pointwise

/-- **Local constancy is not invariant under a sign change at one point.** If `g` is locally constant, `2 g(u₀) ≠ 0`
and `u₀` is not isolated, then `g` with its value at `u₀` negated is not locally constant. Read with
`g x = chartFiberEquiv P H a x _ σ_x`: changing the chosen identification `sheafHIsoRightDerivedSections` of the fibre
over `u₀` to its negative (another natural isomorphism, hence another admissible value of the choice) changes
`chartFiberEquiv` exactly this way, so main's `LocallyConstantOnCharts` does not follow from the axioms.
Source: Mathlib `IsLocallyConstant.iff_eventually_eq`, `Filter.Eventually.exists`. -/
theorem not_isLocallyConstant_update_neg {U M : Type} [TopologicalSpace U] [AddCommGroup M] [DecidableEq U]
    {g : U → M} (hg : IsLocallyConstant g) (u₀ : U) (hne : g u₀ + g u₀ ≠ 0)
    (hnb : (nhdsWithin u₀ ({u₀}ᶜ : Set U)).NeBot) :
    ¬ IsLocallyConstant (Function.update g u₀ (-g u₀)) := by
  intro h
  have h1 : ∀ᶠ y in nhds u₀, Function.update g u₀ (-g u₀) y = Function.update g u₀ (-g u₀) u₀ :=
    (IsLocallyConstant.iff_eventually_eq _).1 h u₀
  have h2 : ∀ᶠ y in nhds u₀, g y = g u₀ := (IsLocallyConstant.iff_eventually_eq _).1 hg u₀
  have h3 : ∀ᶠ y in nhdsWithin u₀ ({u₀}ᶜ : Set U),
      (Function.update g u₀ (-g u₀) y = Function.update g u₀ (-g u₀) u₀ ∧ g y = g u₀) ∧
        y ∈ ({u₀}ᶜ : Set U) :=
    ((h1.and h2).filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (a := u₀) (s := {u₀}ᶜ))
  obtain ⟨y, ⟨hy1, hy2⟩, hyne⟩ := h3.exists
  rw [Function.update_of_ne hyne, Function.update_self, hy2] at hy1
  exact hne (by nth_rewrite 1 [hy1]; exact neg_add_cancel _)

end Pointwise

section Homeomorph

variable {T Z : TopCat.{0}} (e : T ≅ Z)

/-- Global sections over `T` are global sections over `Z` of the inverse image along `e⁻¹`, naturally (the unit of
the inverse image along a homeomorphism is an isomorphism).
Source: `ProductPushforwardPullback.isIso_pullbackAdjunction_unit_app_of_iso`; F1
`TopCat.SheafCohomology.pullbackAdjunction`. -/
def sectionsIsoPullbackInv :
    Stacks.Topology.sectionsFunctor T ≅ sheafPullback e.inv ⋙ Stacks.Topology.sectionsFunctor Z :=
  NatIso.ofComponents
    (fun M ↦
      haveI := ProductPushforwardPullback.isIso_pullbackAdjunction_unit_app_of_iso e.inv e.symm rfl M
      (Stacks.Topology.sectionsFunctor T).mapIso
        (asIso ((TopCat.SheafCohomology.pullbackAdjunction e.inv).unit.app M)))
    (fun {M M'} φ ↦ by
      have h := congrArg (Stacks.Topology.sectionsFunctor T).map
        ((TopCat.SheafCohomology.pullbackAdjunction e.inv).unit.naturality φ)
      rw [Functor.map_comp, Functor.map_comp] at h
      exact h)

/-- Injective abelian sheaves on `T` stay acyclic for global sections after inverse image along `e⁻¹ : Z → T`
(their cohomology is that of an injective sheaf, by homeomorphism invariance).
Source: `HomeomorphCohomology.cohomologyPullback_bijective_of_iso`; Mathlib `CategoryTheory.Abelian.Ext.eq_zero_of_injective`;
ported `LerayDegreewise.rightAcyclic_iff_isZero_rightDerived`, `ProperBaseChange.sheafHIsoRightDerivedSections`. -/
theorem rightAcyclic_sections_pullback_inv (I : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
    [Injective I] : (Stacks.Topology.sectionsFunctor Z).rightAcyclic ((sheafPullback e.inv).obj I) := by
  refine (Stacks.Cohomology.LerayDegreewise.rightAcyclic_iff_isZero_rightDerived
    (Stacks.Topology.sectionsFunctor Z) _).2 fun p hp ↦ ?_
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hI : ∀ x : CategoryTheory.Sheaf.H.{0} I (m + 1), x = 0 := fun x ↦ Abelian.Ext.eq_zero_of_injective x
  have hsub : Subsingleton (CategoryTheory.Sheaf.H.{0} ((sheafPullback e.inv).obj I) (m + 1)) := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨x', rfl⟩ := (HomeomorphCohomology.cohomologyPullback_bijective_of_iso e.symm I (m + 1)).2 x
    obtain ⟨y', rfl⟩ := (HomeomorphCohomology.cohomologyPullback_bijective_of_iso e.symm I (m + 1)).2 y
    rw [hI x', hI y']
  exact (AddCommGrpCat.isZero_of_subsingleton _).of_iso
    (ProperBaseChange.sheafHIsoRightDerivedSections Z ((sheafPullback e.inv).obj I) (m + 1)).symm

/-- **Derived global sections along a homeomorphism**, choice-free: for `e : T ≅ Z` and `e⁻¹^* M ≅ N`,
`R^qΓ(T, M) ≅ R^qΓ(Z, N)`.
Source: `sectionsIsoPullbackInv`, `rightAcyclic_sections_pullback_inv`; ported
`Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso` (The Stacks Project, Tag 015M),
`Stacks.Cohomology.CechDelta.rightDerivedIsoOfIso`. -/
def rightDerivedSectionsIsoOfHomeo (M : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
    (N : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}) (α : (sheafPullback e.inv).obj M ≅ N) (q : ℕ) :
    ((Stacks.Topology.sectionsFunctor T).rightDerived q).obj M ≅
      ((Stacks.Topology.sectionsFunctor Z).rightDerived q).obj N :=
  haveI := Stacks.Cohomology.AbelianColimit.sheafPullback_additive e.inv
  haveI := Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteLimits e.inv
  haveI := Stacks.Cohomology.AbelianColimit.sheafPullback_preservesFiniteColimits e.inv
  (Stacks.Cohomology.CechDelta.rightDerivedIsoOfIso (sectionsIsoPullbackInv e) q).app M ≪≫
    Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso (sheafPullback e.inv)
      (Stacks.Topology.sectionsFunctor Z) (fun I _ ↦ rightAcyclic_sections_pullback_inv e I) M
      (Functor.rightAcyclic_of_exact _ M) q ≪≫
    ((Stacks.Topology.sectionsFunctor Z).rightDerived q).mapIso α

end Homeomorph

namespace ParabolicChartDerived

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] [LocallyPathConnectedSpace S] {π : C(X, S)}
  {D : Set X} {𝒱 : d1_LocalSystem ↥(Dᶜ : Set X)} {s : S}

/-- The inverse image of `ι⁻¹(j_*𝒱)` along `e⁻¹ : Z → π⁻¹(s)` is `j_*𝒱_Z` (from `C.fiberMor`).
Source: `ParabolicChart.isIso_fiberMor`; F1 `TopCat.SheafCohomology.pullbackCompIso`,
`TopCat.SheafCohomology.pullbackIdIso`. -/
def modelPullbackIso (C : ParabolicChart π D 𝒱 s) :
    (sheafPullback C.fiberIso.inv).obj ((Stacks.Topology.restrictionFunctor (TopCat.of X)
        (ProperBaseChange.fiber (TopCat.ofHom π) s)).obj (complementPushforward D 𝒱)) ≅
      complementPushforward C.DZ C.𝒱Z :=
  (sheafPullback C.fiberIso.inv).mapIso (asIso C.fiberMor).symm ≪≫
    ((TopCat.SheafCohomology.pullbackCompIso C.fiberIso.hom C.fiberIso.inv).app
      (complementPushforward C.DZ C.𝒱Z)).symm ≪≫
    eqToIso (congrArg (fun k ↦ (sheafPullback k).obj (complementPushforward C.DZ C.𝒱Z))
      C.fiberIso.inv_hom_id) ≪≫
    (TopCat.SheafCohomology.pullbackIdIso _).app (complementPushforward C.DZ C.𝒱Z)

/-- **The fibre over the centre of a chart, in derived form**: `R^qΓ(π⁻¹(s), ι⁻¹(j_*𝒱)) ≅ R^qΓ(Z, j_*𝒱_Z)`,
choice-free.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (the trivialization
identifies the fibres; checked against source); `rightDerivedSectionsIsoOfHomeo`, `modelPullbackIso`. -/
def fiberDerivedModelIso (C : ParabolicChart π D 𝒱 s) (q : ℕ) :
    ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber (TopCat.ofHom π) s))).rightDerived q).obj
        ((Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) s)).obj
          (complementPushforward D 𝒱)) ≅
      ((Stacks.Topology.sectionsFunctor (TopCat.of C.Z)).rightDerived q).obj (complementPushforward C.DZ C.𝒱Z) :=
  rightDerivedSectionsIsoOfHomeo C.fiberIso _ _ (modelPullbackIso C) q

/-- **The fibre over a point of the chart neighbourhood, in derived form**: for `x ∈ V`,
`R^qΓ(π⁻¹(x), ι⁻¹(j_*𝒱)) ≅ R^qΓ(Z, j_*𝒱_Z)` through the chart re-centred at `x`; its target does not move with `x`.
Source: `fiberDerivedModelIso`, `ParabolicChart.recenter`. -/
def chartFiberDerivedModelIso (C : ParabolicChart π D 𝒱 s) (x : S) (hx : x ∈ C.V) (q : ℕ) :
    ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber (TopCat.ofHom π) x))).rightDerived q).obj
        ((Stacks.Topology.restrictionFunctor (TopCat.of X) (ProperBaseChange.fiber (TopCat.ofHom π) x)).obj
          (complementPushforward D 𝒱)) ≅
      ((Stacks.Topology.sectionsFunctor (TopCat.of C.Z)).rightDerived q).obj (complementPushforward C.DZ C.𝒱Z) :=
  fiberDerivedModelIso (C.recenter x hx) q

end ParabolicChartDerived

variable {S : Type} [TopologicalSpace S] [LocallyPathConnectedSpace S]

/-- **The choice-free fibre identification at a point `x` of a chart neighbourhood.** For a chart `C` (at any point)
and `x ∈ V_C`, the fibre at `x` of the local system of `H` is `R¹Γ(Z_C, j_*𝒱_{Z_C})`: the stalk of `H` is the stalk of
`R¹π_*(j_*𝒱)` (`H.iso`), which is `R¹Γ(π⁻¹(x), j_*𝒱)` by F1's proper base change at `x` (`higherDirectImageStalkIso`,
right derived functors throughout), which is `R¹Γ(Z_C, j_*𝒱_{Z_C})` through the chart re-centred at `x`
(`chartFiberDerivedModelIso`).
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (`𝒲` is a local system
with fibre `H¹_par(U_0, 𝒱_0)`; checked against source); The Stacks Project (2026 online edition), Tag 09V5 (F1's
`ProperBaseChange.higherDirectImageStalkIso`; checked against source in F1's port). -/
def fiberEquivDerivedAt (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1) {s : S}
    (C : ParabolicChart P.π P.D P.𝒱 s) (x : S) (hx : x ∈ C.V) :
    (d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber x ≃+
      ToType (((Stacks.Topology.sectionsFunctor (TopCat.of C.Z)).rightDerived 1).obj
        (complementPushforward C.DZ C.𝒱Z)) :=
  (ParabolicLocalSystemProofs.stalk_forget₂_addEquiv H.sheaf x).trans
    (((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of S) x).mapIso H.iso ≪≫
      ProperBaseChange.higherDirectImageStalkIso (f := TopCat.ofHom P.π) x P.isProperMap.isClosedMap
        (P.isProperMap.isCompact_preimage isCompact_singleton) P.isSeparatedMap 1 (complementPushforward P.D P.𝒱) ≪≫
      ParabolicChartDerived.chartFiberDerivedModelIso C x hx 1).addCommGroupIsoToAddEquiv)

/-- **The fibre identification at `x` through a chart centred at `x`, choice-free** (the derived reading of main's
`ParabolicFibreBaseChange.fiberEquiv`).
Source: `fiberEquivDerivedAt`. -/
def fiberEquivDerived (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1) (x : S)
    (C : ParabolicChart P.π P.D P.𝒱 x) :
    (d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber x ≃+
      ToType (((Stacks.Topology.sectionsFunctor (TopCat.of C.Z)).rightDerived 1).obj
        (complementPushforward C.DZ C.𝒱Z)) :=
  fiberEquivDerivedAt P H C x C.mem

/-- **The corrected `fiberEquiv`**: `fiberEquivDerived` followed by the one choice `sheafHIsoRightDerivedSections` at
the model fibre `Z_C`. Its target is that of main's `ParabolicFibreBaseChange.fiberEquiv`, and the choice it carries
does not depend on the centre of the chart.
Source: `fiberEquivDerived`; F1 `ProperBaseChange.sheafHIsoRightDerivedSections`. -/
def fiberEquivDerivedSheafH (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1) (x : S)
    (C : ParabolicChart P.π P.D P.𝒱 x) :
    (d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber x ≃+
      CategoryTheory.Sheaf.H.{0} (complementPushforward C.DZ C.𝒱Z) 1 :=
  (fiberEquivDerived P H x C).trans
    (ProperBaseChange.sheafHIsoRightDerivedSections (TopCat.of C.Z) (complementPushforward C.DZ C.𝒱Z)
      1).symm.addCommGroupIsoToAddEquiv

/-- The choice-free fibre identification at a point `x` of the neighbourhood `V_a` of the chart at `a`; its target
`R¹Γ(Z_a, j_*𝒱_{Z_a})` is the same for every `x ∈ V_a`.
Source: `fiberEquivDerivedAt`. -/
def chartFiberEquivDerived (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1) (a x : S)
    (hx : x ∈ (P.chart a).V) :
    (d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber x ≃+
      ToType (((Stacks.Topology.sectionsFunctor (TopCat.of (P.chart a).Z)).rightDerived 1).obj
        (complementPushforward (P.chart a).DZ (P.chart a).𝒱Z)) :=
  fiberEquivDerivedAt P H (P.chart a) x hx

/-- **C12 foundation 1, local form, derived reading.** Main's `LocallyConstantOnCharts` with `chartFiberEquivDerived`
in place of `chartFiberEquiv`: along every section `σ` of `H` over an open `U ⊆ V_a`, the identified germs
`x ↦ chartFiberEquivDerived P H a x _ σ_x` are locally constant.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, proof of Lemma 2.2, p. 7 (`λ_t : W → 𝒲_t` is a
continuous family; checked against source).
PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.473. -/
def LocallyConstantOnChartsDerived (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1) : Prop :=
  ∀ (a : S) (U : Opens S) (hU : (U : Set S) ⊆ ((P.chart a).V : Set S))
    (σ : ToType (H.sheaf.presheaf.obj (op U))),
    IsLocallyConstant fun x : U ↦ chartFiberEquivDerived P H a x (hU x.2) (H.sheaf.presheaf.germ U x x.2 σ)

set_option maxRecDepth 8000 in
/-- **Transport inside a chart neighbourhood, derived reading.** Given `LocallyConstantOnChartsDerived P H`, transport
in the local system of `H` along a path inside `V_a` is the identity of `R¹Γ(Z_a, j_*𝒱_{Z_a})` under
`chartFiberEquivDerived`.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, proof of Lemma 2.2, p. 7 (checked against source);
`ParabolicFibreBaseChange.transport_eq_of_locallyConstant`.
PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.473. -/
theorem chartFiberEquivDerived_transport (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1)
    (hF1 : LocallyConstantOnChartsDerived P H) (a : S) {x y : S} (δ : Path x y) (hδ : ∀ t, δ t ∈ (P.chart a).V)
    (hx : x ∈ (P.chart a).V) (hy : y ∈ (P.chart a).V)
    (v : (d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber x) :
    chartFiberEquivDerived P H a y hy
        ((d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).transport
          (Path.Homotopic.Quotient.mk δ) v) =
      chartFiberEquivDerived P H a x hx v :=
  ParabolicFibreBaseChange.transport_eq_of_locallyConstant
    (G := ToType (((Stacks.Topology.sectionsFunctor (TopCat.of (P.chart a).Z)).rightDerived 1).obj
      (complementPushforward (P.chart a).DZ (P.chart a).𝒱Z)))
    H.sheaf H.isLocallyConstant (P.chart a).V
    (fun z hz u ↦ chartFiberEquivDerived P H a z hz u) (hF1 a) δ hδ hx hy v

/-- **Unit F-PBC-2 (statement): sections from a compact chart factor.** Over the chart at `a`, every class `c` of
`R¹Γ(Z_a, j_*𝒱_{Z_a})` is the identified germ, at every point `x ∈ V_a`, of one section of `H` over `V_a`.
Source: Iversen, *Cohomology of Sheaves*, Universitext (1986), §VII.1 (proper base change for `V × Z → V`, `Z`
compact; citation not checked against the text). PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.473. -/
def ChartFactorSections (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1) : Prop :=
  ∀ (a : S) (c : ToType (((Stacks.Topology.sectionsFunctor (TopCat.of (P.chart a).Z)).rightDerived 1).obj
      (complementPushforward (P.chart a).DZ (P.chart a).𝒱Z))),
    ∃ σ : ToType (H.sheaf.presheaf.obj (op (P.chart a).V)),
      ∀ (x : S) (hx : x ∈ (P.chart a).V),
        chartFiberEquivDerived P H a x hx (H.sheaf.presheaf.germ (P.chart a).V x hx σ) = c

set_option maxRecDepth 8000 in
/-- **Unit F-PBC-3 from F-PBC-2.** If every class of the model fibre comes from a section over the chart
neighbourhood, the identified germs of every section are locally constant: near `x₀ ∈ U` the section agrees with
the section of the class of its germ at `x₀` (equal germs; the identifications are injective).
Source: Mathlib `TopCat.Presheaf.germ_eq`, `TopCat.Presheaf.germ_res_apply`,
`IsLocallyConstant.iff_eventually_eq`. -/
theorem locallyConstantOnChartsDerived_of_chartFactorSections (P : ParabolicFamily S)
    (H : LocallyConstantHigherDirectImage P 1) (h : ChartFactorSections P H) :
    LocallyConstantOnChartsDerived P H := by
  intro a U hU σ
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x₀ ↦ ?_
  obtain ⟨τ, hτ⟩ := h a (chartFiberEquivDerived P H a x₀ (hU x₀.2) (H.sheaf.presheaf.germ U x₀ x₀.2 σ))
  have hgerm : H.sheaf.presheaf.germ U x₀ x₀.2 σ = H.sheaf.presheaf.germ (P.chart a).V x₀ (hU x₀.2) τ :=
    (chartFiberEquivDerived P H a x₀ (hU x₀.2)).injective (hτ x₀ (hU x₀.2)).symm
  obtain ⟨W, hxW, iU, iV, hWeq⟩ :=
    TopCat.Presheaf.germ_eq H.sheaf.presheaf x₀.1 x₀.2 (hU x₀.2) σ τ hgerm
  have hWn : (Subtype.val : U → S) ⁻¹' (W : Set S) ∈ nhds x₀ :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (W.isOpen.mem_nhds hxW)
  filter_upwards [hWn] with y hy
  have hy' : H.sheaf.presheaf.germ U y y.2 σ = H.sheaf.presheaf.germ (P.chart a).V y (hU y.2) τ := by
    rw [← TopCat.Presheaf.germ_res_apply H.sheaf.presheaf iU y hy σ,
      ← TopCat.Presheaf.germ_res_apply H.sheaf.presheaf iV y hy τ, hWeq]
  exact (congrArg (chartFiberEquivDerived P H a y (hU y.2)) hy').trans (hτ y (hU y.2))

/-- **Restriction from the tube to the fibre, in derived form** (choice-free): `R^q(Γ(f⁻¹W, -))(A) ⟶
R^qΓ(f⁻¹(y), A|_{f⁻¹(y)})` for `y ∈ W`, the right derived functor of `ProperBaseChangeTube.tubeRestriction` followed
by F1's identification `R^q(Γ(f⁻¹(y), -) ∘ ι⁻¹)(A) ≅ R^qΓ(f⁻¹(y), ι⁻¹A)`. It is `ProperBaseChangeTube.tubeFibreRestriction`
before that file's last step, the choice `sheafHIsoRightDerivedSections` of the fibre.
Source: `ProperBaseChangeTube.tubeRestriction`; ported `Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso`
(The Stacks Project, Tag 015M; checked against source in F1's port). -/
def tubeFibreRestrictionDerived {X Y : TopCat.{0}} (f : X ⟶ Y) (W : Opens Y) (y : Y) (hy : y ∈ W)
    (hcompact : IsCompact (ProperBaseChange.fiber f y)) (hsep : IsSeparatedMap (f.hom : X → Y)) (q : ℕ)
    (A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :
    ((Stacks.Topology.pushforwardSheafFunctor f ⋙ ProperBaseChangeTube.sectionsOver W).rightDerived q).obj A ⟶
      ((Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y))).rightDerived q).obj
        ((Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y)).obj A) :=
  (NatTrans.rightDerived (ProperBaseChangeTube.tubeRestriction f W y hy) q).app A ≫
    (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso
      (Stacks.Topology.restrictionFunctor X (ProperBaseChange.fiber f y))
      (Stacks.Topology.sectionsFunctor (TopCat.of (ProperBaseChange.fiber f y)))
      (fun I _ ↦ ProperBaseChange.rightAcyclic_sections_restriction_of_injective y hcompact hsep I) A
      (Functor.rightAcyclic_of_exact _ A) q).hom

/-- **The germ law of the tube map, choice-free**: F1's proper base change at `y` sends the germ at `y` of the tube
map to `tubeFibreRestrictionDerived`.
Source: The Stacks Project (2026 online edition), Tag 09V5 (F1's `ProperBaseChange.higherDirectImageStalkIso`;
checked against source in F1's port); `ProperBaseChangeTube.tubeMap_germ`. -/
theorem tubeMap_germ_derived {X Y : TopCat.{0}} (f : X ⟶ Y) (W : Opens Y) (y : Y) (hy : y ∈ W)
    (hclosed : IsClosedMap (f.hom : X → Y)) (hcompact : IsCompact (ProperBaseChange.fiber f y))
    (hsep : IsSeparatedMap (f.hom : X → Y)) (q : ℕ) (A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :
    ProperBaseChangeTube.tubeMap f W q A ≫ (ProperBaseChangeTube.germNat W y hy).app _ ≫
        (ProperBaseChange.higherDirectImageStalkIso y hclosed hcompact hsep q A).hom =
      tubeFibreRestrictionDerived f W y hy hcompact hsep q A :=
  ProperBaseChangeTube.tubeMap_germ f W y hy hclosed hcompact hsep q A

/-- **Restriction from the tube to a fibre, read in the model fibre.** For `x ∈ V_a`: `tubeFibreRestrictionDerived`
from the tube `π⁻¹(V_a)` to the fibre `π⁻¹(x)`, then the chart at `a` re-centred at `x`
(`chartFiberDerivedModelIso`), landing in `R¹Γ(Z_a, j_*𝒱_{Z_a})`.
Source: `tubeFibreRestrictionDerived`, `ParabolicChartDerived.chartFiberDerivedModelIso`. -/
def tubeFibreDerived (P : ParabolicFamily S) (a x : S) (hx : x ∈ (P.chart a).V) :
    ((Stacks.Topology.pushforwardSheafFunctor (TopCat.ofHom P.π) ⋙
        ProperBaseChangeTube.sectionsOver (P.chart a).V).rightDerived 1).obj (complementPushforward P.D P.𝒱) ⟶
      ((Stacks.Topology.sectionsFunctor (TopCat.of (P.chart a).Z)).rightDerived 1).obj
        (complementPushforward (P.chart a).DZ (P.chart a).𝒱Z) :=
  tubeFibreRestrictionDerived (TopCat.ofHom P.π) (P.chart a).V x hx
      (P.isProperMap.isCompact_preimage isCompact_singleton) P.isSeparatedMap 1 (complementPushforward P.D P.𝒱) ≫
    (ParabolicChartDerived.chartFiberDerivedModelIso (P.chart a) x hx 1).hom

/-- **The tube classes of a compact chart factor (statement).** Over the chart at `a`, every class `c` of
`R¹Γ(Z_a, j_*𝒱_{Z_a})` is the restriction (`tubeFibreDerived`) of one class of the tube `π⁻¹(V_a)` to every fibre
over `V_a`: the class `pr_Z^*c`, in derived form. Over the product chart the restriction of `pr_Z^*c` to
the fibre over `x`, read through the slice `z ↦ φ⁻¹(x, z)`, is `c` because `pr_Z ∘ (z ↦ φ⁻¹(x, z)) = id` (no homotopy
invariance needed). Source: Iversen, *Cohomology of Sheaves*, Universitext
(1986), §VII.1 (citation not checked against the text). -/
def TubeFibreClasses (P : ParabolicFamily S) : Prop :=
  ∀ (a : S) (c : ToType (((Stacks.Topology.sectionsFunctor (TopCat.of (P.chart a).Z)).rightDerived 1).obj
      (complementPushforward (P.chart a).DZ (P.chart a).𝒱Z))),
    ∃ c' : ToType (((Stacks.Topology.pushforwardSheafFunctor (TopCat.ofHom P.π) ⋙
        ProperBaseChangeTube.sectionsOver (P.chart a).V).rightDerived 1).obj (complementPushforward P.D P.𝒱)),
      ∀ (x : S) (hx : x ∈ (P.chart a).V), tubeFibreDerived P a x hx c' = c

/-- The section of `H` over an open `W` carried by a tube class over `W`: the tube map (unit F-PBC-1) of the class,
carried to `H` by `H.iso`.
Source: `ProperBaseChangeTube.tubeMap`; `LocallyConstantHigherDirectImage.iso`. -/
def tubeSection (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1) (W : Opens S)
    (c' : ToType (((Stacks.Topology.pushforwardSheafFunctor (TopCat.ofHom P.π) ⋙
        ProperBaseChangeTube.sectionsOver W).rightDerived 1).obj (complementPushforward P.D P.𝒱))) :
    ToType (H.sheaf.presheaf.obj (op W)) :=
  H.iso.inv.hom.app (op W)
    (ProperBaseChangeTube.tubeMap (TopCat.ofHom P.π) W 1 (complementPushforward P.D P.𝒱) c')

omit [LocallyPathConnectedSpace S] in
/-- The germ at `x` of a tube section, in the stalk of `R¹π_*(j_*𝒱)`, is the germ of the tube map.
Source: `UniquelyDivisibleSheaf.stalk_forget₂_addEquiv_germ`; Mathlib `TopCat.Presheaf.stalkFunctor_map_germ_apply`. -/
theorem stalk_germ_tubeSection (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1) (W : Opens S)
    (x : S) (hx : x ∈ W)
    (c' : ToType (((Stacks.Topology.pushforwardSheafFunctor (TopCat.ofHom P.π) ⋙
        ProperBaseChangeTube.sectionsOver W).rightDerived 1).obj (complementPushforward P.D P.𝒱))) :
    (Stacks.Topology.sheafStalkFunctor (Y := TopCat.of S) x).map H.iso.hom
        (ParabolicLocalSystemProofs.stalk_forget₂_addEquiv H.sheaf x
          (H.sheaf.presheaf.germ W x hx (tubeSection P H W c'))) =
      (ProperBaseChangeTube.germNat (Y := TopCat.of S) W x hx).app
        (((Stacks.Topology.pushforwardSheafFunctor (TopCat.ofHom P.π)).rightDerived 1).obj
          (complementPushforward P.D P.𝒱))
        (ProperBaseChangeTube.tubeMap (TopCat.ofHom P.π) W 1 (complementPushforward P.D P.𝒱) c') := by
  rw [UniquelyDivisibleSheaf.stalk_forget₂_addEquiv_germ]
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply W x hx H.iso.hom.hom _).trans ?_
  exact congrArg (fun t ↦ TopCat.Presheaf.germ (parabolicHigherDirectImage P 1).obj W x hx t)
    (congrArg (fun φ : parabolicHigherDirectImage P 1 ⟶ parabolicHigherDirectImage P 1 ↦ φ.hom.app (op W)
      (ProperBaseChangeTube.tubeMap (TopCat.ofHom P.π) W 1 (complementPushforward P.D P.𝒱) c'))
      H.iso.inv_hom_id)

set_option maxRecDepth 8000 in
/-- **The identified germs of a tube section.** For a chart `C`, `x ∈ V_C` and a tube class over an open `W ∋ x`, the
choice-free identification at `x` sends the germ of `tubeSection` to the restriction of the tube class to the fibre
over `x`, read in the model fibre of `C`.
Source: `tubeMap_germ_derived`, `stalk_germ_tubeSection`. -/
theorem fiberEquivDerivedAt_tubeSection (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1)
    {s : S} (C : ParabolicChart P.π P.D P.𝒱 s) (W : Opens S) (x : S) (hxC : x ∈ C.V) (hxW : x ∈ W)
    (c' : ToType (((Stacks.Topology.pushforwardSheafFunctor (TopCat.ofHom P.π) ⋙
        ProperBaseChangeTube.sectionsOver W).rightDerived 1).obj (complementPushforward P.D P.𝒱))) :
    fiberEquivDerivedAt P H C x hxC (H.sheaf.presheaf.germ W x hxW (tubeSection P H W c')) =
      (ParabolicChartDerived.chartFiberDerivedModelIso C x hxC 1).hom
        (tubeFibreRestrictionDerived (TopCat.ofHom P.π) W x hxW
          (P.isProperMap.isCompact_preimage isCompact_singleton) P.isSeparatedMap 1 (complementPushforward P.D P.𝒱)
          c') := by
  have hlaw := ConcreteCategory.congr_hom (tubeMap_germ_derived (TopCat.ofHom P.π) W x hxW
    P.isProperMap.isClosedMap (P.isProperMap.isCompact_preimage isCompact_singleton) P.isSeparatedMap 1
    (complementPushforward P.D P.𝒱)) c'
  simp only [ConcreteCategory.comp_apply] at hlaw
  show (ParabolicChartDerived.chartFiberDerivedModelIso C x hxC 1).hom
      ((ProperBaseChange.higherDirectImageStalkIso (f := TopCat.ofHom P.π) x P.isProperMap.isClosedMap
        (P.isProperMap.isCompact_preimage isCompact_singleton) P.isSeparatedMap 1
        (complementPushforward P.D P.𝒱)).hom
        ((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of S) x).map H.iso.hom
          (ParabolicLocalSystemProofs.stalk_forget₂_addEquiv H.sheaf x
            (H.sheaf.presheaf.germ W x hxW (tubeSection P H W c'))))) = _
  rw [stalk_germ_tubeSection P H W x hxW c', hlaw]

set_option maxRecDepth 8000 in
/-- **Unit F-PBC-2 from the tube classes.** The section of `H` over `V_a` is `tubeSection` of the tube class, and its
identified germs are computed by `fiberEquivDerivedAt_tubeSection`.
Source: `fiberEquivDerivedAt_tubeSection`. -/
theorem chartFactorSections_of_tubeFibreClasses (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1)
    (h : TubeFibreClasses P) : ChartFactorSections P H := by
  intro a c
  obtain ⟨c', hc'⟩ := h a c
  exact ⟨tubeSection P H (P.chart a).V c', fun x hx ↦
    (fiberEquivDerivedAt_tubeSection P H (P.chart a) (P.chart a).V x hx hx c').trans (hc' x hx)⟩

/-- **Unit F-PBC-3 from the tube classes**: `LocallyConstantOnChartsDerived` for every rational form.
Source: `chartFactorSections_of_tubeFibreClasses`, `locallyConstantOnChartsDerived_of_chartFactorSections`. -/
theorem locallyConstantOnChartsDerived_of_tubeFibreClasses (P : ParabolicFamily S)
    (H : LocallyConstantHigherDirectImage P 1) (h : TubeFibreClasses P) : LocallyConstantOnChartsDerived P H :=
  locallyConstantOnChartsDerived_of_chartFactorSections P H (chartFactorSections_of_tubeFibreClasses P H h)

section CompObjNaturality

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ D) [F.Additive]

/-- The naturality square of the ported Leray comparison `R^n(F ⋙ G)(M) ≅ R^nG(F M)` for one transformation
`τ : G ⟶ G'` of the outer functor: `R^n(F ◁ τ)` followed by the comparison for `G'` is the comparison for `G`
followed by `R^n τ` at `F M`.
Source: ported `Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso`; The Stacks Project (2026 online edition),
Tag 015M (the Grothendieck spectral sequence; citation not checked against the text). -/
def CompObjIsoHomSquare (G G' : D ⥤ E) [G.Additive] [G'.Additive] (τ : G ⟶ G')
    (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I))
    (hFG' : ∀ I : C, Injective I → G'.rightAcyclic (F.obj I)) (M : C) (hM : F.rightAcyclic M) (n : ℕ) : Prop :=
  (NatTrans.rightDerived (Functor.whiskerLeft F τ) n).app M ≫
      (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F G' hFG' M hM n).hom =
    (Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso F G hFG M hM n).hom ≫
      (NatTrans.rightDerived τ n).app (F.obj M)

/-- **The missing generic input of `TubeFibreClasses` (statement).** The ported Leray comparison
`rightDerivedCompObjIso` is natural in the outer functor: `CompObjIsoHomSquare` for every `τ`. The port defines the
comparison through derived categories and states no naturality; the third step of the route to `TubeFibreClasses`
(`G = Γ(π⁻¹V, -)`, `G' = ι_x⁻¹ ⋙ Γ(π⁻¹(x), -)`, `τ` the restriction of sections to a fibre) needs it. Source: ported
`Stacks.Cohomology.LerayDegreewise.rightDerivedCompObjIso`; The Stacks Project (2026 online edition), Tag 015M
(citation not checked against the text). -/
def RightDerivedCompObjIsoHomNaturality : Prop :=
  ∀ (G G' : D ⥤ E) [G.Additive] [G'.Additive] (τ : G ⟶ G')
    (hFG : ∀ I : C, Injective I → G.rightAcyclic (F.obj I))
    (hFG' : ∀ I : C, Injective I → G'.rightAcyclic (F.obj I)) (M : C) (hM : F.rightAcyclic M) (n : ℕ),
    CompObjIsoHomSquare F G G' τ hFG hFG' M hM n

end CompObjNaturality

end HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicFibreDerived
