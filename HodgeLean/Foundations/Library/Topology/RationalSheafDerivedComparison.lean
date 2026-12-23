module

public import HodgeLean.Foundations.Library.Topology.RationalSheafComparison
public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonComparisonNaturality
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.SpectralSpaceLimit.CohomologyMapUniqueness
public import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.SoftAcyclic

@[expose] public section

/-!
# Rational singular cohomology and derived global sections of the constant sheaf, natural in every map
(natcomp units N0b, N1, N2)

PAPER: weil-qsqrt3-v1.5.tex lem:gm l.466-473 (the stalk of `R¹a_*K` at `b` is `H¹(C_b; K)`, compatibly with transport
and the deck action). C18 `RationalSheafComparison` (`comparison_linearEquiv`,
`comparisonNat`, `comparisonNat_naturality`, `globalResolutionPullbackNat`).

The comparison `singularToRightDerived X hX n : Hⁿ(X; ℚ) →+ RⁿΓ(X, ℚ_X)` is C18's cochain comparison `comparisonNat`
into global sections of C18's fixed injective resolution `resolution X`, followed by Mathlib's identification
`InjectiveResolution.isoRightDerivedObj` of that homology with the right derived functor of
`Stacks.Topology.sectionsFunctor X`. It does not pass through `Sheaf.H`, hence not through
`ProperBaseChange.sheafHIsoRightDerivedSections` (whose per-space `Nonempty.some` allows no cross-space statement).

* `singularToRightDerived_bijective` (unit N0b): κ is bijective on locally contractible Hausdorff spaces whose opens
  are paracompact, from C18's `comparison_linearEquiv` (κ differs from C18's `comparison` by two isomorphisms).
* `derivedCohomologyMap_constants` (unit N1): the ported `derivedCohomologyMap f (constantsFMap f)` on global
  sections is the homology map of C18's resolution-level pullback `globalResolutionPullbackNat f`, for every
  continuous `f`; the witness of the ported specification `IsDerivedCohomologyMap` is the degreewise adjunct
  `resolutionPushforwardMap f` of C18's `resolutionPullbackMap f`.
* `singularToRightDerived_naturality` (unit N2): κ intertwines singular pullback with `derivedCohomologyMap`, for
  every continuous map between locally contractible spaces (N1 and C18's `comparisonNat_naturality`).

Scope: the three units above and the inverse `rightDerivedSingularEquiv`. The homeomorphism form against
`ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo` is not stated here.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicTopology.Singular

namespace HodgeLean.Topology.RationalSheafDerivedComparison

/-- Local contractibility in the form of C18's binder: every neighbourhood of a point contains a contractible open
neighbourhood of it.
Source: Bredon, Sheaf Theory, second edition (1997), §III.1 (the hypothesis of the singular comparison); C18
`HodgeLean.Topology.RationalSheafComparison.comparison`. -/
abbrev LocContr (X : TopCat.{0}) : Prop :=
  ∀ (x : X) (U : Opens X), x ∈ U → ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U

/-- **The comparison κ**: singular `Hⁿ(X; ℚ)` to `RⁿΓ(X, ℚ_X)`, C18's cochain comparison into
global sections of the fixed resolution, then Mathlib's identification of that homology with the right derived
functor.
Source: Bredon, Sheaf Theory, second edition (1997), §II.4 and §III.1; C18
`RationalSheafComparison.comparisonNat`; Mathlib `CategoryTheory.InjectiveResolution.isoRightDerivedObj`. -/
def singularToRightDerived (X : TopCat.{0}) (hX : LocContr X) (n : ℕ) :
    Cohomology ℚ X n →+ ToType (((Stacks.Topology.sectionsFunctor X).rightDerived n).obj
      (HodgeLean.Topology.RationalSheafComparison.constants X)) :=
  ((HodgeLean.Topology.RationalSheafComparison.resolution X).isoRightDerivedObj
      (Stacks.Topology.sectionsFunctor X) n).inv.hom.comp
    (HodgeLean.Topology.RationalSheafComparison.comparisonNat X hX n)

/-- Unit N0b (statement): κ is bijective on locally contractible Hausdorff spaces whose opens are paracompact.
Source: Bredon, Sheaf Theory, second edition (1997), §III.1, Theorem 1.1 (singular and sheaf cohomology agree on
locally contractible paracompact spaces), citation not checked against the text; C18
`RationalSheafComparison.comparison_linearEquiv`. -/
def SingularToRightDerivedBijective : Prop :=
  ∀ (X : TopCat.{0}) (hX : LocContr X) [T2Space X] [∀ U : Opens X, ParacompactSpace U] (n : ℕ),
    Function.Bijective (singularToRightDerived X hX n)

/-- The inverse of κ as an additive equivalence, given N0b.
Source: Bredon, Sheaf Theory, second edition (1997), §III.1; `SingularToRightDerivedBijective`. -/
def rightDerivedSingularEquiv (hbij : SingularToRightDerivedBijective) (X : TopCat.{0}) (hX : LocContr X)
    [T2Space X] [∀ U : Opens X, ParacompactSpace U] (n : ℕ) :
    ToType (((Stacks.Topology.sectionsFunctor X).rightDerived n).obj
      (HodgeLean.Topology.RationalSheafComparison.constants X)) ≃+ Cohomology ℚ X n :=
  (AddEquiv.ofBijective (singularToRightDerived X hX n) (hbij X hX n)).symm

/-- The `f`-map `ℚ_Y ⟶ f_* ℚ_X`: the adjunct of C18's inverse-image identification of the constants.
Source: Bredon, Sheaf Theory, second edition (1997), §I.4 (the `f`-map of constant sheaves); C18
`RationalSheafComparison.pullbackConstantsIso`; Mathlib `TopCat.Sheaf.pullbackPushforwardAdjunction`. -/
def constantsFMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    HodgeLean.Topology.RationalSheafComparison.constants Y ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj
        (HodgeLean.Topology.RationalSheafComparison.constants X) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} f).homEquiv _ _)
    (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso f (AddCommGrpCat.of ℚ)).hom

/-- Unit N1 (statement): on global sections, the ported `derivedCohomologyMap` at the constants is the homology map
of C18's resolution-level pullback, read through Mathlib's identifications at both ends.
Source: The Stacks Project (2026 online edition), Tag 0A37 (the ported specification
`Stacks.Cohomology.SpectralLimit.IsDerivedCohomologyMap`); Bredon, Sheaf Theory, second edition (1997), §II.4. -/
def DerivedCohomologyMapConstants : Prop :=
  ∀ (X Y : TopCat.{0}) (f : X ⟶ Y) (n : ℕ),
    Stacks.Cohomology.SpectralLimit.derivedCohomologyMap f (constantsFMap f) ⊤ ⊤ le_top n =
      ((HodgeLean.Topology.RationalSheafComparison.resolution Y).isoRightDerivedObj
          (Stacks.Topology.sectionsFunctor Y) n).hom ≫
        HomologicalComplex.homologyMap (HodgeLean.Topology.RationalSheafComparison.globalResolutionPullbackNat f) n ≫
        ((HodgeLean.Topology.RationalSheafComparison.resolution X).isoRightDerivedObj
          (Stacks.Topology.sectionsFunctor X) n).inv

/-- Unit N2 (statement): κ intertwines singular pullback with the ported `derivedCohomologyMap`, for every
continuous map between locally contractible spaces. Source: Bredon, Sheaf Theory, second edition (1997),
§III.1 (naturality of the comparison), citation not checked against the text; C18
`RationalSheafComparison.comparisonNat_naturality`. -/
def SingularToRightDerivedNaturality : Prop :=
  ∀ (X Y : TopCat.{0}) (hX : LocContr X) (hY : LocContr Y) (f : X ⟶ Y) (n : ℕ) (v : Cohomology ℚ Y n),
    Stacks.Cohomology.SpectralLimit.derivedCohomologyMap f (constantsFMap f) ⊤ ⊤ le_top n
        (singularToRightDerived Y hY n v) =
      singularToRightDerived X hX n (cohomologyMap ℚ n f v)

/-! ### Unit N0b -/

/-- C18's `comparison` is `resolutionCohomologyEquiv` after the regrading inverse after `comparisonNat`
(definitional; main uses the same `change` in `comparison_naturality_from_resolution`).
Source: C18 `RationalSheafComparison.comparison`, `comparisonNat`, `resolutionRegradeIso`. -/
theorem comparison_apply_eq (X : TopCat.{0}) (hX : LocContr X) (n : ℕ) (v : Cohomology ℚ X n) :
    HodgeLean.Topology.RationalSheafComparison.comparison X hX n v =
      HodgeLean.Topology.RationalSheafComparison.resolutionCohomologyEquiv X n
        ((HodgeLean.Topology.RationalSheafComparison.resolutionRegradeIso X n).inv
          (HodgeLean.Topology.RationalSheafComparison.comparisonNat X hX n v)) :=
  rfl

/-- C18's `comparisonNat` as a function is C18's `comparison` followed by two additive equivalences.
Source: `comparison_apply_eq`; Mathlib `CategoryTheory.Iso.inv_hom_id_apply`. -/
theorem comparisonNat_eq_comp (X : TopCat.{0}) (hX : LocContr X) (n : ℕ) :
    ⇑(HodgeLean.Topology.RationalSheafComparison.comparisonNat X hX n) =
      ⇑(HodgeLean.Topology.RationalSheafComparison.resolutionRegradeIso X n).addCommGroupIsoToAddEquiv ∘
        ⇑(HodgeLean.Topology.RationalSheafComparison.resolutionCohomologyEquiv X n).symm ∘
        ⇑(HodgeLean.Topology.RationalSheafComparison.comparison X hX n) := by
  funext v
  rw [Function.comp_apply, Function.comp_apply, comparison_apply_eq, AddEquiv.symm_apply_apply]
  exact (Iso.inv_hom_id_apply (HodgeLean.Topology.RationalSheafComparison.resolutionRegradeIso X n)
    (HodgeLean.Topology.RationalSheafComparison.comparisonNat X hX n v)).symm

/-- **Unit N0b.** κ is bijective on locally contractible Hausdorff spaces whose opens are paracompact.
Source: Bredon, Sheaf Theory, second edition (1997), §III.1, citation not checked against the text;
C18 `RationalSheafComparison.comparison_linearEquiv`. -/
theorem singularToRightDerived_bijective : SingularToRightDerivedBijective := by
  intro X hX _ _ n
  have hN : Function.Bijective (HodgeLean.Topology.RationalSheafComparison.comparisonNat X hX n) := by
    rw [comparisonNat_eq_comp]
    exact
      (HodgeLean.Topology.RationalSheafComparison.resolutionRegradeIso X n).addCommGroupIsoToAddEquiv.bijective.comp
        ((HodgeLean.Topology.RationalSheafComparison.resolutionCohomologyEquiv X n).symm.bijective.comp
          (HodgeLean.Topology.RationalSheafComparison.comparison_linearEquiv X hX n).1)
  exact (ConcreteCategory.bijective_of_isIso
    ((HodgeLean.Topology.RationalSheafComparison.resolution X).isoRightDerivedObj
      (Stacks.Topology.sectionsFunctor X) n).inv).comp hN

/-! ### Unit N1 -/

/-- The degreewise adjunct of C18's `resolutionPullbackMap f`: a map from the fixed resolution of `ℚ_Y` into the
pushforward of the fixed resolution of `ℚ_X`.
Source: C18 `RationalSheafComparison.resolutionPullbackMap`; Mathlib `TopCat.Sheaf.pullbackPushforwardAdjunction`. -/
def resolutionPushforwardMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (HodgeLean.Topology.RationalSheafComparison.resolution Y).cocomplex ⟶
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).mapHomologicalComplex _).obj
        (HodgeLean.Topology.RationalSheafComparison.resolution X).cocomplex where
  f k := (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} f).unit.app
      ((HodgeLean.Topology.RationalSheafComparison.resolution Y).cocomplex.X k) ≫
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map
      ((HodgeLean.Topology.RationalSheafComparison.resolutionPullbackMap f).f k)
  comm' i j _ := by
    have h : (HodgeLean.Topology.RationalSheafComparison.resolutionPullbackMap f).f i ≫
        (HodgeLean.Topology.RationalSheafComparison.resolution X).cocomplex.d i j =
      (TopCat.Sheaf.pullback AddCommGrpCat.{0} f).map
          ((HodgeLean.Topology.RationalSheafComparison.resolution Y).cocomplex.d i j) ≫
        (HodgeLean.Topology.RationalSheafComparison.resolutionPullbackMap f).f j :=
      (HodgeLean.Topology.RationalSheafComparison.resolutionPullbackMap f).comm i j
    rw [Functor.mapHomologicalComplex_obj_d, Category.assoc, ← Functor.map_comp, h, Functor.map_comp,
      Adjunction.unit_naturality_assoc]

/-- The degree-zero condition of the ported specification for `resolutionPushforwardMap f` and `constantsFMap f`.
Source: C18 `RationalSheafComparison.resolutionPullbackMap_augmentation`. -/
theorem resolutionPushforwardMap_zero {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (HodgeLean.Topology.RationalSheafComparison.resolution Y).ι.f 0 ≫ (resolutionPushforwardMap f).f 0 =
      constantsFMap f ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map
        ((HodgeLean.Topology.RationalSheafComparison.resolution X).ι.f 0) := by
  have hn := congrArg (fun k => k.f 0)
    (HodgeLean.Topology.RationalSheafComparison.resolutionPullbackMap_augmentation f)
  simp only [HodgeLean.Topology.RationalSheafComparison.resolutionPullbackAugmentation, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc] at hn
  -- the degree-zero objects of the single complexes are the constants themselves (definitionally)
  have hsY : ∀ {Z : TopCat.Sheaf AddCommGrpCat.{0} Y}
      (k : HodgeLean.Topology.RationalSheafComparison.constants Y ⟶ Z),
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0
        (HodgeLean.Topology.RationalSheafComparison.constants Y)).hom ≫ k = k :=
    fun k => Category.id_comp k
  have hsX : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0
        ((TopCat.Sheaf.constantFunctor X).obj (AddCommGrpCat.of ℚ))).inv ≫
      (HodgeLean.Topology.RationalSheafComparison.resolution X).ι.f 0 =
      (HodgeLean.Topology.RationalSheafComparison.resolution X).ι.f 0 :=
    Category.id_comp _
  rw [hsX] at hn
  dsimp only [resolutionPushforwardMap, constantsFMap]
  rw [Adjunction.homEquiv_unit,
    ← (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} f).unit_naturality_assoc,
    ← Functor.map_comp, hn]
  simp only [Functor.map_comp, Category.assoc, Adjunction.unit_naturality_assoc]
  exact hsY _

/-- On global sections, the section-complex map of the ported specification at `resolutionPushforwardMap f` is
C18's `globalResolutionPullbackNat f`.
Source: C18 `RationalSheafComparison.globalResolutionPullbackNat`; ported
`Stacks.Cohomology.SpectralLimit.sectionsComplexMap`. -/
theorem sectionsComplexMap_resolutionPushforwardMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    Stacks.Cohomology.SpectralLimit.sectionsComplexMap.{0, 0} f (resolutionPushforwardMap f) ⊤ ⊤ le_top =
      HodgeLean.Topology.RationalSheafComparison.globalResolutionPullbackNat f := by
  have hR : ((Stacks.Cohomology.SpectralLimit.restrictSections.{0, 0} f ⊤ ⊤ le_top).mapHomologicalComplex
        (ComplexShape.up ℕ)).app (HodgeLean.Topology.RationalSheafComparison.resolution X).cocomplex = 𝟙 _ :=
    HomologicalComplex.hom_ext _ _ fun k =>
      CategoryTheory.Functor.map_id ((HodgeLean.Topology.RationalSheafComparison.resolution X).cocomplex.X k).obj
        (op ⊤)
  refine (Stacks.Cohomology.SpectralLimit.sectionsComplexMap_eq_comp f (resolutionPushforwardMap f) ⊤ ⊤
    le_top).trans ?_
  refine (congrArg (fun t => ((Stacks.Cohomology.SpectralLimit.sections.{0, 0} Y ⊤).mapHomologicalComplex
    (ComplexShape.up ℕ)).map (resolutionPushforwardMap f) ≫ t) hR).trans ?_
  exact Category.comp_id _

/-- **Unit N1.** On global sections, `derivedCohomologyMap f (constantsFMap f)` is the homology map of C18's
`globalResolutionPullbackNat f`, read through `isoRightDerivedObj` at both ends.
Source: The Stacks Project (2026 online edition), Tag 0A37 (ported
`Stacks.Cohomology.SpectralLimit.IsDerivedCohomologyMap.eq_derivedCohomologyMap`); C18
`RationalSheafComparison.resolutionPullbackMap_augmentation`. -/
theorem derivedCohomologyMap_constants : DerivedCohomologyMapConstants := by
  intro X Y f n
  refine (Stacks.Cohomology.SpectralLimit.IsDerivedCohomologyMap.eq_derivedCohomologyMap f
    ⟨HodgeLean.Topology.RationalSheafComparison.resolution Y,
      HodgeLean.Topology.RationalSheafComparison.resolution X,
      resolutionPushforwardMap f, resolutionPushforwardMap_zero f, ?_⟩).symm
  exact congrArg (fun t => ((HodgeLean.Topology.RationalSheafComparison.resolution Y).isoRightDerivedObj
        (Stacks.Cohomology.SpectralLimit.sections.{0, 0} Y ⊤) n).hom ≫ HomologicalComplex.homologyMap t n ≫
      ((HodgeLean.Topology.RationalSheafComparison.resolution X).isoRightDerivedObj
        (Stacks.Cohomology.SpectralLimit.sections.{0, 0} X ⊤) n).inv)
    (sectionsComplexMap_resolutionPushforwardMap f).symm

/-! ### Unit N2 -/

/-- **Unit N2.** κ intertwines singular pullback with `derivedCohomologyMap f (constantsFMap f)`, for every
continuous map between locally contractible spaces. Source: Bredon, Sheaf Theory, second edition (1997),
§III.1, citation not checked against the text; `derivedCohomologyMap_constants`; C18
`RationalSheafComparison.comparisonNat_naturality`. -/
theorem singularToRightDerived_naturality : SingularToRightDerivedNaturality := by
  intro X Y hX hY f n v
  have he := ConcreteCategory.congr_hom
    (Iso.inv_hom_id_assoc ((HodgeLean.Topology.RationalSheafComparison.resolution Y).isoRightDerivedObj
        (Stacks.Topology.sectionsFunctor Y) n)
      (HomologicalComplex.homologyMap (HodgeLean.Topology.RationalSheafComparison.globalResolutionPullbackNat f) n ≫
        ((HodgeLean.Topology.RationalSheafComparison.resolution X).isoRightDerivedObj
          (Stacks.Topology.sectionsFunctor X) n).inv))
    (HodgeLean.Topology.RationalSheafComparison.comparisonNat Y hY n v)
  rw [derivedCohomologyMap_constants X Y f n]
  refine Eq.trans ?_ (he.trans ?_)
  · rfl
  · exact congrArg (fun w => ((HodgeLean.Topology.RationalSheafComparison.resolution X).isoRightDerivedObj
        (Stacks.Topology.sectionsFunctor X) n).inv.hom w)
      (HodgeLean.Topology.RationalSheafComparison.comparisonNat_naturality f hX hY n v).symm

end HodgeLean.Topology.RationalSheafDerivedComparison
