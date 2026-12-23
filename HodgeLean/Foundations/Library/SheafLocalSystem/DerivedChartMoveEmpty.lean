module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicFibreBaseChangeEmpty
public import HodgeLean.Foundations.Library.SheafLocalSystem.DerivedChartMove

/-!
# The derived chart move at an empty-divisor product chart, and κ on manifolds (G3′ support)

PAPER: weil-qsqrt3-v1.5.tex lem:gm l.466-473 (the stalk of `R^1 a_* K` at `b` is `H^1(C_b; K)`, compatibly with
transport and the deck action). `ChartMoveDerived` with its coefficient hypothesis `hβ`, and `FibreDeckComparison`; the
empty-divisor fibre step is `ParabolicFibreBaseChangeEmpty.fiberMor_comp_fibreConstantsIso`.

Three generic inputs of G3′ at the actual family:

* `modelPullbackIso_trans_emptyConstantsIso`: for the chart of an empty-divisor product chart re-centred at `x`, the
  coefficient hypothesis `hβ` of `DerivedChartMove.ChartMoveDerived` holds with `β := emptyConstantsIso Z` and
  `γ := fibreConstantsIso π x`. From g4a2's `fiberMor_comp_fibreConstantsIso` and the compatibility of the ported
  `constantSheafIsoPullback` with composition and the identity (`pullbackConstantsIso_comp_hom`,
  `pullbackConstantsIso_hom_of_eq_id`);
* `manifoldSingularEquiv X n : RⁿΓ(X, ℚ_X) ≃+ Hⁿ(X; ℚ)`: the inverse of κ (natcomp N0b) on a σ-compact Hausdorff space
  with an atlas modelled on a finite-dimensional real normed space, with `manifoldSingularEquiv_symm_apply` (its inverse
  is κ) and `manifoldSingularEquiv_derivedCohomologyMap` (natural in continuous maps, natcomp N2);
* `FibreDeckComparison` and its body `fibreDeckComparison` (N2 at `d.hom`), and the
  transport at the constants commuting with self-maps (`rightDerivedSectionsIsoOfHomeo_constants_deck`).

No `Sheaf.H` and no per-space choice: the only choices are the structural ones of the ported constructions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HodgeLean.Foundations.Program
open AlgebraicTopology.Singular
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open HodgeLean.Topology.RationalSheafDerivedComparison

namespace HodgeLean.Foundations.Library.SheafLocalSystem.DerivedChartMoveEmpty

/-! ### C18's inverse image of the constants, along a composite and along the identity -/

/-- C18's `f⁻¹ℚ_Y ≅ ℚ_X` along a self-map equal to the identity is the transport along that equality followed by
the ported `(𝟙)⁻¹ ≅ 𝟭`.
Source: F1 `TopCat.SheafCohomology.constantSheafIsoPullback_id_inv`; `SheafSingular.pullbackConstantsIso_eq`. -/
theorem pullbackConstantsIso_hom_of_eq_id {Z : TopCat.{0}} (k : Z ⟶ Z) (hk : k = 𝟙 Z) (A : AddCommGrpCat.{0}) :
    (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso k A).hom =
      eqToHom (congrArg (fun k' ↦ (sheafPullback k').obj
          ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj A)) hk) ≫
        (TopCat.SheafCohomology.pullbackIdIso Z).hom.app
          ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj A) := by
  subst hk
  rw [SheafSingular.pullbackConstantsIso_eq, eqToHom_refl, Category.id_comp]
  exact ((Iso.inv_comp_eq ((TopCat.SheafCohomology.pullbackIdIso Z).app _)).1
    (TopCat.SheafCohomology.constantSheafIsoPullback_id_inv A)).trans (Category.comp_id _)

/-- C18's inverse image of the constants along a composite `g ≫ f`, through the ported `(g ≫ f)⁻¹ ≅ g⁻¹ ∘ f⁻¹`.
Source: F1 `TopCat.SheafCohomology.constantSheafIsoPullback_comp_inv`; `SheafSingular.pullbackConstantsIso_eq`. -/
theorem pullbackConstantsIso_comp_hom {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Z ⟶ X) (A : AddCommGrpCat.{0}) :
    (TopCat.SheafCohomology.pullbackCompIso f g).inv.app
        ((constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).obj A) ≫
      (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso (g ≫ f) A).hom =
    (sheafPullback g).map (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso f A).hom ≫
      (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso g A).hom := by
  rw [SheafSingular.pullbackConstantsIso_eq, SheafSingular.pullbackConstantsIso_eq,
    SheafSingular.pullbackConstantsIso_eq]
  exact TopCat.SheafCohomology.constantSheafIsoPullback_comp_inv f g A

/-- The transport along an equality of self-maps with the identity, followed by `(𝟙)⁻¹ ≅ 𝟭`, is natural in the sheaf.
Source: Mathlib `CategoryTheory.NatTrans.naturality`, `CategoryTheory.eqToHom_refl`. -/
theorem eqToHom_pullbackIdIso_naturality {Z : TopCat.{0}} (k : Z ⟶ Z) (hk : k = 𝟙 Z)
    {G G' : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}} (φ : G ⟶ G') :
    eqToHom (congrArg (fun k' ↦ (sheafPullback k').obj G) hk) ≫
        (TopCat.SheafCohomology.pullbackIdIso Z).hom.app G ≫ φ =
      (sheafPullback k).map φ ≫ eqToHom (congrArg (fun k' ↦ (sheafPullback k').obj G') hk) ≫
        (TopCat.SheafCohomology.pullbackIdIso Z).hom.app G' := by
  subst hk
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]
  exact ((TopCat.SheafCohomology.pullbackIdIso Z).hom.naturality φ).symm

/-! ### The coefficient hypothesis of the chart move at an empty-divisor product chart -/

/-- **The coefficient hypothesis of the chart move, generic form.** For a homeomorphism `e : T ≅ Z`, sheaves `K` on
`T` and `J` on `Z`, an isomorphism `fm : e^*J ⟶ K` and identifications `γ : K ≅ ℚ_T`, `β : J ≅ ℚ_Z` compatible with
`fm` (`hkey`), the isomorphism `e⁻¹^*K ≅ J` read off `fm` (the shape of fpbc2's `modelPullbackIso`) followed by `β` is
`e⁻¹^*(γ)` followed by C18's `e⁻¹^*ℚ_T ≅ ℚ_Z`.
Source: `pullbackConstantsIso_comp_hom`, `pullbackConstantsIso_hom_of_eq_id`, `eqToHom_pullbackIdIso_naturality`;
Mathlib `CategoryTheory.cancel_epi`, `CategoryTheory.NatTrans.naturality`. -/
theorem pullbackInvIso_trans_of_fiberMor {T Z : TopCat.{0}} (e : T ≅ Z)
    (K : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
    (J : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0})
    (fm : (sheafPullback e.hom).obj J ⟶ K) [IsIso fm]
    (γ : K ≅ HodgeLean.Topology.RationalSheafComparison.constants T)
    (β : J ≅ HodgeLean.Topology.RationalSheafComparison.constants Z)
    (hkey : fm ≫ γ.hom = (sheafPullback e.hom).map β.hom ≫
      (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.hom (AddCommGrpCat.of ℚ)).hom) :
    ((sheafPullback e.inv).mapIso (asIso fm).symm ≪≫
        ((TopCat.SheafCohomology.pullbackCompIso e.hom e.inv).app J).symm ≪≫
        eqToIso (congrArg (fun k ↦ (sheafPullback k).obj J) e.inv_hom_id) ≪≫
        (TopCat.SheafCohomology.pullbackIdIso Z).app J) ≪≫ β =
      (sheafPullback e.inv).mapIso γ ≪≫
        HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.inv (AddCommGrpCat.of ℚ) := by
  have hcomp := pullbackConstantsIso_comp_hom e.hom e.inv (AddCommGrpCat.of ℚ)
  rw [pullbackConstantsIso_hom_of_eq_id _ e.inv_hom_id] at hcomp
  ext1
  refine (cancel_epi ((sheafPullback e.inv).map fm)).1 ?_
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_inv, Iso.app_inv, eqToIso.hom, Iso.app_hom,
    Category.assoc]
  rw [← Functor.map_comp_assoc, IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    ← Functor.map_comp_assoc, hkey, Functor.map_comp_assoc, eqToHom_pullbackIdIso_naturality _ e.inv_hom_id,
    ← Category.assoc ((TopCat.SheafCohomology.pullbackCompIso e.hom e.inv).inv.app J),
    ← (TopCat.SheafCohomology.pullbackCompIso e.hom e.inv).inv.naturality, Category.assoc, hcomp]
  rfl

section EmptyChart

variable {X S Z : Type} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace Z]
  [LocallyPathConnectedSpace S] [CompactSpace Z] [T2Space Z] [LocallyPathConnectedSpace Z]
  [LocallyPathConnectedSpace X] {π : C(X, S)} {s : S}

/-- **The coefficient hypothesis `hβ` of the derived chart move, at an empty-divisor product chart.** For the chart of
an empty-divisor product chart re-centred at `x`, with fibre coordinate `e : π⁻¹(x) ≅ Z`, fpbc2's
`modelPullbackIso : e⁻¹^*(ι⁻¹(j_*ℚ)) ≅ j_*ℚ_Z` followed by `j_*ℚ_Z ≅ ℚ_Z` is `e⁻¹^*(ι⁻¹(j_*ℚ) ≅ ℚ)` followed by C18's
`e⁻¹^*ℚ ≅ ℚ_Z`.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (the trivialization identifies
the fibres; as cited in C11); g4a2's `ParabolicFibreBaseChangeEmpty.fiberMor_comp_fibreConstantsIso`;
`pullbackInvIso_trans_of_fiberMor`. -/
theorem modelPullbackIso_trans_emptyConstantsIso (P : EmptyDivisor.LocalProduct π s Z) (x : S)
    (hx : x ∈ P.toParabolicChart.V) :
    ParabolicFibreDerived.ParabolicChartDerived.modelPullbackIso (P.toParabolicChart.recenter x hx) ≪≫
        ParabolicFibreBaseChangeEmpty.emptyConstantsIso Z =
      (sheafPullback (P.toParabolicChart.recenter x hx).fiberIso.inv).mapIso
          (ParabolicFibreBaseChangeEmpty.fibreConstantsIso π x) ≪≫
        HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso
          (P.toParabolicChart.recenter x hx).fiberIso.inv (AddCommGrpCat.of ℚ) :=
  pullbackInvIso_trans_of_fiberMor (P.toParabolicChart.recenter x hx).fiberIso _ _
    (P.toParabolicChart.recenter x hx).fiberMor (ParabolicFibreBaseChangeEmpty.fibreConstantsIso π x)
    (ParabolicFibreBaseChangeEmpty.emptyConstantsIso Z)
    (ParabolicFibreBaseChangeEmpty.fiberMor_comp_fibreConstantsIso P x hx)

end EmptyChart

/-! ### κ on manifolds -/

section Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **κ inverted on a manifold**: `RⁿΓ(X, ℚ_X) ≃+ Hⁿ(X; ℚ)` on a σ-compact Hausdorff space with an atlas modelled on a
finite-dimensional real normed space (charts give local contractibility, metrizability gives paracompact opens).
Source: Bredon, Sheaf Theory, second edition (1997), §III.1, Theorem 1.1, citation not checked against the text;
natcomp N0b `RationalSheafDerivedComparison.singularToRightDerived_bijective`;
`SheafSingular.exists_contractibleOpen_le_of_chartedSpace`, `SheafSingular.paracompactSpace_opens_of_chartedSpace`. -/
def manifoldSingularEquiv (X : TopCat.{0}) [ChartedSpace E X] [SigmaCompactSpace X] [T2Space X] (n : ℕ) :
    ToType (((Stacks.Topology.sectionsFunctor X).rightDerived n).obj
      (HodgeLean.Topology.RationalSheafComparison.constants X)) ≃+ Cohomology ℚ X n :=
  haveI : ∀ U : Opens X, ParacompactSpace U :=
    fun U ↦ SheafSingular.paracompactSpace_opens_of_chartedSpace (E := E) U
  rightDerivedSingularEquiv singularToRightDerived_bijective X
    (SheafSingular.exists_contractibleOpen_le_of_chartedSpace (E := E)) n

/-- The inverse of `manifoldSingularEquiv` is κ (definitional).
Source: definition of `manifoldSingularEquiv`; Mathlib `AddEquiv.symm_symm`, `AddEquiv.ofBijective_apply`. -/
theorem manifoldSingularEquiv_symm_apply (X : TopCat.{0}) [ChartedSpace E X]
    [SigmaCompactSpace X] [T2Space X] (n : ℕ) (v : Cohomology ℚ X n) :
    (manifoldSingularEquiv (E := E) X n).symm v =
      singularToRightDerived X (SheafSingular.exists_contractibleOpen_le_of_chartedSpace (E := E)) n v :=
  rfl

/-- `manifoldSingularEquiv` inverts κ.
Source: `manifoldSingularEquiv_symm_apply`; Mathlib `AddEquiv.apply_symm_apply`. -/
theorem manifoldSingularEquiv_singularToRightDerived (X : TopCat.{0}) [ChartedSpace E X] [SigmaCompactSpace X]
    [T2Space X] (n : ℕ) (v : Cohomology ℚ X n) :
    manifoldSingularEquiv (E := E) X n
        (singularToRightDerived X (SheafSingular.exists_contractibleOpen_le_of_chartedSpace (E := E)) n v) = v :=
  (manifoldSingularEquiv (E := E) X n).apply_symm_apply v

/-- **`manifoldSingularEquiv` is natural in continuous maps**: it carries the ported pullback map
`derivedCohomologyMap f (constantsFMap f)` on right derived global sections to singular pullback along `f`.
Source: natcomp N2 `RationalSheafDerivedComparison.singularToRightDerived_naturality`;
`manifoldSingularEquiv_singularToRightDerived`. -/
theorem manifoldSingularEquiv_derivedCohomologyMap {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {X Y : TopCat.{0}} [ChartedSpace E X] [SigmaCompactSpace X] [T2Space X]
    [ChartedSpace E' Y] [SigmaCompactSpace Y] [T2Space Y] (f : X ⟶ Y) (n : ℕ)
    (w : ToType (((Stacks.Topology.sectionsFunctor Y).rightDerived n).obj
      (HodgeLean.Topology.RationalSheafComparison.constants Y))) :
    manifoldSingularEquiv (E := E) X n
        (Stacks.Cohomology.SpectralLimit.derivedCohomologyMap f (constantsFMap f) ⊤ ⊤ le_top n w) =
      cohomologyMap ℚ n f (manifoldSingularEquiv (E := E') Y n w) := by
  have hw : w = singularToRightDerived Y (SheafSingular.exists_contractibleOpen_le_of_chartedSpace (E := E')) n
      (manifoldSingularEquiv (E := E') Y n w) :=
    ((manifoldSingularEquiv (E := E') Y n).symm_apply_apply w).symm
  rw [hw, singularToRightDerived_naturality X Y (SheafSingular.exists_contractibleOpen_le_of_chartedSpace (E := E))
      (SheafSingular.exists_contractibleOpen_le_of_chartedSpace (E := E')) f n,
    manifoldSingularEquiv_singularToRightDerived, manifoldSingularEquiv_singularToRightDerived]

end Manifold

/-! ### G3b-1b′: the deck form -/

/-- **G3b-1b′**: κ intertwines the ported pullback map along a homeomorphism `d` of a locally contractible space
with singular pullback along `d`. Source: Bredon, Sheaf Theory, second edition (1997), §III.1 (naturality of the
singular comparison), citation not checked against the text. -/
def FibreDeckComparison : Prop :=
  ∀ (T : TopCat.{0}) (hT : LocContr T) (d : T ≅ T) (v : Cohomology ℚ T 1),
    Stacks.Cohomology.SpectralLimit.derivedCohomologyMap d.hom (constantsFMap d.hom) ⊤ ⊤ le_top 1
        (singularToRightDerived T hT 1 v) =
      singularToRightDerived T hT 1 (cohomologyMap ℚ 1 d.hom v)

/-- **G3b-1b′ holds**: natcomp N2 at `f := d.hom`.
Source: `RationalSheafDerivedComparison.singularToRightDerived_naturality` (natcomp N2). -/
theorem fibreDeckComparison : FibreDeckComparison :=
  fun T hT d v ↦ singularToRightDerived_naturality T T hT hT d.hom 1 v

/-- **The transport at the constants commutes with self-maps.** Along `e : T ≅ C`, with self-maps `dT` of `T` and
`dC` of `C` such that `dC ≫ e⁻¹ = e⁻¹ ≫ dT`, the derived transport at C18's `pullbackConstantsIso e.inv` carries the
pullback map along `dT` to the pullback map along `dC`.
Source: `SingularDerivedTransport.rightDerivedSectionsIsoOfHomeo_constants_hom` (natcomp N4's constants form);
`DerivedChartMove.derivedCohomologyMap_constantsFMap_comp`. -/
theorem rightDerivedSectionsIsoOfHomeo_constants_deck {T C : TopCat.{0}} (e : T ≅ C) (dT : T ⟶ T) (dC : C ⟶ C)
    (h : dC ≫ e.inv = e.inv ≫ dT) (q : ℕ) :
    Stacks.Cohomology.SpectralLimit.derivedCohomologyMap dT (constantsFMap dT) ⊤ ⊤ le_top q ≫
        (ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e
          (HodgeLean.Topology.RationalSheafComparison.constants T)
          (HodgeLean.Topology.RationalSheafComparison.constants C)
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.inv (AddCommGrpCat.of ℚ)) q).hom =
      (ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e
          (HodgeLean.Topology.RationalSheafComparison.constants T)
          (HodgeLean.Topology.RationalSheafComparison.constants C)
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.inv (AddCommGrpCat.of ℚ)) q).hom ≫
        Stacks.Cohomology.SpectralLimit.derivedCohomologyMap dC (constantsFMap dC) ⊤ ⊤ le_top q := by
  rw [SingularDerivedTransport.rightDerivedSectionsIsoOfHomeo_constants_hom]
  exact (DerivedChartMove.derivedCohomologyMap_constantsFMap_comp e.inv dT q).symm.trans
    ((DerivedChartMove.derivedCohomologyMap_constantsFMap_congr h.symm q).trans
      (DerivedChartMove.derivedCohomologyMap_constantsFMap_comp dC e.inv q))

/-- **The deck form through the transport and κ⁻¹.** Along `e : T ≅ C` onto a manifold `C`, with self-maps `dT` of `T`
and `dC` of `C` such that `dC ≫ e⁻¹ = e⁻¹ ≫ dT`, the transport at the constants followed by κ⁻¹ carries the pullback map
along `dT` to singular pullback along `dC`.
Source: `rightDerivedSectionsIsoOfHomeo_constants_deck`, `manifoldSingularEquiv_derivedCohomologyMap` (natcomp N2). -/
theorem manifoldSingularEquiv_transport_deck {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T C : TopCat.{0}} [ChartedSpace E C] [SigmaCompactSpace C] [T2Space C] (e : T ≅ C)
    (dT : T ⟶ T) (dC : C ⟶ C) (h : dC ≫ e.inv = e.inv ≫ dT)
    (w : ToType (((Stacks.Topology.sectionsFunctor T).rightDerived 1).obj
      (HodgeLean.Topology.RationalSheafComparison.constants T))) :
    manifoldSingularEquiv (E := E) C 1
        ((ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e
          (HodgeLean.Topology.RationalSheafComparison.constants T)
          (HodgeLean.Topology.RationalSheafComparison.constants C)
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.inv (AddCommGrpCat.of ℚ)) 1).hom
          (Stacks.Cohomology.SpectralLimit.derivedCohomologyMap dT (constantsFMap dT) ⊤ ⊤ le_top 1 w)) =
      cohomologyMap ℚ 1 dC (manifoldSingularEquiv (E := E) C 1
        ((ParabolicFibreDerived.rightDerivedSectionsIsoOfHomeo e
          (HodgeLean.Topology.RationalSheafComparison.constants T)
          (HodgeLean.Topology.RationalSheafComparison.constants C)
          (HodgeLean.Topology.RationalSheafComparison.pullbackConstantsIso e.inv (AddCommGrpCat.of ℚ)) 1).hom w)) :=
  (congrArg (manifoldSingularEquiv (E := E) C 1)
      (ConcreteCategory.congr_hom (rightDerivedSectionsIsoOfHomeo_constants_deck e dT dC h 1) w)).trans
    (manifoldSingularEquiv_derivedCohomologyMap (E := E) (E' := E) dC 1 _)

end HodgeLean.Foundations.Library.SheafLocalSystem.DerivedChartMoveEmpty

end
