module

public import HodgeLean.Foundations.Program.G34Native.LemGm.StalkSingularNatural
public import HodgeLean.Foundations.Library.SheafLocalSystem.TubePullback
public import HodgeLean.Foundations.Library.Families.CompactChartContinuationChartMove
public import HodgeLean.Foundations.Program.G34Native.PrymCohomologyDefs

@[expose] public section

/-!
# G4b′: flatness of the choice-free stalk comparison at the actual family

PAPER: weil-qsqrt3-v1.5.tex, §8.1, Lemma `lem:gm`, l.466-473 (`R¹a_*K` is a local system on `B` whose stalk at `b`
is `H¹(C_b; K)`; its transport is the topological transport of the fibres). The derived chart move, κ's naturality
at the chart homeomorphisms and the first chart statement; the statement `actualStalkSingular_flat`, read with
`actualStalkSingularNatural`; `actualStalkSingularNatural`, `actualStalkSingularNatural_chartFiberEquivDerived`;
`TubePullback.locallyConstantOnChartsDerived`.

For `b` in the base, `C_b = (centreCover b).C`, `𝓡 = R¹π̄_*(p_*ℚ)` with its deck `ℚ[G]`-structure and a choice of
chart walks `walks`:

* `StalkSingularFlat.chartCompact a`: the trivialization `a⁻¹(V_a) ≃ₜ V_a × C_a` of the hinge's product chart at
  `a`, as a chart of main's compact chart walks; `StalkSingularFlat.actualProducts`, the open product charts of the
  actual family built from it;
* `StalkSingularFlat.geoCohomology_transport_chart`: along a path inside `V_a`, transport in `geoCohomology` carries
  the pullback of a class of `H¹(C_a; ℚ)` along the fibre coordinate at the start to its pullback along the fibre
  coordinate at the end (G4a's first statement, read through the fibre homeomorphisms and the dual-homology mark);
* `StalkSingularFlat.stalkR1Equiv_germ`, `StalkSingularFlat.stalk_iso_germ`: G3's stalk step and a rational form's
  stalk map on germs;
* **`actualStalkSingularNatural_flat` (G4b′)**: for every section `s` of `𝓡` over an open `U`, the family
  `x ↦ actualStalkSingularNatural x (s_x)` is a flat section of `geoCohomology` over `U`.

The proof takes any rational form `H` of `R¹a_*(j_*ℚ)` (one exists by C11; `H` does not enter the statement), moves
`s` to a section `σ` of `H` near a point `x₀` (`underlyingIso`, `H.iso`), and writes G3′ at `x` near `x₀` as the
pullback along the fibre coordinate `C_x ≅ C_{x₀}` of the model value `chartFiberEquivDerived … x₀ x (σ_x)`
(G3′'s chart form and chart independence); that value is locally constant (F-PBC-3) and the pullbacks are carried by
transport (G4a). No definition of this file uses choice.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.SheafLocalSystem
open HodgeLean.Foundations.Library.HigherDirectImage
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.LemGm

open MarkedCompactTotal (printedCommonWindowFamily)

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "F" => printedCommonWindowFamily actualCover actualMonodromy

set_option quotPrecheck false in
local notation "𝓡" => ((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup))
  actualBaseProjHom).rightDerived 1).obj (actualDeckStructure ℚ).sheaf

attribute [local instance] CompactParabolicFamily.curve_locallyPathConnectedSpace
attribute [local instance] StalkSingularChart.base_locallyPathConnectedSpace

namespace StalkSingularFlat

/-- **The compact product chart of the actual family at `a`**: over the neighbourhood `V_a` of the hinge's chart at
`a`, the trivialization `a⁻¹(V_a) ≃ₜ V_a × C_a` of the product chart `actualLocalProduct a`, as a chart of main's
compact chart walks.
Source: `EmptyDivisor.LocalProduct.homeomorph` of `actualLocalProduct a`; Hatcher, *Algebraic Topology* (2002), §4.2
(local trivializations of a fibre bundle; citation not checked against the text). -/
def chartCompact (a : boundary_punctured 17) :
    CompactFamilyChart (F).projection ((actualCompactFamily.chart a).V : Set (boundary_punctured 17))
      (MarkedFullBaseGlobalSheet.centreCover a).C where
  trivialization := (actualLocalProduct a).homeomorph
  overBase _ := rfl

/-- **Open product charts of the actual family**: every point `b` of the base has the open product chart
`chartCompact b` over `V_b`.
Source: `chartCompact`; C11's `ParabolicChart.mem`. -/
theorem actualProducts : HasOpenProducts (F).projection := fun b ↦
  ⟨((actualCompactFamily.chart b).V : Set (boundary_punctured 17)), (MarkedFullBaseGlobalSheet.centreCover b).C,
    inferInstance, inferInstance, (actualCompactFamily.chart b).V.isOpen, (actualCompactFamily.chart b).mem,
    ⟨chartCompact b⟩⟩

/-- The fibre coordinate of `chartCompact a` at `y ∈ V_a`, after the fibre homeomorphism `(F).fibre y`, is g4a2's
fibre coordinate `actualChartCoordinateIso a y hy`.
Source: `CompactFamilyChart.fibreCoordinate`, `actualChartCoordinateIso_hom_apply` (definitions). -/
theorem ofHom_fibreCoordinate (a y : boundary_punctured 17) (hy : y ∈ (actualCompactFamily.chart a).V) :
    TopCat.ofHom ⟨((F).fibre y).trans ((chartCompact a).fibreCoordinate ⟨y, hy⟩),
        (((F).fibre y).trans ((chartCompact a).fibreCoordinate ⟨y, hy⟩)).continuous⟩ =
      (actualChartCoordinateIso a y hy).hom :=
  ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- A path of the base inside `V_a`, as a path of the subtype `V_a`.
Source: Mathlib `Continuous.subtype_mk`. -/
def pathIn (a : boundary_punctured 17) {y z : boundary_punctured 17} (γ : Path y z)
    (hγ : ∀ t, γ t ∈ (actualCompactFamily.chart a).V) (hy : y ∈ (actualCompactFamily.chart a).V)
    (hz : z ∈ (actualCompactFamily.chart a).V) :
    Path (⟨y, hy⟩ : ((actualCompactFamily.chart a).V : Set (boundary_punctured 17))) ⟨z, hz⟩ where
  toFun t := ⟨γ t, hγ t⟩
  continuous_toFun := γ.continuous.subtype_mk _
  source' := Subtype.ext γ.source
  target' := Subtype.ext γ.target

/-- `pathIn` followed by the inclusion of `V_a` is the original path.
Source: `pathIn` (definition); Mathlib `Path.ext`. -/
theorem pathIn_map (a : boundary_punctured 17) {y z : boundary_punctured 17} (γ : Path y z)
    (hγ : ∀ t, γ t ∈ (actualCompactFamily.chart a).V) (hy : y ∈ (actualCompactFamily.chart a).V)
    (hz : z ∈ (actualCompactFamily.chart a).V) :
    (pathIn a γ hγ hy hz).map (f := Subtype.val) continuous_subtype_val = γ :=
  Path.ext rfl

/-- **The compact move inside one chart, on integral `H₁`** (G4a's first statement read through the fibre
homeomorphisms): for a path `γ` from `y` to `z` inside `V_a`, the integral `H₁` map of the fibre coordinate at `z` is
that of the inverse of main's compact move along `γ` followed by that of the fibre coordinate at `y`.
Source: `CompactChartContinuation.fibreMove_selectedWalk_h1_eq_chart` (unit G4a, first statement);
`b6m_H1Equiv_trans_aux`, `b6m_H1Equiv_symm_aux`. -/
theorem h1_compactMove_symm (walks : HasWalks (compactDeck (F))) (a : boundary_punctured 17)
    {y z : boundary_punctured 17} (hy : y ∈ (actualCompactFamily.chart a).V)
    (hz : z ∈ (actualCompactFamily.chart a).V) (γ : Path y z) (hγ : ∀ t, γ t ∈ (actualCompactFamily.chart a).V)
    (w : b6m_H1 (MarkedFullBaseGlobalSheet.centreCover z).C) :
    b6m_H1Equiv (((F).fibre z).trans ((chartCompact a).fibreCoordinate ⟨z, hz⟩)) w =
      b6m_H1Equiv (((F).fibre y).trans ((chartCompact a).fibreCoordinate ⟨y, hy⟩))
        (b6m_H1Equiv (compactMove (F) walks (Path.Homotopic.Quotient.mk γ)).symm w) := by
  have hG4a : b6m_H1Equiv (fibreMove (selectedWalk walks (Path.Homotopic.Quotient.mk γ))) =
      (chartCompact a).geometricH1Transport ⟨y, hy⟩ ⟨z, hz⟩ := by
    have h := fibreMove_selectedWalk_h1_eq_chart actualProducts walks (chartCompact a) (pathIn a γ hγ hy hz)
    rwa [pathIn_map] at h
  have hM : (b6m_H1Equiv (fibreMove (selectedWalk walks (Path.Homotopic.Quotient.mk γ)))).symm =
      ((b6m_H1Equiv ((chartCompact a).fibreCoordinate ⟨y, hy⟩)).trans
        (b6m_H1Equiv ((chartCompact a).fibreCoordinate ⟨z, hz⟩)).symm).symm :=
    congrArg LinearEquiv.symm hG4a
  have hmove : b6m_H1Equiv (compactMove (F) walks (Path.Homotopic.Quotient.mk γ)) =
      ((b6m_H1Equiv ((F).fibre y)).trans
        (b6m_H1Equiv (fibreMove (selectedWalk walks (Path.Homotopic.Quotient.mk γ))))).trans
          (b6m_H1Equiv ((F).fibre z).symm) := by
    rw [b6m_H1Equiv_trans_aux, b6m_H1Equiv_trans_aux]
    rfl
  rw [← b6m_H1Equiv_symm_aux, hmove, ← b6m_H1Equiv_symm_aux ((F).fibre z), ← b6m_H1Equiv_trans_aux,
    ← b6m_H1Equiv_trans_aux]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    LinearEquiv.apply_symm_apply, hM]

/-- **Transport of `geoCohomology` inside one chart.** For a path `γ` from `y` to `z` inside `V_a` and a class `m` of
`H¹(C_a; ℚ)`, transport in `geoCohomology` along `γ` carries the singular pullback of `m` along the fibre coordinate
`C_y ≅ C_a` to its pullback along the fibre coordinate `C_z ≅ C_a`.
Source: `PrymCohomology.geoCohomology`, `cohomologyContinuation` (transport is the pullback along the inverse
compact move); `CohomologyContinuation.pullback_comp` (through the dual-homology mark); `h1_compactMove_symm`
(unit G4a, first statement). -/
theorem geoCohomology_transport_chart (walks : HasWalks (compactDeck (F))) (a : boundary_punctured 17)
    {y z : boundary_punctured 17} (hy : y ∈ (actualCompactFamily.chart a).V)
    (hz : z ∈ (actualCompactFamily.chart a).V) (γ : Path y z) (hγ : ∀ t, γ t ∈ (actualCompactFamily.chart a).V)
    (m : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (MarkedFullBaseGlobalSheet.centreCover a).C) 1) :
    (PrymCohomology.geoCohomology actualCover actualMonodromy walks).transport (Path.Homotopic.Quotient.mk γ)
        (AlgebraicTopology.Singular.cohomologyMap ℚ 1 (actualChartCoordinateIso a y hy).hom m) =
      AlgebraicTopology.Singular.cohomologyMap ℚ 1 (actualChartCoordinateIso a z hz).hom m := by
  have h := CohomologyContinuation.pullback_comp
    (X := TopCat.of (MarkedFullBaseGlobalSheet.centreCover z).C)
    (Y := TopCat.of (MarkedFullBaseGlobalSheet.centreCover y).C)
    (Z := TopCat.of (MarkedFullBaseGlobalSheet.centreCover a).C)
    (compactMove (F) walks (Path.Homotopic.Quotient.mk γ)).symm
    (((F).fibre y).trans ((chartCompact a).fibreCoordinate ⟨y, hy⟩))
    (((F).fibre z).trans ((chartCompact a).fibreCoordinate ⟨z, hz⟩))
    (h1_compactMove_symm walks a hy hz γ hγ) m
  refine Eq.trans ?_ (h.symm.trans (congrArg (fun k ↦ AlgebraicTopology.Singular.cohomologyMap ℚ 1 k m)
    (ofHom_fibreCoordinate a z hz)))
  exact congrArg (fun k ↦ AlgebraicTopology.Singular.cohomologyMap ℚ 1
    (TopCat.ofHom ⟨(compactMove (F) walks (Path.Homotopic.Quotient.mk γ)).symm,
      (compactMove (F) walks (Path.Homotopic.Quotient.mk γ)).symm.continuous⟩)
    (AlgebraicTopology.Singular.cohomologyMap ℚ 1 k m)) (ofHom_fibreCoordinate a y hy).symm

/-- The isomorphism of abelian sheaves behind G3's stalk step: the underlying abelian sheaf of `𝓡` is `R¹a_*(j_*ℚ)`
of the hinge (`isotypicHomSheafSelfIso`, then unit G2a's `actualCompactR1Iso`).
Source: `StalkSingular.stalkR1Equiv` (its sheaf-level step); `isotypicHomSheafSelfIso`, `actualCompactR1Iso`. -/
def underlyingIso :
    (sheafCompose _ (forget₂ (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup)) AddCommGrpCat.{0})).obj (𝓡) ≅
      parabolicHigherDirectImage actualCompactFamily 1 :=
  (isotypicHomSheafSelfIso (MonoidAlgebra ℚ PrintedReflectionGroup) _ (𝓡)).symm ≪≫ actualCompactR1Iso.symm

/-- **G3's stalk step on germs**: `stalkR1Equiv` sends the germ of a section `s` of `𝓡` to the germ of its image under
`underlyingIso`.
Source: `CompactParabolicBridge.stalkForget₂AddEquiv_germ`; Mathlib `TopCat.Presheaf.stalkFunctor_map_germ_apply`. -/
theorem stalkR1Equiv_germ (b : boundary_punctured 17) (U : Opens (boundary_punctured 17)) (hb : b ∈ U)
    (s : ToType ((𝓡).presheaf.obj (op U))) :
    StalkSingular.stalkR1Equiv b ((𝓡).presheaf.germ U b hb s) =
      TopCat.Presheaf.germ (parabolicHigherDirectImage actualCompactFamily 1).obj U b hb
        (underlyingIso.hom.hom.app (op U) s) :=
  (congrArg (((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) b).mapIso
      underlyingIso).addCommGroupIsoToAddEquiv) (CompactParabolicBridge.stalkForget₂AddEquiv_germ (𝓡) U b hb s)).trans
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U b hb underlyingIso.hom.hom _)

/-- **A rational form's stalk map on germs**: for a rational form `H` of `R¹a_*(j_*ℚ)` and a section `t` of
`R¹a_*(j_*ℚ)`, the stalk map of `H.iso` sends the germ of `H.iso⁻¹ t` to the germ of `t`.
Source: `UniquelyDivisibleSheaf.stalk_forget₂_addEquiv_germ`; Mathlib `TopCat.Presheaf.stalkFunctor_map_germ_apply`,
`Iso.inv_hom_id`. -/
theorem stalk_iso_germ (H : LocallyConstantHigherDirectImage actualCompactFamily 1) (b : boundary_punctured 17)
    (U : Opens (boundary_punctured 17)) (hb : b ∈ U)
    (t : ToType ((parabolicHigherDirectImage actualCompactFamily 1).obj.obj (op U))) :
    ((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) b).mapIso
        H.iso).addCommGroupIsoToAddEquiv
        (ParabolicLocalSystemProofs.stalk_forget₂_addEquiv H.sheaf b
          (H.sheaf.presheaf.germ U b hb (H.iso.inv.hom.app (op U) t))) =
      TopCat.Presheaf.germ (parabolicHigherDirectImage actualCompactFamily 1).obj U b hb t := by
  show (Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) b).map H.iso.hom
      (ParabolicLocalSystemProofs.stalk_forget₂_addEquiv H.sheaf b
        (H.sheaf.presheaf.germ U b hb (H.iso.inv.hom.app (op U) t))) = _
  rw [UniquelyDivisibleSheaf.stalk_forget₂_addEquiv_germ]
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply U b hb H.iso.hom.hom _).trans ?_
  exact congrArg (fun t' ↦ TopCat.Presheaf.germ (parabolicHigherDirectImage actualCompactFamily 1).obj U b hb t')
    (congrArg (fun φ : parabolicHigherDirectImage actualCompactFamily 1 ⟶
        parabolicHigherDirectImage actualCompactFamily 1 ↦ φ.hom.app (op U) t) H.iso.inv_hom_id)

set_option maxRecDepth 8000 in
/-- **G4b′ for a given rational form.** For a rational form `H` of `R¹a_*(j_*ℚ)` at the hinge, every choice of chart
walks, every open `U` and every section `s` of `𝓡` over `U`, the family `x ↦ actualStalkSingularNatural x (s_x)` is a
flat section of `geoCohomology` over `U`. Near `x₀ ∈ U`, `s` is moved to a section `σ` of `H` over
`W = U ∩ V_{x₀}`; G3′ at `y ∈ W` is the pullback along the fibre coordinate `C_y ≅ C_{x₀}` of the model value of
`σ_y`, which is locally constant (F-PBC-3), and transport carries these pullbacks to each other (G4a).
Source: `TubePullback.locallyConstantOnChartsDerived` (F-PBC-3), `actualStalkSingularNatural_chartFiberEquivDerived`
(G3′ in chart form), `geoCohomology_transport_chart` (G4a, first statement), `stalkR1Equiv_germ`, `stalk_iso_germ`. -/
theorem flat_of_rationalForm (H : LocallyConstantHigherDirectImage actualCompactFamily 1)
    (walks : HasWalks (compactDeck (F))) (U : Opens (boundary_punctured 17)) (s : ToType ((𝓡).presheaf.obj (op U))) :
    (PrymCohomology.geoCohomology actualCover actualMonodromy walks).IsFlatSection U
      (fun x ↦ actualStalkSingularNatural x ((𝓡).presheaf.germ U x x.2 s)) := by
  intro x₀
  let a : boundary_punctured 17 := x₀
  let W : Opens (boundary_punctured 17) := U ⊓ (actualCompactFamily.chart a).V
  have hWU : W ≤ U := inf_le_left
  have hWV : (W : Set (boundary_punctured 17)) ⊆ ((actualCompactFamily.chart a).V : Set (boundary_punctured 17)) :=
    fun _ h ↦ h.2
  let s' : ToType ((𝓡).presheaf.obj (op W)) := (𝓡).presheaf.map (homOfLE hWU).op s
  let σ : ToType (H.sheaf.presheaf.obj (op W)) :=
    H.iso.inv.hom.app (op W) (underlyingIso.hom.hom.app (op W) s')
  let f : W → ToType (((Stacks.Topology.sectionsFunctor (TopCat.of (actualCompactFamily.chart a).Z)).rightDerived 1).obj
      (complementPushforward (actualCompactFamily.chart a).DZ (actualCompactFamily.chart a).𝒱Z)) := fun x ↦
    ParabolicFibreDerived.chartFiberEquivDerived actualCompactFamily H a x (hWV x.2) (H.sheaf.presheaf.germ W x x.2 σ)
  have hc : IsLocallyConstant f := TubePullback.locallyConstantOnChartsDerived actualCompactFamily H a W hWV σ
  have hv : ∀ (y : boundary_punctured 17) (hy : y ∈ W),
      StalkSingular.stalkR1Equiv y ((𝓡).presheaf.germ U y (hWU hy) s) =
        ((Stacks.Topology.sheafStalkFunctor (Y := TopCat.of (boundary_punctured 17)) y).mapIso
          H.iso).addCommGroupIsoToAddEquiv
          (ParabolicLocalSystemProofs.stalk_forget₂_addEquiv H.sheaf y (H.sheaf.presheaf.germ W y hy σ)) := by
    intro y hy
    exact (congrArg (StalkSingular.stalkR1Equiv y)
      (TopCat.Presheaf.germ_res_apply (𝓡).presheaf (homOfLE hWU) y hy s).symm).trans
      ((stalkR1Equiv_germ y W hy s').trans
        (stalk_iso_germ H y W hy (underlyingIso.hom.hom.app (op W) s')).symm)
  have hval : ∀ (y : boundary_punctured 17) (hy : y ∈ W),
      actualStalkSingularNatural y ((𝓡).presheaf.germ U y (hWU hy) s) =
        AlgebraicTopology.Singular.cohomologyMap ℚ 1 (actualChartCoordinateIso a y (hWV hy)).hom
          (actualChartModelSingularNatural a (f ⟨y, hy⟩)) := fun y hy ↦
    actualStalkSingularNatural_chartFiberEquivDerived H a y (hWV hy) _ _ (hv y hy)
  refine ⟨W, hWU, ⟨x₀.2, (actualCompactFamily.chart a).mem⟩, fun y z hy hz γ hγ ↦ ?_⟩
  have hconst : f ⟨y, hy⟩ = f ⟨z, hz⟩ := by
    have h01 := (hc.comp_continuous (f := fun t : unitInterval ↦ (⟨γ t, hγ t⟩ : W))
      (γ.continuous.subtype_mk hγ)).apply_eq_of_preconnectedSpace 0 1
    exact (congrArg f (Subtype.ext γ.source : (⟨γ 0, hγ 0⟩ : W) = ⟨y, hy⟩)).symm.trans
      (h01.trans (congrArg f (Subtype.ext γ.target : (⟨γ 1, hγ 1⟩ : W) = ⟨z, hz⟩)))
  refine (congrArg (fun v ↦ (PrymCohomology.geoCohomology actualCover actualMonodromy walks).transport
    (Path.Homotopic.Quotient.mk γ) v) (hval y hy)).trans ?_
  refine (geoCohomology_transport_chart walks a (hWV hy) (hWV hz) γ (fun t ↦ hWV (hγ t)) _).trans ?_
  refine Eq.trans ?_ (hval z hz).symm
  exact congrArg (fun c ↦ AlgebraicTopology.Singular.cohomologyMap ℚ 1 (actualChartCoordinateIso a z (hWV hz)).hom
    (actualChartModelSingularNatural a c)) hconst

end StalkSingularFlat

/-- **G4b′: flatness of the choice-free stalk comparison.** For every choice of chart walks, every open `U` of the
base and every section `s` of the sheaf of `ℚ[G]`-modules `𝓡 = R¹π̄_*(p_*ℚ)` over `U`, the family of G3′ values
`x ↦ actualStalkSingularNatural x (s_x) ∈ H¹(C_x; ℚ)` is a flat section of `geoCohomology` over `U`.
Source: weil-qsqrt3 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma `lem:gm`, TeX l.466-473 (`R¹a_*K` is the local system
of the fibres `H¹(C_b; K)`; checked against source); Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, proof of
Lemma 2.2, p. 7 (transport inside a chart is the identity of the model fibre; as cited in `ParabolicFibreDerived`);
`StalkSingularFlat.flat_of_rationalForm` at C11's rational form `parabolicRationalForm actualCompactFamily` (the form
enters the proof only; any form gives the statement). -/
theorem actualStalkSingularNatural_flat (walks : HasWalks (compactDeck (F))) (U : Opens (boundary_punctured 17))
    (s : ToType ((𝓡).presheaf.obj (op U))) :
    (PrymCohomology.geoCohomology actualCover actualMonodromy walks).IsFlatSection U
      (fun x ↦ actualStalkSingularNatural x ((𝓡).presheaf.germ U x x.2 s)) :=
  StalkSingularFlat.flat_of_rationalForm (parabolicRationalForm actualCompactFamily) walks U s

end HodgeLean.Foundations.Program.G34Native.LemGm
