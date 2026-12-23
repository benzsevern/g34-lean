module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactCommonWindow
public import HodgeLean.Foundations.Program.G34Native.CommonPrymVariationDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedBaseComparisonDefs
public import HodgeLean.Foundations.Library.Families.CompactChartTransportDefs
public import HodgeLean.Foundations.Library.Families.TentMove

import all HodgeLean.Foundations.Program.G34Native.MarkedCompactCommonWindowProofs
import all HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredChartProofs

/-! Bodies of Unit E3 (Route E): the common-window charts of the printed compact family cover the
centred tent move. The public statements are in `PrintedCommonWindowSphere`. -/

public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library
open HodgeLean.Foundations.Library.Hurwitz HodgeLean.Foundations.Library.Families

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover radius sheetSubgroup powered_positions_separated)
open MarkedFullBaseChart (position)
open MarkedCompactFibreSeam (canonicalPatchParameter)

local notation "B" => boundary_punctured 17

attribute [local instance] b4cov_sphChartedSpace

namespace PrintedCommonWindowSphereProofs

/-- The positions of the branch points depend continuously on the base point.
Source: `MarkedPlumbingAtlasDefs.plumbingPosition_continuous`. -/
theorem position_continuous (j : Fin 20) :
    Continuous (fun b : B ↦ position b j) := by
  have hpower : Continuous (fun b : B ↦ fun k : Fin 17 ↦
      ((markedRootPlumbingRadius : ℂ) * b.val k) ^ markedRootPlumbingExponent k) :=
    continuous_pi fun k ↦
      (continuous_const.mul ((continuous_apply k).comp continuous_subtype_val)).pow _
  exact (MarkedPlumbingAtlasDefs.plumbingPosition_continuous
    j.val (MarkedPlumbingAtlasDefs.plumbingChain j)).comp hpower

/-- The centred tent move at `a`, with displacement read from an arbitrary base point, is jointly
continuous in the base point and the sphere point.
Source: `b65x_lift_continuous` (`BraidBridgesThreeIsotopy.lean:356`), through
`MarkedFullBaseCentredChart.sphere_pushes_continuous`. -/
theorem centredMove_continuous (a : B) :
    Continuous fun p : B × OnePoint ℂ ↦
      OnePoint.map (b65x_round (position a) (fun j ↦ position p.1 j - position a j)
        (radius a)) p.2 := by
  have hv : Continuous (fun b : B ↦ fun j ↦ position b j - position a j) :=
    continuous_pi fun j ↦ (position_continuous j).sub continuous_const
  unfold b65x_round
  exact MarkedFullBaseCentredChart.sphere_pushes_continuous
    (position a) (fun b j ↦ position b j - position a j) hv (radius a)
    (powered_positions_separated a).1 (List.finRange 20)

/-- A nonconstant cover map: a Galois cover of the sphere is surjective.
Source: `GaloisCurveCover.surjective`. -/
theorem map_nonconstant {G : Type} [Group G] {r : ℕ} (D : GaloisCurveCover G r) :
    ∃ x y, D.map x ≠ D.map y := by
  obtain ⟨x, hx⟩ := D.surjective OnePoint.infty
  obtain ⟨y, hy⟩ := D.surjective ((0 : ℂ) : OnePoint ℂ)
  refine ⟨x, y, ?_⟩
  rw [hx, hy]
  exact OnePoint.infty_ne_coe 0

/-- Family-generic chart step: two lifts of tent moves about the same centres from one Galois cover of
a family give a transition that preserves the period-marked intersection forms of the family.
Source: `Families.tentMove_pairing_transport_step` and `CommonPrymVariation.periodMark_loopClass`. -/
theorem chartStep_form_of_tentMoves {ι G : Type} [Group G] {r : ℕ}
    (D : ι → GaloisCurveCover G r)
    (Q : ∀ i, LinearMap.BilinForm ℤ (b3_periodLattice ℂ (D i).C))
    (hQ : ∀ i, b3_IsIntersectionForm ℂ (Q i)) (i₀ i₁ i₂ : ι)
    {n : ℕ} (c v₁ v₂ : Fin n → ℂ) {R : ℝ} (hR : 0 < R)
    (hv₁ : ∀ j, ‖v₁ j‖ < R) (hv₂ : ∀ j, ‖v₂ j‖ < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (c i) (c j))
    (κ₁ : (D i₀).C ≃ₜ (D i₁).C)
    (hκ₁ : ∀ x, (D i₁).map (κ₁ x) = OnePoint.map (b65x_round c v₁ R) ((D i₀).map x))
    (κ₂ : (D i₀).C ≃ₜ (D i₂).C)
    (hκ₂ : ∀ x, (D i₂).map (κ₂ x) = OnePoint.map (b65x_round c v₂ R) ((D i₀).map x))
    (x y : b6m_H1 (D i₁).C) :
    Q i₂ (CommonPrymVariation.periodMark (D i₂) (b6m_H1Equiv (κ₁.symm.trans κ₂) x))
        (CommonPrymVariation.periodMark (D i₂) (b6m_H1Equiv (κ₁.symm.trans κ₂) y)) =
      Q i₁ (CommonPrymVariation.periodMark (D i₁) x) (CommonPrymVariation.periodMark (D i₁) y) :=
  tentMove_pairing_transport_step c v₁ v₂ hR hv₁ hv₂ hsep (D i₀).map (D i₁).map (D i₂).map
    (D i₀).holomorphic_map (D i₁).holomorphic_map (D i₂).holomorphic_map
    (map_nonconstant (D i₀)) (map_nonconstant (D i₁)) (map_nonconstant (D i₂)) κ₁ hκ₁ κ₂ hκ₂
    (CommonPrymVariation.periodMark (D i₀)).toLinearMap
    (CommonPrymVariation.periodMark_loopClass (D i₀))
    (CommonPrymVariation.periodMark (D i₁)).toLinearMap
    (CommonPrymVariation.periodMark_loopClass (D i₁))
    (CommonPrymVariation.periodMark (D i₂)).toLinearMap
    (CommonPrymVariation.periodMark_loopClass (D i₂))
    (Q i₀) (hQ i₀) (Q i₁) (hQ i₁) (Q i₂) (hQ i₂) x y

end PrintedCommonWindowSphereProofs

/-- Every point in the closure of the printed window graph lies over the centred tent move. -/
theorem printedCommonWindow_closure_sphere_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement) (a : B)
    (q : Total × (B × (centreCover a).C))
    (hq : q ∈ closure (printedCommonWindowGraph hmono a)) :
    (baseMap q.1).2 =
      OnePoint.map (b65x_round (position a) (fun j ↦ position q.2.1 j - position a j) (radius a))
        ((centreCover a).map q.2.2) := by
  let M : B × OnePoint ℂ → OnePoint ℂ := fun p ↦
    OnePoint.map (b65x_round (position a) (fun j ↦ position p.1 j - position a j) (radius a)) p.2
  let G : Total × (B × (centreCover a).C) → B × OnePoint ℂ :=
    fun q ↦ (q.2.1, (centreCover a).map q.2.2)
  have hM : Continuous M := PrintedCommonWindowSphereProofs.centredMove_continuous a
  have hG : Continuous G := (continuous_fst.comp continuous_snd).prodMk
    ((centreCover a).holomorphic_map.continuous.comp (continuous_snd.comp continuous_snd))
  have hS : Continuous (fun q : Total × (B × (centreCover a).C) ↦ (baseMap q.1).2) :=
    continuous_snd.comp (compact_total_continuous.comp continuous_fst)
  have hclosed : IsClosed {q : Total × (B × (centreCover a).C) | (baseMap q.1).2 = M (G q)} :=
    isClosed_eq hS (hM.comp hG)
  refine closure_minimal (s := printedCommonWindowGraph hmono a) ?_ hclosed hq
  rintro q ⟨z, p, hx, hy⟩
  obtain ⟨L, hL₀, hL⟩ := MarkedCompactCommonWindowProofs.window_based_lift hcover hmono a
  rw [MarkedCompactCommonWindowProofs.window_endpoint_of_lift hcover hmono a L hL₀ hL z p] at hx
  change (baseMap q.1).2 = M (q.2.1, (centreCover a).map q.2.2)
  rw [hx, hy]
  exact congrArg (fun w : MarkedFullBaseDescent.Configuration ↦ w.val.2) (congrFun hL z)

/-- The parameters of the printed common window are centred parameters at `a`. -/
theorem printedCommonWindow_displacement_aux (a : B) :
    ∀ b ∈ printedCommonWindow a, ∀ j, ‖position b j - position a j‖ < radius a := by
  rintro b ⟨u, -, rfl⟩ j
  exact u.property j

set_option maxHeartbeats 400000 in
/-- A common-window chart whose inverse fibre coordinates cover the centred tent move. -/
theorem printedCommonWindow_sphereChart_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement) (a : B) :
    ∃ chart : CompactFamilyChart (printedCommonWindowFamily hcover hmono).projection
        (printedCommonWindow a) (centreCover a).C,
      ∀ (b : printedCommonWindow a) (x : (centreCover a).C),
        (centreCover b.val).map (((printedCommonWindowFamily hcover hmono).fibre b.val).symm
          ((chart.fibreCoordinate b).symm x)) =
          OnePoint.map (b65x_round (position a) (fun j ↦ position b.val j - position a j)
            (radius a)) ((centreCover a).map x) := by
  let F := printedCommonWindowFamily hcover hmono
  let U := printedCommonWindow a
  let D := centreCover a
  let π : Total → B := Prod.fst ∘ baseMap
  have hb : a ∈ U := ⟨canonicalPatchParameter a, Joined.refl _, rfl⟩
  have hn : (π ⁻¹' U).Nonempty :=
    ⟨attach (.inl (PathSubgroupCover.sheet sheetSubgroup (infinityPath a))), hb⟩
  have hbase : ∀ q ∈ printedCommonWindowGraph hmono a, q.2.1 = π q.1 := by
    rintro q ⟨z, p, hx, hy⟩
    exact (congrArg Prod.fst hy).trans ((congrArg π hx).symm)
  obtain ⟨e, hs, ht, hp, hg⟩ := openPartialHomeomorph_of_punctured_product_graph π
    compact_total_continuous.fst U _ hn hbase (printed_common_window_atlas hcover hmono a).2
  let target := (Homeomorph.setCongr ht).trans
    ((Homeomorph.Set.prod U (univ : Set D.C)).trans
      ((Homeomorph.refl U).prodCongr (Homeomorph.Set.univ D.C)))
  let chart : CompactFamilyChart π U D.C :=
    ⟨((Homeomorph.setCongr hs.symm).trans e.toHomeomorphSourceTarget).trans target,
      fun x ↦ hp x.val (hs.symm ▸ x.property)⟩
  refine ⟨chart, fun b x ↦ ?_⟩
  suffices key : ∀ w : {y : Total // π y = b.val}, chart.fibreCoordinate b w = x →
      (centreCover b.val).map ((F.fibre b.val).symm w) =
        OnePoint.map (b65x_round (position a) (fun j ↦ position b.val j - position a j)
          (radius a)) ((centreCover a).map x) from
    key _ ((chart.fibreCoordinate b).apply_symm_apply x)
  intro w hfx
  have hsph : F.sphere w.val = (centreCover b.val).map ((F.fibre b.val).symm w) :=
    (congrArg (fun y : {y : Total // F.projection y = b.val} ↦ F.sphere y.val)
      ((F.fibre b.val).apply_symm_apply w)).symm.trans
        (F.sphere_fibre b.val ((F.fibre b.val).symm w))
  have hwU : π w.val ∈ U := by
    have h1 : π w.val = b.val := w.property
    exact Set.mem_of_eq_of_mem h1 b.property
  have hw : w.val ∈ e.source := by
    rw [hs]
    exact hwU
  have hew : e w.val = (b.val, x) := Prod.ext ((hp w.val hw).trans w.property) hfx
  have hy : (b.val, x) ∈ e.target := ht.symm ▸ ⟨b.property, mem_univ _⟩
  have hcl := (hg w.val hw (b.val, x) hy).mpr hew
  exact hsph.symm.trans
    (printedCommonWindow_closure_sphere_aux hcover hmono a (w.val, (b.val, x)) hcl)

namespace PrintedCommonWindowSphereProofs

/-- The chart step at the printed family for a chart satisfying the covering clause of
`printedCommonWindow_sphereChart`, with the transitions as explicit homeomorphisms.
Source: `chartStep_form_of_tentMoves`, `powered_positions_separated` and
`printedCommonWindow_displacement_aux`. -/
theorem chartStep_form_of_sphereChart
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement) (a : B)
    (chart : CompactFamilyChart (printedCommonWindowFamily hcover hmono).projection
      (printedCommonWindow a) (centreCover a).C)
    (hchart : ∀ (b : printedCommonWindow a) (x : (centreCover a).C),
        (centreCover b.val).map (((printedCommonWindowFamily hcover hmono).fibre b.val).symm
          ((chart.fibreCoordinate b).symm x)) =
          OnePoint.map (b65x_round (position a) (fun j ↦ position b.val j - position a j)
            (radius a)) ((centreCover a).map x))
    (b₁ b₂ : printedCommonWindow a) (x y : b6m_H1 (centreCover b₁.val).C)
    (κ₁ : (centreCover a).C ≃ₜ (centreCover b₁.val).C)
    (hκ₁ : κ₁ = (chart.fibreCoordinate b₁).symm.trans
      ((printedCommonWindowFamily hcover hmono).fibre b₁.val).symm)
    (κ₂ : (centreCover a).C ≃ₜ (centreCover b₂.val).C)
    (hκ₂ : κ₂ = (chart.fibreCoordinate b₂).symm.trans
      ((printedCommonWindowFamily hcover hmono).fibre b₂.val).symm) :
    CommonPrymVariation.form MarkedPrintedBaseComparison.fullBaseIndex b₂.val
        (CommonPrymVariation.periodMark (centreCover b₂.val) (b6m_H1Equiv (κ₁.symm.trans κ₂) x))
        (CommonPrymVariation.periodMark (centreCover b₂.val) (b6m_H1Equiv (κ₁.symm.trans κ₂) y)) =
      CommonPrymVariation.form MarkedPrintedBaseComparison.fullBaseIndex b₁.val
        (CommonPrymVariation.periodMark (centreCover b₁.val) x)
        (CommonPrymVariation.periodMark (centreCover b₁.val) y) := by
  have h₁ (z : (centreCover a).C) : (centreCover b₁.val).map (κ₁ z) =
      OnePoint.map (b65x_round (position a) (fun j ↦ position b₁.val j - position a j)
        (radius a)) ((centreCover a).map z) := by
    rw [hκ₁, Homeomorph.trans_apply]
    exact hchart b₁ z
  have h₂ (z : (centreCover a).C) : (centreCover b₂.val).map (κ₂ z) =
      OnePoint.map (b65x_round (position a) (fun j ↦ position b₂.val j - position a j)
        (radius a)) ((centreCover a).map z) := by
    rw [hκ₂, Homeomorph.trans_apply]
    exact hchart b₂ z
  exact PrintedCommonWindowSphereProofs.chartStep_form_of_tentMoves centreCover
    (CommonPrymVariation.form MarkedPrintedBaseComparison.fullBaseIndex)
    (fun b ↦ (markedPrintedGeometricPrymFamily.factor
      (MarkedPrintedBaseComparison.fullBaseIndex b)).intersection_spec)
    a b₁.val b₂.val (position a)
    (fun j ↦ position b₁.val j - position a j) (fun j ↦ position b₂.val j - position a j)
    (powered_positions_separated a).1
    (printedCommonWindow_displacement_aux a b₁.val b₁.property)
    (printedCommonWindow_displacement_aux a b₂.val b₂.property)
    (powered_positions_separated a).2 κ₁ h₁ κ₂ h₂ x y

end PrintedCommonWindowSphereProofs

set_option maxHeartbeats 400000 in
/-- Chart step of Unit E4 at the printed family, in the forms of `CommonPrymVariation`. -/
theorem printedCommonWindow_chartStep_form_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement) (a : B) :
    ∃ chart : CompactFamilyChart (printedCommonWindowFamily hcover hmono).projection
        (printedCommonWindow a) (centreCover a).C,
      ∀ (b₁ b₂ : printedCommonWindow a) (x y : b6m_H1 (centreCover b₁.val).C),
        CommonPrymVariation.form MarkedPrintedBaseComparison.fullBaseIndex b₂.val
            (CommonPrymVariation.periodMark (centreCover b₂.val)
              (b6m_H1Equiv (((chart.fibreCoordinate b₁).symm.trans
                ((printedCommonWindowFamily hcover hmono).fibre b₁.val).symm).symm.trans
                  ((chart.fibreCoordinate b₂).symm.trans
                    ((printedCommonWindowFamily hcover hmono).fibre b₂.val).symm)) x))
            (CommonPrymVariation.periodMark (centreCover b₂.val)
              (b6m_H1Equiv (((chart.fibreCoordinate b₁).symm.trans
                ((printedCommonWindowFamily hcover hmono).fibre b₁.val).symm).symm.trans
                  ((chart.fibreCoordinate b₂).symm.trans
                    ((printedCommonWindowFamily hcover hmono).fibre b₂.val).symm)) y)) =
          CommonPrymVariation.form MarkedPrintedBaseComparison.fullBaseIndex b₁.val
            (CommonPrymVariation.periodMark (centreCover b₁.val) x)
            (CommonPrymVariation.periodMark (centreCover b₁.val) y) := by
  have h := printedCommonWindow_sphereChart_aux hcover hmono a
  exact ⟨h.choose, fun b₁ b₂ x y ↦ PrintedCommonWindowSphereProofs.chartStep_form_of_sphereChart
    hcover hmono a h.choose h.choose_spec b₁ b₂ x y _ rfl _ rfl⟩

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
