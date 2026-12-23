module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseLoopFactorization
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseSubgroupComparison

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredLift

open MarkedFullBaseGlobalSheet MarkedFullBaseCentredChart
open MarkedFullBaseDescent (Configuration infinitySection)

local notation "Dref" => centreCover referenceParameter
local notation "yref" => centreInfinity referenceParameter
local notation "href" => GaloisCurveCover.puncturedMap_isQuotientCoveringMap Dref

/-- The canonical separated component projection.
Source: componentChartProjection and powered_positions_separated. -/
abbrev centredLiftChart (c : boundary_punctured 17) (v : CentredParameters c (radius c)) :=
  componentChartProjection c (powered_positions_separated c).1
    (powered_positions_separated c).2 v

/-- Apply the window inclusion and change basepoint along the consumer's path.
Source: MarkedFullBaseTransportChecks, the hchart argument. -/
def centredLiftBasedLoop (c : boundary_punctured 17)
    (v : CentredParameters c (radius c)) (z : ComponentChartTotal c v)
    (a : Path referenceConfiguration (centredLiftChart c v z).val)
    (l : FundamentalGroup (windowComponent c v) (centredLiftChart c v z)) :
    FundamentalGroup Configuration referenceConfiguration :=
  FundamentalGroup.fromPath
    (((Path.Homotopic.Quotient.mk a).trans
      (l.toPath.map ⟨Subtype.val, continuous_subtype_val⟩)).trans
      (Path.Homotopic.Quotient.mk a).symm)

/-- Recover the static sphere coordinate through the inverse radial chart.
Source: centredChart_isHomeomorph and centre_branch. -/
def centredLiftVerticalProjection (c : boundary_punctured 17)
    (v : CentredParameters c (radius c)) :
    C(windowComponent c v, (centreCover c).puncturedBase) := by
  let roll : C(windowComponent c v, CentredConfiguration c (radius c)) :=
    ⟨fun w ↦ ⟨w.val, w.property.choose⟩, continuous_subtype_val.subtype_mk _⟩
  let e := IsHomeomorph.homeomorph _ (centredChart_isHomeomorph c
    (powered_positions_separated c).1 (powered_positions_separated c).2)
  have hmem (w : CentreComplement c) : w.val ∈ (centreCover c).puncturedBase := by
    change w.val ∉ Set.range (centreCover c).branch
    rw [centre_branch c]
    exact w.property
  let f : C(CentreComplement c, (centreCover c).puncturedBase) :=
    ⟨fun w ↦ ⟨w.val, hmem w⟩, continuous_subtype_val.subtype_mk hmem⟩
  exact ⟨fun w ↦ f (e.symm (roll w)).2,
    f.continuous.comp (e.symm.continuous.comp roll.continuous).snd⟩

/-- The inverse chart reads the sheet's static basepoint.
Source: Homeomorph.symm_apply_apply for centredChart. -/
theorem centredLiftVerticalProjection_chart (c : boundary_punctured 17)
    (v : CentredParameters c (radius c)) (z : ComponentChartTotal c v) :
    centredLiftVerticalProjection c v (centredLiftChart c v z) =
      (centreCover c).puncturedMap z.2 := by
  let e := IsHomeomorph.homeomorph _ (centredChart_isHomeomorph c
    (powered_positions_separated c).1 (powered_positions_separated c).2)
  let w := (centreCover c).puncturedMap z.2
  let u : CentreComplement c := ⟨w.val, by
    change w.val ∉ Set.range (fun j ↦ (MarkedFullBaseChart.position c j : OnePoint ℂ))
    rw [← centre_branch c]
    exact w.property⟩
  apply Subtype.ext
  change (e.symm (e (z.1.val, u))).2.val = w.val
  rw [Homeomorph.symm_apply_apply]

/-- The based vertical loop in the literal static punctured base.
Source: centredLiftVerticalProjection_chart and FundamentalGroup.mapOfEq. -/
def centredLiftVerticalLoop (c : boundary_punctured 17)
    (v : CentredParameters c (radius c)) (z : ComponentChartTotal c v)
    (l : FundamentalGroup (windowComponent c v) (centredLiftChart c v z)) :=
  FundamentalGroup.mapOfEq (centredLiftVerticalProjection c v)
    (centredLiftVerticalProjection_chart c v z) l

/-- Static monodromy uses the sheet already present in the chart total.
Source: GaloisCurveCover.puncturedMap_isQuotientCoveringMap. -/
def centredLiftMonodromy (c : boundary_punctured 17)
    (v : CentredParameters c (radius c)) (z : ComponentChartTotal c v) :=
  (centreCover c).puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite
    (⟨z.2, rfl⟩ : (centreCover c).puncturedMap ⁻¹' {((centreCover c).puncturedMap z.2)})

private def chartParameter (c : boundary_punctured 17)
    (v : CentredParameters c (radius c)) :
    C(windowComponent c v, pathComponent v) :=
  ⟨fun w ↦ ⟨⟨w.val.val.1, w.property.choose⟩, w.property.choose_spec⟩,
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
      _).subtype_mk _⟩

private theorem chartCoordinates_injective (c : boundary_punctured 17)
    (v : CentredParameters c (radius c)) :
    Function.Injective (fun w ↦ (chartParameter c v w, centredLiftVerticalProjection c v w)) := by
  intro w w' h
  let roll : windowComponent c v → CentredConfiguration c (radius c) :=
    fun u ↦ ⟨u.val, u.property.choose⟩
  let e := IsHomeomorph.homeomorph _ (centredChart_isHomeomorph c
    (powered_positions_separated c).1 (powered_positions_separated c).2)
  have hfst (u : windowComponent c v) :
      (e.symm (roll u)).1 = (chartParameter c v u).val := by
    have he := congrArg (fun p : CentredConfiguration c (radius c) ↦ p.val.val.1)
      (e.apply_symm_apply (roll u))
    exact Subtype.ext he
  have h₁ := congrArg (fun p ↦ p.1.val) h
  have h₂ := congrArg (fun p ↦ p.2.val) h
  have he : e.symm (roll w) = e.symm (roll w') :=
    Prod.ext ((hfst w).trans (h₁.trans (hfst w').symm)) (Subtype.ext h₂)
  exact Subtype.ext (congrArg (fun u : CentredConfiguration c (radius c) ↦ u.val) (e.symm.injective he))

set_option maxHeartbeats 400000 in
/-- A loop in any canonical centred component lifts to the product total exactly when
its vertical monodromy fixes the given sheet.
Source: Mathlib IsCoveringMap.liftPath and IsCoveringMap.monodromy_map. -/
theorem centredLift_mem_range_iff (c : boundary_punctured 17)
    (v : CentredParameters c (radius c)) (z : ComponentChartTotal c v)
    (l : FundamentalGroup (windowComponent c v) (centredLiftChart c v z)) :
    l ∈ (FundamentalGroup.map (centredLiftChart c v) z).range ↔
      centredLiftMonodromy c v z (centredLiftVerticalLoop c v z l) = 1 := by
  let p := (centreCover c).puncturedMap
  let hp := (centreCover c).puncturedMap_isQuotientCoveringMap
  let P : C((centreCover c).puncturedSurface, (centreCover c).puncturedBase) :=
    ⟨p, hp.isCoveringMap.continuous⟩
  let q := centredLiftChart c v
  let U := chartParameter c v
  let V := centredLiftVerticalProjection c v
  let x : p ⁻¹' {p z.2} := ⟨z.2, rfl⟩
  have hV (w : ComponentChartTotal c v) : V (q w) = P w.2 :=
    centredLiftVerticalProjection_chart c v w
  have hfix (δ : FundamentalGroup (centreCover c).puncturedBase (p z.2)) :
      centredLiftMonodromy c v z δ = 1 ↔ hp.isCoveringMap.monodromy δ.asHom x = x := by
    change hp.fundamentalGroupToMulOpposite x δ = 1 ↔ _
    rw [hp.fundamentalGroupToMulOpposite_apply_eq_iff, MulOpposite.unop_one, one_smul]
    exact ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ (congrArg Subtype.val h).symm⟩
  have hlift (k : Path (q z) (q z)) :
      (centredLiftVerticalLoop c v z (FundamentalGroup.fromPath ⟦k⟧)).asHom =
        ⟦(k.map V.continuous).cast (hV z).symm (hV z).symm⟧ := by
    unfold centredLiftVerticalLoop
    rw [FundamentalGroup.mapOfEq_apply] <;> rfl
  constructor
  · rintro ⟨δ, rfl⟩
    obtain ⟨k, hk⟩ := Quotient.exists_rep δ.asHom
    have hδ : FundamentalGroup.fromPath ⟦k⟧ = δ := congrArg FundamentalGroup.fromPath hk
    rw [← hδ, (hfix _), show FundamentalGroup.map q z (FundamentalGroup.fromPath ⟦k⟧) =
      FundamentalGroup.fromPath ⟦k.map q.continuous⟧ from rfl, hlift]
    have he : ((k.map q.continuous).map V.continuous).cast (hV z).symm (hV z).symm =
        (k.map continuous_snd).map P.continuous := by
      apply Path.ext
      funext t
      exact hV (k t)
    rw [he]
    exact hp.isCoveringMap.monodromy_map (Path.Homotopic.Quotient.mk (k.map continuous_snd))
  · intro h
    obtain ⟨k, hk⟩ := Quotient.exists_rep l.asHom
    have hl : FundamentalGroup.fromPath ⟦k⟧ = l := congrArg FundamentalGroup.fromPath hk
    have hx := (hfix _).mp h
    rw [← hl, hlift] at hx
    let kv := (k.map V.continuous).cast (hV z).symm (hV z).symm
    let L := hp.isCoveringMap.liftPath kv.toContinuousMap z.2 kv.source
    have hL := hp.isCoveringMap.liftPath_lifts kv.toContinuousMap z.2 kv.source
    have h₀ := hp.isCoveringMap.liftPath_zero kv.toContinuousMap z.2 kv.source
    have h₁ : L 1 = z.2 :=
      (hp.isCoveringMap.monodromy_eq_apply_one (γ := kv) (e := x) (Γ := L) hL h₀).symm.trans
        (congrArg Subtype.val hx)
    let kS : Path z.2 z.2 := ⟨L, h₀, h₁⟩
    let kP : Path z.1 z.1 := k.map U.continuous
    have he : (kP.prod kS).map q.continuous = k := by
      apply Path.ext
      funext t
      apply chartCoordinates_injective c v
      exact Prod.ext rfl ((hV (kP t, kS t)).trans (congrFun hL t))
    refine ⟨FundamentalGroup.fromPath ⟦kP.prod kS⟧, ?_⟩
    change FundamentalGroup.fromPath ⟦(kP.prod kS).map q.continuous⟧ = l
    rw [he, hl]

example (c : boundary_punctured 17) (v : CentredParameters c (radius c))
    (z : ComponentChartTotal c v) :
    (centredLiftChart c v z).val.val.1 = z.1.val.val := rfl

example (c : boundary_punctured 17) (v : CentredParameters c (radius c))
    (z : ComponentChartTotal c v)
    (a : Path referenceConfiguration (centredLiftChart c v z).val) :
    centredLiftBasedLoop c v z a 1 = 1 := by
  unfold centredLiftBasedLoop
  change FundamentalGroup.fromPath
    (((Path.Homotopic.Quotient.mk a).trans
      ((Path.Homotopic.Quotient.refl (centredLiftChart c v z)).map
        ⟨Subtype.val, continuous_subtype_val⟩)).trans
      (Path.Homotopic.Quotient.mk a).symm) = 1
  have hmap :
      (Path.Homotopic.Quotient.refl (centredLiftChart c v z)).map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(windowComponent c v, Configuration)) =
        Path.Homotopic.Quotient.refl (centredLiftChart c v z).val := by
    rfl
  rw [hmap, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
  rfl

example (c : boundary_punctured 17) (v : CentredParameters c (radius c))
    (z : ComponentChartTotal c v) :
    centredLiftVerticalProjection c v (centredLiftChart c v z) =
      (centreCover c).puncturedMap z.2 :=
  centredLiftVerticalProjection_chart c v z

example (c : boundary_punctured 17) (v : CentredParameters c (radius c))
    (z : ComponentChartTotal c v) :
    centredLiftMonodromy c v z (centredLiftVerticalLoop c v z 1) = 1 := by
  unfold centredLiftVerticalLoop
  rw [map_one, map_one]

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredLift
