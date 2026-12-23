module
-- shake: keep-all

public import Mathlib.Data.Finset.Lattice.Fold
public import HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCoverDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredChart
public import HodgeLean.Foundations.Program.G34Native.MarkedRootPlumbing
public import HodgeLean.Foundations.Program.G34Native.MarkedRootPeriodsFullDefs

public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet

open MarkedFullBaseChart (position)
open MarkedFullBaseDescent (Configuration infinitySection)
open MarkedFullBaseCentredChart

/-- The powered branch positions are pairwise distinct on the punctured base.
Source: marked_plumbing_distinct. -/
theorem position_injective (c : boundary_punctured 17) :
    Function.Injective (fun j ↦ (position c j : OnePoint ℂ)) := by
  let u (j : Fin 17) := ((markedRootPlumbingRadius : ℂ) * c.val j) ^ markedRootPlumbingExponent j
  have hc (j : Fin 17) : 0 < ‖c.val j‖ ∧ ‖c.val j‖ < 1 := c.property j
  have hnorm (j : Fin 17) : ‖u j‖ < (1001 / 1000 : ℝ) := by
    have hu : u j = c.val j ^ markedRootPlumbingExponent j := by
      change ((1 : ℂ) * c.val j) ^ markedRootPlumbingExponent j = _
      rw [one_mul]
    rw [hu, norm_pow]
    exact (pow_le_one₀ (norm_nonneg _) (hc j).2.le).trans_lt (by norm_num)
  have hmem : u ∈ marked_plumbing_neighborhood := Set.mem_iInter.mpr hnorm
  have hne (j : Fin 17) : u j ≠ 0 := by
    change ((1 : ℂ) * c.val j) ^ markedRootPlumbingExponent j ≠ 0
    rw [one_mul]
    exact pow_ne_zero _ (norm_pos_iff.mp (hc j).1)
  exact marked_plumbing_distinct ⟨u, hmem⟩ hne

/-- The boundary base parameter used for the parameter meridians.
Source: markedRootPlumbingReference and boundary_cover. -/
-- Exposed because the basepoints of reference paths and parameter meridians must match definitionally.
@[expose] abbrev referenceParameter : boundary_punctured 17 :=
  boundary_cover 17 (fun _ ↦ markedRootPlumbingReference)

local notation "e" => markedRootPlumbingExponent
local notation "branches" c => (fun j : Fin 20 ↦ (position c j : OnePoint ℂ))

private def centreReferencePresentation : OrderedBranchPresentation (branches referenceParameter) :=
  markedPlumbingBasePresentation e
    ⟨fun j ↦ (markedRootPlumbingRadius : ℂ) * referenceParameter.val j,
      marked_root_plumbing_radius_mem e referenceParameter marked_root_plumbing_reference_pos⟩

private theorem continuous_centrePresentationPositions {c : boundary_punctured 17}
    (p : Path referenceParameter c) :
    Continuous (fun t : unitInterval ↦ position (p t)) :=
  continuous_pi fun j ↦
    (MarkedPlumbingAtlasDefs.plumbingPosition_continuous j.val
      (MarkedPlumbingAtlasDefs.plumbingChain j)).comp
      (continuous_pi fun k ↦ (continuous_const.mul
        (((continuous_apply k).comp continuous_subtype_val).comp p.continuous)).pow (e k))

namespace MarkedFullBaseGlobalSheetDefs

set_option maxHeartbeats 400000 in
-- choice-def: The chart and endpoint use the subtype's fibre and branch equations directly.
private def centrePresentationAmbient {c : boundary_punctured 17}
    (p : Path referenceParameter c) :
    {E : (unitInterval × OnePoint ℂ) ≃ₜ (unitInterval × OnePoint ℂ) //
      (∀ t z, (E (t, z)).1 = t) ∧
        (∀ z, E (0, z) = (0, z)) ∧
        (∀ t, E (t, OnePoint.infty) = (t, OnePoint.infty)) ∧
        ∀ t j, E (t, (branches (p 0)) j) = (t, (branches (p t)) j)} := by
  let a (t : unitInterval) := position (p t)
  have ha := continuous_centrePresentationPositions p
  have hi (t : unitInterval) : Function.Injective (a t) :=
    fun i j h ↦ position_injective (p t) (congrArg OnePoint.some h)
  let A (t : ℝ) := a (projIcc 0 1 zero_le_one t)
  have hA := b65x_isotopy_sphere A (ha.comp continuous_projIcc)
    (fun t _ ↦ hi (projIcc 0 1 zero_le_one t))
  let E := hA.choose_spec.choose
  have hE := hA.choose_spec.choose_spec
  have htime (t : unitInterval) : A t.val = a t := by
    simp only [A, Set.projIcc_val]
  have hzero : A 0 = a 0 := htime 0
  exact ⟨E,
    (fun t z ↦ congrArg Prod.fst (hE.1 t z)),
    (fun z ↦ by
      rw [hE.1]
      induction z using OnePoint.rec with
      | infty => rfl
      | coe z =>
        exact congrArg (fun w : ℂ ↦ ((0 : unitInterval), (w : OnePoint ℂ))) (hE.2.2.1 z)),
    (fun t ↦ by rw [hE.1]; rfl),
    (fun t j ↦ by
      rw [hE.1]
      change (t, (hA.choose t.val (a 0 j) : OnePoint ℂ)) = (t, (a t j : OnePoint ℂ))
      rw [← congrFun hzero j, hE.2.2.2 t.val t.property j, htime t])⟩

/-- The complement chart of the ambient motion used in the retained presentation.
Source: `b65x_isotopy_sphere` and `BranchConfigurationChart.ofAmbient`. -/
@[no_expose] def centrePresentationPathChart {c : boundary_punctured 17}
    (p : Path referenceParameter c) :
    BranchConfigurationChart (fun (t : unitInterval) ↦ branches (p t)) 0 :=
  let E := centrePresentationAmbient p
  BranchConfigurationChart.ofAmbient E.val E.property.1 E.property.2.1 E.property.2.2.2

example {c : boundary_punctured 17} (p : Path referenceParameter c)
    (y : ↥(Set.range (branches (p 0)))ᶜ) :
    (centrePresentationPathChart p).move 0 y = y :=
  (centrePresentationPathChart p).move_reference y

/-- The sphere endpoint of the motion defining the retained presentation.
Source: `b65x_isotopy_sphere` and the ambient motion in `centrePresentationPathChart`. -/
@[no_expose] def centrePresentationPathEndpoint {c : boundary_punctured 17}
    (p : Path referenceParameter c) :
    {T : OnePoint ℂ ≃ₜ OnePoint ℂ //
      ∀ j, T ((branches referenceParameter) j) = (branches c) j} := by
  let E := centrePresentationAmbient p
  have hf := E.property.1
  let T : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    { toFun := fun z ↦ (E.val (1, z)).2
      invFun := fun z ↦ (E.val.symm (1, z)).2
      left_inv := fun z ↦ by
        have h : (1, (E.val (1, z)).2) = E.val (1, z) :=
          Prod.ext (hf 1 z).symm rfl
        exact congrArg Prod.snd ((congrArg E.val.symm h).trans (E.val.symm_apply_apply _))
      right_inv := fun z ↦ by
        have h := hf (E.val.symm (1, z)).1 (E.val.symm (1, z)).2
        change (E.val (E.val.symm (1, z))).1 = _ at h
        rw [E.val.apply_symm_apply] at h
        have hp : (1, (E.val.symm (1, z)).2) = E.val.symm (1, z) := Prod.ext h rfl
        exact congrArg Prod.snd ((congrArg E.val hp).trans (E.val.apply_symm_apply _))
      continuous_toFun := continuous_snd.comp (E.val.continuous.comp
        (continuous_const.prodMk continuous_id))
      continuous_invFun := continuous_snd.comp (E.val.symm.continuous.comp
        (continuous_const.prodMk continuous_id)) }
  refine ⟨T, fun j ↦ ?_⟩
  have h : T ((branches (p 0)) j) = (branches (p 1)) j :=
    congrArg Prod.snd (E.property.2.2.2 1 j)
  simpa only [p.source, p.target] using h

example {c : boundary_punctured 17} (p : Path referenceParameter c) :
    (centrePresentationPathEndpoint p).val ((branches referenceParameter) 0) = (branches c) 0 :=
  (centrePresentationPathEndpoint p).property 0

end MarkedFullBaseGlobalSheetDefs

set_option maxHeartbeats 400000 in
private def transportCentrePresentation {c : boundary_punctured 17}
    (p : Path referenceParameter c) : OrderedBranchPresentation (branches c) := by
  let a (t : unitInterval) := position (p t)
  have ha := continuous_centrePresentationPositions p
  have hi (t : unitInterval) : Function.Injective (a t) :=
    fun i j h ↦ position_injective (p t) (congrArg OnePoint.some h)
  let D (t : unitInterval) (j : Fin 20) : OnePoint ℂ := a t j
  let T := MarkedFullBaseGlobalSheetDefs.centrePresentationPathChart p
  let q : Path (0 : unitInterval) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
  have hsource : D 0 = branches referenceParameter := congrArg (fun b ↦ branches b) p.source
  have htarget : D 1 = branches c := congrArg (fun b ↦ branches b) p.target
  exact htarget ▸ (hsource.symm ▸ centreReferencePresentation : OrderedBranchPresentation (D 0)).move
    T q a ha hi (fun _ _ ↦ rfl)

private theorem cast_presentation_y {r : ℕ} {b b' : Fin r → OnePoint ℂ}
    (h : b = b') (R : OrderedBranchPresentation b) :
    (h ▸ R : OrderedBranchPresentation b').y.val = R.y.val := by
  cases h
  rfl

namespace MarkedFullBaseGlobalSheetDefs

private def centrePresentationAwayFromReference (c : boundary_punctured 17) :
    OrderedBranchPresentation (branches c) := by
  classical
  letI := boundary_punctured_pathConnectedSpace 17
  exact if h : ∀ j, 0 < (c.val j).re then
    markedPlumbingBasePresentation e
      ⟨fun j ↦ (markedRootPlumbingRadius : ℂ) * c.val j,
        marked_root_plumbing_radius_mem e c h⟩
  else
    transportCentrePresentation (PathConnectedSpace.somePath referenceParameter c)

/-- The reference presentation transported to the powered branches at the centre.
Source: `markedPlumbingBasePresentation` and `OrderedBranchPresentation.move`. -/
def centrePresentation (c : boundary_punctured 17) :
    OrderedBranchPresentation (branches c) := by
  classical
  exact if h : referenceParameter = c then
    (congrArg (fun b ↦ branches b) h) ▸ centreReferencePresentation
  else
    centrePresentationAwayFromReference c

private theorem centrePresentation_eq_of_pos
    (c : boundary_punctured 17) (hc : ∀ j, 0 < (c.val j).re) :
    centrePresentation c = (markedPlumbingBasePresentation e
      ⟨fun j ↦ (markedRootPlumbingRadius : ℂ) * c.val j,
        marked_root_plumbing_radius_mem e c hc⟩ : OrderedBranchPresentation (branches c)) := by
  unfold centrePresentation
  by_cases h : referenceParameter = c
  · subst c
    rw [dite_eq_left (rfl : referenceParameter = referenceParameter)]
    rfl
  · rw [dite_eq_right h]
    unfold centrePresentationAwayFromReference
    exact dite_eq_left hc

local notation "slitParameter(" c ", " hc ")" =>
  (Subtype.mk (fun j ↦ (markedRootPlumbingRadius : ℂ) * (Subtype.val (c : boundary_punctured 17)) j)
    (marked_root_plumbing_radius_mem e c hc) :
      marked_smoothing_domain (markedRootPlumbingChart e))

set_option maxHeartbeats 400000 in
/-- The retained basepoint follows the shared slit chart on the positive locus
and the selected ambient path elsewhere.
Source: `centrePresentation_y_along_positive_path_aux` and `centrePresentationPathChart`. -/
theorem centrePresentation_y_over_path (c : boundary_punctured 17) :
    letI := boundary_punctured_pathConnectedSpace 17
    ((¬ ∀ j, 0 < (c.val j).re) →
      (centrePresentation c).y.val =
        (centrePresentationPathEndpoint (PathConnectedSpace.somePath referenceParameter c)).val
          (centrePresentation referenceParameter).y.val) ∧
    (∀ hc : ∀ j, 0 < (c.val j).re,
      let T := markedPlumbingBaseChart e
      let r := slitParameter(referenceParameter, marked_root_plumbing_reference_pos)
      let t := slitParameter(c, hc)
      (centrePresentation c).y =
        T.move t ((T.move r).symm (centrePresentation referenceParameter).y)) := by
  letI := boundary_punctured_pathConnectedSpace 17
  constructor
  · intro hc
    have h : referenceParameter ≠ c := by
      intro heq
      subst c
      exact hc marked_root_plumbing_reference_pos
    unfold centrePresentation
    rw [dite_eq_right h, dite_eq_left (rfl : referenceParameter = referenceParameter)]
    have haway : centrePresentationAwayFromReference c =
        transportCentrePresentation (PathConnectedSpace.somePath referenceParameter c) := by
      unfold centrePresentationAwayFromReference
      exact dite_eq_right hc
    rw [haway]
    unfold transportCentrePresentation
    rw [cast_presentation_y]
    let p := PathConnectedSpace.somePath referenceParameter c
    have hs : (fun j : Fin 20 ↦ (position (p 0) j : OnePoint ℂ)) = branches referenceParameter :=
      congrArg (fun b ↦ branches b) p.source
    change (centrePresentationPathEndpoint p).val
        (hs.symm ▸ centreReferencePresentation :
          OrderedBranchPresentation (fun j ↦ (position (p 0) j : OnePoint ℂ))).y.val =
      (centrePresentationPathEndpoint p).val centreReferencePresentation.y.val
    rw [cast_presentation_y]
  · intro hc
    dsimp only
    rw [centrePresentation_eq_of_pos c hc,
      centrePresentation_eq_of_pos referenceParameter marked_root_plumbing_reference_pos]
    change _ = (markedPlumbingBaseChart e).move _
      (((markedPlumbingBaseChart e).move _).symm
        ((markedPlumbingBaseChart e).move _ (markedPlumbingReferencePresentation e).y))
    rw [Homeomorph.symm_apply_apply]
    rfl

#print axioms centrePresentation_y_over_path

private theorem positiveSegment_mem (c : boundary_punctured 17)
    (hc : ∀ j, 0 < (c.val j).re) (t : unitInterval) (j : Fin 17) :
    (Path.segment referenceParameter.val c.val t j) ∈ Metric.ball (0 : ℂ) 1 ∧
      0 < (Path.segment referenceParameter.val c.val t j).re := by
  have he : Path.segment referenceParameter.val c.val t j =
      Path.segment (referenceParameter.val j) (c.val j) t := by
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply]
  rw [he]
  have hball (v : boundary_punctured 17) : v.val j ∈ Metric.ball (0 : ℂ) 1 :=
    Metric.mem_ball.mpr (by rw [dist_zero_right]; exact (v.property j).2)
  have hhalf : Convex ℝ {z : ℂ | 0 < z.re} :=
    convex_halfSpace_gt Complex.reLm.isLinear 0
  have hm : Path.segment (referenceParameter.val j) (c.val j) t ∈
      segment ℝ (referenceParameter.val j) (c.val j) := by
    rw [← Path.range_segment]
    exact ⟨t, rfl⟩
  exact ⟨(convex_ball (0 : ℂ) 1).segment_subset (hball _) (hball _) hm,
    hhalf.segment_subset (marked_root_plumbing_reference_pos j) (hc j) hm⟩

private def positiveSegment (c : boundary_punctured 17) (hc : ∀ j, 0 < (c.val j).re) :
    Path referenceParameter c where
  toFun t := ⟨Path.segment referenceParameter.val c.val t, fun j ↦
    ⟨norm_pos_iff.mpr (fun hz ↦ by
      have h := (positiveSegment_mem c hc t j).2
      rw [hz, Complex.zero_re] at h
      exact (lt_irrefl _) h),
      by simpa only [Metric.mem_ball, dist_zero_right] using (positiveSegment_mem c hc t j).1⟩⟩
  continuous_toFun := (Path.segment referenceParameter.val c.val).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment referenceParameter.val c.val).source
  target' := Subtype.ext (Path.segment referenceParameter.val c.val).target

/-- The path used by the centre comparison. The positive off-reference branch
uses the segment in the positive locus. The other branch uses the original choice.
Source: `Path.segment` and `PathConnectedSpace.somePath`. -/
-- choice-def: Off the positive locus the path must match the choice used by the retained presentation.
@[no_expose] def centreSelectedPath (c : boundary_punctured 17) : Path referenceParameter c :=
  letI := boundary_punctured_pathConnectedSpace 17
  if h : c ≠ referenceParameter ∧ ∀ j, 0 < (c.val j).re then
    positiveSegment c h.2
  else
    PathConnectedSpace.somePath referenceParameter c

/-- The basepoint and ordered fundamental-group classes read by E1.
Source: `OrderedBranchPresentation`. -/
abbrev BasedTuple (D : Fin 20 → OnePoint ℂ) :=
  Σ y : ↥(Set.range D)ᶜ, Fin 20 → FundamentalGroup ↥(Set.range D)ᶜ y

/-- Read the based tuple of a branch presentation.
Source: `OrderedBranchPresentation.y` and `OrderedBranchPresentation.gamma`. -/
@[expose] def presentationTuple {D : Fin 20 → OnePoint ℂ} (R : OrderedBranchPresentation D) :
    BasedTuple D :=
  ⟨R.y, R.gamma⟩

/-- Identify complements under equality of their ordered branch positions.
Source: `Homeomorph.setCongr`. -/
@[expose] def complementChange {A Z : Fin 20 → OnePoint ℂ} (h : A = Z) :
    ↥(Set.range A)ᶜ ≃ₜ ↥(Set.range Z)ᶜ :=
  Homeomorph.setCongr (congrArg (fun D : Fin 20 → OnePoint ℂ ↦ (Set.range D)ᶜ) h)

private theorem moved_tuple {D : unitInterval → Fin 20 → OnePoint ℂ}
    {A Z : Fin 20 → OnePoint ℂ} (hs : D 0 = A) (ht : D 1 = Z)
    (T : BranchConfigurationChart D 0) (q : Path (0 : unitInterval) 1)
    (a : unitInterval → Fin 20 → ℂ) (ha : Continuous a) (hi : ∀ t, Function.Injective (a t))
    (hbranch : ∀ t j, (a t j : OnePoint ℂ) = D (q t) j)
    (R : OrderedBranchPresentation A) :
    let E := (complementChange hs.symm).trans ((T.move 1).trans (complementChange ht))
    presentationTuple (ht ▸ (hs.symm ▸ R : OrderedBranchPresentation (D 0)).move
      T q a ha hi hbranch) =
      ⟨E R.y, fun j ↦ FundamentalGroup.map ⟨E, E.continuous⟩ R.y (R.gamma j)⟩ := by
  cases hs
  cases ht
  rfl

local notation "Slit" => marked_smoothing_domain (markedRootPlumbingChart e)

private def selectedPathSlitParameter (c : boundary_punctured 17) (hc : ∀ j, 0 < (c.val j).re) : ↥Slit :=
  ⟨fun j ↦ (markedRootPlumbingRadius : ℂ) * c.val j, marked_root_plumbing_radius_mem e c hc⟩

set_option maxHeartbeats 400000 in
private def positivePathChart (s : C(unitInterval, ↥Slit)) :
    BranchConfigurationChart (fun t ↦ markedPlumbingBaseBranches e (s t)) 0 := by
  let T := markedPlumbingBaseChart e
  let move (t : unitInterval) := (T.move (s 0)).symm.trans (T.move (s t))
  let F (u : unitInterval × ↥(Set.range (markedPlumbingBaseBranches e (s 0)))ᶜ) :=
    T.chart (s u.1, (T.move (s 0)).symm u.2)
  let G (u : BranchConfigurationChart.Total (fun t ↦ markedPlumbingBaseBranches e (s t))) :=
    (T.chart.symm ⟨(s u.val.1, u.val.2), u.property⟩).2
  have hG (u : BranchConfigurationChart.Total (fun t ↦ markedPlumbingBaseBranches e (s t))) :
      G u = (T.move (s u.val.1)).symm ⟨u.val.2, u.property⟩ := by
    let y := (T.move (s u.val.1)).symm ⟨u.val.2, u.property⟩
    have h : T.chart (s u.val.1, y) = ⟨(s u.val.1, u.val.2), u.property⟩ :=
      (T.chart_fibre _ _).trans (Subtype.ext (Prod.ext rfl
        (congrArg Subtype.val ((T.move (s u.val.1)).apply_symm_apply
          ⟨u.val.2, u.property⟩))))
    change (T.chart.symm ⟨(s u.val.1, u.val.2), u.property⟩).2 = y
    rw [← h, Homeomorph.symm_apply_apply]
  have hF (u : unitInterval × ↥(Set.range (markedPlumbingBaseBranches e (s 0)))ᶜ) :
      (F u).val.2 = (move u.1 u.2).val :=
    congrArg (fun x ↦ x.val.2) (T.chart_fibre _ _)
  refine
    { move := move
      move_reference := fun z ↦ (T.move (s 0)).apply_symm_apply z
      chart_fibre := fun _ _ ↦ rfl
      chart :=
        { toFun := fun u ↦ ⟨(u.1, (move u.1 u.2).val), (move u.1 u.2).property⟩
          invFun := fun u ↦ (u.val.1, T.move (s 0) (G u))
          left_inv := ?_
          right_inv := ?_
          continuous_toFun := ?_
          continuous_invFun := ?_ } }
  · intro u
    let v : BranchConfigurationChart.Total (fun t ↦ markedPlumbingBaseBranches e (s t)) :=
      ⟨(u.1, (move u.1 u.2).val), (move u.1 u.2).property⟩
    change (u.1, T.move (s 0) (G v)) = u
    refine Prod.ext rfl ?_
    change T.move (s 0) (G v) = u.2
    rw [hG]
    change T.move (s 0) ((T.move (s u.1)).symm
      (T.move (s u.1) ((T.move (s 0)).symm u.2))) = u.2
    rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
  · intro u
    apply Subtype.ext
    change (u.val.1, (move u.val.1 (T.move (s 0) (G u))).val) = u.val
    rw [hG]
    change (u.val.1, (T.move (s u.val.1)
      ((T.move (s 0)).symm (T.move (s 0) _))).val) = u.val
    rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
  · have h : Continuous F := T.chart.continuous.comp
      ((s.continuous.comp continuous_fst).prodMk
        ((T.move (s 0)).symm.continuous.comp continuous_snd))
    exact (continuous_fst.prodMk
      ((continuous_snd.comp (continuous_subtype_val.comp h)).congr hF)).subtype_mk _
  · have h : Continuous G := continuous_snd.comp (T.chart.symm.continuous.comp
      (((s.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
    exact (continuous_fst.comp continuous_subtype_val).prodMk ((T.move (s 0)).continuous.comp h)

private theorem loop_hext {X : Type*} [TopologicalSpace X] {x y : X}
    {p : Path x x} {q : Path y y} (h : ∀ u, p u = q u) :
    HEq (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) := by
  have he : x = y := p.source.symm.trans ((h 0).trans q.source)
  subst y
  have hpq : p = q := Path.ext (funext h)
  subst q
  rfl

private theorem slit_tuple_transport (r t : ↥Slit) :
    let T := markedPlumbingBaseChart e
    let E := (T.move r).symm.trans (T.move t)
    let R := markedPlumbingBasePresentation e r
    presentationTuple (markedPlumbingBasePresentation e t) =
      ⟨E R.y, fun j ↦ FundamentalGroup.map ⟨E, E.continuous⟩ R.y (R.gamma j)⟩ := by
  let T := markedPlumbingBaseChart e
  let S := markedPlumbingReferencePresentation e
  let E := (T.move r).symm.trans (T.move t)
  have hy : E (T.move r S.y) = T.move t S.y :=
    congrArg (T.move t) ((T.move r).symm_apply_apply S.y)
  have he (z : ↥(Set.range (markedPlumbingBaseBranches e (markedPlumbingBaseReference e)))ᶜ) :
      E (T.move r z) = T.move t z :=
    congrArg (T.move t) ((T.move r).symm_apply_apply z)
  refine Sigma.ext hy.symm (Function.hfunext rfl ?_)
  intro i j hij
  have hij' : i = j := eq_of_heq hij
  subst j
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (S.gamma i).toPath
  have hp' : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = S.gamma i :=
    congrArg FundamentalGroup.fromPath hp
  change HEq
    (FundamentalGroup.map ⟨T.move t, (T.move t).continuous⟩ S.y (S.gamma i))
    (FundamentalGroup.map ⟨E, E.continuous⟩ (T.move r S.y)
      (FundamentalGroup.map ⟨T.move r, (T.move r).continuous⟩ S.y (S.gamma i)))
  rw [← hp']
  exact loop_hext (p := p.map (T.move t).continuous)
    (q := (p.map (T.move r).continuous).map E.continuous) (fun u ↦ (he (p u)).symm)

private theorem slit_tuple_endpoints (s : C(unitInterval, ↥Slit)) (r t : ↥Slit)
    (hs : s 0 = r) (ht : s 1 = t) :
    let D (u : unitInterval) := markedPlumbingBaseBranches e (s u)
    let E := (complementChange (congrArg (markedPlumbingBaseBranches e) hs).symm).trans
      (((positivePathChart s).move 1).trans
        (complementChange (congrArg (markedPlumbingBaseBranches e) ht)))
    let R := markedPlumbingBasePresentation e r
    presentationTuple (markedPlumbingBasePresentation e t) =
      ⟨E R.y, fun j ↦ FundamentalGroup.map ⟨E, E.continuous⟩ R.y (R.gamma j)⟩ := by
  subst r
  subst t
  exact slit_tuple_transport (s 0) (s 1)

set_option maxHeartbeats 400000 in
/-- The branchwise selected path carries the retained basepoint and ordered generators.
On the positive locus the chart is the shared slit chart rebased at the starting fibre.
Source: `centrePresentation`, `markedPlumbingBasePresentation` and `centrePresentationPathChart`. -/
theorem centre_selected_path_chart (c : boundary_punctured 17) (hc : c ≠ referenceParameter) :
    let p := centreSelectedPath c
    let D (t : unitInterval) := branches (p t)
    let hs : D 0 = branches referenceParameter := congrArg (fun b ↦ branches b) p.source
    let ht : D 1 = branches c := congrArg (fun b ↦ branches b) p.target
    ∃ T : BranchConfigurationChart D 0,
      (∀ (t : unitInterval) (z : ↥(Set.range (D 0))ᶜ),
        z.val = OnePoint.infty → (T.move t z).val = OnePoint.infty) ∧
      let E := (complementChange hs.symm).trans ((T.move 1).trans (complementChange ht))
      let R := centrePresentation referenceParameter
      presentationTuple (centrePresentation c) =
        ⟨E R.y, fun j ↦ FundamentalGroup.map ⟨E, E.continuous⟩ R.y (R.gamma j)⟩ := by
  classical
  letI := boundary_punctured_pathConnectedSpace 17
  dsimp only
  by_cases hpos : ∀ j, 0 < (c.val j).re
  · rw [centreSelectedPath, dif_pos ⟨hc, hpos⟩]
    let p := positiveSegment c hpos
    let hp (u : unitInterval) (j : Fin 17) := (positiveSegment_mem c hpos u j).2
    let s : C(unitInterval, ↥Slit) :=
      ⟨fun u ↦ selectedPathSlitParameter (p u) (hp u), Continuous.subtype_mk
        (continuous_pi fun j ↦ continuous_const.mul
          ((continuous_apply j).comp (continuous_subtype_val.comp p.continuous))) _⟩
    refine ⟨positivePathChart s, ?_, ?_⟩
    · intro u z hz
      let T := markedPlumbingBaseChart e
      have hz' : ((T.move (s 0)).symm z).val = OnePoint.infty := by
        let z₀ : ↥(Set.range (markedPlumbingBaseBranches e (markedPlumbingBaseReference e)))ᶜ :=
          ⟨OnePoint.infty, by rintro ⟨j, hj⟩; exact OnePoint.coe_ne_infty _ hj⟩
        have he : T.move (s 0) z₀ = z :=
          Subtype.ext ((markedPlumbingBaseChart_move_infty e (s 0) z₀ rfl).trans hz.symm)
        rw [← he, Homeomorph.symm_apply_apply]
      exact markedPlumbingBaseChart_move_infty e (s u) _ hz'
    · rw [centrePresentation_eq_of_pos c hpos,
        centrePresentation_eq_of_pos referenceParameter marked_root_plumbing_reference_pos]
      have hs : s 0 = selectedPathSlitParameter referenceParameter marked_root_plumbing_reference_pos := by
        apply Subtype.ext
        change (fun j ↦ (markedRootPlumbingRadius : ℂ) * (p 0).val j) =
          (fun j ↦ (markedRootPlumbingRadius : ℂ) * referenceParameter.val j)
        rw [p.source]
      have ht : s 1 = selectedPathSlitParameter c hpos := by
        apply Subtype.ext
        change (fun j ↦ (markedRootPlumbingRadius : ℂ) * (p 1).val j) =
          (fun j ↦ (markedRootPlumbingRadius : ℂ) * c.val j)
        rw [p.target]
      exact slit_tuple_endpoints s _ _ hs ht
  · rw [centreSelectedPath, dif_neg (fun h ↦ hpos h.2)]
    let p := PathConnectedSpace.somePath referenceParameter c
    refine ⟨centrePresentationPathChart p, ?_, ?_⟩
    · intro t z hz
      change ((centrePresentationAmbient p).val (t, z.val)).2 = OnePoint.infty
      rw [hz, (centrePresentationAmbient p).property.2.2.1 t]
    · have he : centrePresentation c = transportCentrePresentation p := by
        unfold centrePresentation
        rw [dite_eq_right (Ne.symm hc)]
        unfold centrePresentationAwayFromReference
        exact dite_eq_right hpos
      have hr : centrePresentation referenceParameter = centreReferencePresentation := by
        unfold centrePresentation
        rw [dite_eq_left (rfl : referenceParameter = referenceParameter)]
      rw [he, hr]
      unfold transportCentrePresentation
      exact moved_tuple (congrArg (fun b ↦ branches b) p.source)
        (congrArg (fun b ↦ branches b) p.target) (centrePresentationPathChart p)
        ⟨⟨id, continuous_id⟩, rfl, rfl⟩ (fun t ↦ position (p t))
        (continuous_centrePresentationPositions p)
        (fun t i j hij ↦ position_injective (p t) (congrArg OnePoint.some hij))
        (fun _ _ ↦ rfl) centreReferencePresentation

#print axioms centre_selected_path_chart

end MarkedFullBaseGlobalSheetDefs

/-- The centre index supplies the transported marking to the compact cover exporter.
Source: `markedPlumbingBasePresentation` and `OrderedBranchPresentation.move`. -/
-- Exposed because supplied-cover inputs use the index positions and presentation definitionally.
@[expose] def centreIndex (c : boundary_punctured 17) : PrintedCoverIndex :=
  ⟨printedMonodromy, Relation.EqvGen.refl _, branches c, position_injective c,
    some (MarkedFullBaseGlobalSheetDefs.centrePresentation c)⟩

namespace MarkedFullBaseGlobalSheetDefs

/-- On the positive slit, the centre index uses the selector's ordered presentation.
Source: `markedRootPlumbingSelector` and `centreIndex`. -/
theorem centreIndex_eq_rootPlumbingSelector
    (c : boundary_punctured 17) (hc : ∀ j, 0 < (c.val j).re) :
    centreIndex c = markedRootPlumbingSelector e
      ⟨fun j ↦ (markedRootPlumbingRadius : ℂ) * c.val j,
        marked_root_plumbing_radius_mem e c hc⟩ := by
  have hne : (fun j ↦ (markedRootPlumbingRadius : ℂ) * c.val j) ≠ (1 : Fin 17 → ℂ) := by
    intro h
    have hcoord := congrFun h 0
    have hlt := (c.property 0).2
    rw [markedRootPlumbingRadius, Complex.ofReal_one, one_mul, Pi.one_apply] at hcoord
    rw [hcoord, norm_one] at hlt
    exact (lt_irrefl 1) hlt
  let t : marked_smoothing_domain (markedRootPlumbingChart e) :=
    ⟨fun j ↦ (markedRootPlumbingRadius : ℂ) * c.val j, marked_root_plumbing_radius_mem e c hc⟩
  let indexOf (P : Option (OrderedBranchPresentation (markedPlumbingBaseBranches e t))) :
      PrintedCoverIndex :=
    ⟨printedMonodromy, Relation.EqvGen.refl _, markedPlumbingBaseBranches e t,
      markedPlumbingBaseBranches_injective e t, P⟩
  calc
    centreIndex c = indexOf (some (markedPlumbingBasePresentation e t)) :=
      congrArg (fun P : OrderedBranchPresentation (branches c) ↦ indexOf (some P))
        (centrePresentation_eq_of_pos c hc)
    _ = markedRootPlumbingSelector e t :=
      congrArg indexOf (if_neg (show t.val ≠ 1 from hne)).symm

#print axioms centreIndex_eq_rootPlumbingSelector

/-- On the positive overlap both exporters use the same transported slit presentation.
Source: `centreIndex` and `markedRootPlumbingSelector`. -/
theorem centreIndex_eq_slitSelector (c : boundary_punctured 17)
    (hc : ∀ j, 0 < (c.val j).re)
    (t : marked_smoothing_domain (markedRootPlumbingChart e))
    (ht : t.val = fun j ↦ (markedRootPlumbingRadius : ℂ) * c.val j) :
    centreIndex c = markedRootPlumbingSelector e t := by
  have heq : t = ⟨fun j ↦ (markedRootPlumbingRadius : ℂ) * c.val j,
      marked_root_plumbing_radius_mem e c hc⟩ := Subtype.ext ht
  rw [heq]
  exact centreIndex_eq_rootPlumbingSelector c hc

end MarkedFullBaseGlobalSheetDefs

/-- The selected cover at the actual powered branch configuration.
Source: marked_plumbing_distinct and markedPrintedCover_marking. -/
-- Exposed because supplied and printed punctured cover types must agree definitionally.
@[expose] def centreCover (c : boundary_punctured 17) : GaloisCurveCover PrintedReflectionGroup 20 :=
  markedPrintedGeometricPrymFamily.cover (centreIndex c)

-- The actual centre export retains the slit-transported generators at the reference.
example :
    let exported := (centreIndex referenceParameter).suppliedCover (by decide : 2 ≤ 20)
      printedMonodromy_nielsen printedMonodromy_nontrivial
      (MarkedFullBaseGlobalSheetDefs.centrePresentation referenceParameter)
    exported.1.val = centreCover referenceParameter ∧
      HEq exported.2.gamma centreReferencePresentation.gamma := by
  refine ⟨rfl, ?_⟩
  change HEq (MarkedFullBaseGlobalSheetDefs.centrePresentation referenceParameter).gamma
    centreReferencePresentation.gamma
  have hpos : ∀ j, 0 < (referenceParameter.val j).re := marked_root_plumbing_reference_pos
  have hp : MarkedFullBaseGlobalSheetDefs.centrePresentation referenceParameter =
      centreReferencePresentation :=
    MarkedFullBaseGlobalSheetDefs.centrePresentation_eq_of_pos referenceParameter hpos
  exact (congrArg (fun P : OrderedBranchPresentation (branches referenceParameter) ↦
    HEq P.gamma centreReferencePresentation.gamma) hp).mpr HEq.rfl

/-- The selected cover retains its powered branch marking.
Source: markedPrintedCover_marking. -/
theorem centre_branch (c : boundary_punctured 17) :
    (centreCover c).branch = fun j ↦ (position c j : OnePoint ℂ) :=
  (markedPrintedCover_marking (centreIndex c)).2

-- Checks the retained label at the powered centre.
example (c : boundary_punctured 17) : (centreCover c).branch 0 = (position c 0 : OnePoint ℂ) :=
  congrFun (centre_branch c) 0

/-- Pairwise distances padded by one on the diagonal.
Source: the separation condition of centredChart. -/
def pairDistance (c : boundary_punctured 17) (ij : Fin 20 × Fin 20) : ℝ :=
  if ij.1 = ij.2 then 1 else dist (position c ij.1) (position c ij.2)

/-- Evaluate the padded distance at a pair of labels. -/
theorem pairDistance_eq_ite (c : boundary_punctured 17) (ij : Fin 20 × Fin 20) :
    pairDistance c ij = (if ij.1 = ij.2 then 1 else dist (position c ij.1) (position c ij.2)) := by
  unfold pairDistance
  rfl

/-- One third of the minimum distance, using one for the diagonal entries.
Source: the finite labelled positions and the three-radius condition of centredChart. -/
def radius (c : boundary_punctured 17) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (pairDistance c) / 3

/-- Express the radius using the finite minimum of the padded distances. -/
theorem radius_eq_inf_pairDistance (c : boundary_punctured 17) :
    radius c = Finset.univ.inf' Finset.univ_nonempty (pairDistance c) / 3 := by
  unfold radius
  rfl

-- Checks the numerical upper bound from the padded diagonal.
example (c : boundary_punctured 17) : radius c ≤ 1 / 3 := by
  rw [radius_eq_inf_pairDistance]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (Finset.inf'_le (pairDistance c) (Finset.mem_univ ((0, 0) : Fin 20 × Fin 20))).trans_eq
    (by rw [pairDistance_eq_ite, if_pos rfl])

/-- Base the global covering at infinity over the boundary reference.
Source: MarkedFullBaseDescent.infinitySection. -/
-- Exposed because the reference loop and sheet types use the infinity-section basepoint.
@[expose] abbrev referenceConfiguration : Configuration :=
  infinitySection referenceParameter

/-- The distinguished unpunctured point at infinity in the static base.
Source: MarkedFullBaseDescent.infinity_avoids_powered_branches. -/
-- Exposed because the pointed inclusion and reference fundamental-group maps share the infinity basepoint.
@[expose] def centreInfinity (c : boundary_punctured 17) : (centreCover c).puncturedBase :=
  ⟨OnePoint.infty, by
    change OnePoint.infty ∉ Set.range (centreCover c).branch
    rw [centre_branch]
    exact MarkedFullBaseDescent.infinity_avoids_powered_branches c⟩

/-- Include the centre's punctured sphere as the moving complement fibre.
Source: centre_branch and MarkedFullBaseDescent.Configuration. -/
-- Exposed because the source basepoint of the pointed inclusion must map to the infinity-section basepoint.
@[expose] def includeCentre (c : boundary_punctured 17) : C((centreCover c).puncturedBase, Configuration) :=
  ⟨fun x ↦ ⟨(c, x.val), by
      change x.val ∉ Set.range (fun j ↦ (position c j : OnePoint ℂ))
      rw [← centre_branch c]
      exact x.property⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

/-- Kill the image of the reference cover's monodromy kernel and all loops along the infinity section.
Source: IsCoveringMap.monodromyPerm, MarkedFullBaseDescent.infinitySection,
and G34 v1.5, Lemma 8.2. -/
def sheetSubgroup : Subgroup (FundamentalGroup Configuration referenceConfiguration) :=
  Subgroup.normalClosure
    ((((centreCover referenceParameter).puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromyPerm
      (centreInfinity referenceParameter)).ker.map (FundamentalGroup.map (includeCentre referenceParameter)
        (centreInfinity referenceParameter)) : Subgroup (FundamentalGroup Configuration referenceConfiguration)) ∪
      (FundamentalGroup.map infinitySection referenceParameter).range : Set (FundamentalGroup Configuration referenceConfiguration))

/-- Identify the global sheet subgroup with the normal closure of its generators. -/
theorem sheetSubgroup_eq_normalClosure :
    sheetSubgroup =
      Subgroup.normalClosure
        ((((centreCover referenceParameter).puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromyPerm
          (centreInfinity referenceParameter)).ker.map (FundamentalGroup.map (includeCentre referenceParameter)
            (centreInfinity referenceParameter)) : Subgroup (FundamentalGroup Configuration referenceConfiguration)) ∪
          (FundamentalGroup.map infinitySection referenceParameter).range : Set (FundamentalGroup Configuration referenceConfiguration)) := by
  unfold sheetSubgroup
  rfl

-- Checks that the powered meridian at label zero is included in the subgroup.
example :
    FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (MarkedFullBaseDescent.parameterMeridian 0)) ∈ sheetSubgroup := by
  rw [sheetSubgroup_eq_normalClosure]
  exact Subgroup.subset_normalClosure (Or.inr
    ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (boundary_loop (fun _ ↦ markedRootPlumbingReference) 0)), rfl⟩)

/-- One sheet space over the full moving complement.
Source: PathSubgroupCover.Total and sheetSubgroup. -/
-- Exposed because sheet constructors and topology instances use the path-subgroup quotient type.
@[expose] abbrev Total := PathSubgroupCover.Total sheetSubgroup

/-- The projection of the global sheet space onto the moving complement.
Source: PathSubgroupCover.projection and sheetSubgroup. -/
-- Exposed because sheet restriction witnesses and covering-map endpoints use the path endpoint definitionally.
@[expose] def projection : Total → Configuration := PathSubgroupCover.projection sheetSubgroup

-- Checks the projection of the constant path sheet.
example : projection (PathSubgroupCover.sheet sheetSubgroup (Path.Homotopic.Quotient.refl referenceConfiguration)) =
    referenceConfiguration := rfl

/-- The static product projection, transported to the centred chart through the radial motion.
Source: centredChart and GaloisCurveCover.puncturedMap. -/
-- Exposed because component restriction witnesses read the transported parameter coordinate definitionally.
@[expose] def chartProjection (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j)) :
    C(CentredParameters c R × (centreCover c).puncturedSurface, CentredConfiguration c R) where
  toFun z := centredChart c hR hsep (z.1, ⟨((centreCover c).puncturedMap z.2).val, by
    rw [← centre_branch c]
    exact ((centreCover c).puncturedMap z.2).property⟩)
  continuous_toFun := by
    apply (centredChart_isHomeomorph c hR hsep).continuous.comp
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    exact continuous_subtype_val.comp
      ((centreCover c).puncturedMap_isQuotientCoveringMap.isCoveringMap.continuous.comp continuous_snd)

-- Checks the base coordinate of the chart projection.
example (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (z : CentredParameters c R × (centreCover c).puncturedSurface) :
    (chartProjection c hR hsep z).val.val.1 = z.1.val := rfl

/-- One path component of the centred parameter window, read from global configurations.
Source: pathComponent and CentredParameters. -/
-- Exposed because restriction witnesses use the path-component membership predicate definitionally.
@[expose] def windowComponent (c : boundary_punctured 17) {R : ℝ} (b : CentredParameters c R) :
    Set Configuration :=
  {x | ∃ h : ∀ j : Fin 20, ‖position x.val.1 j - position c j‖ < R,
    (⟨x.val.1, h⟩ : CentredParameters c R) ∈ pathComponent b}

-- Checks the selected component contains the point at infinity over its parameter.
example (c : boundary_punctured 17) {R : ℝ} (b : CentredParameters c R) :
    infinitySection b.val ∈ windowComponent c b :=
  ⟨b.property, Joined.refl b⟩

/-- The static punctured cover times a single component of the centred parameter window.
Source: pathComponent and centreCover. -/
-- Exposed because component chart terms and instances use the product type directly.
@[expose] abbrev ComponentChartTotal (c : boundary_punctured 17) {R : ℝ} (b : CentredParameters c R) :=
  pathComponent b × (centreCover c).puncturedSurface

/-- Restrict the transported static chart to the chosen parameter component.
Source: chartProjection and windowComponent. -/
-- Exposed because the pullback charts use the restricted projection coordinates definitionally.
@[expose] def componentChartProjection (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) : C(ComponentChartTotal c b, windowComponent c b) where
  toFun z := ⟨(chartProjection c hR hsep (z.1.val, z.2)).val,
    ⟨(chartProjection c hR hsep (z.1.val, z.2)).property, z.1.property⟩⟩
  continuous_toFun := (continuous_subtype_val.comp ((chartProjection c hR hsep).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))).subtype_mk _

-- Checks the component map still retains the original parameter coordinate.
example (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (z : ComponentChartTotal c b) :
    (componentChartProjection c hR hsep b z).val.val.1 = z.1.val.val := rfl

/-- Restrict the single path quotient to the chosen component of the centred window.
Source: projection and windowComponent. -/
-- Exposed because restriction terms and instances use the preimage subtype directly.
@[expose] abbrev RestrictedTotal (c : boundary_punctured 17) {R : ℝ} (b : CentredParameters c R) :=
  projection ⁻¹' windowComponent c b

/-- The restricted projection uses the same endpoint and the restriction witness.
Source: RestrictedTotal and projection. -/
-- Exposed because restricted-cover diagrams use the global endpoint definitionally.
@[expose] def restrictedProjection (c : boundary_punctured 17) {R : ℝ} (b : CentredParameters c R) :
    RestrictedTotal c b → windowComponent c b :=
  (windowComponent c b).restrictPreimage projection

-- Checks both definitions against the global projection.
example (c : boundary_punctured 17) {R : ℝ} (b : CentredParameters c R) (z : RestrictedTotal c b) :
    (restrictedProjection c b z).val = projection z.val := rfl

#print axioms centreCover
#print axioms centre_branch

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
