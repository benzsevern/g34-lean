module
-- shake: keep-all

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Homotopy.Lifting

public section

namespace HodgeLean.Foundations.Library.Hurwitz

theorem isOpen_movingGraphComplement_aux {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y]
    [T2Space Y] {ι : Type*} [Finite ι] (branch : ι → B → Y)
    (hbranch : ∀ j, Continuous (branch j)) :
    IsOpen {p : B × Y | p.2 ∉ Set.range (fun j ↦ branch j p.1)} := by
  have hOpen : IsOpen (⋂ j, {p : B × Y | p.2 ≠ branch j p.1}) :=
    isOpen_iInter_of_finite fun j ↦
      isOpen_ne_fun continuous_snd ((hbranch j).comp continuous_fst)
  have hComplement : {p : B × Y | p.2 ∉ Set.range (fun j ↦ branch j p.1)} =
      ⋂ j, {p : B × Y | p.2 ≠ branch j p.1} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_range, Set.mem_iInter, not_exists, ne_eq, eq_comm]
  exact hComplement.symm ▸ hOpen

theorem openSubset_loopNullNeighborhood_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {s : Set X} (hs : IsOpen s) :
    ∀ x : s, ∃ U : TopologicalSpace.Opens s, ∃ hx : x ∈ U,
      ∀ l : FundamentalGroup U ⟨x, hx⟩,
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, s)) ⟨x, hx⟩ l = 1 := by
  intro x
  let S : TopologicalSpace.Opens X := ⟨s, hs⟩
  let c := chartAt E x.val
  have hS : Nonempty S := ⟨x⟩
  let e : OpenPartialHomeomorph s E := c.subtypeRestr hS
  have hxe : x ∈ e.source := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact mem_chart_source E x.val
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hxe)
  let V := Metric.ball (e x) r
  let f := (e.symm.restrOpen V Metric.isOpen_ball).symm
  have hf : f.target = V := by
    change e.target ∩ V = V
    exact Set.inter_eq_right.mpr hball
  have hxV : e x ∈ V := Metric.mem_ball_self hr
  have hxf : x ∈ f.source := by
    have h : e x ∈ f.target := hf.symm ▸ hxV
    have hx' := f.map_target h
    change e.symm (e x) ∈ f.source at hx'
    rwa [e.left_inv hxe] at hx'
  let U : TopologicalSpace.Opens s := ⟨f.source, f.open_source⟩
  refine ⟨U, hxf, fun l ↦ ?_⟩
  letI : ContractibleSpace V := (convex_ball (e x) r).contractibleSpace ⟨e x, hxV⟩
  haveI : ContractibleSpace f.target := hf ▸ (inferInstance : ContractibleSpace V)
  haveI : ContractibleSpace U := f.toHomeomorphSourceTarget.contractibleSpace
  calc
    _ = FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, s))
        ⟨x, hxf⟩ 1 := congrArg _ (Subsingleton.elim l 1)
    _ = 1 := map_one _

#print axioms isOpen_movingGraphComplement_aux
#print axioms openSubset_loopNullNeighborhood_aux

end HodgeLean.Foundations.Library.Hurwitz
