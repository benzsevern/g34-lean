module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreLocalGraphDefs

import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
import HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCoverProofs
import HodgeLean.Foundations.Program.G34Native.PuncturedGeometricConnected

public section

noncomputable section

open Set Filter Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre sheetSubgroup centre_branch)

local notation "B" => boundary_punctured 17

open Path.Homotopic.Quotient in
private lemma monodromy_val_of_lift_aux {S E X : Type*}
    [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace X]
    {proj : E → X} (cov : IsCoveringMap proj)
    (L : C(S, E)) (g : C(S, X)) (hL : proj ∘ L = g)
    {v u : S} (r : Path.Homotopic.Quotient v u)
    {a : X} (e : proj ⁻¹' {a}) (he : L v = e.val) (ha : a = g v) :
    (cov.monodromy ((r.map g).cast ha rfl) e).val = L u := by
  let P : C(E, X) := ⟨proj, cov.continuous⟩
  have hPg : P.comp L = g := DFunLike.ext _ _ (congrFun hL)
  subst g
  subst a
  have hm := cov.monodromy_map (r.map L)
  have he' : e = ⟨L v, rfl⟩ := Subtype.ext he.symm
  rw [he', cast_rfl_rfl, map_comp]
  exact congrArg Subtype.val hm

namespace MarkedCompactFibreLocalGraphProofs

open Path.Homotopic.Quotient in
set_option maxHeartbeats 400000 in
/-- Continue the graph from a specified regular lift reached by a path prefix.
Source: the monodromy of lifted paths and composition of path prefixes. -/
theorem regular_lift_graph_of_anchor
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B)
    {s : (centreCover b).puncturedBase}
    (q₀ : Path.Homotopic.Quotient (centreInfinity b) s)
    (L : C((centreCover b).puncturedSurface, MarkedFullBaseGlobalSheet.Total))
    (hL₀ : L ((centreCover b).puncturedMap_isQuotientCoveringMap.isCoveringMap.monodromy
      q₀ (Classical.choose (h b))).val =
        PathSubgroupCover.sheet sheetSubgroup ((infinityPath b).trans (q₀.map (includeCentre b))))
    (hL : MarkedFullBaseGlobalSheet.projection ∘ L = includeCentre b ∘ (centreCover b).puncturedMap)
    (u : (centreCover b).puncturedSurface) (y : CompactFibre b)
    (hy : y.val = attach (.inl (L u))) :
    (u.val, y) ∈ printedFibrePathGraph h b := by
  let D := centreCover b
  let Q := D.puncturedMap_isQuotientCoveringMap
  let cov := Q.isCoveringMap
  let v := cov.monodromy q₀ (Classical.choose (h b))
  let a := (infinityPath b).trans (q₀.map (includeCentre b))
  let f : C(D.puncturedSurface, D.puncturedBase) := ⟨D.puncturedMap, cov.continuous⟩
  let i := includeCentre b
  let s₀ := PathSubgroupCover.sheet sheetSubgroup a
  have hv : f v.val = s := v.property
  have hs : MarkedFullBaseGlobalSheet.projection s₀ = (i.comp f) v.val :=
    (congrArg i hv).symm
  let := D.puncturedSurface_pathConnected v.val
  let r := mk (PathConnectedSpace.somePath v.val u)
  let p := (r.map f).cast hv.symm rfl
  have hp : cov.monodromy p v = ⟨u, rfl⟩ := by
    apply cov.monodromy_eq_of_map_eq r
    change r.map f = ((r.map f).cast hv.symm rfl).cast hv rfl
    rw [Path.Homotopic.Quotient.cast_cast, cast_rfl_rfl]
  refine ⟨f u, q₀.trans p, ?_, ?_⟩
  · change u.val = (cov.monodromy (q₀.trans p) (Classical.choose (h b))).val.val
    rw [cov.monodromy_trans_apply]
    exact (congrArg (fun w ↦ w.val.val) hp).symm
  · have hpath : r.map (i.comp f) = (p.map i).cast hs.symm rfl := by
      change r.map (i.comp f) = (((r.map f).cast hv.symm rfl).map i).cast hs.symm rfl
      rw [map_comp, map_cast]
      erw [Path.Homotopic.Quotient.cast_cast, cast_rfl_rfl]
    have hend : (hcover.monodromy (p.map i) ⟨s₀, rfl⟩).val = L u := by
      have he := monodromy_val_of_lift_aux hcover L (i.comp f) hL r
        ⟨s₀, rfl⟩ hL₀ hs
      have hp' : p.map i = (r.map (i.comp f)).cast hs rfl := by
        rw [hpath]
        erw [Path.Homotopic.Quotient.cast_cast, cast_rfl_rfl]
      exact (congrArg (fun q ↦ (hcover.monodromy q ⟨s₀, rfl⟩).val) hp').trans he
    have hmap {x y z : D.puncturedBase} (q : Path.Homotopic.Quotient x y)
        (t : Path.Homotopic.Quotient y z) :
        (q.trans t).map i = (q.map i).trans (t.map i) := by
      obtain ⟨q, rfl⟩ := mk_surjective q
      obtain ⟨t, rfl⟩ := mk_surjective t
      exact congrArg mk (Path.map_trans q t i.continuous)
    change y.val = attach (.inl (PathSubgroupCover.sheet sheetSubgroup
      ((infinityPath b).trans ((q₀.trans p).map i))))
    let j : Path.Homotopic.Quotient MarkedFullBaseGlobalSheet.referenceConfiguration
        (i (centreInfinity b)) := infinityPath b
    have hprefix : a.trans (p.map i) = j.trans ((q₀.trans p).map i) :=
      (trans_assoc j (q₀.map i) (p.map i)).trans
        (congrArg (fun t ↦ j.trans t) (hmap q₀ p).symm)
    exact hy.trans (congrArg (fun w ↦ attach (.inl w))
      (hend.symm.trans ((PathSubgroupCover.monodromy_sheet sheetSubgroup hcover a (p.map i)).trans
        (congrArg (PathSubgroupCover.sheet sheetSubgroup) hprefix))))

open Path.Homotopic.Quotient in
set_option maxHeartbeats 400000 in
/-- A based regular lift gives the endpoint of a printed graph path.
Source: the monodromy of a lifted path and the based path-subgroup cover. -/
theorem based_regular_lift_graph
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B)
    (L : C((centreCover b).puncturedSurface, MarkedFullBaseGlobalSheet.Total))
    (hL₀ : L (Classical.choose (h b)).val = PathSubgroupCover.sheet sheetSubgroup (infinityPath b))
    (hL : MarkedFullBaseGlobalSheet.projection ∘ L = includeCentre b ∘ (centreCover b).puncturedMap)
    (u : (centreCover b).puncturedSurface) (y : CompactFibre b)
    (hy : y.val = attach (.inl (L u))) :
    (u.val, y) ∈ printedFibrePathGraph h b := by
  apply regular_lift_graph_of_anchor hcover h b (refl (centreInfinity b)) L ?_ hL u y hy
  have hm : (refl (centreInfinity b)).map (includeCentre b) =
      refl (includeCentre b (centreInfinity b)) := rfl
  let j : Path.Homotopic.Quotient MarkedFullBaseGlobalSheet.referenceConfiguration
      (includeCentre b (centreInfinity b)) := infinityPath b
  have hj : j.trans ((refl (centreInfinity b)).map (includeCentre b)) = j :=
    (congrArg (fun t ↦ j.trans t) hm).trans (trans_refl j)
  have hsheet : PathSubgroupCover.sheet sheetSubgroup
      ((infinityPath b).trans ((refl (centreInfinity b)).map (includeCentre b))) =
      PathSubgroupCover.sheet sheetSubgroup (infinityPath b) :=
    congrArg (PathSubgroupCover.sheet sheetSubgroup) hj
  rw [IsCoveringMap.monodromy_refl, id_eq]
  exact hL₀.trans hsheet.symm

#print axioms regular_lift_graph_of_anchor

#print axioms based_regular_lift_graph

end MarkedCompactFibreLocalGraphProofs

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
