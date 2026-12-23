module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreVertical

import HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCoverProofs

public section

noncomputable section

open Set HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.MarkedCompactFibreProofs

open MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre sheetSubgroup)

theorem printed_global_vertical_stabilizer_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : boundary_punctured 17)
    {s : (centreCover b).puncturedBase}
    (w : MarkedFullBaseGlobalSheet.projection ⁻¹' {includeCentre b s})
    (p : Path.Homotopic.Quotient (centreInfinity b) s)
    (hp : PathSubgroupCover.sheet sheetSubgroup
      ((infinityPath b).trans (p.map (includeCentre b))) = w.val)
    (l : Path.Homotopic.Quotient s s) :
    let C := (centreCover b).puncturedMap_isQuotientCoveringMap.isCoveringMap
    let v := C.monodromy p (Classical.choose (h b))
    C.monodromy l v = v ↔ hcover.monodromy (l.map (includeCentre b)) w = w := by
  dsimp only
  let C := (centreCover b).puncturedMap_isQuotientCoveringMap.isCoveringMap
  let x := Classical.choose (h b)
  let g := includeCentre b
  let a := infinityPath b
  let u : MarkedFullBaseGlobalSheet.projection ⁻¹' {g (centreInfinity b)} :=
    ⟨PathSubgroupCover.sheet sheetSubgroup a, rfl⟩
  have hw : hcover.monodromy (p.map g) u = w :=
    Subtype.ext ((PathSubgroupCover.monodromy_sheet sheetSubgroup hcover a (p.map g)).trans hp)
  have hmap : (p.trans l).map g = (p.map g).trans (l.map g) := by
    refine Quotient.inductionOn₂ p l (fun P L ↦ ?_)
    exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans P L g.continuous)
  have hsheet : PathSubgroupCover.sheet sheetSubgroup (a.trans ((p.trans l).map g)) =
      (hcover.monodromy (l.map g) w).val := by
    calc
      _ = (hcover.monodromy ((p.trans l).map g) u).val :=
        (PathSubgroupCover.monodromy_sheet sheetSubgroup hcover a ((p.trans l).map g)).symm
      _ = _ := by rw [hmap, hcover.monodromy_trans_apply, hw]
  let attachSheet (y : MarkedFullBaseGlobalSheet.Total) := attach (.inl y)
  have hinj : Function.Injective attachSheet := fun _ _ he ↦
    Sum.inl_injective (Quotient.exact he : pointLabel (.inl _) = pointLabel (.inl _))
  have hcompare := printed_fibre_path_endpoints_eq_iff hcover h b (p.trans l) p
  dsimp only at hcompare
  change (C.monodromy (p.trans l) x).val.val = (C.monodromy p x).val.val ↔
    _ at hcompare
  rw [C.monodromy_trans_apply] at hcompare
  constructor
  · intro hfix
    have he := hcompare.mp (congrArg (fun y ↦ y.val.val) hfix)
    apply Subtype.ext
    exact hsheet.symm.trans ((hinj (congrArg Subtype.val he)).trans hp)
  · intro hfix
    apply Subtype.ext
    apply Subtype.ext
    apply hcompare.mpr
    apply Subtype.ext
    exact congrArg attachSheet (hsheet.trans ((congrArg Subtype.val hfix).trans hp.symm))

#print axioms printed_global_vertical_stabilizer_aux

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal.MarkedCompactFibreProofs
