module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreSeamProofs

/-! Implication from the global covering and printed monodromy agreement to a marked
centred patch and the signed regular graph relation. Centre uniqueness is a separate
obligation. -/

@[expose] public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedMovingDiscFill
open MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre radius
  powered_positions_separated sheetSubgroup)

local notation "B" => boundary_punctured 17

namespace MarkedCompactFibreSeam

/-- Build the centred patch with the given regular sheet at its marked model point.
Source: `moving_disc_sheet_comparison` and `moving_disc_full_loop_range_aux`. -/
theorem patch_through_marked_sheet
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20)
    (s : PowerDisc.Punctured) (w : MarkedFullBaseGlobalSheet.Total)
    (hw : MarkedFullBaseGlobalSheet.projection w =
      movingDiscChart b (powered_positions_separated b).1 (powered_positions_separated b).2
        (canonicalPatchParameter b) j (⟨canonicalPatchParameter b, Joined.refl _⟩, s)) :
    ∃ a : Patch, a.centre = b ∧ a.parameter.val = b ∧ a.label = j ∧
      (discModelPoint a.sheet).1.val = a.parameter ∧
      (discModelPoint a.sheet).2.val ^ 2 = s.val ∧
      seam a (discModelPoint a.sheet) = w :=
  patch_through_marked_sheet_aux hcover h b j s w hw


/-- A single signed seam match gives the graph relation throughout the punctured disc.
Source: `IsCoveringMap.eq_of_comp_eq` and the based regular lift endpoint formula. -/
theorem printed_signed_seam_graph
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20)
    (f : C(PowerDisc.Disc, (centreCover b).C)) (d : C(PowerDisc.Disc, PowerDisc.Disc))
    (hd₀ : d ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩)
    (hf : ∀ z, (centreCover b).map (f z) =
      ((MarkedFullBaseChart.position b j + (radius b : ℂ) * (d z).val ^ 2 : ℂ) : OnePoint ℂ))
    (hr : ∀ z : PowerDisc.Punctured, f (fillCoordinate z) ∈ (centreCover b).puncturedSurface)
    (L : C((centreCover b).puncturedSurface, MarkedFullBaseGlobalSheet.Total))
    (hL₀ : L (Classical.choose (h b)).val = PathSubgroupCover.sheet sheetSubgroup (infinityPath b))
    (hL : MarkedFullBaseGlobalSheet.projection ∘ L = includeCentre b ∘ (centreCover b).puncturedMap)
    (a : Patch) (ha : a.centre = b) (u : pathComponent a.parameter)
    (hu₀ : u.val = a.parameter) (hu : u.val.val = b) (hj : a.label = j)
    (flip : Bool) (hg : ∀ z, z.val ≠ 0 → (signedPatchCoordinate flip d z).val ≠ 0)
    (z₀ : PowerDisc.Punctured)
    (hmatch : seam a (u, puncturedCoordinate (signedPatchCoordinate flip d) hg z₀) =
      L ⟨f (fillCoordinate z₀), hr z₀⟩) :
    (signedPatchCoordinate flip d) ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ ∧
      ∀ z, z.val ≠ 0 → (signedPatchCoordinate flip d z).val ≠ 0 ∧
        (f z, attachedFibreDisc a u hu (signedPatchCoordinate flip d z)) ∈
          printedFibrePathGraph h b :=
  printed_signed_seam_graph_aux hcover h b j f d hd₀ hf hr L hL₀ hL a ha u hu₀ hu hj flip hg z₀ hmatch


-- Read the actual attachment's marked endpoint without the constructor.
example (a : Patch) : seam a (discModelPoint a.sheet) = a.sheet.val.2 := by
  unfold seam
  rw [a.based]

end MarkedCompactFibreSeam
end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal
