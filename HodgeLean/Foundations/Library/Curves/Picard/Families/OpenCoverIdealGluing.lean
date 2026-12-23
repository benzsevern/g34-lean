module

public import HodgeLean.Foundations.Library.Curves.Picard.Families.DirectedIdealGluing
public import HodgeLean.Foundations.Library.Curves.Picard.Families.OpenCoverRefinement

@[expose] public section

/-! # Ideal descent for arbitrary scheme open covers
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.Families
namespace OpenCoverIdealGluing
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme} (U : X.OpenCover) (J : ∀ i, (U.X i).IdealSheafData)
    (hJ : ∀ i j, (J i).comap (pullback.fst (U.f i) (U.f j)) =
      (J j).comap (pullback.snd (U.f i) (U.f j)))

include hJ in
/-- Compatible ideals have equal restrictions along any two maps to the same point of the cover.
Source: Mathlib, pullback.lift and Scheme.IdealSheafData.comap_comp. -/
theorem restriction_eq {W : Scheme} (i j : U.I₀) (f : W ⟶ U.X i) (g : W ⟶ U.X j)
    (h : f ≫ U.f i = g ≫ U.f j) : (J i).comap f = (J j).comap g := by
  have hh := congrArg (fun K => K.comap (pullback.lift f g h)) (hJ i j)
  simpa only [← Scheme.IdealSheafData.comap_comp, pullback.lift_fst, pullback.lift_snd] using hh

/-- The specified local ideal on each piece of the directed refinement.
Source: Mathlib, Scheme.IdealSheafData.comap. -/
def refinedIdeal (k : (OpenCoverRefinement.refinement U).I₀) :
    ((OpenCoverRefinement.refinement U).X k).IdealSheafData :=
  (J k.1).comap k.2.ι

include hJ in
/-- The refined ideals are compatible with the directed transition maps.
Source: restriction_eq and Scheme.Cover.LocallyDirected.trans_map. -/
theorem refinedIdeal_comap {i j : (OpenCoverRefinement.refinement U).I₀} (f : i ⟶ j) :
    (refinedIdeal U J j).comap
        ((OpenCoverRefinement.refinement U).functorOfLocallyDirected.map f) =
      refinedIdeal U J i := by
  let V := OpenCoverRefinement.refinement U
  change ((J j.1).comap j.2.ι).comap (V.functorOfLocallyDirected.map f) =
    (J i.1).comap i.2.ι
  rw [← Scheme.IdealSheafData.comap_comp]
  apply restriction_eq U J hJ
  change (V.functorOfLocallyDirected.map f ≫ j.2.ι) ≫ U.f j.1 = i.2.ι ≫ U.f i.1
  change (V.functorOfLocallyDirected.map f ≫ j.2.ι) ≫ U.f j.1 = V.f i
  rw [Category.assoc]
  exact V.trans_map f

variable [Small.{0} U.I₀]

/-- The actual descended ideal of a compatible family on an arbitrary open cover.
Source: DirectedIdealGluing.gluedIdeal and OpenCoverRefinement.refinement. -/
def gluedIdeal : X.IdealSheafData :=
  DirectedIdealGluing.gluedIdeal (OpenCoverRefinement.refinement U)
    (refinedIdeal U J) (refinedIdeal_comap U J hJ)

/-- The descended ideal retains every original ideal as its literal pullback.
Source: DirectedIdealGluing.gluedIdeal_comap; the top open in each cover component. -/
theorem gluedIdeal_comap (i : U.I₀) : (gluedIdeal U J hJ).comap (U.f i) = J i := by
  have hh := DirectedIdealGluing.gluedIdeal_comap (OpenCoverRefinement.refinement U)
    (refinedIdeal U J) (refinedIdeal_comap U J hJ) ⟨i, ⊤⟩
  change (gluedIdeal U J hJ).comap ((⊤ : (U.X i).Opens).ι ≫ U.f i) =
    (J i).comap (⊤ : (U.X i).Opens).ι at hh
  rw [Scheme.IdealSheafData.comap_comp] at hh
  have h := congrArg (fun K => K.comap (U.X i).topIso.inv) hh
  simpa only [← Scheme.IdealSheafData.comap_comp, Scheme.toIso_inv_ι, Scheme.toIso_inv_ι_assoc,
    Scheme.IdealSheafData.comap_id] using h

end OpenCoverIdealGluing
end HodgeLean.Foundations.Curves.Picard.Families
