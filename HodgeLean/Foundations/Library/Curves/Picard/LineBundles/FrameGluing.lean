module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.FrameMatching
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingContraction

@[expose] public section

/-! # Reconstruction from local section coordinates

Unique gluing in the actual module sheaf inverts the coordinate map.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme} {M : X.Modules}

/-- Compatible frame coordinates glue to an actual module section. -/
theorem FrameCover.toMatching_surjective (F : FrameCover M) (V : X.Opens) :
    Function.Surjective (F.toMatching V) := by
  intro s
  let sf (i : F.I) : Γ(M, V ⊓ F.opens i) :=
    (F.coordinate i _ inf_le_right).symm (s.value i)
  have hs : ∀ i j,
      M.presheaf.map (homOfLE (inf_le_left :
        (V ⊓ F.opens i) ⊓ (V ⊓ F.opens j) ≤ V ⊓ F.opens i)).op (sf i) =
      M.presheaf.map (homOfLE inf_le_right).op (sf j) := by
    intro i j
    let W := (V ⊓ F.opens i) ⊓ (V ⊓ F.opens j)
    have hi : W ≤ F.opens i := inf_le_left.trans inf_le_right
    have hj : W ≤ F.opens j := inf_le_right.trans inf_le_right
    apply (F.coordinate j W hj).injective
    rw [F.coordinate_change i j W hi hj,
      F.naturality i (V ⊓ F.opens i) W inf_le_right hi inf_le_left,
      F.naturality j (V ⊓ F.opens j) W inf_le_right hj inf_le_right]
    change (F.cocycle.value i j W hi hj : Γ(X, W)) *
      X.presheaf.map (homOfLE inf_le_left).op
        (F.coordinate i _ inf_le_right ((F.coordinate i _ inf_le_right).symm (s.value i))) =
      X.presheaf.map (homOfLE inf_le_right).op
        (F.coordinate j _ inf_le_right ((F.coordinate j _ inf_le_right).symm (s.value j)))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact (Matching.compatible_on s i j W
      (inf_le_left.trans inf_le_left) hi hj).symm
  obtain ⟨a, ha, -⟩ := TopCat.Sheaf.existsUnique_gluing' (F := ⟨M.presheaf, M.isSheaf⟩)
    (fun i => V ⊓ F.opens i) V (fun _ => homOfLE inf_le_left)
    (Matching.chart_cover F.cocycle V) sf hs
  refine ⟨a, ?_⟩
  ext i
  change F.coordinate i _ inf_le_right (M.presheaf.map (homOfLE inf_le_left).op a) = _
  rw [ha i]
  exact LinearEquiv.apply_symm_apply _ _

/-- The actual sheaf is isomorphic to its matching-coordinate reconstruction. -/
def FrameCover.matchingIso (F : FrameCover M) : M ≅ Matching.sheaf F.cocycle := by
  apply (SheafOfModules.fullyFaithfulForget _).preimageIso
  refine PresheafOfModules.isoMk (fun V => ?_) ?_
  · change ModuleCat.of Γ(X, V.unop) Γ(M, V.unop) ≅
      ModuleCat.of Γ(X, V.unop) (Matching F.cocycle V.unop)
    exact (LinearEquiv.ofBijective (F.toMatchingLinear V.unop)
      ⟨F.toMatching_injective V.unop, F.toMatching_surjective V.unop⟩).toModuleIso
  · intro V W f
    ext s
    exact F.toMatching_restrict f.unop.le s

/-- A tensor inverse of any actual locally rank-one module sheaf. -/
def Line.dual (L : Line X) : Line X := Matching.line L.frameCover.cocycle.dual

/-- Evaluation of an actual line against its constructed tensor inverse. -/
def Line.contraction (L : Line X) : tensor L.module L.dual.module ≅ unit X :=
  tensorIso L.frameCover.matchingIso (Iso.refl _) ≪≫
    Matching.contraction L.frameCover.cocycle

end HodgeLean.Foundations.Curves.Picard.LineBundles
