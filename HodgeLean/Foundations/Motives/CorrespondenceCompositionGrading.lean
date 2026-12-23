module

public import HodgeLean.Foundations.Motives.CorrespondenceIntegerGrading

@[expose] public section

/-! # Integer grading of correspondence composition
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false in
/-- Triple-product composition adds arbitrary integer correspondence degrees.
Source: Fulton, Intersection Theory, second edition, §16.1. -/
theorem compose_mem_piece (X Y Z : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (nX nY nZ : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (hZ : dim Z.left = nZ) (r s : ℤ)
    (Γ : Correspondence X Y nX r) (Δ : Correspondence Y Z nY s) :
    compose X Y Z Γ.val Δ.val ∈ chowPiece (gagam_product X Z).left ((nX : ℤ) + (r + s)) := by
  let A := gagam_product X Y
  let B := gagam_product Y Z
  let T := gagam_product A Z
  let C := gagam_product X Z
  let p12 : T ⟶ A := CartesianMonoidalCategory.fst A Z
  let p23 : T ⟶ B := a2_p23 X Y Z
  let p13 : T ⟶ C := a2_p13 X Y Z
  haveI : Flat p12.left := by
    change Flat (Limits.pullback.fst A.hom Z.hom)
    infer_instance
  haveI : Flat p23.left := MorphismProperty.of_isPullback
    (a2g_isPullback_p23 (X := X) (Y := Y) (Z := Z)).flip (inferInstance : Flat X.hom)
  haveI : IsProper (p13.left ≫ C.hom) := by
    rw [Over.w p13]
    infer_instance
  haveI : IsProper p13.left := IsProper.of_comp p13.left C.hom
  have hA : dim A.left = nX + nY := correspondence_product_dimension X Y nX nY hX hY
  have hT : dim T.left = (nX + nY) + nZ :=
    correspondence_product_dimension A Z (nX + nY) nZ hA hZ
  have hC : dim C.left = nX + nZ := correspondence_product_dimension X Z nX nZ hX hZ
  let a := flat T A p12 Γ.val
  let b := flat T B p23 Δ.val
  have ha : a ∈ chowPiece T.left ((nX : ℤ) + r) :=
    flat_mem_piece_int p12 _ Γ.val Γ.property
  have hb : b ∈ chowPiece T.left ((nY : ℤ) + s) :=
    flat_mem_piece_int p23 _ Δ.val Δ.property
  have hab := chowMul_mem_piece_int T ((nX : ℤ) + r) ((nY : ℤ) + s) a b ha hb
  have heq : ((nX : ℤ) + r + ((nY : ℤ) + s)) + ((nX + nZ : ℕ) : ℤ) =
      ((nX : ℤ) + (r + s)) + (((nX + nY) + nZ : ℕ) : ℤ) := by
    push_cast
    omega
  exact push_mem_piece_int ((nX + nY) + nZ) (nX + nZ) hT hC
    ((nX : ℤ) + r + ((nY : ℤ) + s)) ((nX : ℤ) + (r + s)) heq p13
    (a3i_chowMul T.left a b) hab

end HodgeLean.Foundations.Motives
