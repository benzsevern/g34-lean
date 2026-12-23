module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionChow
public import HodgeLean.Foundations.Motives.CorrespondenceTotalBaseChange
public import HodgeLean.Foundations.Motives.CorrespondenceFunctoriality
public import HodgeLean.Foundations.Motives.CorrespondenceProjection

@[expose] public section

/-! # Functorial Chow action through the triple product
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- Triple-product composition acts by successive Chow actions in every total degree. -/
theorem chowAction_compose (X Y Z : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (Γ : a3i_ChowTotal (gagam_product X Y).left)
    (Δ : a3i_ChowTotal (gagam_product Y Z).left) (a : a3i_ChowTotal X.left) :
    chowAction X Z (compose X Y Z Γ Δ) a = chowAction Y Z Δ (chowAction X Y Γ a) := by
  let A := gagam_product X Y
  let B := gagam_product Y Z
  let C := gagam_product X Z
  let T := gagam_product A Z
  let p1 : A ⟶ X := CartesianMonoidalCategory.fst X Y
  let p2 : A ⟶ Y := CartesianMonoidalCategory.snd X Y
  let q1 : C ⟶ X := CartesianMonoidalCategory.fst X Z
  let q2 : C ⟶ Z := CartesianMonoidalCategory.snd X Z
  let r1 : B ⟶ Y := CartesianMonoidalCategory.fst Y Z
  let r2 : B ⟶ Z := CartesianMonoidalCategory.snd Y Z
  let p12 : T ⟶ A := CartesianMonoidalCategory.fst A Z
  let p13 : T ⟶ C := a2_p13 X Y Z
  let p23 : T ⟶ B := a2_p23 X Y Z
  let z : T ⟶ Z := CartesianMonoidalCategory.snd A Z
  haveI : Flat p1.left := by change Flat (Limits.pullback.fst X.hom Y.hom); infer_instance
  haveI : Flat p2.left := by change Flat (Limits.pullback.snd X.hom Y.hom); infer_instance
  haveI : Flat q1.left := by change Flat (Limits.pullback.fst X.hom Z.hom); infer_instance
  haveI : Flat r1.left := by change Flat (Limits.pullback.fst Y.hom Z.hom); infer_instance
  haveI : Flat p12.left := by change Flat (Limits.pullback.fst A.hom Z.hom); infer_instance
  haveI : IsProper p2.left := by change IsProper (Limits.pullback.snd X.hom Y.hom); infer_instance
  haveI : IsProper q2.left := by change IsProper (Limits.pullback.snd X.hom Z.hom); infer_instance
  haveI : IsProper r2.left := by change IsProper (Limits.pullback.snd Y.hom Z.hom); infer_instance
  have hs13 : IsPullback p12.left p13.left p1.left q1.left := a2g_isPullback_prodMap p1
  have hs23 : IsPullback p12.left p23.left p2.left r1.left := a2g_isPullback_prodMap p2
  haveI : Flat p13.left := MorphismProperty.of_isPullback hs13 (inferInstance : Flat p1.left)
  haveI : Flat p23.left := MorphismProperty.of_isPullback hs23 (inferInstance : Flat p2.left)
  haveI : IsProper p13.left := MorphismProperty.of_isPullback (P := @IsProper) hs13 (by
    change IsProper (Limits.pullback.fst X.hom Y.hom); infer_instance)
  haveI : IsProper p23.left := MorphismProperty.of_isPullback hs23 (inferInstance : IsProper p2.left)
  have hx : p13 ≫ q1 = p12 ≫ p1 := CartesianMonoidalCategory.lift_fst _ _
  have hz13 : p13 ≫ q2 = z := CartesianMonoidalCategory.lift_snd _ _
  have hz23 : p23 ≫ r2 = z := CartesianMonoidalCategory.lift_snd _ _
  have hflat : flat T C p13 (flat C X q1 a) = flat T A p12 (flat A X p1 a) := by
    rw [← flat_comp p13 q1, ← flat_comp p12 p1, hx]
  let u := a3i_chowMul A.left (flat A X p1 a) Γ
  have hA := correspondence_product_dimension X Y (dim X.left) (dim Y.left) rfl rfl
  have hB := correspondence_product_dimension Y Z (dim Y.left) (dim Z.left) rfl rfl
  have hT := correspondence_product_dimension A Z (dim X.left + dim Y.left) (dim Z.left) hA rfl
  have hbc := flat_base_change_total (dim X.left + dim Y.left) (dim Y.left)
    ((dim X.left + dim Y.left) + dim Z.left) (dim Y.left + dim Z.left)
    hA rfl hT hB (by omega) (by omega) (by omega) p2 r1 p12 p23 hs23 u
  let v := a3i_chowMul T.left (flat T A p12 Γ) (flat T B p23 Δ)
  let c := flat T A p12 (flat A X p1 a)
  have hmul : flat T A p12 u = a3i_chowMul T.left c (flat T A p12 Γ) :=
    flat_fst_chowMul A Z _ Γ
  have hpush13 (b : a3i_ChowTotal T.left) : push T Z (p13 ≫ q2) b = push T Z z b := by
    exact congrArg (cycleQuotient Z.left)
      (a2g_pushforward_congr (congrArg (fun f : T ⟶ Z => f.left) hz13) b.out)
  have hpush23 (b : a3i_ChowTotal T.left) : push T Z (p23 ≫ r2) b = push T Z z b := by
    exact congrArg (cycleQuotient Z.left)
      (a2g_pushforward_congr (congrArg (fun f : T ⟶ Z => f.left) hz23) b.out)
  have hleft : chowAction X Z (compose X Y Z Γ Δ) a =
      push T Z z (a3i_chowMul T.left v c) := by
    change push C Z q2 (a3i_chowMul C.left (flat C X q1 a) (push T C p13 v)) = _
    rw [a3i_chowMul_comm C, ← chow_projection_formula_total p13 v (flat C X q1 a),
      ← push_comp p13 q2, hpush13, hflat]
  have hright : chowAction Y Z Δ (chowAction X Y Γ a) =
      push T Z z (a3i_chowMul T.left (a3i_chowMul T.left c (flat T A p12 Γ))
        (flat T B p23 Δ)) := by
    change push B Z r2 (a3i_chowMul B.left (flat B Y r1 (push A Y p2 u)) Δ) = _
    rw [hbc, ← chow_projection_formula_total p23 (flat T A p12 u) Δ,
      ← push_comp p23 r2, hpush23, hmul]
  rw [hleft, hright]
  apply congrArg (push T Z z)
  exact (a3i_chowMul_comm T v c).trans
    (a3i_chowMul_assoc T c (flat T A p12 Γ) (flat T B p23 Δ)).symm

end HodgeLean.Foundations.Motives
