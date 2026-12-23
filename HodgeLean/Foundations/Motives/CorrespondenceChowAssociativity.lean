module

public import HodgeLean.Foundations.Motives.CorrespondenceChowComposition
public import HodgeLean.Foundations.Motives.CorrespondenceProductSquares

@[expose] public section

/-! # Associativity of Chow correspondence composition
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- Both parenthesizations integrate the same triple product on the four-factor scheme. -/
theorem compose_assoc (X Y Z W : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    [IsIntegral W.left] [Smooth W.hom] [IsProjective W.hom]
    (Γ : a3i_ChowTotal (gagam_product X Y).left)
    (Δ : a3i_ChowTotal (gagam_product Y Z).left)
    (Θ : a3i_ChowTotal (gagam_product Z W).left) :
    compose X Z W (compose X Y Z Γ Δ) Θ = compose X Y W Γ (compose Y Z W Δ Θ) := by
  let A := gagam_product X Y
  let B := gagam_product Y Z
  let C := gagam_product Z W
  let D := gagam_product X Z
  let E := gagam_product Y W
  let F := gagam_product X W
  let T := gagam_product A Z
  let U := gagam_product B W
  let V := gagam_product D W
  let H := gagam_product A W
  let Q := gagam_product T W
  let a : T ⟶ A := CartesianMonoidalCategory.fst A Z
  let b : T ⟶ B := a2_p23 X Y Z
  let c : T ⟶ D := a2_p13 X Y Z
  let d : U ⟶ B := CartesianMonoidalCategory.fst B W
  let e : U ⟶ C := a2_p23 Y Z W
  let f : U ⟶ E := a2_p13 Y Z W
  let g : V ⟶ D := CartesianMonoidalCategory.fst D W
  let h : V ⟶ C := a2_p23 X Z W
  let i : V ⟶ F := a2_p13 X Z W
  let j : H ⟶ A := CartesianMonoidalCategory.fst A W
  let k : H ⟶ E := a2_p23 X Y W
  let l : H ⟶ F := a2_p13 X Y W
  let r : Q ⟶ T := CartesianMonoidalCategory.fst T W
  let s : Q ⟶ V := a2g_prodMap c W
  let t : Q ⟶ U := a2g_prodMap b W
  let u : Q ⟶ H := a2g_prodMap a W
  haveI : Flat a.left := by change Flat (Limits.pullback.fst A.hom Z.hom); infer_instance
  haveI : Flat d.left := by change Flat (Limits.pullback.fst B.hom W.hom); infer_instance
  haveI : Flat g.left := by change Flat (Limits.pullback.fst D.hom W.hom); infer_instance
  haveI : Flat j.left := by change Flat (Limits.pullback.fst A.hom W.hom); infer_instance
  haveI : Flat r.left := by change Flat (Limits.pullback.fst T.hom W.hom); infer_instance
  have hb := a2g_isPullback_p23 (X := X) (Y := Y) (Z := Z)
  have he := a2g_isPullback_p23 (X := Y) (Y := Z) (Z := W)
  have hh := a2g_isPullback_p23 (X := X) (Y := Z) (Z := W)
  have hk := a2g_isPullback_p23 (X := X) (Y := Y) (Z := W)
  haveI : Flat b.left := MorphismProperty.of_isPullback hb.flip (inferInstance : Flat X.hom)
  haveI : Flat e.left := MorphismProperty.of_isPullback he.flip (inferInstance : Flat Y.hom)
  haveI : Flat h.left := MorphismProperty.of_isPullback hh.flip (inferInstance : Flat X.hom)
  haveI : Flat k.left := MorphismProperty.of_isPullback hk.flip (inferInstance : Flat X.hom)
  have hc := a2g_isPullback_prodMap (CartesianMonoidalCategory.fst X Y) (Z := Z)
  have hf := a2g_isPullback_prodMap (CartesianMonoidalCategory.fst Y Z) (Z := W)
  haveI : Flat (CartesianMonoidalCategory.fst X Y).left := by
    change Flat (Limits.pullback.fst X.hom Y.hom); infer_instance
  haveI : Flat c.left := MorphismProperty.of_isPullback hc (inferInstance : Flat (CartesianMonoidalCategory.fst X Y).left)
  haveI : Flat (CartesianMonoidalCategory.fst Y Z).left := by
    change Flat (Limits.pullback.fst Y.hom Z.hom); infer_instance
  haveI : Flat f.left := MorphismProperty.of_isPullback hf (inferInstance : Flat (CartesianMonoidalCategory.fst Y Z).left)
  have hs := a2g_isPullback_prodMap c (Z := W)
  have ht := a2g_isPullback_prodMap b (Z := W)
  have hu := a2g_isPullback_prodMap a (Z := W)
  haveI : Flat s.left := MorphismProperty.of_isPullback hs (inferInstance : Flat c.left)
  haveI : Flat t.left := MorphismProperty.of_isPullback ht (inferInstance : Flat b.left)
  haveI : Flat u.left := MorphismProperty.of_isPullback hu (inferInstance : Flat a.left)
  haveI : IsProper c.left := proper_of_projective_over c
  haveI : IsProper f.left := proper_of_projective_over f
  haveI : IsProper i.left := proper_of_projective_over i
  haveI : IsProper l.left := proper_of_projective_over l
  haveI : IsProper s.left := proper_of_projective_over s
  haveI : IsProper u.left := proper_of_projective_over u
  have hbase : IsPullback a.left b.left (CartesianMonoidalCategory.snd X Y).left
      (CartesianMonoidalCategory.fst Y Z).left :=
    a2g_isPullback_prodMap (CartesianMonoidalCategory.snd X Y)
  have hright : IsPullback t.left u.left f.left k.left :=
    (prodMap_isPullback a b (CartesianMonoidalCategory.snd X Y)
      (CartesianMonoidalCategory.fst Y Z) hbase W).flip
  have hA := correspondence_product_dimension X Y (dim X.left) (dim Y.left) rfl rfl
  have hB := correspondence_product_dimension Y Z (dim Y.left) (dim Z.left) rfl rfl
  have hD := correspondence_product_dimension X Z (dim X.left) (dim Z.left) rfl rfl
  have hE := correspondence_product_dimension Y W (dim Y.left) (dim W.left) rfl rfl
  have hT := correspondence_product_dimension A Z (dim X.left + dim Y.left) (dim Z.left) hA rfl
  have hU := correspondence_product_dimension B W (dim Y.left + dim Z.left) (dim W.left) hB rfl
  have hV := correspondence_product_dimension D W (dim X.left + dim Z.left) (dim W.left) hD rfl
  have hH := correspondence_product_dimension A W (dim X.left + dim Y.left) (dim W.left) hA rfl
  have hQ := correspondence_product_dimension T W ((dim X.left + dim Y.left) + dim Z.left) (dim W.left) hT rfl
  let P := a3i_chowMul T.left (flat T A a Γ) (flat T B b Δ)
  let R := a3i_chowMul U.left (flat U B d Δ) (flat U C e Θ)
  have hbcL := flat_base_change_total ((dim X.left + dim Y.left) + dim Z.left)
    (dim X.left + dim Z.left) (((dim X.left + dim Y.left) + dim Z.left) + dim W.left)
    ((dim X.left + dim Z.left) + dim W.left) hT hD hQ hV (by omega) (by omega) (by omega)
    c g r s hs P
  have hbcR := flat_base_change_total ((dim Y.left + dim Z.left) + dim W.left)
    (dim Y.left + dim W.left) (((dim X.left + dim Y.left) + dim Z.left) + dim W.left)
    ((dim X.left + dim Y.left) + dim W.left) hU hE hQ hH (by omega) (by omega) (by omega)
    f k t u hright R
  have hΓ : u ≫ j = r ≫ a := CartesianMonoidalCategory.lift_fst _ _
  have hΔ : t ≫ d = r ≫ b := CartesianMonoidalCategory.lift_fst _ _
  have hΘ : s ≫ h = t ≫ e := by
    dsimp [s, h, t, e, c, b, A, B, C, D, E, F, T, U, V, H, Q, a2g_prodMap, a2_p13, a2_p23, gagam_product]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst_assoc,
        CartesianMonoidalCategory.lift_snd_assoc]
  have hp : s ≫ i = u ≫ l := by
    dsimp [s, i, u, l, c, a, A, B, C, D, E, F, T, U, V, H, Q, a2g_prodMap, a2_p13, gagam_product]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst_assoc,
        CartesianMonoidalCategory.lift_snd_assoc]
  let G := flat Q T r (flat T A a Γ)
  let D' := flat Q T r (flat T B b Δ)
  let T' := flat Q U t (flat U C e Θ)
  have hfΓ : flat Q H u (flat H A j Γ) = G := by
    change flat Q H u (flat H A j Γ) = flat Q T r (flat T A a Γ)
    rw [← flat_comp u j, ← flat_comp r a, hΓ]
  have hfΔ : flat Q U t (flat U B d Δ) = D' := by
    change flat Q U t (flat U B d Δ) = flat Q T r (flat T B b Δ)
    rw [← flat_comp t d, ← flat_comp r b, hΔ]
  have hfΘ : flat Q V s (flat V C h Θ) = T' := by
    change flat Q V s (flat V C h Θ) = flat Q U t (flat U C e Θ)
    rw [← flat_comp s h, ← flat_comp t e, hΘ]
  have hmL : flat Q T r P = a3i_chowMul Q.left G D' := flat_fst_chowMul T W _ _
  have hmR : flat Q U t R = a3i_chowMul Q.left D' T' := by
    have hm := flat_prodMap_chowMul T B X W b
      (a2g_fst A Z ≫ a2g_fst X Y) hb (flat U B d Δ) (flat U C e Θ)
    change flat Q U t R = a3i_chowMul Q.left (flat Q U t (flat U B d Δ)) T' at hm
    rwa [hfΔ] at hm
  have hpush (v : a3i_ChowTotal Q.left) : push Q F (s ≫ i) v = push Q F (u ≫ l) v := by
    exact congrArg (cycleQuotient F.left)
      (a2g_pushforward_congr (congrArg (fun m : Q ⟶ F => m.left) hp) v.out)
  have hL : compose X Z W (compose X Y Z Γ Δ) Θ =
      push Q F (s ≫ i) (a3i_chowMul Q.left (a3i_chowMul Q.left G D') T') := by
    change push V F i (a3i_chowMul V.left (flat V D g (push T D c P)) (flat V C h Θ)) = _
    rw [hbcL, ← chow_projection_formula_total s (flat Q T r P) (flat V C h Θ),
      ← push_comp s i, hmL, hfΘ]
  have hR : compose X Y W Γ (compose Y Z W Δ Θ) =
      push Q F (u ≫ l) (a3i_chowMul Q.left (a3i_chowMul Q.left D' T') G) := by
    change push H F l (a3i_chowMul H.left (flat H A j Γ) (flat H E k (push U E f R))) = _
    rw [hbcR, a3i_chowMul_comm H, ← chow_projection_formula_total u (flat Q U t R) (flat H A j Γ),
      ← push_comp u l, hmR, hfΓ]
  rw [hL, hR, hpush]
  apply congrArg (push Q F (u ≫ l))
  exact (a3i_chowMul_assoc Q G D' T').trans (a3i_chowMul_comm Q G (a3i_chowMul Q.left D' T'))

end HodgeLean.Foundations.Motives
