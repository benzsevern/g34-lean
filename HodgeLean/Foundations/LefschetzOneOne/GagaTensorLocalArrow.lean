module

public import HodgeLean.Foundations.LefschetzOneOne.GagaTensorSectionCoordinates

@[expose] public section

/-! # Local reconstruction of an actual tensor arrow -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne
variable {X : Scheme} {M N P : X.Modules}

/-- Read the scalar of a tensor arrow on the two specified unit-coordinate sections. -/
def tensorArrowCoefficient (F : FrameCover M) (G : FrameCover N) (H : FrameCover P)
    (i : F.I) (j : G.I) (k : H.I) (V : X.Opens)
    (hi : V ≤ F.opens i) (hj : V ≤ G.opens j) (hk : V ≤ H.opens k)
    (h : tensor M P ⟶ tensor N P) : Γ(X, V) :=
  tensorSectionCoordinate G H j k V hj hk (h.app V (tensorSection M P V
    ((F.coordinate i V hi).symm 1) ((H.coordinate k V hk).symm 1)))

/-- The scalar of the tensor arrow gives a linear arrow in the original two frames. -/
def tensorLocalArrow (F : FrameCover M) (G : FrameCover N) (H : FrameCover P)
    (i : F.I) (j : G.I) (k : H.I) (V : X.Opens)
    (hi : V ≤ F.opens i) (hj : V ≤ G.opens j) (hk : V ≤ H.opens k)
    (h : tensor M P ⟶ tensor N P) : Γ(M, V) →ₗ[Γ(X, V)] Γ(N, V) :=
  (F.coordinate i V hi).toLinearMap.smulRight
    ((G.coordinate j V hj).symm (tensorArrowCoefficient F G H i j k V hi hj hk h))

/-- Every pure section is its coordinate times the unit-coordinate pure section. -/
theorem tensorSection_eq_smul_generator (F : FrameCover M) (H : FrameCover P)
    (i : F.I) (k : H.I) (V : X.Opens) (hi : V ≤ F.opens i) (hk : V ≤ H.opens k)
    (s : Γ(M, V)) (t : Γ(P, V)) :
    tensorSection M P V s t = (F.coordinate i V hi s * H.coordinate k V hk t) •
      tensorSection M P V ((F.coordinate i V hi).symm 1) ((H.coordinate k V hk).symm 1) := by
  apply (tensorSectionCoordinate F H i k V hi hk).injective
  rw [map_smul, tensorSectionCoordinate_pure, tensorSectionCoordinate_pure,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, one_mul]
  exact (mul_one _).symm

/-- The reconstructed local arrow retains the specified tensor arrow on every pure section. -/
theorem tensorLocalArrow_pure (F : FrameCover M) (G : FrameCover N) (H : FrameCover P)
    (i : F.I) (j : G.I) (k : H.I) (V : X.Opens)
    (hi : V ≤ F.opens i) (hj : V ≤ G.opens j) (hk : V ≤ H.opens k)
    (h : tensor M P ⟶ tensor N P) (s : Γ(M, V)) (t : Γ(P, V)) :
    tensorSection N P V (tensorLocalArrow F G H i j k V hi hj hk h s) t =
      h.app V (tensorSection M P V s t) := by
  apply (tensorSectionCoordinate G H j k V hj hk).injective
  rw [tensorSectionCoordinate_pure]
  change (G.coordinate j V hj)
      (F.coordinate i V hi s • (G.coordinate j V hj).symm
        (tensorArrowCoefficient F G H i j k V hi hj hk h)) * H.coordinate k V hk t = _
  rw [map_smul, LinearEquiv.apply_symm_apply]
  rw [tensorSection_eq_smul_generator F H i k V hi hk s t, Scheme.Modules.Hom.app_smul, map_smul]
  change (F.coordinate i V hi s * tensorArrowCoefficient F G H i j k V hi hj hk h) *
    H.coordinate k V hk t = (F.coordinate i V hi s * H.coordinate k V hk t) *
      tensorArrowCoefficient F G H i j k V hi hj hk h
  exact mul_right_comm _ _ _

/-- Local tensor reconstructions agree on every common subordinate open. -/
theorem tensorLocalArrow_independent (F : FrameCover M) (G : FrameCover N) (H : FrameCover P)
    (i i' : F.I) (j j' : G.I) (k k' : H.I) (V : X.Opens)
    (hi : V ≤ F.opens i) (hj : V ≤ G.opens j) (hk : V ≤ H.opens k)
    (hi' : V ≤ F.opens i') (hj' : V ≤ G.opens j') (hk' : V ≤ H.opens k')
    (h : tensor M P ⟶ tensor N P) (s : Γ(M, V)) :
    tensorLocalArrow F G H i j k V hi hj hk h s =
      tensorLocalArrow F G H i' j' k' V hi' hj' hk' h s := by
  apply tensorSection_right_generator_injective G H j k V hj hk
  exact (tensorLocalArrow_pure F G H i j k V hi hj hk h s _).trans
    (tensorLocalArrow_pure F G H i' j' k' V hi' hj' hk' h s _).symm

/-- Local tensor reconstruction commutes with actual restriction of sections. -/
theorem tensorLocalArrow_restrict (F : FrameCover M) (G : FrameCover N) (H : FrameCover P)
    (i : F.I) (j : G.I) (k : H.I) (V W : X.Opens)
    (hi : V ≤ F.opens i) (hj : V ≤ G.opens j) (hk : V ≤ H.opens k)
    (hWV : W ≤ V) (h : tensor M P ⟶ tensor N P) (s : Γ(M, V)) :
    tensorLocalArrow F G H i j k W (hWV.trans hi) (hWV.trans hj) (hWV.trans hk) h
        (M.presheaf.map (homOfLE hWV).op s) =
      N.presheaf.map (homOfLE hWV).op (tensorLocalArrow F G H i j k V hi hj hk h s) := by
  apply tensorSection_right_generator_injective G H j k W (hWV.trans hj) (hWV.trans hk)
  let t := (H.coordinate k V hk).symm 1
  have ht : P.presheaf.map (homOfLE hWV).op t =
      (H.coordinate k W (hWV.trans hk)).symm 1 := by
    rw [FrameCover.inverse_naturality]
    exact congrArg (H.coordinate k W (hWV.trans hk)).symm (map_one _)
  dsimp only
  rw [tensorLocalArrow_pure, ← ht, ← tensorSection_restrict]
  calc
    _ = (tensor N P).presheaf.map (homOfLE hWV).op
        (h.app V (tensorSection M P V s t)) :=
      (PresheafOfModules.naturality_apply h.val (homOfLE hWV).op
        (tensorSection M P V s t))
    _ = _ := by
      rw [← tensorLocalArrow_pure F G H i j k V hi hj hk h s t,
        tensorSection_restrict]


#print axioms tensorLocalArrow_independent
#print axioms tensorLocalArrow_restrict

#print axioms tensorArrowCoefficient
#print axioms tensorLocalArrow
#print axioms tensorSection_eq_smul_generator
#print axioms tensorLocalArrow_pure
end HodgeLean.Foundations.LefschetzOneOne
