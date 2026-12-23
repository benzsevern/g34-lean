module

public import HodgeLean.Foundations.LefschetzOneOne.GagaTensorLocalArrow
public import HodgeLean.Foundations.LefschetzOneOne.GagaLocalArrowGluing
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorLineFaithfulness

@[expose] public section

/-! # Global reconstruction of arrows after tensoring by a line -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne
variable {X : Scheme} {M N P : X.Modules}

/-- Actual tensor arrows lift through any three specified rank-one frame covers. -/
theorem tensorMap_right_surjective_of_frames (F : FrameCover M) (G : FrameCover N)
    (H : FrameCover P) :
    Function.Surjective (fun f : M ⟶ N ↦ tensorMap f (𝟙 P)) := by
  intro h
  let I := F.I × G.I × H.I
  let U : I → X.Opens := fun i ↦ F.opens i.1 ⊓ (G.opens i.2.1 ⊓ H.opens i.2.2)
  have hU : ∀ x : X, ∃ i, x ∈ U i := by
    intro x
    obtain ⟨i, hi⟩ := F.covers x
    obtain ⟨j, hj⟩ := G.covers x
    obtain ⟨k, hk⟩ := H.covers x
    exact ⟨(i,j,k), hi,hj,hk⟩
  let a : ∀ i V, V ≤ U i → Γ(M, V) →ₗ[Γ(X, V)] Γ(N, V) := fun i V hi ↦
    tensorLocalArrow F G H i.1 i.2.1 i.2.2 V (hi.trans inf_le_left)
      (hi.trans (inf_le_right.trans inf_le_left)) (hi.trans (inf_le_right.trans inf_le_right)) h
  have ha : ∀ i V W (hV : V ≤ U i) (hW : W ≤ U i) (hWV : W ≤ V) (s : Γ(M, V)),
      a i W hW (M.presheaf.map (homOfLE hWV).op s) =
        N.presheaf.map (homOfLE hWV).op (a i V hV s) := by
    intro i V W hV hW hWV s
    exact tensorLocalArrow_restrict F G H i.1 i.2.1 i.2.2 V W _ _ _ hWV h s
  have hab : ∀ i j V (hi : V ≤ U i) (hj : V ≤ U j) (s : Γ(M, V)),
      a i V hi s = a j V hj s := by
    intro i j V hi hj s
    exact tensorLocalArrow_independent F G H i.1 j.1 i.2.1 j.2.1 i.2.2 j.2.2 V
      _ _ _ _ _ _ h s
  let f := glueLocalArrow U hU a ha hab
  refine ⟨f, ?_⟩
  change tensorMap f (𝟙 P) = h
  apply tensor_hom_ext
  intro V s t
  rw [tensorMap_section]
  change tensorSection N P V (f.app V s) t = h.app V (tensorSection M P V s t)
  apply localArrow_section_ext U hU V
  intro i
  rw [tensorSection_restrict]
  have hn : (tensor N P).presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op
      (h.app V (tensorSection M P V s t)) =
      h.app (V ⊓ U i) ((tensor M P).presheaf.map (homOfLE inf_le_left).op
        (tensorSection M P V s t)) :=
    (PresheafOfModules.naturality_apply h.val (homOfLE inf_le_left).op _).symm
  rw [hn, tensorSection_restrict]
  have hf : N.presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op (f.app V s) =
      a i (V ⊓ U i) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op s) :=
    gluedLocalArrowSection_restrict U hU a ha hab V s i
  rw [hf]
  exact tensorLocalArrow_pure F G H i.1 i.2.1 i.2.2 (V ⊓ U i) _ _ _ h _ _

/-- Tensoring by any actual algebraic line compares all arrows between actual algebraic lines bijectively. -/
theorem tensorMap_right_line_bijective (M N P : Line X) :
    Function.Bijective (fun f : M.module ⟶ N.module ↦ tensorMap f (𝟙 P.module)) :=
  ⟨fun _ _ h ↦ tensorMap_right_line_injective M N P _ _ h,
    tensorMap_right_surjective_of_frames M.frameCover N.frameCover P.frameCover⟩

#print axioms tensorMap_right_surjective_of_frames
#print axioms tensorMap_right_line_bijective
end HodgeLean.Foundations.LefschetzOneOne
