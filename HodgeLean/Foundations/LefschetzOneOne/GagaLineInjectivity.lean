module

public import HodgeLean.Foundations.LefschetzOneOne.GagaLocalComparison
public import HodgeLean.Foundations.LefschetzOneOne.GagaPresentationReductions
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PullbackFrames

@[expose] public section

/-! # Injective morphism comparison for algebraic lines -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Analytification detects equality of morphisms between algebraic line modules. -/
theorem analytify_line_map_injective (M N : Line X.left) :
    Function.Injective (fun f : M.module ⟶ N.module ↦ (analytifyModules X).map f) := by
  intro f g hfg
  change (analytifyModules X).map f = (analytifyModules X).map g at hfg
  apply module_hom_ext_local f g
  intro x
  let F := M.frameCover
  let G := N.frameCover
  obtain ⟨i, hi⟩ := F.covers x
  obtain ⟨j, hj⟩ := G.covers x
  let U := F.opens i ⊓ G.opens j
  exact ⟨U, ⟨hi, hj⟩, analytify_map_eq_on_frame_open X f g hfg U
    (F.frameOn i U inf_le_left) (G.frameOn j U inf_le_right)⟩

/-- The fixed presentation comparison is injective for every pair of finite line sums. -/
theorem presentationHomComparison_injective (P Q : GagaLineSum X.left) :
    Function.Injective (fun f : P.module ⟶ Q.module ↦ (analytifyModules X).map f) :=
  lineSumMapInjective X P Q (fun i j ↦ analytify_line_map_injective X (P.line i) (Q.line j))

#print axioms analytify_line_map_injective
#print axioms presentationHomComparison_injective
end HodgeLean.Foundations.LefschetzOneOne
