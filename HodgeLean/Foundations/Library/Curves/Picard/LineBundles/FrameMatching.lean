module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.FrameCocycle
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingDual

@[expose] public section

/-! # Matching coordinates of an actual sheaf

The given geometric frames read each section in compatible local coordinates.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme} {M : X.Modules}

theorem module_res_res {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W)
    (s : Γ(M, W)) : M.presheaf.map (homOfLE hUV).op
      (M.presheaf.map (homOfLE hVW).op s) =
    M.presheaf.map (homOfLE (hUV.trans hVW)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem FrameCover.coordinate_change (F : FrameCover M) (i j : F.I) (V : X.Opens)
    (hi : V ≤ F.opens i) (hj : V ≤ F.opens j) (s : Γ(M, V)) :
    F.coordinate j V hj s = (F.cocycle.value i j V hi hj : Γ(X, V)) *
      F.coordinate i V hi s := by
  have hh := linearFrame_apply (F.change i j V hi hj) (F.coordinate i V hi s)
  change F.coordinate j V hj ((F.coordinate i V hi).symm (F.coordinate i V hi s)) =
    F.coordinate i V hi s * (F.cocycle.value i j V hi hj : Γ(X, V)) at hh
  rw [LinearEquiv.symm_apply_apply] at hh
  exact hh.trans (mul_comm _ _)

/-- Read the compatible local coordinates of an actual module section. -/
def FrameCover.toMatching (F : FrameCover M) (V : X.Opens) (s : Γ(M, V)) :
    Matching F.cocycle V where
  value i := F.coordinate i (V ⊓ F.opens i) inf_le_right
    (M.presheaf.map (homOfLE inf_le_left).op s)
  compatible i j := by
    change X.presheaf.map _ (F.coordinate j _ _ _) =
      _ * X.presheaf.map _ (F.coordinate i _ _ _)
    rw [← F.naturality j _ _ inf_le_right inf_le_right,
      ← F.naturality i _ _ inf_le_right (inf_le_left.trans inf_le_right)]
    simp only [module_res_res]
    exact F.coordinate_change i j _ (inf_le_left.trans inf_le_right) inf_le_right _

/-- Coordinates preserve module addition and scalar multiplication. -/
def FrameCover.toMatchingLinear (F : FrameCover M) (V : X.Opens) :
    Γ(M, V) →ₗ[Γ(X, V)] Matching F.cocycle V where
  toFun := F.toMatching V
  map_add' s t := by
    ext i
    change F.coordinate i _ _ (M.presheaf.map _ (s + t)) = _ + _
    rw [map_add, map_add]
    rfl
  map_smul' a s := by
    ext i
    change F.coordinate i _ _ (M.presheaf.map _ (a • s)) = _
    rw [Scheme.Modules.map_smul, map_smul]
    rfl

/-- Reading section coordinates commutes with restriction. -/
theorem FrameCover.toMatching_restrict (F : FrameCover M) {V W : X.Opens}
    (h : W ≤ V) (s : Γ(M, V)) :
    F.toMatching W (M.presheaf.map (homOfLE h).op s) =
      Matching.restrict h (F.toMatching V s) := by
  ext i
  change F.coordinate i _ _ (M.presheaf.map _ (M.presheaf.map _ s)) =
    X.presheaf.map _ (F.coordinate i _ _ (M.presheaf.map _ s))
  rw [← F.naturality i _ _ inf_le_right inf_le_right]
  simp only [module_res_res]

/-- The given frames detect equality of module sections. -/
theorem FrameCover.toMatching_injective (F : FrameCover M) (V : X.Opens) :
    Function.Injective (F.toMatching V) := by
  intro s t h
  apply TopCat.Sheaf.eq_of_locally_eq' (F := ⟨M.presheaf, M.isSheaf⟩)
    (fun i => V ⊓ F.opens i) V (fun _ => homOfLE inf_le_left)
    (Matching.chart_cover F.cocycle V)
  intro i
  exact (F.coordinate i _ inf_le_right).injective
    (congrArg (fun z => z.value i) h)

end HodgeLean.Foundations.Curves.Picard.LineBundles
