module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.FrameCover

@[expose] public section

/-! # Transition units of section coordinates

Changes of actual linear frames determine a cocycle on the given cover.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- A linear automorphism of a ring is multiplication by its value at one. -/
theorem linearFrame_apply {R : Type*} [CommRing R] (e : R ≃ₗ[R] R) (a : R) :
    e a = a * e 1 := by
  simpa using e.map_smul a (1 : R)

/-- The unit specified by a linear automorphism of the rank-one free module. -/
def linearFrameScalar {R : Type*} [CommRing R] (e : R ≃ₗ[R] R) : Rˣ where
  val := e 1
  inv := e.symm 1
  val_inv := by
    have h := e.symm_apply_apply 1
    rw [linearFrame_apply] at h
    exact h
  inv_val := by
    have h := e.apply_symm_apply 1
    rw [linearFrame_apply] at h
    exact h

theorem linearFrameScalar_trans {R : Type*} [CommRing R] (e f : R ≃ₗ[R] R) :
    linearFrameScalar (e.trans f) = linearFrameScalar e * linearFrameScalar f := by
  apply Units.ext
  exact linearFrame_apply f (e 1)

variable {X : Scheme} {M : X.Modules}

/-- The actual change of section coordinates between two frames. -/
def FrameCover.change (F : FrameCover M) (i j : F.I) (V : X.Opens)
    (hi : V ≤ F.opens i) (hj : V ≤ F.opens j) : Γ(X, V) ≃ₗ[Γ(X, V)] Γ(X, V) :=
  (F.coordinate i V hi).symm.trans (F.coordinate j V hj)

theorem FrameCover.change_restrict (F : FrameCover M) (i j : F.I) (V W : X.Opens)
    (hi : V ≤ F.opens i) (hj : V ≤ F.opens j)
    (hWi : W ≤ F.opens i) (hWj : W ≤ F.opens j) (hWV : W ≤ V) (a : Γ(X, V)) :
    X.presheaf.map (homOfLE hWV).op (F.change i j V hi hj a) =
      F.change i j W hWi hWj (X.presheaf.map (homOfLE hWV).op a) := by
  change X.presheaf.map (homOfLE hWV).op
    (F.coordinate j V hj ((F.coordinate i V hi).symm a)) = _
  rw [← F.naturality, F.inverse_naturality]
  rfl

/-- The unit cocycle of a cover with linear section coordinates. -/
abbrev FrameCover.cocycle (F : FrameCover M) : Cocycle X where
  I := F.I
  opens := F.opens
  covers := F.covers
  value i j V hi hj := linearFrameScalar (F.change i j V hi hj)
  restrict i j V W hWi hWj hVi hVj hWV := by
    apply Units.ext
    change X.presheaf.map (homOfLE hWV).op (F.change i j V hVi hVj 1) =
      F.change i j W hWi hWj 1
    rw [F.change_restrict, map_one]
  identity i V h := by
    apply Units.ext
    change F.coordinate i V h ((F.coordinate i V h).symm 1) = 1
    exact LinearEquiv.apply_symm_apply _ _
  cocycle i j k V hi hj hk := by
    rw [← linearFrameScalar_trans]
    congr 1
    ext a
    exact congrArg (F.coordinate k V hk)
      ((F.coordinate j V hj).symm_apply_apply ((F.coordinate i V hi).symm a))

end HodgeLean.Foundations.Curves.Picard.LineBundles
