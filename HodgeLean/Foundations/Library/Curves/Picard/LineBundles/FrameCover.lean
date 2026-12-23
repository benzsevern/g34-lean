module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.SheafFrames

@[expose] public section

/-! # Coordinate data of a line

Geometric frames give linear coordinates on every subordinate open.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme}

/-- A cover with actual linear section coordinates and restriction compatibility.
Source: Hartshorne, Algebraic Geometry, Chapter II, §5. -/
structure FrameCover (M : X.Modules) where
  I : Type
  opens : I → X.Opens
  covers : ∀ x : X, ∃ i, x ∈ opens i
  coordinate : ∀ i V, V ≤ opens i → Γ(M, V) ≃ₗ[Γ(X, V)] Γ(X, V)
  naturality : ∀ i V W (hV : V ≤ opens i) (hW : W ≤ opens i) (hWV : W ≤ V)
    (s : Γ(M, V)), coordinate i W hW (M.presheaf.map (homOfLE hWV).op s) =
      X.presheaf.map (homOfLE hWV).op (coordinate i V hV s)

/-- Choose the given local frames of an actual line. -/
def Line.frameCover (L : Line X) : FrameCover L.module where
  I := X
  opens x := (L.trivial x).choose
  covers x := ⟨x, (L.trivial x).choose_spec.1⟩
  coordinate x V h := frameCoordinate (L.trivial x).choose_spec.2.some V h
  naturality x V W hV hW hWV s :=
    frameCoordinate_restrict (L.trivial x).choose_spec.2.some hV hW hWV s

/-- Inverse coordinates commute with the actual module restriction. -/
theorem FrameCover.inverse_naturality {M : X.Modules} (F : FrameCover M)
    (i : F.I) (V W : X.Opens) (hV : V ≤ F.opens i) (hW : W ≤ F.opens i)
    (hWV : W ≤ V) (a : Γ(X, V)) :
    M.presheaf.map (homOfLE hWV).op ((F.coordinate i V hV).symm a) =
      (F.coordinate i W hW).symm (X.presheaf.map (homOfLE hWV).op a) := by
  apply (F.coordinate i W hW).injective
  rw [F.naturality i V W hV hW hWV, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

end HodgeLean.Foundations.Curves.Picard.LineBundles
