module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.FrameDualProofs
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorSections

/-! # Frames of the dual module

Implication from a family of local frames `s i` of a sheaf of modules `M` over opens `U i` to a
family of local frames `s' i` of the dual `M^∨ = Hom(M, O_X)` over the same opens, whose change of
frame is inverse to that of `s`: where `s j = c • s i` with `c * d = 1`, `s' j = d • s' i`.

Not claimed here: any statement about modules without local frames, any rank other than one,
any comparison of `M^∨` with an inverse in the Picard group, or any statement about the double
dual. The consumer is the body of `translationDifference_firstOrderFrames_aux` (Unit 8.6,
`AbelianDeformPolarisationFirstOrderFramesProofs.lean`), which needs frames of `L^∨` for a glued
line `L`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace HodgeLean.Foundations.Library.AlgebraicGeometry.FrameDual

universe u v

/-- Local frames of a module give local frames of its dual on the same opens, with the inverse
change of frame (the dual basis `s'(s) = 1`). Source: Hartshorne, *Algebraic Geometry*, GTM 52
(1977), Ch. II, §5, Exercise 5.1 (preamble: definition of the dual `Ě = Hom(E, O_X)` of a locally
free sheaf of finite rank) and Ch. II, Prop. 6.12 and its proof (`L⁻¹ = Hom(L, O_X)` for invertible
`L`) (citation not checked against the text); the frame form with inverse transitions is a library
lemma with no textbook statement. NYLL port, `Scheme.Modules.IsFrameOn` and `Scheme.Modules.dual`.
-/
theorem exists_dual_frames_of_frames {X : Scheme.{u}} {M : X.Modules} {ι : Type v}
    {U : ι → X.Opens} {s : ∀ i, Γ(M, U i)} (hs : ∀ i, Scheme.Modules.IsFrameOn (s i) (U i)) :
    ∃ s' : ∀ i, Γ(Scheme.Modules.dual M, U i),
      (∀ i, Scheme.Modules.IsFrameOn (s' i) (U i)) ∧
        ∀ (i j : ι) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (c d : Γ(X, W)), c * d = 1 →
          M.presheaf.map (homOfLE hj).op (s j) = c • M.presheaf.map (homOfLE hi).op (s i) →
          (Scheme.Modules.dual M).presheaf.map (homOfLE hj).op (s' j) =
            d • (Scheme.Modules.dual M).presheaf.map (homOfLE hi).op (s' i) :=
  exists_dual_frames_of_frames_aux hs

example {X : Scheme.{u}} (U : X.Opens) :=
  exists_dual_frames_of_frames (M := 𝟙_ X.Modules) (U := fun _ : Unit => U)
    (s := fun _ => Scheme.Modules.unitSection U) (fun _ => Scheme.Modules.isFrameOn_unitSection U)

#print axioms exists_dual_frames_of_frames

end HodgeLean.Foundations.Library.AlgebraicGeometry.FrameDual
