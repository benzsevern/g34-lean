module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModFamilyBaseChange
import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPI

/-! # The pullback-pasting fibre comparison is a group homomorphism

Leaf module for the HMOD.1 origin block (`G34PaperHmwcOriginStepsProofs`, unit U1). The pasting
isomorphism `b1_complexFiber_baseChangeIso A c σ` between the fibre of `A` at `σ ≫ c` and the fibre
of `c^*A` at `σ` respects the chosen fibre group laws. U1 uses it to see that the cover's fibre
identification sends the unit of the fibre to the unit of the framed object. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFibreBaseChangePointed

/-- The inverse of the pullback-pasting isomorphism `b1_complexFiber_baseChangeIso A c σ` is a
homomorphism of the chosen fibre group objects. This is Lean bookkeeping for the step "the fibre of `𝒜`
over the image of `z`" in the proof of Thm. thm:transfer: the fibre of the pulled-back family at a
cover point is the fibre of the ordinary family, as group schemes. The same statement is the private
`precomposeFibreComparison_isMonHom` (`G34PaperHmwcContinuityStepsProofs.lean`, with the `eqToIso`
factor). Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6, proof of Thm. thm:transfer (TeX line 371;
checked against source); `b1_baseChange_comp_iso`; Mathlib
`CategoryTheory.Limits.pullbackLeftPullbackSndIso`. -/
theorem b1_complexFiber_baseChangeIso_inv_isMonHom {M M' : Over (Spec (CommRingCat.of ℂ))}
    (A : RelativeAbelianScheme M.left) (c : M' ⟶ M) (σ : ComplexPoint M') :
    IsMonHom (b1_complexFiber_baseChangeIso A c σ).inv := by
  obtain ⟨i, hi, hiFst⟩ := b1_baseChange_comp_iso A c.left σ.left
  have he : (b1_complexFiber_baseChangeIso A c σ).inv = i.hom :=
    Over.OverMorphism.ext (pullback.hom_ext
      ((pullbackLeftPullbackSndIso_hom_fst A.total.hom c.left σ.left).trans hiFst.symm)
      ((Over.w (b1_complexFiber_baseChangeIso A c σ).inv).trans (Over.w i.hom).symm))
  rw [he]
  exact hi

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFibreBaseChangePointed

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperHmwcFibreBaseChangePointed.b1_complexFiber_baseChangeIso_inv_isMonHom
