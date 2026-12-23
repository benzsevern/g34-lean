module

public import HodgeLean.Foundations.Program.G34Native.RelativePrymVHSComparisonProofs

/-! # Marked cohomology of a polarized lattice model

Implication from the integral period marking of a theta model and the defining
period evaluation of its rational comparison. The statements give fibrewise
compatibility with filtration, polarization and the quadratic generator.
-/

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
/-- The marked cohomology filtration is the annihilator of the transported period filtration.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §§1.2–1.4;
`b5_period_filtration` and `b60b_h10_period`. -/
public theorem sixfold_markedHodgeOne
    {Λ L : Type} [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ] [AddCommGroup L]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (φ : Λ →+ Λ) (hsq : ∀ x, φ (φ x) = (-3 : ℤ) • x)
    (hφ : F ≤ F.comap (b2_cplxMap φ))
    (e : L ≃+ Λ)
    (compare : b2b_dual L ≃ₗ[ℚ] HQ (b63g2_sixfold Λ F hF Q hQ φ hsq hφ).X 1)
    (hperiod : ∀ x l,
      b63g4_periodEval (b63g2_sixfold Λ F hF Q hQ φ hsq hφ).X
        (b5_periodEquiv Λ F hF Q hQ (e l)) (compare x) = x l) :
    (b2b_hodgeOne L (F.comap (b2_cplxMap e.toAddMonoidHom))).map
        (compare.toLinearMap.baseChange ℂ) =
      b60c_F (b63g2_sixfold Λ F hF Q hQ φ hsq hφ) :=
  sixfold_markedHodgeOne_aux F hF Q hQ φ hsq hφ e compare hperiod

set_option maxHeartbeats 400000 in
example
    {Λ L : Type} [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ] [AddCommGroup L]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (φ : Λ →+ Λ) (hsq : ∀ x, φ (φ x) = (-3 : ℤ) • x)
    (hφ : F ≤ F.comap (b2_cplxMap φ))
    (e : L ≃+ Λ)
    (compare : b2b_dual L ≃ₗ[ℚ] HQ (b63g2_sixfold Λ F hF Q hQ φ hsq hφ).X 1)
    (hperiod : ∀ x l,
      b63g4_periodEval (b63g2_sixfold Λ F hF Q hQ φ hsq hφ).X
        (b5_periodEquiv Λ F hF Q hQ (e l)) (compare x) = x l) :
    (b2b_hodgeOne L (F.comap (b2_cplxMap e.toAddMonoidHom))).map
        (compare.toLinearMap.baseChange ℂ) =
      b60c_F (b63g2_sixfold Λ F hF Q hQ φ hsq hφ) :=
  sixfold_markedHodgeOne F hF Q hQ φ hsq hφ e compare hperiod

set_option maxHeartbeats 400000 in
/-- The cohomology marking preserves the dual of the transported integral Riemann form.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §§2.2, 4.1–4.2;
`b64e_model_rational_form` and `b2bpol_dualForm_comp`. -/
public theorem sixfold_markedDualForm
    {Λ L : Type} [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ] [AddCommGroup L]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (φ : Λ →+ Λ) (hsq : ∀ x, φ (φ x) = (-3 : ℤ) • x)
    (hφ : F ≤ F.comap (b2_cplxMap φ))
    (e : L ≃+ Λ)
    (compare : b2b_dual L ≃ₗ[ℚ] HQ (b63g2_sixfold Λ F hF Q hQ φ hsq hφ).X 1)
    (hperiod : ∀ x l,
      b63g4_periodEval (b63g2_sixfold Λ F hF Q hQ φ hsq hφ).X
        (b5_periodEquiv Λ F hF Q hQ (e l)) (compare x) = x l) :
    let P := b63g2_sixfold Λ F hF Q hQ φ hsq hφ
    ∀ x y, b2b_dualForm L (Q.compl₁₂ e.toIntLinearEquiv.toLinearMap
      e.toIntLinearEquiv.toLinearMap) x y =
        polarizationForm (torusCohomology_cupProductOf P.X)
          (thetaFactor_nondegenerate Λ F hF Q hQ φ hsq hφ) (compare x) (compare y) :=
  sixfold_markedDualForm_aux F hF Q hQ φ hsq hφ e compare hperiod

set_option maxHeartbeats 400000 in
example
    {Λ L : Type} [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ] [AddCommGroup L]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (φ : Λ →+ Λ) (hsq : ∀ x, φ (φ x) = (-3 : ℤ) • x)
    (hφ : F ≤ F.comap (b2_cplxMap φ))
    (e : L ≃+ Λ)
    (compare : b2b_dual L ≃ₗ[ℚ] HQ (b63g2_sixfold Λ F hF Q hQ φ hsq hφ).X 1)
    (hperiod : ∀ x l,
      b63g4_periodEval (b63g2_sixfold Λ F hF Q hQ φ hsq hφ).X
        (b5_periodEquiv Λ F hF Q hQ (e l)) (compare x) = x l) :
    let P := b63g2_sixfold Λ F hF Q hQ φ hsq hφ
    ∀ x y, b2b_dualForm L (Q.compl₁₂ e.toIntLinearEquiv.toLinearMap
      e.toIntLinearEquiv.toLinearMap) x y =
        polarizationForm (torusCohomology_cupProductOf P.X)
          (thetaFactor_nondegenerate Λ F hF Q hQ φ hsq hφ) (compare x) (compare y) :=
  sixfold_markedDualForm F hF Q hQ φ hsq hφ e compare hperiod

set_option maxHeartbeats 400000 in
/-- The marked Weil generator acts on rational characters by precomposition.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §§1.2, 5.5;
`b63g_modelOperator` and `b63g_dualOperator`. -/
public theorem sixfold_markedWeilGenerator
    {Λ L : Type} [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ] [AddCommGroup L]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (φ : Λ →+ Λ) (hsq : ∀ x, φ (φ x) = (-3 : ℤ) • x)
    (hφ : F ≤ F.comap (b2_cplxMap φ))
    (e : L ≃+ Λ)
    (compare : b2b_dual L ≃ₗ[ℚ] HQ (b63g2_sixfold Λ F hF Q hQ φ hsq hφ).X 1)
    (hperiod : ∀ x l,
      b63g4_periodEval (b63g2_sixfold Λ F hF Q hQ φ hsq hφ).X
        (b5_periodEquiv Λ F hF Q hQ (e l)) (compare x) = x l) :
    let P := b63g2_sixfold Λ F hF Q hQ φ hsq hφ
    ∀ x, compare (x ∘ₗ (e.symm.toIntLinearEquiv.toLinearMap ∘ₗ
      φ.toIntLinearMap ∘ₗ e.toIntLinearEquiv.toLinearMap)) = P.W.J (compare x) :=
  sixfold_markedWeilGenerator_aux F hF Q hQ φ hsq hφ e compare hperiod

set_option maxHeartbeats 400000 in
example
    {Λ L : Type} [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ] [AddCommGroup L]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (φ : Λ →+ Λ) (hsq : ∀ x, φ (φ x) = (-3 : ℤ) • x)
    (hφ : F ≤ F.comap (b2_cplxMap φ))
    (e : L ≃+ Λ)
    (compare : b2b_dual L ≃ₗ[ℚ] HQ (b63g2_sixfold Λ F hF Q hQ φ hsq hφ).X 1)
    (hperiod : ∀ x l,
      b63g4_periodEval (b63g2_sixfold Λ F hF Q hQ φ hsq hφ).X
        (b5_periodEquiv Λ F hF Q hQ (e l)) (compare x) = x l) :
    let P := b63g2_sixfold Λ F hF Q hQ φ hsq hφ
    ∀ x, compare (x ∘ₗ (e.symm.toIntLinearEquiv.toLinearMap ∘ₗ
      φ.toIntLinearMap ∘ₗ e.toIntLinearEquiv.toLinearMap)) = P.W.J (compare x) :=
  sixfold_markedWeilGenerator F hF Q hQ φ hsq hφ e compare hperiod

end HodgeLean.Foundations.Program.G34Native
