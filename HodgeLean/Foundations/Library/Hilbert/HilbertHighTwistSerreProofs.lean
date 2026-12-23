module

public import HodgeLean.Foundations.Library.Hilbert.HilbertProjectiveChartsDefs
public import HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistStepsHalves
public import HodgeLean.Foundations.Library.Hilbert.HilbertChartEmbedding
public import HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistSteps
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

namespace HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistSerreProofs

open HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Body of `chartIdeal_highTwist_baseChange`: Serre finiteness and vanishing plus
cohomology and base change at high twist, read on the standard charts of the family. -/
theorem chartIdeal_highTwist_baseChange_aux {S A H : Scheme.{0}} (p : A ⟶ S) [IsProjective p]
    (h : H ⟶ S) [IsLocallyNoetherian H] (Z : (pullback p h).IdealSheafData)
    (hflat : Flat (Z.subschemeι ≫ pullback.snd p h)) (U : H.affineOpens) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      Module.Finite Γ(H, U)
          (twistQuotient Γ(H, U) (chartPresentation p).ambientDimension m (chartIdeal p h Z U)) ∧
        Module.Projective Γ(H, U)
          (twistQuotient Γ(H, U) (chartPresentation p).ambientDimension m (chartIdeal p h Z U)) ∧
        ∀ (T : Scheme.{0}) (t : T ⟶ H), t ⁻¹ᵁ U.1 = ⊤ →
          ∀ s : homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U) m,
            letI := (t.app U.1).hom.toAlgebra;
            ((1 : Γ(T, t ⁻¹ᵁ U.1)) ⊗ₜ[Γ(H, U)]
                (Submodule.mkQ (((chartIdeal p h Z U).restrictScalars Γ(H, U)).comap
                  (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1))
                    Γ(H, U) m).subtype) s) = 0 ↔
              ∀ i, ((pullback.fst (Z.subschemeι ≫ pullback.snd p h) t).app
                  (chartOpen p h Z U i)).hom
                (chartRingHom p h Z U i
                  (s : MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)))
                  = 0) := by
  obtain ⟨m₁, hproj⟩ := chartIdeal_highTwist_projective_of_flat p h Z U hflat
  obtain ⟨m₂, hinj⟩ := chartIdeal_highTwist_baseChange_injective p h Z hflat U
  refine ⟨max m₁ m₂, fun m hm => ⟨twistQuotient_finite _ _ _ _,
    hproj m (le_of_max_le_left hm), fun T t ht s => ?_⟩⟩
  exact ⟨chartIdeal_highTwist_baseChange_forward p h Z U m T t ht s,
    hinj m (le_of_max_le_right hm) T t ht s⟩

#print axioms chartIdeal_highTwist_baseChange_aux

end HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistSerreProofs
