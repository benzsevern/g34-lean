module

public import HodgeLean.Foundations.Library.Hilbert.HilbertProjectiveChartsDefs
public import HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistStepsHalves
public import HodgeLean.Foundations.Library.Hilbert.HilbertChartPresentation
public import HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistGenerate
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

namespace HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistSerreProofs

open HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Body of `chartIdeal_highTwist_generate`: global generation of the ideal `K` at
high twist by the degree-`m` part of a homogeneous ideal `J' ≥ J`, stable under pullback. -/
theorem chartIdeal_highTwist_generate_aux {S A H : Scheme.{0}} (p : A ⟶ S) [IsProjective p]
    (h : H ⟶ S) [IsLocallyNoetherian H] (Z : (pullback p h).IdealSheafData)
    (K : Z.subscheme.IdealSheafData) (U : H.affineOpens) :
    ∃ J' : Ideal (MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)),
      J'.IsHomogeneous
          (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) ∧
        chartIdeal p h Z U ≤ J' ∧
        ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (T : Scheme.{0}) (t : T ⟶ H), t ⁻¹ᵁ U.1 = ⊤ →
          (K.comap (pullback.fst (Z.subschemeι ≫ pullback.snd p h) t) = ⊥ ↔
            ∀ i, ∀ s : homogeneousSubmodule
                (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U) m,
              (s : MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) ∈ J' →
              ((pullback.fst (Z.subschemeι ≫ pullback.snd p h) t).app
                  (chartOpen p h Z U i)).hom
                (chartRingHom p h Z U i
                  (s : MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)))
                  = 0) := by
  obtain ⟨haff, hsurj, hover⟩ := chartOpen_affinePresentation p h Z U
  obtain ⟨m₀, hgen⟩ := chartKIdeal_highTwist_generate_of_charts p h Z K U haff hsurj hover
  exact ⟨chartKIdeal p h Z K U, chartKIdeal_isHomogeneous p h Z K U,
    chartIdeal_le_chartKIdeal p h Z K U, m₀, fun m hm T t ht =>
      ⟨fun hK i s hs => chartKIdeal_highTwist_generate_forward p h Z U K T t hK i _ hs,
        hgen m hm T t ht⟩⟩

#print axioms chartIdeal_highTwist_generate_aux

end HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistSerreProofs
