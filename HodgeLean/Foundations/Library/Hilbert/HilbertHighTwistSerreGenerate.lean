module

public import HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistSerreGenerateProofs

/-! # The high-twist generation criterion for a projective family

The two chart implications give the vanishing criterion with `J' = chartKIdeal p h Z K U`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Global generation at high twist, on the standard charts: for an ideal `K` on the family `Z` over
a locally Noetherian base and an affine open `U`, there is a homogeneous ideal `J' ≥ J`
(`J = chartIdeal`) and a twist `m₀` from which on `K` pulls back to zero along a test map
`t : T ⟶ H` into `U` exactly when every degree-`m` element of `J'` restricts to zero on every chart
of `Z_T`. Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Thm. II.5.17 (Serre: `F(m)` is
globally generated for `m ≫ 0`) and Prop. II.5.15 with Ex. II.5.10 (the saturated homogeneous ideal
of a closed subscheme) (citation not checked against the text); Grothendieck, EGA III₁, Publ. Math.
IHÉS 11 (1961), Thm. 2.2.1 (citation not checked against the text). -/
theorem chartIdeal_highTwist_generate {S A H : Scheme.{0}} (p : A ⟶ S) [IsProjective p]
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
                  = 0) :=
  HilbertHighTwistSerreProofs.chartIdeal_highTwist_generate_aux p h Z K U

#print axioms chartIdeal_highTwist_generate

end HodgeLean.Foundations.Library.Hilbert
