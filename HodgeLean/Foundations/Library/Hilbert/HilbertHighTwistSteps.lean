module

public import HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistStepsProofs

/-! # The reverse chart implication for high-twist base change

For a flat projective family over a locally Noetherian base, the G2 comparison tests a
scalar-extended graded class by restriction to all standard charts of the pulled-back family.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Injectivity of base change at high twist, on the charts: for a flat family, from some twist on,
for every test map `t : T ⟶ H` into `U` with `B = Γ(T, t⁻¹ U)`, a degree-`m` form `s` that restricts
to zero on every chart of `Z_T` has `1 ⊗ [s] = 0` in `B ⊗ (R[x]/J)_m`. Source: Grothendieck, EGA
III₂, Publ. Math. IHÉS 17 (1963), Prop. 7.9.9 (cohomology and base change) (citation not checked
against the text); Hartshorne, Algebraic Geometry, GTM 52 (1977), Thm. III.12.11 and Ex. II.5.9
(citation not checked against the text); Mumford, Lectures on Curves on an Algebraic Surface, Annals
of Math. Studies 59 (1966), Lecture 7 (citation not checked against the text). -/
theorem chartIdeal_highTwist_baseChange_injective {S A H : Scheme.{0}} (p : A ⟶ S)
    [IsProjective p] (h : H ⟶ S) [IsLocallyNoetherian H] (Z : (pullback p h).IdealSheafData)
    (hflat : Flat (Z.subschemeι ≫ pullback.snd p h)) (U : H.affineOpens) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (T : Scheme.{0}) (t : T ⟶ H), t ⁻¹ᵁ U.1 = ⊤ →
      ∀ s : homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U) m,
        letI := (t.app U.1).hom.toAlgebra;
        (∀ i, ((pullback.fst (Z.subschemeι ≫ pullback.snd p h) t).app
            (chartOpen p h Z U i)).hom
          (chartRingHom p h Z U i
            (s : MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)))
            = 0) →
        (1 : Γ(T, t ⁻¹ᵁ U.1)) ⊗ₜ[Γ(H, U)]
            (Submodule.mkQ (((chartIdeal p h Z U).restrictScalars Γ(H, U)).comap
              (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1))
                Γ(H, U) m).subtype) s) = 0 :=
  HilbertHighTwistStepsProofs.chartIdeal_highTwist_baseChange_injective_aux p h Z hflat U

#print axioms chartIdeal_highTwist_baseChange_injective

end HodgeLean.Foundations.Library.Hilbert
