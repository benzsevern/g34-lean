module

public import HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistSerreProofs
public import HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistSerreGenerate

/-! # High-twist base change on the standard charts

The eventual two-way criterion combines the open reverse implication in `HilbertHighTwistSteps`
with the chartwise forward implication, finiteness, and projectivity for flat families.
`HilbertHighTwistSerreGenerate` supplies the generation criterion and is re-exported here.
Together the two criteria give the high-twist datum.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Serre finiteness and vanishing with cohomology and base change at high twist, on the standard
charts: for a flat family `Z` in a projective ambient over a locally Noetherian base and an affine
open `U = Spec R`, from some twist `m₀` on, `(R[x]/J)_m` (with `J = chartIdeal`) is finite projective
over `R`, and for every test map `t : T ⟶ H` into `U` with `B = Γ(T, t⁻¹ U)`, `1 ⊗ [s] = 0` in
`B ⊗ (R[x]/J)_m` iff `s` restricts to zero on every chart of `Z_T`. Source: Grothendieck, EGA III₁,
Publ. Math. IHÉS 11 (1961), Thm. 2.2.1 (Serre vanishing and finiteness for a projective morphism)
(citation not checked against the text); Grothendieck, EGA III₂, Publ. Math. IHÉS 17 (1963), Prop.
7.9.9 (cohomology and base change) (citation not checked against the text); Hartshorne, Algebraic
Geometry, GTM 52 (1977), Thm. III.5.2, Thm. III.9.9 and Ex. II.5.9 (`Γ_*` of a closed subscheme of
`ℙⁿ_A` in high degree) (citation not checked against the text). -/
theorem chartIdeal_highTwist_baseChange {S A H : Scheme.{0}} (p : A ⟶ S) [IsProjective p]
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
                  = 0) :=
  HilbertHighTwistSerreProofs.chartIdeal_highTwist_baseChange_aux p h Z hflat U

#print axioms chartIdeal_highTwist_baseChange

end HodgeLean.Foundations.Library.Hilbert
