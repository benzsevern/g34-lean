module

public import HodgeLean.Foundations.Library.Hilbert.ComplexProjPresentationDefs

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial ProjSpaceCech
open AlgebraicGeometry.Scheme.Modules

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The degree-`d` equations generate the chart ideal in each standard coordinate ring.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590 v1, Lemma 2.1(c) and §5 (checked against source). -/
def ComplexProjDegreeEquationsSpan {n : ℕ} (I : SaturatedIdeal n)
    (J : (degreeProjectiveSpace n).left.IdealSheafData) (d : ℕ) : Prop :=
  ∀ i : Fin (n + 1),
    J.ideal ⟨ProjSpace.standardOpen ℂ n i,
      Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one ℂ n i) Nat.one_pos⟩ =
      Ideal.span {z | ∃ a : homogeneousSubmodule (Fin (n + 1)) ℂ d,
        a.val ∈ I.ideal ∧ ProjSpace.homogeneousRatioSection ℂ n d a i = z}

example (I : SaturatedIdeal 0) (J : (degreeProjectiveSpace 0).left.IdealSheafData)
    (h : ComplexProjDegreeEquationsSpan I J 0) :
    ComplexProjDegreeEquationsSpan I J 0 := by
  exact h

#print axioms ComplexProjDegreeEquationsSpan

end HodgeLean.Foundations.Library.Hilbert
