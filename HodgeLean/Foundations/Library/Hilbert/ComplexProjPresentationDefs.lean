module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.HilbertData
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs

/-! # Chart presentation of a complex projective closed subscheme -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry.Scheme.Modules

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The coordinate fractions of the homogeneous ideal generate the actual
defining ideal on every standard affine chart.
Source: Stacks Project, Lemma 27.13.7 and §31.32 (checked against source). -/
def ComplexProjPresents {n : ℕ} (I : SaturatedIdeal n)
    (J : (degreeProjectiveSpace n).left.IdealSheafData) : Prop :=
  ∀ i : Fin (n + 1),
    J.ideal ⟨ProjSpace.standardOpen ℂ n i,
      Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one ℂ n i) Nat.one_pos⟩ =
      Ideal.span {z | ∃ (d : ℕ) (a : homogeneousSubmodule (Fin (n + 1)) ℂ d),
        a.val ∈ I.ideal ∧ ProjSpace.homogeneousRatioSection ℂ n d a i = z}

example {n : ℕ} (I : SaturatedIdeal n)
    (J : (degreeProjectiveSpace n).left.IdealSheafData) : Prop :=
  ComplexProjPresents I J

/-- The rank of the pushed-forward twisted quotient over the complex base.
Source: Stacks Project, Lemma 27.13.7, and Nitsure, §2 (checked against source). -/
def complexProjQuotientRank {n : ℕ}
    (J : (degreeProjectiveSpace n).left.IdealSheafData) (d : ℕ) : ℕ :=
  let p := (degreeProjectiveSpace n).hom
  let F := (Scheme.Modules.pushforward J.subschemeι).obj
    ((Scheme.Modules.pullback J.subschemeι).obj (projectiveDegreeTwist n d))
  Module.finrank Γ(Spec ↧ℂ, ⊤) Γ((Scheme.Modules.pushforward p).obj F, ⊤)

example {n : ℕ} (J : (degreeProjectiveSpace n).left.IdealSheafData) (d : ℕ) : ℕ :=
  complexProjQuotientRank J d

end HodgeLean.Foundations.Library.Hilbert
