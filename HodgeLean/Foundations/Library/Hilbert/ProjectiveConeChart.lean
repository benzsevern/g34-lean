module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveConeChartProofs

/-! # Dimension comparison on a projective cone chart

Implication from a coordinate avoiding the homogeneous prime to dimension
comparisons on the corresponding affine and projective opens.
-/

public section

noncomputable section

open AlgebraicGeometry MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Dimension is unchanged by inverting a nonzero element of a finite type domain.
Source: Stacks Project, Lemma 10.116.1 (Tag 00P0). -/
theorem ringKrullDim_away_eq_of_finiteType_domain
    (K R : Type*) [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    [Algebra.FiniteType K R] (x : R) (hx : x ≠ 0) :
    ringKrullDim (Localization.Away x) = ringKrullDim R :=
  ringKrullDim_away_eq_of_finiteType_domain_aux K R x hx

example
    (K R : Type*) [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    [Algebra.FiniteType K R] (x : R) (hx : x ≠ 0) :
    ringKrullDim (Localization.Away x) = ringKrullDim R :=
  ringKrullDim_away_eq_of_finiteType_domain K R x hx

/-- A coordinate chart through the generic point has the dimension of its closure.
Source: Stacks Project, Lemma 33.20.3 (Tag 0A21). -/
theorem projectiveClosure_basicOpen_krullDim_eq
    {K : Type*} [Field K] {n : ℕ}
    (y : Proj (homogeneousSubmodule (Fin (n + 1)) K))
    (i : Fin (n + 1)) (hi : X i ∉ y.asHomogeneousIdeal.toIdeal) :
    topologicalKrullDim {z : closure ({y} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) K))) //
        X i ∉ z.val.asHomogeneousIdeal.toIdeal} =
      topologicalKrullDim (closure ({y} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) K)))) :=
  projectiveClosure_basicOpen_krullDim_eq_aux y i hi

example
    {K : Type*} [Field K] {n : ℕ}
    (y : Proj (homogeneousSubmodule (Fin (n + 1)) K))
    (i : Fin (n + 1)) (hi : X i ∉ y.asHomogeneousIdeal.toIdeal) :
    topologicalKrullDim {z : closure ({y} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) K))) //
        X i ∉ z.val.asHomogeneousIdeal.toIdeal} =
      topologicalKrullDim (closure ({y} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) K)))) :=
  projectiveClosure_basicOpen_krullDim_eq y i hi

/-- The localized cone has one more dimension than the corresponding projective chart.
Source: Stacks Project, Sections 27.8 (Tag 01M3) and 37.51 (Tag 0EKF), and Lemma 10.116.1 (Tag 00P0). -/
theorem projectiveCone_away_ringKrullDim_eq
    {K : Type*} [Field K] {n : ℕ}
    (y : Proj (homogeneousSubmodule (Fin (n + 1)) K))
    (i : Fin (n + 1)) (hi : X i ∉ y.asHomogeneousIdeal.toIdeal) :
    ringKrullDim (Localization.Away
      (Ideal.Quotient.mk y.asHomogeneousIdeal.toIdeal (X i))) =
      topologicalKrullDim {z : closure ({y} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) K))) //
        X i ∉ z.val.asHomogeneousIdeal.toIdeal} + 1 :=
  projectiveCone_away_ringKrullDim_eq_aux y i hi

example
    {K : Type*} [Field K] {n : ℕ}
    (y : Proj (homogeneousSubmodule (Fin (n + 1)) K))
    (i : Fin (n + 1)) (hi : X i ∉ y.asHomogeneousIdeal.toIdeal) :
    ringKrullDim (Localization.Away
      (Ideal.Quotient.mk y.asHomogeneousIdeal.toIdeal (X i))) =
      topologicalKrullDim {z : closure ({y} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) K))) //
        X i ∉ z.val.asHomogeneousIdeal.toIdeal} + 1 :=
  projectiveCone_away_ringKrullDim_eq y i hi

end HodgeLean.Foundations.Library.Hilbert
