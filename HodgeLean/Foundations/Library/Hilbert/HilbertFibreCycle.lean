module

public import HodgeLean.Foundations.Library.Hilbert.HilbertFibreCycleProofs

/-! # Fibre cycles and reduced point closures

Implication from Noetherian fibre ideals to effective integral cycle coefficients,
and from a smooth projective embedding to the reduced closure's Hilbert polynomial.
Not treated here, for relative incidence: realization by global Hilbert
parameters and compatibility with transport.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeLean.Adapters

namespace HodgeLean.Foundations.Library.Hilbert

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The integral cycle is effective and agrees coefficientwise with the
fundamental cycle in the retained codimension.
Source: Stacks Project, Tag 02QS; `a3b2_idealCycle_apply`. -/
theorem codimensionFundamentalCycle_coefficients
    {X : Scheme.{u}} [IsNoetherian X] (J : X.IdealSheafData) (d : ℕ) :
    (∀ x, 0 ≤ codimensionFundamentalCycle J d x) ∧
      ∀ x, Order.coheight x = d →
        (codimensionFundamentalCycle J d x : ℚ) =
          a3b2_idealCycle J (a3b2_components_finite_of_isNoetherian J)
            (a3b2_length_ne_top_of_isLocallyNoetherian J) x :=
  codimensionFundamentalCycle_coefficients_aux J d

example
    {X : Scheme.{u}} [IsNoetherian X] (J : X.IdealSheafData) (d : ℕ) :
    (∀ x, 0 ≤ codimensionFundamentalCycle J d x) ∧
      ∀ x, Order.coheight x = d →
        (codimensionFundamentalCycle J d x : ℚ) =
          a3b2_idealCycle J (a3b2_components_finite_of_isNoetherian J)
            (a3b2_length_ne_top_of_isLocallyNoetherian J) x :=
  codimensionFundamentalCycle_coefficients J d

/-- The reduced closure contributes the singleton cycle of its generic point.
Source: Stacks Project, Tag 02QS; `a2g_fundCycle_of_isIntegral`. -/
theorem codimensionFundamentalCycle_primeIdeal
    {X : Scheme.{u}} [IsNoetherian X] (x : X) {d : ℕ} (hx : Order.coheight x = d) :
    codimensionFundamentalCycle (ccm3_primeIdeal X x) d =
      codimensionCycleSubgroup.single x hx 1 :=
  codimensionFundamentalCycle_primeIdeal_aux x hx

example
    {X : Scheme.{u}} [IsNoetherian X] (x : X) {d : ℕ} (hx : Order.coheight x = d) :
    codimensionFundamentalCycle (ccm3_primeIdeal X x) d =
      codimensionCycleSubgroup.single x hx 1 :=
  codimensionFundamentalCycle_primeIdeal x hx

/-- The homogeneous prime of a projective point is saturated.
Source: Hartshorne, Algebraic Geometry, I, Proposition 2.4. -/
theorem exists_saturatedIdeal_of_projectivePoint
    {n : ℕ} (y : Proj (homogeneousSubmodule (Fin (n + 1)) ℂ)) :
    ∃ I : SaturatedIdeal n, I.ideal = y.asHomogeneousIdeal.toIdeal :=
  exists_saturatedIdeal_of_projectivePoint_aux y

example {n : ℕ} (y : Proj (homogeneousSubmodule (Fin (n + 1)) ℂ)) :
    ∃ I : SaturatedIdeal n, I.ideal = y.asHomogeneousIdeal.toIdeal :=
  exists_saturatedIdeal_of_projectivePoint y

/-- The closure of the image has dimension equal to relative dimension minus ambient coheight.
Source: Stacks Project, Tags 0A21 and 02G2. -/
theorem projectivePoint_closure_dimension
    {X : Scheme.{0}} (s : X ⟶ Spec (.of ℂ)) (r : ℕ)
    [SmoothOfRelativeDimension r s]
    {n : ℕ} (j : X ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) ℂ))
    [IsClosedImmersion j] (x : X) (d : ℕ)
    (hx : Order.coheight x = d) (hd : d ≤ r) :
    topologicalKrullDim
      (closure ({j x} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) ℂ)))) =
        (r - d : ℕ) :=
  projectivePoint_closure_dimension_aux s r j x d hx hd

example
    {X : Scheme.{0}} (s : X ⟶ Spec (.of ℂ)) (r : ℕ)
    [SmoothOfRelativeDimension r s]
    {n : ℕ} (j : X ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) ℂ))
    [IsClosedImmersion j] (x : X) (d : ℕ)
    (hx : Order.coheight x = d) (hd : d ≤ r) :
    topologicalKrullDim
      (closure ({j x} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) ℂ)))) =
        (r - d : ℕ) :=
  projectivePoint_closure_dimension s r j x d hx hd

/-- The graded coordinate Hilbert series of a reduced projective point closure.
Source: Hartshorne, Algebraic Geometry, I, Theorem 7.5. -/
theorem projectivePoint_quotientHilbertSeries
    {n : ℕ} (y : Proj (homogeneousSubmodule (Fin (n + 1)) ℂ)) (e : ℕ)
    (hy : topologicalKrullDim
      (closure ({y} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) ℂ)))) = (e : ℕ)) :
    ∃ N : Polynomial ℚ, N.eval 1 ≠ 0 ∧
      ∀ t : ℕ,
        (quotientHilbertFunction n y.asHomogeneousIdeal.toIdeal t : ℚ) =
          ((N : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ (e + 1)).coeff t :=
  projectivePoint_quotientHilbertSeries_aux y e hy

example
    {n : ℕ} (y : Proj (homogeneousSubmodule (Fin (n + 1)) ℂ)) (e : ℕ)
    (hy : topologicalKrullDim
      (closure ({y} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) ℂ)))) = (e : ℕ)) :
    ∃ N : Polynomial ℚ, N.eval 1 ≠ 0 ∧
      ∀ t : ℕ,
        (quotientHilbertFunction n y.asHomogeneousIdeal.toIdeal t : ℚ) =
          ((N : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ (e + 1)).coeff t :=
  projectivePoint_quotientHilbertSeries y e hy

/-- The reduced point closure has eventual Hilbert polynomial of degree equal to its dimension.
Source: Hartshorne, Algebraic Geometry, I, Theorem 7.5. -/
theorem projectivePoint_quotientHilbertPolynomial
    {n : ℕ} (y : Proj (homogeneousSubmodule (Fin (n + 1)) ℂ)) (e : ℕ)
    (hy : topologicalKrullDim
      (closure ({y} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) ℂ)))) = (e : ℕ)) :
    ∃ P : Polynomial ℚ, P.natDegree = e ∧
      ∃ b : ℕ, ∀ t ≥ b,
        (quotientHilbertFunction n y.asHomogeneousIdeal.toIdeal t : ℚ) =
          P.eval (t : ℚ) :=
  projectivePoint_quotientHilbertPolynomial_aux y e hy

example
    {n : ℕ} (y : Proj (homogeneousSubmodule (Fin (n + 1)) ℂ)) (e : ℕ)
    (hy : topologicalKrullDim
      (closure ({y} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) ℂ)))) = (e : ℕ)) :
    ∃ P : Polynomial ℚ, P.natDegree = e ∧
      ∃ b : ℕ, ∀ t ≥ b,
        (quotientHilbertFunction n y.asHomogeneousIdeal.toIdeal t : ℚ) =
          P.eval (t : ℚ) :=
  projectivePoint_quotientHilbertPolynomial y e hy

/-- The homogeneous prime of the image of a point on a smooth projective
scheme gives the saturated ideal and Hilbert polynomial of its reduced closure.
Source: Hartshorne, Algebraic Geometry, I, Proposition 7.1 and Theorem 7.5;
Stacks Project, Tag 0A21. -/
theorem exists_hilbertPolynomial_of_projectivePoint
    {X : Scheme.{0}} (s : X ⟶ Spec (.of ℂ)) (r : ℕ) [SmoothOfRelativeDimension r s]
    {n : ℕ} (j : X ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) ℂ))
    [IsClosedImmersion j] (x : X) (d : ℕ) (hx : Order.coheight x = d) (hd : d ≤ r) :
    ∃ (I : SaturatedIdeal n) (P : Polynomial ℚ),
      I.ideal = (j x).asHomogeneousIdeal.toIdeal ∧ P.natDegree = r - d ∧
      ∃ b : ℕ, ∀ t ≥ b, (quotientHilbertFunction n I.ideal t : ℚ) = P.eval (t : ℚ) := by
  obtain ⟨I, hI⟩ := exists_saturatedIdeal_of_projectivePoint (j x)
  obtain ⟨P, hP, b, hb⟩ := projectivePoint_quotientHilbertPolynomial (j x) (r - d)
    (projectivePoint_closure_dimension s r j x d hx hd)
  refine ⟨I, P, hI, hP, b, ?_⟩
  rw [hI]
  exact hb

example
    {X : Scheme.{0}} (s : X ⟶ Spec (.of ℂ)) (r : ℕ) [SmoothOfRelativeDimension r s]
    {n : ℕ} (j : X ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) ℂ))
    [IsClosedImmersion j] (x : X) (d : ℕ) (hx : Order.coheight x = d) (hd : d ≤ r) :
    ∃ (I : SaturatedIdeal n) (P : Polynomial ℚ),
      I.ideal = (j x).asHomogeneousIdeal.toIdeal ∧ P.natDegree = r - d ∧
      ∃ b : ℕ, ∀ t ≥ b, (quotientHilbertFunction n I.ideal t : ℚ) = P.eval (t : ℚ) :=
  exists_hilbertPolynomial_of_projectivePoint s r j x d hx hd

end HodgeLean.Foundations.Library.Hilbert
