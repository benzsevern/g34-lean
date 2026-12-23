module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Regular.Flat

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.RegularPairChart
open Polynomial

/-- The binomial quotient chart, with its original quotient presentation.
Source: Hartshorne, Algebraic Geometry, II.7, affine charts of a blowup. -/
abbrev ring {R : Type*} [CommRing R] (u v : R) :=
  R[X] ⧸ Ideal.span {C u - X * C v}

/-- The coefficient homomorphism into the binomial quotient.
Source: Hartshorne, Algebraic Geometry, II.7, affine charts of a blowup. -/
abbrev coeff {R : Type*} [CommRing R] (u v : R) : R →+* ring u v :=
  (Ideal.Quotient.mk (Ideal.span {C u - X * C v})).comp C

/-- The distinguished ratio in the binomial quotient.
Source: Hartshorne, Algebraic Geometry, II.7, affine charts of a blowup. -/
abbrev ratio {R : Type*} [CommRing R] (u v : R) : ring u v :=
  Ideal.Quotient.mk (Ideal.span {C u - X * C v}) X

example {R : Type*} [CommRing R] (u v : R) :
    ring u v = (R[X] ⧸ Ideal.span {C u - X * C v}) := rfl

example {R : Type*} [CommRing R] (u v : R) :
    coeff u v = (Ideal.Quotient.mk (Ideal.span {C u - X * C v})).comp C := rfl

example {R : Type*} [CommRing R] (u v : R) :
    ratio u v = Ideal.Quotient.mk (Ideal.span {C u - X * C v}) X := rfl

end AlgebraicGeometry.RegularPairChart
