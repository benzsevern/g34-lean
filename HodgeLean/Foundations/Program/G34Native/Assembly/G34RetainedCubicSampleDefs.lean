module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicDefs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Fixed samples and monomials of the retained graph cubic -/

@[expose] public noncomputable section

open MvPolynomial HodgeLean.Papers
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (graphCubeFrameAt)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ
local notation "Forms[" n "," d "]" => homogeneousSubmodule (Fin (n + 1)) ℂ d

/-- Exponents of a degree-`d` coordinate monomial on projective `n`-space.
Source: Mathlib, `MvPolynomial.isHomogeneous_monomial`. -/
abbrev RetainedCubicMonomial (n d : ℕ) := {ν : Fin (n + 1) →₀ ℕ // ν.degree = d}

/-- The homogeneous polynomial with the indicated monomial and coefficient one.
Source: Mathlib, `MvPolynomial.isHomogeneous_monomial`. -/
def retainedCubicMonomialForm {n d : ℕ} (ν : RetainedCubicMonomial n d) : Forms[n,d] :=
  ⟨monomial ν.val 1, isHomogeneous_monomial 1 ν.property⟩

example : (retainedCubicMonomialForm (n := 1) (d := 1) ⟨Finsupp.single 1 1,
    Finsupp.degree_single _ _⟩).val = X 1 := rfl

/-- Evaluate homogeneous forms at the given cover lifts in the retained frame.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX lines 149–151,
checked against source. The coordinates use `GraphCubeFrameData.values`. -/
def retainedCubicSampleEval {b : wtr_Domain 4} {d : ℕ} {ι : Type}
    (sample : ι → Cover) (w : (graphCubeFrameAt b).domain) :
    Forms[(graphCubeFrameAt b).n,d] →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi fun a ↦
    (aeval ((graphCubeFrameAt b).values (w, sample a))).toLinearMap.comp
      (homogeneousSubmodule (Fin ((graphCubeFrameAt b).n + 1)) ℂ d).subtype

example {b : wtr_Domain 4} {d : ℕ} {ι : Type} (sample : ι → Cover)
    (w : (graphCubeFrameAt b).domain) (f : Forms[(graphCubeFrameAt b).n,d]) (a : ι) :
    retainedCubicSampleEval sample w f a = aeval ((graphCubeFrameAt b).values (w, sample a)) f.val :=
  rfl

/-- The square minor whose columns are samples of the selected pivot monomials.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX lines 149–151,
checked against source, for the retained embedded family. -/
def retainedCubicSampleMinor {b : wtr_Domain 4} {d k : ℕ} (sample : Fin k → Cover)
    (pivot : Fin k → RetainedCubicMonomial (graphCubeFrameAt b).n d)
    (w : (graphCubeFrameAt b).domain) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun a l ↦ retainedCubicSampleEval sample w (retainedCubicMonomialForm (pivot l)) a

example {b : wtr_Domain 4} {d k : ℕ} (sample : Fin k → Cover)
    (pivot : Fin k → RetainedCubicMonomial (graphCubeFrameAt b).n d)
    (w : (graphCubeFrameAt b).domain) (a l : Fin k) :
    retainedCubicSampleMinor sample pivot w a l =
      retainedCubicSampleEval sample w (retainedCubicMonomialForm (pivot l)) a := rfl

#print axioms RetainedCubicMonomial
#print axioms retainedCubicMonomialForm
#print axioms retainedCubicSampleEval
#print axioms retainedCubicSampleMinor

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
