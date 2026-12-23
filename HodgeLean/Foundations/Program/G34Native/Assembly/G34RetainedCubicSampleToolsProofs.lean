module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSampleDefs

/-! # The monomial basis and its evaluation along the period chart -/

@[expose] public noncomputable section

open MvPolynomial HodgeLean.Papers
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (graphCubeFrameAt)
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.G34RetainedCubicSampleTools

local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ
local notation "PeriodModel" => Fin (4 ^ 2) → ℂ

/-- Restrict the coefficient basis to exactly the exponents of the chosen degree.
Source: Mathlib, `MvPolynomial.basisRestrictSupport` and `homogeneousSubmodule_eq_finsupp_supported`. -/
def monomialBasis (n d : ℕ) :
    Module.Basis (RetainedCubicMonomial n d) ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ d) :=
  (basisRestrictSupport ℂ {ν : Fin (n + 1) →₀ ℕ | ν.degree = d}).map
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported _ _ _).symm)

/-- The restricted coefficient basis uses the actual monomials with unit coefficient.
Source: Mathlib, `MvPolynomial.basisRestrictSupport`. -/
theorem monomialBasis_apply {n d : ℕ} (ν : RetainedCubicMonomial n d) :
    monomialBasis n d ν = retainedCubicMonomialForm ν := by
  classical
  let exponents : Set (Fin (n + 1) →₀ ℕ) := {v | v.degree = d}
  let degrees := homogeneousSubmodule (Fin (n + 1)) ℂ d
  let basis := basisRestrictSupport ℂ exponents
  have hsupport : restrictSupport ℂ exponents = degrees :=
    (homogeneousSubmodule_eq_finsupp_supported _ _ _).symm
  let e := LinearEquiv.ofEq _ _ hsupport
  apply Subtype.ext
  calc
    _ = ((basis ν).val : MvPolynomial (Fin (n + 1)) ℂ) :=
      (congrArg (fun x : degrees ↦ x.val) (Module.Basis.map_apply basis e ν)).trans
        (LinearEquiv.coe_ofEq_apply hsupport (basis ν))
    _ = (basis.repr.symm (Finsupp.single ν 1)).val :=
      congrArg Subtype.val (basis.repr_symm_single_one ν).symm
    _ = _ := by
      change AddMonoidAlgebra.ofCoeff
        (↑((Finsupp.supportedEquivFinsupp (R := ℂ) exponents).symm
          (Finsupp.single ν (1 : ℂ))) : (Fin (n + 1) →₀ ℕ) →₀ ℂ) =
            AddMonoidAlgebra.ofCoeff (Finsupp.single ν.val 1)
      exact congrArg AddMonoidAlgebra.ofCoeff
        (Finsupp.supportedEquivFinsupp_symm_single (R := ℂ) exponents ν 1)

/-- Evaluating a fixed monomial at a fixed lift is holomorphic in the period.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX lines 149–151,
checked against source. The frame's joint holomorphy is `GraphCubeFrameData.holomorphic`. -/
theorem sampleMonomial_contMDiff {b : wtr_Domain 4} {d : ℕ} {ι : Type}
    (sample : ι → Cover) (a : ι) (ν : RetainedCubicMonomial (graphCubeFrameAt b).n d) :
    ContMDiff 𝓘(ℂ, PeriodModel) 𝓘(ℂ, ℂ) ω (fun w : (graphCubeFrameAt b).domain ↦
      retainedCubicSampleEval sample w (retainedCubicMonomialForm ν) a) := by
  let C := graphCubeFrameAt b
  have pair : ContMDiff 𝓘(ℂ, PeriodModel) (𝓘(ℂ, PeriodModel).prod 𝓘(ℂ, Cover)) ω
      (fun w : C.domain ↦ (w, sample a)) := contMDiff_id.prodMk contMDiff_const
  have values := C.holomorphic.comp pair
  change ContMDiff 𝓘(ℂ, PeriodModel) 𝓘(ℂ, ℂ) ω
    (fun w : C.domain ↦ aeval (C.values (w, sample a)) (monomial ν.val (1 : ℂ)))
  simp only [aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact contMDiff_finsetProd (fun i _ ↦
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (C.n + 1) ↦ ℂ) i).contMDiff.comp
      values).pow _))

#print axioms monomialBasis
#print axioms monomialBasis_apply
#print axioms sampleMonomial_contMDiff

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.G34RetainedCubicSampleTools
