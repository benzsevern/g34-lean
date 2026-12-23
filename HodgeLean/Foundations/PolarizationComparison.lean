module

public import HodgeLean.Foundations.PositivePolarizationProofs

@[expose] public section

/-! # Comparison of the two polarization predicates -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Module
open scoped TensorProduct
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Symplectic NumberField

namespace HodgeLean.Foundations

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- **Positivity implies nondegeneracy.** If `ω` is positive for some `I` (`p1_IsPositive`), the
contraction `contract ω : V^∨ → V` is bijective. Over `ℝ`, `c (φ) = 0` gives
`φ (c (φ ∘ I)) = -(φ ∘ I) (c φ) = 0` by alternation of `B_ω`, so `φ = 0`; injectivity descends
to `ℚ`, and `dim V^∨ = dim V`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed., §4.1 (the Riemann form of a
positive definite Hermitian form is nondegenerate); Bourbaki, *Algèbre*, ch. IX, §1. -/
theorem p1_isNondegenerate_of_isPositive {ω : ⋀[ℚ]^2 V}
    {I : ℝ ⊗[ℚ] V →ₗ[ℝ] ℝ ⊗[ℚ] V} (h : p1_IsPositive ω I) : IsNondegenerate ω :=
  p1_isNondegenerate_of_isPositive_aux h

end Linear

variable (A : Over (Spec ↧ℂ)) [GrpObj A]
  [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]

/-- **`p1_IsPolarization` is `PolarizationPositive`.** A class is a polarization exactly when its
2-vector is nondegenerate and its form `E_ω` is a polarization of the weight-one Hodge structure.
For nondegenerate `ω` and `I² = -1`, invariance of `B_ω` under `Iᵀ` is invariance of `E_ω` under `I`
(the first Riemann relation, `spec_firstRiemannRelation`), and `B_ω (φ ∘ I, φ) = E_ω (x, I x)` for
`x = contract ω φ` (`spec_polarizationPositive_iff`). Source: Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed., §4.1–4.2; `spec_polarizationPositive_iff`, `spec_firstRiemannRelation`. -/
theorem p1_isPolarization_iff (pol : HQ A 2) :
    p1_IsPolarization A pol ↔
      ∃ hη : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf A) pol),
        PolarizationPositive (finiteBetti_abelian A) (spec_bettiDeRhamIso_abelian A)
          (hodgeDecomposition_of_abelian A) (torusCohomology_cupProductOf A) hη :=
  p1_isPolarization_iff_aux A pol

/-- **A polarization is nondegenerate.** `IsNondegenerate (polarizationVec … pol)` follows from
`p1_IsPolarization A pol` by `p1_isNondegenerate_of_isPositive`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed., §4.1;
`p1_isNondegenerate_of_isPositive`. -/
theorem p1_isNondegenerate {pol : HQ A 2} (hP : p1_IsPolarization A pol) :
    IsNondegenerate (polarizationVec (torusCohomology_cupProductOf A) pol) :=
  letI := (torusCohomology_cupProductOf A).finite
  p1_isNondegenerate_of_isPositive hP

/-- **A polarization is of type `(1,1)`.** `pol ∈ Hdg¹(A; ℚ)`.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed., §4.1 (first Riemann relation);
`p1_isPolarization_iff`, `spec_polarizationPositive_iff`. -/
theorem p1_mem_hdg {pol : HQ A 2} (hP : p1_IsPolarization A pol) :
    (pol : H^(2 * 1)(A; ℚ)) ∈ Hdg^1(A; ℚ) :=
  p1_mem_hdg_aux A hP

variable [IsCommMonObj A]

/-- **The adjoint of an endomorphism action is an endomorphism action.** For a polarization,
the `E_ω`-adjoint of the action of every `φ ∈ End⁰(A)` on `H¹(A; ℚ)` is the action of an
element of `End⁰(A)`. The action of `φ` is a Hodge endomorphism, the adjoint of a Hodge
endomorphism is a Hodge endomorphism (`E_ω` is `I`-invariant), and every Hodge endomorphism of
`H¹` is the action of an element of `End⁰(A)` (`gagaw_spec_abelianEnd0Action_range`). This is the
witness `hR` that `p1_rosati` takes.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed., §5.1 (the Rosati involution is
the adjoint for the Riemann form) and Proposition 1.2.1; Mumford, *Abelian Varieties*, §20;
`gagaw_spec_abelianEnd0Action_range`. -/
theorem p1_adjoint_mem_range {pol : HQ A 2} (hP : p1_IsPolarization A pol)
    (φ : AbelianEnd0 A) :
    letI := (torusCohomology_cupProductOf A).finite
    p1_adjoint (polarizationVec (torusCohomology_cupProductOf A) pol) (p1_isNondegenerate A hP)
        (abelianEnd0Action A φ).unop ∈
      Set.range fun ψ : AbelianEnd0 A => (abelianEnd0Action A ψ).unop :=
  p1_adjoint_mem_range_aux A hP φ

end HodgeLean.Foundations
