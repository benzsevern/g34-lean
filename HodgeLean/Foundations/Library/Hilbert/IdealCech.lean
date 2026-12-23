module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModuleFiniteCohomology

@[expose] public section

/-! # The native Čech graded module of polynomial equations

These are the existing NYLL homogeneous-fraction complexes, applied to the actual
polynomial ideal, with their actual coordinate multiplication operators.
-/

noncomputable section
open MvPolynomial ProjSpaceCech
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- The actual graded ideal as a native homogeneous-fraction Čech input.
Source: Nitsure, §2, ideal-sheaf cohomology on projective space;
ProjSpaceCech.GradedModule.sub and its coordinate-localization construction. -/
def idealCechModule (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    GradedModule ℂ n :=
  (GradedModule.free ℂ n).sub (I.restrictScalars ℂ)
    (fun j a ha => I.mul_mem_left (X j) ha)

/-- The actual coordinate quotient as a native graded module.
Source: Nitsure, §2, the homogeneous coordinate quotient;
ProjSpaceCech.GradedModule.quot. -/
def coordinateCechModule (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    GradedModule ℂ n :=
  (GradedModule.free ℂ n).quot (I.restrictScalars ℂ)
    (fun j a ha => I.mul_mem_left (X j) ha)

/-- Checked: in every natural degree, the native ideal module contains precisely
the original homogeneous equations; no cohomology comparison is assumed.
Source: the definitions of idealCechModule and GradedModule.freeGrade. -/
theorem idealCechModule_grade (n d : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    (idealCechModule n I).grade (d : ℤ) =
      I.restrictScalars ℂ ⊓ homogeneousSubmodule (Fin (n + 1)) ℂ d := by
  change GradedModule.freeGrade ℂ n (d : ℤ) ⊓ I.restrictScalars ℂ = _
  rw [GradedModule.freeGrade_of_nonneg ℂ n (Int.natCast_nonneg d), Int.toNat_natCast,
    inf_comm]

/-- A degreewise surjective native presentation of the coordinate quotient.
Source: the standard graded quotient presentation; Nitsure, §2. -/
def coordinateCechPresentation (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    GradedModule.Presentation (coordinateCechModule n I) where
  J := Unit
  d₀ _ := 0
  hom := {
    toLinearMap := (I.restrictScalars ℂ).mkQ.comp (LinearMap.proj ())
    mem_grade := by
      intro d f hf
      refine ⟨f (), ?_, rfl⟩
      have h : f () ∈ GradedModule.freeGrade ℂ n (d + 0) := hf () (Set.mem_univ ())
      rw [add_zero] at h
      exact h
    xMul_comm := fun _ => rfl }
  surj := by
    rintro d q ⟨a, ha, rfl⟩
    refine ⟨fun _ => a, fun _ _ => ?_, rfl⟩
    change a ∈ GradedModule.freeGrade ℂ n (d + 0)
    rw [add_zero]
    exact ha

/-- Composition of native graded homomorphisms.
Source: the degree and coordinate compatibility in GradedModule.Hom. -/
def gradedHomComp {n : ℕ} {D E F : GradedModule ℂ n}
    (g : GradedModule.Hom E F) (f : GradedModule.Hom D E) : GradedModule.Hom D F where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  mem_grade d a ha := g.mem_grade d _ (f.mem_grade d a ha)
  xMul_comm j := by
    rw [LinearMap.comp_assoc, f.xMul_comm j, ← LinearMap.comp_assoc, g.xMul_comm j,
      LinearMap.comp_assoc]

/-- A degreewise surjective map transports an actual finite graded presentation.
Source: finite graded presentations; Nitsure, §2. -/
def mapGradedPresentation {n : ℕ} {D E : GradedModule ℂ n}
    (σ : GradedModule.Presentation D) (f : GradedModule.Hom D E)
    (hsurj : ∀ d a, a ∈ E.grade d → ∃ b ∈ D.grade d, f.toLinearMap b = a) :
    GradedModule.Presentation E where
  J := σ.J
  d₀ := σ.d₀
  hom := gradedHomComp f σ.hom
  surj d a ha := by
    obtain ⟨b, hb, hba⟩ := hsurj d a ha
    obtain ⟨c, hc, hcb⟩ := σ.surj d b hb
    exact ⟨c, hc, by change f.toLinearMap (σ.hom.toLinearMap c) = a; rw [hcb, hba]⟩

/-- Evaluation identifies the equations in the native quotient-presentation kernel
with the graded ideal. The carrier of the native submodule construction is retained.
Source: the standard graded ideal/quotient sequence; Nitsure, §2. -/
def idealKernelEvaluation (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    GradedModule.Hom (coordinateCechPresentation n I).ker (idealCechModule n I) where
  toLinearMap := LinearMap.proj ()
  mem_grade d f hf := by
    refine ⟨?_, ?_⟩
    · have h : f () ∈ GradedModule.freeGrade ℂ n (d + 0) := hf.1 () (Set.mem_univ ())
      rw [add_zero] at h
      exact h
    · exact (Submodule.Quotient.mk_eq_zero (I.restrictScalars ℂ)).mp hf.2
  xMul_comm _ := rfl

/-- Checked: every homogeneous ideal equation lifts in its own degree to the
kernel of the actual coordinate-quotient presentation.
Source: the standard graded ideal/quotient sequence; Nitsure, §2. -/
theorem idealKernelEvaluation_surjective (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    ∀ d a, a ∈ (idealCechModule n I).grade d →
      ∃ b ∈ (coordinateCechPresentation n I).ker.grade d,
        (idealKernelEvaluation n I).toLinearMap b = a := by
  intro d a ha
  refine ⟨fun _ => a, ⟨?_, ?_⟩, rfl⟩
  · intro i hi
    change a ∈ GradedModule.freeGrade ℂ n (d + 0)
    rw [add_zero]
    exact ha.1
  · exact (Submodule.Quotient.mk_eq_zero (I.restrictScalars ℂ)).mpr ha.2

/-- An actual finite degreewise presentation of the native ideal module, obtained
from the Noetherian kernel theorem and the checked evaluation map.
Source: Hilbert's basis theorem; Nitsure, §2;
ProjSpaceCech.GradedModule.Presentation.ker_isFG. -/
def idealCechPresentation (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    GradedModule.Presentation (idealCechModule n I) :=
  mapGradedPresentation
    (Classical.choice (GradedModule.Presentation.ker_isFG (coordinateCechPresentation n I)))
    (idealKernelEvaluation n I) (idealKernelEvaluation_surjective n I)

/-- Checked: the actual native ideal Čech cohomology is finite dimensional.
This uses its constructed finite presentation, without a regularity assumption.
Source: finiteness of coherent projective cohomology; Nitsure, §2;
ProjSpaceCech.GradedModule.finite_cohomology_of_isFG. -/
theorem idealCech_finite_cohomology (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (i : ℕ) :
    Module.Finite ℂ (GradedModule.H (idealCechModule n I) i) :=
  GradedModule.finite_cohomology_of_isFG _ ⟨idealCechPresentation n I⟩ i

/-- Shifting degrees transports a native finite graded presentation.
Source: graded twists of a finite presentation; Nitsure, §2. -/
def shiftGradedPresentation {n : ℕ} {D : GradedModule ℂ n}
    (σ : GradedModule.Presentation D) (t : ℤ) :
    GradedModule.Presentation (D.shift t) where
  J := σ.J
  d₀ j := σ.d₀ j + t
  hom := {
    toLinearMap := σ.hom.toLinearMap
    mem_grade := by
      intro d f hf
      apply σ.hom.mem_grade (d + t)
      intro j hj
      have h : f j ∈ GradedModule.freeGrade ℂ n (d + (σ.d₀ j + t)) := hf j hj
      change f j ∈ GradedModule.freeGrade ℂ n ((d + t) + σ.d₀ j)
      rwa [show d + (σ.d₀ j + t) = (d + t) + σ.d₀ j by omega] at h
    xMul_comm := σ.hom.xMul_comm }
  surj d a ha := by
    obtain ⟨f, hf, hfa⟩ := σ.surj (d + t) a ha
    refine ⟨f, ?_, hfa⟩
    intro j hj
    have h : f j ∈ GradedModule.freeGrade ℂ n ((d + t) + σ.d₀ j) := hf j hj
    change f j ∈ GradedModule.freeGrade ℂ n (d + (σ.d₀ j + t))
    rwa [show (d + t) + σ.d₀ j = d + (σ.d₀ j + t) by omega] at h

/-- Checked: all twists of the actual ideal Čech module have finite-dimensional
cohomology. The presentation is constructed before applying the native finiteness theorem.
Source: finiteness of twisted coherent projective cohomology; Nitsure, §§2–3. -/
theorem idealCech_twist_finite_cohomology (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (t : ℤ) (i : ℕ) :
    Module.Finite ℂ (GradedModule.H ((idealCechModule n I).shift t) i) :=
  GradedModule.finite_cohomology_of_isFG _
    ⟨shiftGradedPresentation (idealCechPresentation n I) t⟩ i

#print axioms shiftGradedPresentation
#print axioms idealCech_twist_finite_cohomology

#print axioms idealCechPresentation
#print axioms idealCech_finite_cohomology

#print axioms gradedHomComp
#print axioms mapGradedPresentation
#print axioms idealKernelEvaluation
#print axioms idealKernelEvaluation_surjective

#print axioms idealCechModule
#print axioms coordinateCechModule
#print axioms idealCechModule_grade
#print axioms coordinateCechPresentation

end HodgeLean.Foundations.Library.Hilbert
