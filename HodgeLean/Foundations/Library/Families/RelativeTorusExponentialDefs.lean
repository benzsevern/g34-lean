module

public import HodgeLean.Foundations.Library.Families.RelativeTorusFibre
public import HodgeLean.Foundations.Library.Families.RelativeDegreeOnePeriodCoordinates

/-! # The exponential of a pulled-back abelian scheme in local Lie coordinates
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Manifold TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program
open scoped ContDiff CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativeTorusExponential

open RelativeDegreeOnePeriodCoordinates (fibreDimension)

/-- The kernel of the exponential of the actual fibre.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1
(checked against source). -/
abbrev fibreLattice {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) (hP : IsProjective (b1_complexFiber A σ).total.hom) :
    Submodule ℤ (Fin (fibreDimension A σ) → ℂ) :=
  letI : IsProjective (b1_complexFiber A σ).total.hom := hP
  letI : IsIntegral (b1_complexFiber A σ).total.left := b1_baseChange_isIntegral_of_field A σ.left
  abelianPeriodLattice (b1_complexFiber A σ).total

/-- The fibre exponential in the coordinates used by the existing period comparison.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1
(checked against source). -/
def fibreExp {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) (hP : IsProjective (b1_complexFiber A σ).total.hom)
    (v : Fin (fibreDimension A σ) → ℂ) : ComplexPoint (b1_complexFiber A σ).total :=
  letI : IsProjective (b1_complexFiber A σ).total.hom := hP
  letI : IsIntegral (b1_complexFiber A σ).total.left := b1_baseChange_isIntegral_of_field A σ.left
  letI : IsCommMonObj (b1_complexFiber A σ).total := isCommMonObj_of_complexSelfProductIntegral _
    (complexSelfProductIntegral_of_isIntegral _)
  (complexExponential (b1_complexFiber A σ).total (fibreDimension A σ) v).toMul

/-- The fibre lattice is precisely the kernel of the fibre exponential.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1
(checked against source). -/
theorem fibreExp_eq_one_iff {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) (hP : IsProjective (b1_complexFiber A σ).total.hom)
    (v : Fin (fibreDimension A σ) → ℂ) :
    fibreExp A σ hP v = 1 ↔ v ∈ fibreLattice A σ hP := Iff.rfl

/-- The total space of the pullback on complex points.
Source: Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §9.1.1,
Theorem 9.3 (checked against source), and `relTorus_pullback_trivialization`. -/
abbrev PullbackPoints {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) :=
  {x : B × ComplexPoint (Over.mk (A.total.hom ≫ M.hom)) //
    Point.map (relTorus_totalProj M A) x.2 = q x.1}

/-- A fibre point in the total space of the pullback.
Source: `relTorus_fibreHomeomorph`, using the fibre of the morphism on complex points. -/
def pointInPullback {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (b : B)
    (x : ComplexPoint (b1_complexFiber A (q b)).total) : PullbackPoints M A q :=
  ⟨(b, relTorus_fibreIncl M A (q b) x), by
    obtain ⟨incl, hincl⟩ := relTorus_fibreHomeomorph M A (q b)
    change Point.map (relTorus_totalProj M A) (relTorus_fibreIncl M A (q b) x) = q b
    rw [← hincl x]
    exact (incl x).2⟩

/-- A frame of the relative exponential on an open set. The jointly continuous map uses
the actual fibre exponential. A kernel vector through the centre extends to a holomorphic
section of the kernel in the same frame.
Source: Conrad, *Abelian Varieties: Geometry, Parameter Spaces, and Arithmetic* (2005), §7.1
(checked against source); Corvaja–Noguchi–Zannier, *Analytic and rational sections of relative
semi-abelian varieties* (2020), §4.2, Eq. (4.6) (checked against source for a disc). -/
structure LocalExponential (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Type} [TopologicalSpace B] [ChartedSpace E B]
    {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    {U : Set B} (centre : U) (r : ℕ) where
  frame : ∀ b : U, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A (q b)) → ℂ)
  continuous_exp : Continuous (fun p : U × (Fin r → ℂ) ↦
    pointInPullback A q p.1 (fibreExp A (q p.1) (hP p.1) (frame p.1 p.2)))
  extend_kernel : ∀ (v : Fin r → ℂ), frame centre v ∈ fibreLattice A (q centre) (hP centre) →
    ∃ (W : Set B) (hWU : W ⊆ U) (s : B → Fin r → ℂ),
      IsOpen W ∧ centre.1 ∈ W ∧ ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Fin r → ℂ) ω s W ∧
      s centre = v ∧ ∀ b (hb : b ∈ W),
        frame ⟨b, hWU hb⟩ (s b) ∈ fibreLattice A (q b) (hP b)

example {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) (hP : IsProjective (b1_complexFiber A σ).total.hom) :
    fibreExp A σ hP 0 = 1 :=
  (fibreExp_eq_one_iff A σ hP 0).mpr (Submodule.zero_mem _)

#print axioms fibreLattice
#print axioms fibreExp
#print axioms fibreExp_eq_one_iff
#print axioms PullbackPoints
#print axioms pointInPullback
#print axioms LocalExponential

end HodgeLean.Foundations.Library.Families.RelativeTorusExponential
