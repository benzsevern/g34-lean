module

public import HodgeLean.Foundations.Library.AlgebraicGeometry.SingularCycles.BoundaryDefs
public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonDefs
public import Other.AlgebraicTopology.Singular.SupportNaturality

@[expose] public section

/-! # Absolute classes and retained generators

Supported witnesses, retained coefficients and comparison maps stay explicit.
-/

noncomputable section
open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
open HodgeLean.Adapters
open scoped Classical
namespace AlgebraicGeometry.SingularCycles

/-- Forget the support of the collected rational cycle on its actual analytic space.
Source: Fulton, Intersection Theory, second edition, §19.1; Hatcher, §3.1. -/
def absoluteClass {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ))
    (b : X →₀ ℚ) (k : ℕ) :=
  forgetSupport ℚ (a3b4_an s) (a3b4_cycleSupport s (collectedCycle b)) ((2 : ℕ) * k)

example {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ))
    (b : X →₀ ℚ) (k : ℕ) : absoluteClass s b k (0 : _) = (0 : _) := map_zero _

/-- Extend the specified retained family using finite rational coefficients.
Source: Fulton, Intersection Theory, second edition, §19.1; Mathlib Finsupp.linearCombination. -/
def retainedCombination {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : ι → V) : (ι →₀ ℚ) →ₗ[ℚ] V := Finsupp.linearCombination ℚ b

example : retainedCombination (fun _ : Unit => (3 : ℚ))
    (Finsupp.single () (2 : ℚ)) = (6 : ℚ) := by
  norm_num [retainedCombination]

/-- Pull back on singular cohomology before the specified rational/sheaf comparison.
The contractible basis is supplied independently of finite type.
Source: Bredon, Sheaf Theory, second edition, II.4, II.6 and III.1. -/
def comparedPullback {X Y : TopCat.{0}}
    (hX : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (f : X ⟶ Y) (n : ℕ) :=
  (HodgeLean.Topology.RationalSheafComparison.comparison X hX n).comp
    (cohomologyMap ℚ n f).toAddMonoidHom

example {X Y : TopCat.{0}}
    (hX : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (f : X ⟶ Y) (n : ℕ) : comparedPullback hX f n (0 : _) = (0 : _) := map_zero _

end AlgebraicGeometry.SingularCycles
