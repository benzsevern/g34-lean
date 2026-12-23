module

public import HodgeLean.Foundations.Program.SchoenCycleClassDefs
public import HodgeLean.Foundations.Program.SchoenCyclePushDefs
public import HodgeLean.Foundations.Program.SchoenCycleC2NormalizedSumHelpers

@[expose] public section

/-! # Supported basis and dependent witness transport

The coefficients and supported groups retain their specified ambient spaces.
-/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeLean.Foundations HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations.Program
open scoped BigOperators Manifold ContDiff OnePoint TensorProduct
namespace HodgeLean.WitnessSelection.StageTwo

/-- Coordinates for a specified change of rational basis, in contravariant order.
Source: Bourbaki, Algebra, II, §3, coordinates relative to a basis. -/
def basisCoefficients {V : Type*} [AddCommGroup V] [Module ℚ V]
    {n m : ℕ} (b c : Module.Basis (Fin n) ℚ V)
    (a : Fin n → Fin m → ℚ) (j : Fin n) (t : Fin m) : ℚ :=
  ∑ i, b.repr (c j) i * a i t

example {V : Type*} [AddCommGroup V] [Module ℚ V] {n m : ℕ}
    (b : Module.Basis (Fin n) ℚ V) (a : Fin n → Fin m → ℚ) :
    basisCoefficients b b a = a := by
  funext j t
  simp [basisCoefficients, Module.Basis.repr_self, Finsupp.single_apply]

/-- The actual cycle after changing the coefficients of the retained component orbit.
Repeated primes are collected by the existing rational orbit construction.
Source: Fulton, Intersection Theory, §1.4. -/
def changedOrbit {V : Type*} [AddCommGroup V] [Module ℚ V]
    {n m : ℕ} (b c : Module.Basis (Fin n) ℚ V)
    (a : Fin n → Fin m → ℚ) {Q W : Over (Spec ↧ℂ)} [IsIntegral Q.left]
    (ι : Q ⟶ W) (δ : W ⟶ W) (j : Fin n) : AlgebraicCycle W.left ℚ :=
  s2e_rationalOrbitCycle ι δ m (basisCoefficients b c a j)

example {V : Type*} [AddCommGroup V] [Module ℚ V] {n m : ℕ}
    (b c : Module.Basis (Fin n) ℚ V) (a : Fin n → Fin m → ℚ)
    {Q W : Over (Spec ↧ℂ)} [IsIntegral Q.left] (ι : Q ⟶ W) (δ : W ⟶ W) (j) :
    changedOrbit b c a ι δ j =
      s2e_rationalOrbitCycle ι δ m (basisCoefficients b c a j) := rfl

end HodgeLean.WitnessSelection.StageTwo
