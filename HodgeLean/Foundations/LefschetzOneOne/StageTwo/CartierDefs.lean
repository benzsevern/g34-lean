module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.Coefficients
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingSheaf
public import HodgeLean.Foundations.Library.Curves.CurveDivisorsDefs

@[expose] public section

/-! # Local meromorphic equations and their divisor modules

Matching coordinates use the transition fⱼ/fᵢ for the local frames 1/fᵢ of O(D).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry
open HodgeLean.Foundations.Curves.Picard.LineBundles
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- A Cartier presentation retains local meromorphic equations, their regular unit ratios,
and the associated integral Weil divisor. The ratio convention is that of O(D).
Source: Hartshorne, Algebraic Geometry, II.6, Cartier divisors and Proposition 6.13. -/
structure CartierPresentation (X : Scheme) [IsIntegral X] [IsLocallyNoetherian X] where
  transitions : Cocycle X
  equation : transitions.I → X.functionField
  nonzero : ∀ i, equation i ≠ 0
  ratio : ∀ i j (V : X.Opens) (hi : V ≤ transitions.opens i)
    (hj : V ≤ transitions.opens j) [Nonempty V],
    X.germToFunctionField V (transitions.value i j V hi hj : Γ(X, V)) * equation i =
      equation j
  divisor : AlgebraicCycle.weilDivisors X ℤ
  order : ∀ i (x : X), x ∈ transitions.opens i → divisor.1 x = X.ord (equation i) x

/-- The actual O(D) is the matching module of the local coefficients in frames 1/fᵢ.
Source: Hartshorne, Algebraic Geometry, II.6, Proposition 6.13; Matching.line. -/
def divisorLine {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (D : CartierPresentation X) : Line X := Matching.line D.transitions

example {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (D : CartierPresentation X) (x : X) : ∃ U : X.Opens, x ∈ U ∧
    Nonempty ((divisorLine D).module.restrict U.ι ≅ unit U.toScheme) :=
  (divisorLine D).trivial x

/-- The single-chart identity cocycle used for a principal Cartier divisor.
Source: Hartshorne, Algebraic Geometry, II.6, principal Cartier divisors. -/
def principalTransitions (X : Scheme) : Cocycle X where
  I := Unit
  opens _ := ⊤
  covers _ := ⟨(), trivial⟩
  value _ _ _ _ _ := 1
  restrict _ _ _ _ _ _ _ _ _ := map_one _
  identity _ _ _ := rfl
  cocycle _ _ _ _ _ _ _ := one_mul _

example (X : Scheme) (V : X.Opens) :
    (principalTransitions X).value () () V le_top le_top = 1 := rfl

end HodgeLean.Foundations.LefschetzOneOne.StageTwo
