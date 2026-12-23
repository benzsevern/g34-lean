module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSampleDefs
public import HodgeLean.Foundations.Library.Hilbert.CTrimJointMapDefs

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial HodgeLean.Papers
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
  (graphCubeFrameAt graphPeriodShift graphQuotientLift theta filtration)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

/-- The zero lift followed by the sixteen ordered division lifts.
Source: G34 v1.5, §2.1 (subsec:moduli), TeX lines 149–151, checked against source. -/
def retainedCubicMarkLift (n : ℕ) (w : wtr_Domain 4) : Fin 17 → ((Fin 4 ⊕ Fin 4) → ℂ) :=
  Fin.cases 0 fun i : Fin 16 ↦ (n : ℂ)⁻¹ • graphPeriodShift w
    (Pi.basisFun ℤ ((Fin 4 ⊕ Fin 4) × Fin 2) (Fintype.equivOfCardEq (by decide) i))

example (n : ℕ) (w : wtr_Domain 4) : retainedCubicMarkLift n w 0 = 0 := rfl

/-- The homogeneous values of the actual retained frame at the ordered mark.
Source: G34 v1.5, §2.1 (subsec:moduli), TeX lines 149–151, checked against source. -/
def retainedCubicMarkValues (n : ℕ) {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain)
    (j : Fin 17) : Fin ((graphCubeFrameAt b).n + 1) → ℂ :=
  (graphCubeFrameAt b).values (w, retainedCubicMarkLift n w.val j)

example (n : ℕ) {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain) :
    retainedCubicMarkValues n w 0 = (graphCubeFrameAt b).values (w, 0) := rfl

/-- The ordered native mark followed by the immersion of the same retained frame.
Source: G34 v1.5, §2.1 (subsec:moduli), TeX lines 149–151, checked against source. -/
def retainedCubicMarkImage (n : ℕ) {b : wtr_Domain 4} (w : (graphCubeFrameAt b).domain)
    (j : Fin 17) : Spec ↧ℂ ⟶ (degreeProjectiveSpace (graphCubeFrameAt b).n).left :=
  (theta w.val (QuotientAddGroup.mk
    ((filtration w.val).mkQ (graphQuotientLift (retainedCubicMarkLift n w.val j))))).left ≫
      retainedCubicImmersion w

/-- The determinant and pivot values, then the degree entries and marked ratios. -/
abbrev RetainedCubicJointIndex (N s k : ℕ) :=
  Option (Fin 17) ⊕ ((Fin s × Fin k) ⊕ (Fin 17 × Fin (N + 1)))

/-- The common denominator as a polynomial over the old coefficient ring. -/
def retainedCubicJointDenominator {R : Type} [CommRing R] (N s k : ℕ) (δ : R) :
    MvPolynomial (RetainedCubicJointIndex N s k) R :=
  C δ * X (Sum.inl none) * ∏ j : Fin 17, X (Sum.inl (some j))

/-- Substitution for the additional variables, including the normalized pivot coordinates. -/
def retainedCubicJointEntries {N s k : ℕ} (c : Fin 17 → Fin (N + 1))
    (det : ℂ) (B : Fin s → Fin k → ℂ) (v : Fin 17 → Fin (N + 1) → ℂ) :
    RetainedCubicJointIndex N s k → ℂ
  | .inl none => det
  | .inl (some j) => v j (c j)
  | .inr (.inl (j, l)) => B j l
  | .inr (.inr (j, i)) => v j i / v j (c j)

example (B : Fin 1 → Fin 1 → ℂ) (v : Fin 17 → Fin 2 → ℂ) :
    retainedCubicJointEntries (fun _ ↦ 1) 2 B v (Sum.inr (Sum.inl (0, 0))) = B 0 0 := rfl

#print axioms retainedCubicMarkLift
#print axioms retainedCubicMarkValues
#print axioms retainedCubicMarkImage
#print axioms RetainedCubicJointIndex
#print axioms retainedCubicJointDenominator
#print axioms retainedCubicJointEntries

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
