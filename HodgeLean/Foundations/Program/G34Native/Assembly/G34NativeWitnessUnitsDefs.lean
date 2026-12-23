module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicGrassmannianDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicSpecializationDefs

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeLean.Papers
open AlgebraicGeometry.Scheme.Modules
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
open scoped Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "N[" b "]" => GraphCubeFrameData.n (graphCubeFrameAt b)
local notation "Model" => (Fin (4 ^ 2) → ℂ)

/-- The uniform degree data for A2's samples and A5's ideal comparison.
Source: G34 v1.5 §2.1 (subsec:moduli), TeX line 150, checked against source;
the degree clauses are those of `retainedCubic_exists_uniformDegree`. -/
structure RetainedNativeDegree (b : wtr_Domain 4) (d k : ℕ) : Prop where
  positive : 0 < d
  rank_eq : k = 3 ^ 8 * d ^ 8
  surjective : ∀ w : (graphCubeFrameAt b).domain,
    Function.Surjective (retainedCubicRestriction w d)
  nextSurjective : ∀ w : (graphCubeFrameAt b).domain,
    Function.Surjective (retainedCubicRestriction w (d + 1))
  rank : ∀ w : (graphCubeFrameAt b).domain,
    complexProjQuotientRank (retainedCubicImmersion w).ker d = k
  nextRank : ∀ w : (graphCubeFrameAt b).domain,
    complexProjQuotientRank (retainedCubicImmersion w).ker (d + 1) = 3 ^ 8 * (d + 1) ^ 8
  generates : ∀ w : (graphCubeFrameAt b).domain,
    Epi ((pullbackPushforwardAdjunction (degreeProjectiveSpace N[b]).hom).counit.app
      (kernel ((pullbackPushforwardAdjunction (retainedCubicImmersion w).ker.subschemeι).unit.app
        (projectiveDegreeTwist N[b] d))))
  polynomial : ∀ w : (graphCubeFrameAt b).domain,
    HasGeometricHilbertPolynomial (degreeProjectiveSpace N[b]) (coefficientSpec ℂ)
      (projectiveDegreeTwist N[b]) retainedCubicPolynomial (retainedCubicIdeal w)

example {b : wtr_Domain 4} {k : ℕ} (h : RetainedNativeDegree b 2 k) : k = 6 ^ 8 := by
  norm_num [h.rank_eq]

/-- A2–A4 data on a single open at the centre. The A3 entries and A4 quotient use
the same evaluations, so A5 can recover the evaluated ideal.
Source: G34 v1.5 §2.1 (subsec:moduli), TeX line 150, checked against source. -/
structure RetainedNativeCoefficientChart (b : wtr_Domain 4) (n d k : ℕ) where
  W : TopologicalSpace.Opens (graphCubeFrameAt b).domain
  w₀ : W
  centre : w₀.val.val = b
  R₀ : Type
  [ring : CommRing R₀]
  [algebra : Algebra ℂ R₀]
  [finiteType : Algebra.FiniteType ℂ R₀]
  a₀ : ℂ →ₐ[ℂ] R₀
  q₀ : W → R₀ →ₐ[ℂ] ℂ
  pivots : A3MarkedPivots N[b] a₀ (fun _ : W ↦ AlgHom.id ℂ ℂ) q₀ w₀
  marks : ∀ w j, pivots.p w j = retainedCubicMarkImage n w.val j
  holomorphic : ∀ x, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : W ↦ q₀ w x)
  i : coefficientSpec R₀ ⟶ projectiveDegreeGrassmannian N[b] d k
  s : ℕ
  order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial N[b] d
  rows : Fin s ≃ Fin pivots.degreeRows
  cols : Fin k ≃ Fin pivots.degreeColumns
  quotient : ∀ w : W,
    f5sheaf_QuotIso (grassmannianLocusSectionQuotient (coefficientSpecMap (q₀ w) ≫ i))
      (f5sheaf_matHom (retainedDegreeQuotientMatrix order
        (fun j l ↦ q₀ w (pivots.B (rows j) (cols l))))) ∧
    (retainedDegreeProjection order (fun j l ↦ q₀ w (pivots.B (rows j) (cols l)))).ker =
      (retainedCubicRestriction w.val d).ker

attribute [instance] RetainedNativeCoefficientChart.ring RetainedNativeCoefficientChart.algebra
  RetainedNativeCoefficientChart.finiteType

example {b : wtr_Domain 4} {n d k : ℕ} (C : RetainedNativeCoefficientChart b n d k) :
    C.pivots.p C.w₀ 0 = retainedCubicMarkImage n C.w₀.val 0 := by
  rw [C.marks]

#print axioms RetainedNativeDegree
#print axioms RetainedNativeCoefficientChart

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
