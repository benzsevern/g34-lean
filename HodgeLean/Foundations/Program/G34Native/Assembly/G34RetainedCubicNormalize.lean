module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicNormalizeProofs

/-! # G34 C1.3(a), A2 — normalized monomials

Implication from the fixed minor and kernel equality to the normalized basis
on the same retained open.
-/

@[expose] public noncomputable section

open AlgebraicGeometry MvPolynomial HodgeLean.Papers
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (graphCubeFrameAt)
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ
local notation "PeriodModel" => Fin (4 ^ 2) → ℂ

/-- Solve the rectangular coefficient system holomorphically on the same open.
The complementary monomials minus their pivot combinations form a basis of the
degree restriction kernel.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli), TeX lines 149–151,
checked against source.
Falsifier: on the projective line the degree-one section `X₁` is missed by sampling only
`[1:0]`, and a repeated lift gives a singular rank-two minor. -/
theorem retainedCubic_exists_normalizedMonomials
    {b : wtr_Domain 4} {d k s : ℕ} (W : TopologicalSpace.Opens (graphCubeFrameAt b).domain)
    (sample : Fin k → Cover)
    (order : Fin k ⊕ Fin s ≃ RetainedCubicMonomial (graphCubeFrameAt b).n d)
    (hdet : ∀ w : W, (retainedCubicSampleMinor sample (order ∘ Sum.inl) w.val).det ≠ 0)
    (hker : ∀ w : W, (retainedCubicSampleEval sample w.val).ker =
      (retainedCubicRestriction w.val d).ker) :
    ∃ B : Fin s → Fin k → (graphCubeFrameAt b).domain → ℂ,
      (∀ j l, ContMDiffOn 𝓘(ℂ, PeriodModel) 𝓘(ℂ, ℂ) ω (B j l) W) ∧
      ∀ w : W,
        (∀ a j, (∑ l, retainedCubicSampleMinor sample (order ∘ Sum.inl) w.val a l * B j l w.val) =
          retainedCubicSampleEval sample w.val (retainedCubicMonomialForm (order (Sum.inr j))) a) ∧
        let q := fun j : Fin s ↦ retainedCubicMonomialForm (order (Sum.inr j)) -
          ∑ l, B j l w.val • retainedCubicMonomialForm (order (Sum.inl l))
        LinearIndependent ℂ q ∧ Submodule.span ℂ (Set.range q) = (retainedCubicRestriction w.val d).ker :=
  G34RetainedCubicNormalizeProofs.retainedCubic_exists_normalizedMonomials_aux W sample order hdet hker

#print axioms retainedCubic_exists_normalizedMonomials

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
