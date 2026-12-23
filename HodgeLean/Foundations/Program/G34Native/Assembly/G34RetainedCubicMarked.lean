module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicMarkedProofs

/-! # G34 C1.3(a), A3 — marked pivots and detecting coefficient algebra

Implication from the retained graph frame and A2 coefficient data to the common
coefficient algebra and ambient marked sections. The relative degree quotient
and the incidence of those sections with its subscheme belong to A4–A7.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial HodgeLean.Papers
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap (A3MarkedPivots)
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (GraphCubeFrameData graphCubeFrameAt)

open scoped ContDiff Manifold

local notation "center(" b ")" =>
  Subtype.mk b (GraphCubeFrameData.center_mem (graphCubeFrameAt b))
local notation "Cover" => (Fin 4 ⊕ Fin 4) → ℂ

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

/-- Choose one nonzero coordinate for each ordered mark on one open containing the centre.
The old denominator, the minor determinant and the 17 chosen coordinates give one
polynomial denominator on the enlarged list of coefficients.
Source: G34 v1.5, §2.1 (subsec:moduli), TeX lines 149–151, checked against source. -/
theorem retainedCubic_exists_markedPivots
    {b : wtr_Domain 4} (n : ℕ) {d k s : ℕ}
    (W : TopologicalSpace.Opens (graphCubeFrameAt b).domain) (hb : center(b) ∈ W)
    (sample : Fin k → Cover)
    (pivot : Fin k → RetainedCubicMonomial (graphCubeFrameAt b).n d)
    (B : Fin s → Fin k → (graphCubeFrameAt b).domain → ℂ)
    (hdet : ∀ w : W, (retainedCubicSampleMinor sample pivot w.val).det ≠ 0)
    {R : Type} [CommRing R] [Algebra ℂ R] (q : W → R →ₐ[ℂ] ℂ) (δ : R)
    (hδcont : Continuous (fun w : W ↦ q w δ)) (hδ : q ⟨center(b), hb⟩ δ ≠ 0) :
    ∃ (W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain)
      (_ : center(b) ∈ W₀) (hle : W₀ ≤ W) (c : Fin 17 → Fin ((graphCubeFrameAt b).n + 1)),
      (∀ w : W₀, (retainedCubicSampleMinor sample pivot w.val).det ≠ 0) ∧
      (∀ (w : W₀) j, retainedCubicMarkValues n w.val j (c j) ≠ 0) ∧
      ∀ w : W₀, MvPolynomial.eval₂ (q ⟨w.val, hle w.property⟩).toRingHom
        (retainedCubicJointEntries c (retainedCubicSampleMinor sample pivot w.val).det
          (fun j l ↦ B j l w.val) (retainedCubicMarkValues n w.val))
        (retainedCubicJointDenominator (graphCubeFrameAt b).n s k δ) ≠ 0 :=
  G34RetainedCubicMarkedProofs.retainedCubic_exists_markedPivots_aux n W hb sample pivot B hdet q δ hδcont hδ

/-- Realize the joint localized substitution in a finite-type detecting coefficient algebra.
The ordered ambient sections use their selected standard charts and specialize to the
same marked images in the retained immersion. Holomorphic degree entries and old
evaluations give holomorphic evaluation at each element of the detecting algebra.
Source: G34 v1.5, §2.1 (subsec:moduli), TeX lines 149–151, checked against source. -/
theorem retainedCubic_exists_detectingCoefficients
    {b : wtr_Domain 4} (n : ℕ) {d k s : ℕ}
    (W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain) (hb₀ : center(b) ∈ W₀)
    (sample : Fin k → Cover)
    (pivot : Fin k → RetainedCubicMonomial (graphCubeFrameAt b).n d)
    (B : Fin s → Fin k → (graphCubeFrameAt b).domain → ℂ)
    (c : Fin 17 → Fin ((graphCubeFrameAt b).n + 1))
    (hc : ∀ (w : W₀) j, retainedCubicMarkValues n w.val j (c j) ≠ 0)
    {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (q : W₀ → R →ₐ[ℂ] ℂ) (δ : R)
    (hδ : ∀ w : W₀, MvPolynomial.eval₂ (q w).toRingHom
      (retainedCubicJointEntries c (retainedCubicSampleMinor sample pivot w.val).det
        (fun j l ↦ B j l w.val) (retainedCubicMarkValues n w.val))
      (retainedCubicJointDenominator (graphCubeFrameAt b).n s k δ) ≠ 0) :
    ∃ (R₀ : Type) (ring : CommRing R₀), letI := ring
      ∃ (alg : Algebra ℂ R₀), letI := alg
        ∃ (a₀ : R →ₐ[ℂ] R₀) (q₀ : W₀ → R₀ →ₐ[ℂ] ℂ)
          (A₃ : A3MarkedPivots (graphCubeFrameAt b).n a₀ q q₀ ⟨center(b), hb₀⟩)
          (row : Fin s ≃ Fin A₃.degreeRows) (col : Fin k ≃ Fin A₃.degreeColumns),
          Algebra.FiniteType ℂ R₀ ∧ A₃.c = c ∧
          A₃.v = (fun w ↦ retainedCubicMarkValues n w.val) ∧
          A₃.p = (fun w ↦ retainedCubicMarkImage n w.val) ∧
          (∀ w j l, A₃.BAt w (row j) (col l) = B j l w.val) ∧
          ((∀ j l, ContMDiffOn 𝓘(ℂ, Fin (4 ^ 2) → ℂ) 𝓘(ℂ, ℂ) ω (B j l) W₀) →
            (∀ r, MDifferentiable 𝓘(ℂ, Fin (4 ^ 2) → ℂ) 𝓘(ℂ, ℂ)
              (fun w : W₀ ↦ q w r)) →
            ∀ x, MDifferentiable 𝓘(ℂ, Fin (4 ^ 2) → ℂ) 𝓘(ℂ, ℂ)
              (fun w : W₀ ↦ q₀ w x)) :=
  G34RetainedCubicMarkedProofs.retainedCubic_exists_detectingCoefficients_aux n W₀ hb₀ sample pivot B c hc q δ hδ

#print axioms retainedCubic_exists_markedPivots
#print axioms retainedCubic_exists_detectingCoefficients

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic
