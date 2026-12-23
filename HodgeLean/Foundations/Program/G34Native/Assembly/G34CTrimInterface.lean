module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34CTrimInterfaceProofs

/-! # G34 C1.3 C3a interface: the frame rank of the cubic charts and holomorphic evaluations

Two inputs that connect B4's output to C2a/C2b and C3a. First, the frame rank of every
chosen cubic chart `graphCubeFrameAt b` is `g34N`, the rank of the marked fibres `D.obj`:
the chart's `basis` field indexes a basis of the level-three theta sections by
`Fin (n + 1)`, and that space has dimension `3⁸ = g34N + 1` at every period. Second
(adapter (b)), B4's holomorphic coefficient evaluations give, on the retained open, an
open set and holomorphic functions `q_s · r` for the manifold analytic structure of the
period open: the `P, hU, hq` binders of `g34_orderLabelEvaluations`.
Implication from B4's `hhol` and A7's `evaluationsOver` for the second statement. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers
open HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus (graphCubeFrameAt)
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native

open G34PaperModuliA2W G34CTrimInterfaceProofs

local notation "Model" => (Fin (4 ^ 2) → ℂ)
local notation "Retained(" q ", " s ")" => {w // q w s ≠ 0}

/-- The chosen cubic chart at every period has frame rank `g34N`: its basis of the level-three theta
sections has `3⁸ = g34N + 1` elements, whatever chart is chosen. Source: Birkenhake–Lange, *Complex
Abelian Varieties*, 2nd ed. (2004), §3.2, Thm. 3.2.7 (`h⁰(L) = d₁⋯d_g` for a positive line bundle of
type `(d₁, …, d_g)`; here `L³` of the principal G34 polarization, type `(3, …, 3)`), citation not
checked against the text; G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.1 (subsec:moduli, TeX lines 149–150),
checked against source. -/
theorem g34_graphCubeFrameAt_rank (b : wtr_Domain 4) : (graphCubeFrameAt b).n = g34N :=
  g34_graphCubeFrameAt_rank_aux b

/-- C3a adapter (b): B4's holomorphic coefficient evaluations on the period open `W₀` give an open
retained set `{q₀ · s ≠ 0}` and holomorphic retained evaluations `q_s · r` of every element of
`Localization.Away s`, for the manifold analytic structure of `W₀`. Source: Gunning–Rossi, *Analytic
Functions of Several Complex Variables* (1965), Ch. I, §A, Thm. 2 (complex differentiable functions
are holomorphic, and quotients by nonvanishing holomorphic functions are holomorphic), citation not
checked against the text; G34 v1.5 (weil-qsqrt3-v1.5.tex), §6 (TeX line 369, the holomorphic local
period map), checked against source. -/
theorem g34_retainedEvaluations_holomorphic {b : wtr_Domain 4}
    {W₀ : TopologicalSpace.Opens (graphCubeFrameAt b).domain}
    {R₀ : Type} [CommRing R₀] [Algebra ℂ R₀] {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ}
    (hhol : ∀ x, MDifferentiable 𝓘(ℂ, Model) 𝓘(ℂ, ℂ) (fun w : W₀ ↦ q₀ w x))
    (s : R₀) (q_s : Retained(q₀, s) → Localization.Away s →ₐ[ℂ] ℂ)
    (hq : EvaluationsOver (IsScalarTower.toAlgHom ℂ R₀ (Localization.Away s))
      (fun w ↦ q₀ w.val) q_s) :
    IsOpen {w : W₀ | q₀ w s ≠ 0} ∧
      ∀ r : Localization.Away s,
        (an_manifoldSpace Model W₀).IsHolFun (fun x : {w : W₀ | q₀ w s ≠ 0} ↦ q_s x r) :=
  g34_retainedEvaluations_holomorphic_aux hhol s q_s hq

#print axioms g34_graphCubeFrameAt_rank
#print axioms g34_retainedEvaluations_holomorphic

end HodgeLean.Foundations.Program.G34Native
