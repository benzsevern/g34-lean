module
-- shake: keep-all

public import HodgeLean.Foundations.Program.RelativeTorusKernelDefs
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! General layer for local holomorphic period-kernel matrices of a lattice local system over a
complex manifold: the matrix condition consumed by `b63e_analytic_kernel_frame`, and the
period-functional input it is built from. -/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.LocalPeriodKernelMatrices

section

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]
variable (L : b2_LatticeLocalSystem B)

open scoped Classical in
/-- The flat section of `Λ ⊗ 𝒪_B` over a simply connected set `U` through `v` at `c`,
extended by zero off `U`.
Source: Voisin, *Hodge Theory I*, ch. 9 (flat sections of a local system). -/
def flatSection (U : Set B) (hU : IsSimplyConnected U) (c : U) (v : L.cFiber c) :
    ∀ b, L.cFiber b :=
  fun b ↦ if h : b ∈ U then (L.flatTransport U hU ⟨b, h⟩ c).symm v else 0

omit [ChartedSpace E B] in
example (U : Set B) (hU : IsSimplyConnected U) (c : U) :
    flatSection L U hU c 0 = 0 := by
  funext b
  unfold flatSection
  split_ifs <;> simp

/-- Local holomorphic matrices on simply connected open neighbourhoods inside the windows `W c`,
of constant rank, whose kernels in flat coordinates at `c` are the transported subspaces `F b`.
Source: Griffiths, *Periods of integrals on algebraic manifolds I*, Amer. J. Math. 90 (1968),
§1; Voisin, *Hodge Theory I*, §10.1.2. -/
def HasLocalKernelMatrices (F : ∀ b, Submodule ℂ (L.cFiber b)) (W : B → Set B) : Prop :=
  ∀ c : B,
    ∃ (U : Set B) (hU : IsSimplyConnected U)
      (hc : c ∈ U), IsOpen U ∧ U ⊆ W c ∧
      ∃ (m r : ℕ)
        (M : B → Matrix (Fin m) (Fin (Module.finrank ℂ (L.cFiber c))) ℂ),
        (∀ i j, b2_IsHolomorphicOn E (fun b ↦ M b i j) U) ∧
        ∀ b (hb : b ∈ U), (M b).rank = r ∧
          (LinearMap.ker (M b).mulVecLin).comap
              (b2_coord (L.cFiber c)).toLinearMap =
            (F b).map (L.flatTransport U hU ⟨b, hb⟩ ⟨c, hc⟩).toLinearMap

/-- Local period functionals: finitely many linear functionals on each fibre whose values on
flat sections are holomorphic and whose common kernel is `F b`. For a family of curves these are
`x ↦ ∫_x ω_k(b)` for a local holomorphic frame `ω_k` of the Hodge bundle.
Source: Griffiths, *Periods of integrals on algebraic manifolds I*, §1; Voisin,
*Hodge Theory I*, §10.1.2, Theorem 10.9 (holomorphy of the period map). -/
def HasLocalHolomorphicPeriodFunctionals (F : ∀ b, Submodule ℂ (L.cFiber b))
    (W : B → Set B) : Prop :=
  ∀ c : B,
    ∃ (U : Set B) (hU : IsSimplyConnected U)
      (hc : c ∈ U), IsOpen U ∧ U ⊆ W c ∧
      ∃ (m : ℕ) (φ : Fin m → ∀ b, L.cFiber b →ₗ[ℂ] ℂ),
        (∀ i (v : L.cFiber c),
          b2_IsHolomorphicOn E (fun b ↦ φ i b (flatSection L U hU ⟨c, hc⟩ v b)) U) ∧
        ∀ b ∈ U, ⨅ i, LinearMap.ker (φ i b) = F b

example (F : ∀ b, Submodule ℂ (L.cFiber b)) (W : B → Set B)
    (h : HasLocalKernelMatrices E L F W) (c : B) :
    ∃ U : Set B, c ∈ U ∧ IsOpen U ∧ U ⊆ W c := by
  obtain ⟨U, _, hc, hUo, hW, _⟩ := h c
  exact ⟨U, hc, hUo, hW⟩

example (F : ∀ b, Submodule ℂ (L.cFiber b)) (W : B → Set B)
    (h : HasLocalHolomorphicPeriodFunctionals E L F W) (c : B) :
    ∃ U : Set B, c ∈ U ∧ IsOpen U ∧ U ⊆ W c := by
  obtain ⟨U, _, hc, hUo, hW, _⟩ := h c
  exact ⟨U, hc, hUo, hW⟩

end

end HodgeLean.Foundations.Program.LocalPeriodKernelMatrices
