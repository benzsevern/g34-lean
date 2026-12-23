module
-- shake: keep-all

public import HodgeLean.Foundations.Program.LocalPeriodKernelMatricesProofs

/-! Implication from local holomorphic period functionals with half-rank common kernels to local
holomorphic kernel matrices of constant rank, for any lattice local system over a complex
manifold. The geometric content (holomorphy of periods of a holomorphic family) is an input, not
a claim of this module. -/

public section

noncomputable section

namespace HodgeLean.Foundations.Program.LocalPeriodKernelMatrices

section

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]
variable (L : b2_LatticeLocalSystem B)

/-- Take `M b i j = φ_i(b)(flat section through the `j`-th coordinate vector at `c`)`: its kernel
in flat coordinates is the transported common kernel `F b`, and its rank is
`finrank (ℂ ⊗ Λ_c) / 2` because `2 · dim F b = rk Λ_b = rk Λ_c`.
Source: Griffiths, *Periods of integrals on algebraic manifolds I*, Amer. J. Math. 90 (1968),
§1; Voisin, *Hodge Theory I*, §10.1.2; `Matrix.rank` and
`LinearMap.finrank_range_add_finrank_ker`.
Paper: weil-qsqrt3 v1.5, §8.2, paragraph before Lemma 8.3 (TeX l. 494), through its G34 instance
`full_base_period_kernel_matrices_of_forms`; general lemma over any lattice local system, no paper
quantifier. -/
theorem local_kernel_matrices_of_period_functionals
    (F : ∀ b, Submodule ℂ (L.cFiber b)) (W : B → Set B)
    (hdim : ∀ b, 2 * Module.finrank ℂ (F b) = Module.finrank ℂ (L.cFiber b))
    (hfun : HasLocalHolomorphicPeriodFunctionals E L F W) :
    HasLocalKernelMatrices E L F W :=
  local_kernel_matrices_of_period_functionals_aux E L F W hdim hfun

example (F : ∀ b, Submodule ℂ (L.cFiber b)) (W : B → Set B)
    (hdim : ∀ b, 2 * Module.finrank ℂ (F b) = Module.finrank ℂ (L.cFiber b))
    (hfun : HasLocalHolomorphicPeriodFunctionals E L F W) (c : B) :
    ∃ U : Set B, c ∈ U ∧ IsOpen U ∧ U ⊆ W c := by
  obtain ⟨U, _, hc, hUo, hW, _⟩ := local_kernel_matrices_of_period_functionals E L F W hdim hfun c
  exact ⟨U, hc, hUo, hW⟩

end

/-! ## Non-vacuity: the zero matrix family fails the kernel condition -/

section

variable {B : Type*} [TopologicalSpace B] (L : b2_LatticeLocalSystem B)

/-- At a point where the subspace is proper, the zero matrix (rank `0`, kernel everything) does not
have the transported subspace as kernel: the kernel condition of `HasLocalKernelMatrices`
excludes it.
Source: `LinearMap.ker_eq_top` and `Submodule.comap_map_eq_of_injective`. -/
theorem zero_matrix_fails_kernel (F : ∀ b, Submodule ℂ (L.cFiber b)) (U : Set B)
    (hU : IsSimplyConnected U) (b c : U) (m : ℕ) (hF : F b ≠ ⊤) :
    (LinearMap.ker (0 : Matrix (Fin m) (Fin (Module.finrank ℂ (L.cFiber c))) ℂ).mulVecLin).comap
        (b2_coord (L.cFiber c)).toLinearMap ≠
      (F b).map (L.flatTransport U hU b c).toLinearMap := by
  intro h
  apply hF
  have hk : LinearMap.ker
      (0 : Matrix (Fin m) (Fin (Module.finrank ℂ (L.cFiber c))) ℂ).mulVecLin = ⊤ := by
    rw [LinearMap.ker_eq_top]
    ext x i
    simp
  rw [hk, Submodule.comap_top] at h
  have h2 := congrArg (Submodule.comap (L.flatTransport U hU b c).toLinearMap) h
  rw [Submodule.comap_top,
    Submodule.comap_map_eq_of_injective (L.flatTransport U hU b c).injective] at h2
  exact h2.symm

end

end HodgeLean.Foundations.Program.LocalPeriodKernelMatrices
