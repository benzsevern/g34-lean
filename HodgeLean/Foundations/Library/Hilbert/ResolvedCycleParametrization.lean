module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.ResolvedCycleParametrizationProofs

/-! # Relative-cycle parametrization from resolved pieces

Implication from proper holomorphic refinements, effective-cycle coverage and locally constant fibre
classes to a cycle parametrization. The construction of the refinements and of the cycle data is not
proved in this file. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Library.Hilbert

universe u

/-- Countably many effective-cycle pieces with finite jointly surjective smooth refinements
give a cycle parametrization in the supplied frame.
Coverage is by the fibre class of an effective Hilbert word. The earlier cycle equality
would additionally require the word loci at `boundary_g34_universalFamily` to recover
the exact support and multiplicities of each effective cycle. Lemma 6.1 supplies class
representatives. Exact cycle recovery at that marked family has no supplier here.
Source: G34 v1.5, Section 6, Lemma 6.1 (checked against source). -/
theorem cycleParametrization_nonempty_of_resolvedEffectiveCoverage
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {B : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
    {V : B → Type*} [∀ m, AddCommGroup (V m)] {W : Type*}
    (X : B → Scheme.{u}) (d : B → ℕ) [∀ m, CompactSpace (X m)]
    (component : ∀ m (x : X m), Order.coheight x = d m → V m)
    (frame : ∀ m, V m → W)
    {I : Type} [Countable I] {P : I → Type} [∀ i, TopologicalSpace (P i)]
    (S : ∀ i, an_ReducedSpace (P i)) (π : ∀ i, P i → B)
    (hπ : ∀ i, an_IsProperHom (S i) (an_manifoldSpace E B) (π i))
    (cycle : ∀ i (p : P i), codimensionCycleSubgroup (X (π i p)) (d (π i p)))
    (heffective : ∀ i p x, 0 ≤ cycle i p x)
    (hcover : ∀ m (c : codimensionCycleSubgroup (X m) (d m)), (∀ x, 0 ≤ c x) →
      ∃ i, ∃ p : P i, ∃ e : π i p = m,
        cycleClassOnCyclesOfComponents (component m) (e ▸ cycle i p) =
          cycleClassOnCyclesOfComponents (component m) c)
    {J : I → Type} [∀ i, Finite (J i)] (dim : ∀ i, J i → ℕ)
    {N : ∀ i, J i → Type} [∀ i j, TopologicalSpace (N i j)]
    [∀ i j, T2Space (N i j)] [∀ i j, SecondCountableTopology (N i j)]
    [∀ i j, ChartedSpace (Fin (dim i j) → ℂ) (N i j)]
    [∀ i j, IsManifold 𝓘(ℂ, Fin (dim i j) → ℂ) ω (N i j)]
    (f : ∀ i j, N i j → P i)
    (hf : ∀ i j, an_IsProperHom (an_manifoldSpace (Fin (dim i j) → ℂ) (N i j)) (S i) (f i j))
    (hsurj : ∀ i (p : P i), ∃ j, ∃ n : N i j, f i j n = p)
    (hclass : ∀ i j, IsLocallyConstant (fun n : N i j ↦
      frame (π i (f i j n))
        (cycleClassOnCyclesOfComponents (component (π i (f i j n))) (cycle i (f i j n))))) :
    Nonempty (f1_CycleParametrization E B (fun m ↦
      frame m '' (AddSubmonoid.closure
        {a | ∃ (x : X m) (hx : Order.coheight x = d m), a = component m x hx} : Set (V m)))) :=
  cycleParametrization_nonempty_of_resolvedEffectiveCoverage_aux X d component frame S π hπ cycle heffective hcover dim f hf hsurj hclass

end HodgeLean.Foundations.Library.Hilbert
