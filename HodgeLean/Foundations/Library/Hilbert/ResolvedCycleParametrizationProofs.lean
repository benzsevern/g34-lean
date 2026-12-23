module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpace
public import HodgeLean.Foundations.Program.CycleSpreadingDefs
public import Other.AlgebraicGeometry.Cycle.ClassOnCycles

import HodgeLean.Foundations.Library.Analytic.ProperHolomorphicComposition
import HodgeLean.Foundations.Library.Hilbert.RelativeCycleIncidenceProofs

/-! Proof target for assembling the resolved relative-cycle parametrization. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry HodgeLean.Foundations.Analytic HodgeLean.Foundations.Program
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Library.Hilbert

universe u

theorem cycleParametrization_nonempty_of_resolvedEffectiveCoverage_aux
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
        {a | ∃ (x : X m) (hx : Order.coheight x = d m), a = component m x hx} : Set (V m)))) := by
  let projection (k : Sigma J) : N k.1 k.2 → B := π k.1 ∘ f k.1 k.2
  have hpiece (k : Sigma J) :
      an_IsProperHom (an_manifoldSpace (Fin (dim k.1 k.2) → ℂ) (N k.1 k.2))
        (an_manifoldSpace E B) (projection k) :=
    an_isProperHom_comp _ _ _ (hf k.1 k.2) (hπ k.1)
  have hresolved (m : B) (c : codimensionCycleSubgroup (X m) (d m))
      (hc : ∀ x, 0 ≤ c x) :
      ∃ k : Sigma J, ∃ n : N k.1 k.2, ∃ e : projection k n = m,
        cycleClassOnCyclesOfComponents (component m) (e ▸ cycle k.1 (f k.1 k.2 n)) =
          cycleClassOnCyclesOfComponents (component m) c := by
    obtain ⟨i, p, e, hp⟩ := hcover m c hc
    obtain ⟨j, n, rfl⟩ := hsurj i p
    exact ⟨⟨i, j⟩, n, e, hp⟩
  exact ⟨
    { «ι» := Sigma J
      dim := fun k ↦ dim k.1 k.2
      P := fun k ↦ N k.1 k.2
      π := projection
      proper := fun k ↦ (hpiece k).1
      holomorphic := fun k ↦ (an_manifold_isHom_iff (projection k)).1 (hpiece k).2
      cls := fun k n ↦ frame (projection k n)
        (cycleClassOnCyclesOfComponents (component (projection k n)) (cycle k.1 (f k.1 k.2 n)))
      cls_locallyConstant := fun k ↦ hclass k.1 k.2
      incidence := fun m w ↦ RelativeCycleIncidenceProofs.relativeCycleIncidence_of_effectiveClassCoverage X d component frame
        projection (fun k n ↦ cycle k.1 (f k.1 k.2 n)) (fun k n ↦ heffective k.1 (f k.1 k.2 n))
        hresolved m w }⟩

#print axioms cycleParametrization_nonempty_of_resolvedEffectiveCoverage_aux

end HodgeLean.Foundations.Library.Hilbert
