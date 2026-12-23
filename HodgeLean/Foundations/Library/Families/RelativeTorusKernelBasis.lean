module

public import HodgeLean.Foundations.Library.Families.RelativeTorusKernelBasisProofs

/-! # Local continuation of a full kernel basis

Implication from a closed family of kernels in a fixed frame, isolation at the zero
section, and continuous continuation of a full central lattice basis.
-/

public section

open Filter
open scoped Topology

namespace HodgeLean.Foundations.Library.Families

/-- A finite integral basis of the central kernel that also gives a real basis of the frame
extends locally to continuous sections giving an integral basis of every nearby kernel.
The corresponding real bases give fibrewise linear isomorphisms from the real coefficient space.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1,
Lemma 1.1.1 (checked against source for full period lattices). The relative step uses
compactness of the closed coefficient box and local isolation of the zero section. -/
theorem exists_fibrewiseKernelBasis
    {B V ι : Type*} [TopologicalSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] {b₀ : B} (K : B → Submodule ℤ V)
    (β : Module.Basis ι ℤ (K b₀)) (βReal : Module.Basis ι ℝ V)
    (hβ : ∀ i, βReal i = (β i : V))
    (hclosed : IsClosed {p : B × V | p.2 ∈ K p.1})
    (hzero : ∀ᶠ p : B × V in 𝓝 (b₀, (0 : V)), p.2 ∈ K p.1 → p.2 = 0)
    (hextend : ∀ i, ∃ (W : Set B) (s : B → V), IsOpen W ∧ b₀ ∈ W ∧
      ContinuousOn s W ∧ s b₀ = (β i : V) ∧ ∀ b ∈ W, s b ∈ K b) :
    ∃ (W : Set B) (_ : IsOpen W) (h₀ : b₀ ∈ W)
        (βZ : ∀ b : W, Module.Basis ι ℤ (K b))
        (βR : W → Module.Basis ι ℝ V),
      (∀ i, Continuous fun b : W ↦ (βZ b i : V)) ∧
      (∀ i, βZ ⟨b₀, h₀⟩ i = β i) ∧
      ∀ b i, βR b i = (βZ b i : V) :=
  exists_fibrewiseKernelBasis_aux K β βReal hβ hclosed hzero hextend

#print axioms exists_fibrewiseKernelBasis

end HodgeLean.Foundations.Library.Families
