module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryDiagonalLimit
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryEigenframes
public import HodgeLean.Papers.G34BoundaryDefs

@[expose] public section

/-!
# Passage from the rational limit to a selected complex summand

The inclusion into the entire complexified rational fibre is retained.
The marking equation allows the inverse-transport sign without altering the
range of the deposited sum of logarithms.
-/

noncomputable section
open Module
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program

section Linear
variable {E H : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup H] [Module ℂ H]

/-- B5: transversality to a logarithm range restricts along an injective
summand inclusion which intertwines the logarithms up to scalar.
Source: G34 v1.5, Lemma 8.3; restriction to a K-embedding summand. -/
theorem boundary_summand_inf_range (F : Submodule ℂ H) (N : Module.End ℂ H)
    (hF : F ⊓ LinearMap.range N = ⊥) (i : E →ₗ[ℂ] H) (hi : Function.Injective i)
    (M : Module.End ℂ E) (a : ℂ) (hmark : ∀ x, i (M x) = a • N (i x)) :
    F.comap i ⊓ LinearMap.range M = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨v, hv⟩ := hx.2
  have hix : i x ∈ F ⊓ LinearMap.range N := by
    refine ⟨hx.1, ?_⟩
    refine ⟨a • i v, ?_⟩
    rw [map_smul, ← hmark v, hv]
  rw [hF] at hix
  change i x = 0 at hix
  change x = 0
  exact hi (hix.trans (map_zero i).symm)

end Linear

/-- B6: a retained split eight-column frame of the full rational limit gives exactly
the two limit fields used by the G34 boundary consumer. The deposited
logarithms are compared to the actual rational diagonal logarithm through
the injective marking, with an explicit scalar `a` supplied by that comparison.
Source: G34 v1.5, Lemmas 8.1--8.3; Schmid, Invent. Math. 22 (1973),
Theorem 6.16. -/
theorem boundary_g34_limit_fields
    (V : d1_PolarizedVHS ℂ e1_punctured) (z₀ : ℍ)
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    {Λ : Submodule ℤ (V.L.fiber (e1_cover z₀))}
    (hΛ : e1_IsIntegralLattice (e1_T V z₀) Λ)
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (i : (Fin 4 ⊕ Fin 4 → ℂ) →ₗ[ℂ] V.L.cFiber (e1_cover z₀))
    (hi : Function.Injective i) (a : ℂ)
    (hmark : ∀ x, i (Matrix.toLin' (∑ j, HodgeLean.Papers.g34b_Mlog ι ε c j) x) =
      a • ((e1_N V z₀).baseChange ℂ) (i x))
    (A : Module.End ℂ (V.L.cFiber (e1_cover z₀))) (a₁ a₂ : ℂ) (hne : a₁ ≠ a₂)
    (hrange : LinearMap.range i = A.eigenspace a₁)
    (σ : Fin 4 ⊕ Fin 4 → V.L.cFiber (e1_cover z₀))
    (hli : LinearIndependent ℂ σ)
    (hleft : ∀ j, A (σ (Sum.inl j)) = a₁ • σ (Sum.inl j))
    (hright : ∀ j, A (σ (Sum.inr j)) = a₂ • σ (Sum.inr j))
    (hframe : Submodule.span ℂ (Set.range σ) = e1_limitHodge V z₀ 1) :
    let F₀ := (e1_limitHodge V z₀ 1).comap i
    finrank ℂ F₀ = 4 ∧ F₀ ⊓ LinearMap.range
      (Matrix.toLin' (∑ j, HodgeLean.Papers.g34b_Mlog ι ε c j)) = ⊥ := by
  constructor
  · have he := (Submodule.equivMapOfInjective i hi
        ((e1_limitHodge V z₀ 1).comap i)).finrank_eq
    rw [Submodule.map_comap_eq, hrange, inf_comm] at he
    have hd := boundary_eigenframe_finrank σ hli A a₁ a₂ hne hleft hright
    rw [hframe] at hd
    exact he.trans hd
  · exact boundary_summand_inf_range _ _
      (e1_limitHodge_inf_range_weightOne V z₀ hw h0 hΛ) i hi _ a hmark

end HodgeLean.Foundations.Program
