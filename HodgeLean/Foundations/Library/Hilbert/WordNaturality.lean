module

public import HodgeLean.Foundations.Library.Hilbert.TensorKoszul

@[expose] public section

/-! # Naturality of the coordinate-word differential -/
noncomputable section
namespace HodgeLean.Foundations.Library.Hilbert
variable {ι : Type} [Fintype ι]
variable {V W : ℤ → Type} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]
variable [∀ t, AddCommGroup (W t)] [∀ t, Module ℂ (W t)]
variable (X : ∀ t, ι → V t →ₗ[ℂ] V (t + 1))
variable (Y : ∀ t, ι → W t →ₗ[ℂ] W (t + 1))

/-- Maps commuting with coordinates commute with every word differential. -/
theorem wordDifferential_natural (f : ∀ t, V t →ₗ[ℂ] W t)
    (hf : ∀ t j, (f (t + 1)).comp (X t j) = (Y t j).comp (f t))
    (t : ℤ) (k : ℕ) (a : CoordinateWords ι (V t) (k + 1)) :
    CoordinateWords.map (ι := ι) (f (t + 1)) k (wordDifferential X t k a) =
      wordDifferential Y t k (CoordinateWords.map (ι := ι) (f t) (k + 1) a) := by
  induction k with
  | zero =>
    simp only [CoordinateWords.map, wordDifferential, LinearMap.pi_apply,
      LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => LinearMap.congr_fun (hf t j) (a j)
  | succ k ih =>
    funext j
    simp only [CoordinateWords.map, wordDifferential, LinearMap.pi_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sub_apply,
      LinearMap.sum_apply, map_sub, map_sum]
    rw [ih]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    simp only [CoordinateWords.map_comp, hf]

#print axioms wordDifferential_natural
end HodgeLean.Foundations.Library.Hilbert
