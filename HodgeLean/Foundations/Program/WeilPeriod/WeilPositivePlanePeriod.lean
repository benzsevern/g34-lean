module

public import HodgeLean.Foundations.Program.UniversalFamilyB60cGraph
public import HodgeLean.Papers.WeilTransfer

@[expose] public section

/-! Period-domain coordinates for a positive half-dimensional plane in any balanced rank. -/
noncomputable section
open scoped Matrix ComplexOrder
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program

/-- Positive half-dimensional planes determine an actual point of the bounded period domain.
Source: van Geemen, LNM 1594, §§5.7–5.10 (bounded graph coordinates). -/
theorem weil_positive_plane_period {n : ℕ}
    (F : Submodule ℂ ((Fin n → ℂ) × (Fin n → ℂ)))
    (hdim : Module.finrank ℂ F = n)
    (hpos : ∀ v ∈ F, v ≠ 0 →
      ∑ i, Complex.normSq (v.2 i) < ∑ i, Complex.normSq (v.1 i)) :
    ∃ τ : wtr_Domain n, F = (Matrix.toLin' (wtr_toMat n τ)).graph := by
  obtain ⟨A, hF, hA⟩ := b60c_positive_subspace_matrix F hdim hpos
  let z : Fin (n ^ 2) → ℂ := fun k =>
    A (finProdFinEquiv.symm (Fin.cast (sq n) k)).1
      (finProdFinEquiv.symm (Fin.cast (sq n) k)).2
  have hz : wtr_toMat n z = A := by
    ext i j
    change A (finProdFinEquiv.symm (Fin.cast (sq n)
      (Fin.cast (sq n).symm (finProdFinEquiv (i, j))))).1
      (finProdFinEquiv.symm (Fin.cast (sq n)
      (Fin.cast (sq n).symm (finProdFinEquiv (i, j))))).2 = A i j
    simp only [Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.symm_apply_apply]
  have hD : z ∈ wtr_Domain n := by
    change z ∈ (wtr_Domain n : Set (Fin (n ^ 2) → ℂ))
    rw [wtr_domain_coe]
    change (1 - (wtr_toMat n z)ᴴ * wtr_toMat n z).PosDef
    rw [hz]
    exact hA
  exact ⟨⟨z, hD⟩, by simpa only [hz] using hF⟩

#print axioms weil_positive_plane_period
end HodgeLean.Foundations.Program
