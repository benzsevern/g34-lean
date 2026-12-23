module

public import HodgeLean.Foundations.Program.G34Native.MarkedUntwistedLimitDefs

import HodgeLean.Papers.G34Boundary

@[expose] public section

noncomputable section
open scoped BigOperators Matrix
open HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native

theorem marked_smoothing_forward_of_inverse_range_aux
    (W : TopologicalSpace.Opens (Fin 17 → ℂ))
    (s : marked_smoothing_domain W → PrintedCoverIndex)
    (eigenvalue : ℂ)
    (mark : ∀ t, ((Fin 4 → ℂ) × (Fin 4 → ℂ)) ≃ₗ[ℂ]
      (Module.End.eigenspace
        ((markedPrintedGeometricPrymFamily.toPrymFamily.fiber (s t)).W.J.baseChange ℂ) eigenvalue))
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) (ε : ℤ) (c : Fin 17 → ℕ)
    (chartCoords : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (head tail : (Fin 17 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (hback : ∀ t : marked_smoothing_domain W,
      (marked_smoothing_plane (s t) eigenvalue (mark t)).map
        (chartCoords.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
          (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).symm.toLinearMap) =
        LinearMap.range ((Matrix.toLin' (head t)).prod (Matrix.toLin' (tail t)))) :
    ∀ t : marked_smoothing_domain W,
      (LinearMap.range ((Matrix.toLin' (head t)).prod (Matrix.toLin' (tail t)))).map
        ((LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).toLinearMap ∘ₗ
          (LinearMap.id + Matrix.toLin'
            (∑ j, (Complex.log (t.val j) / (2 * Real.pi * Complex.I)) • g34b_Mlog ι ε c j)) ∘ₗ
          chartCoords.symm.toLinearMap) =
        marked_smoothing_plane (s t) eigenvalue (mark t) := by
  intro t
  let printed := LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ
  let A : Fin 17 → Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ := fun j ↦
    (Complex.log (t.val j) / (2 * Real.pi * Complex.I)) • g34b_Mlog ι ε c j
  let L := Matrix.toLin' (∑ j, A j)
  have hpair (i j : Fin 17) : A i * A j = 0 := by
    have hN : (g34b_N i).map ι * (g34b_N j).map ι = 0 := by
      change ι.mapMatrix (g34b_N i) * ι.mapMatrix (g34b_N j) = 0
      rw [← map_mul, g34b_h1 i j, map_zero]
    simp only [A, g34b_Mlog, smul_mul_assoc, mul_smul_comm, hN, smul_zero]
  have hsq : L.comp L = 0 := by
    dsimp only [L]
    rw [← Matrix.toLin'_mul, Finset.sum_mul]
    simp only [Finset.mul_sum, hpair, Finset.sum_const_zero, map_zero]
  let inverse := chartCoords.toLinearMap ∘ₗ marked_limit_untwist ι ε c t ∘ₗ
    printed.symm.toLinearMap
  let forward := printed.toLinearMap ∘ₗ (LinearMap.id + L) ∘ₗ chartCoords.symm.toLinearMap
  have hcancel : forward.comp inverse = LinearMap.id := by
    apply LinearMap.ext
    intro x
    let plus : Module.End ℂ (Fin 4 ⊕ Fin 4 → ℂ) := LinearMap.id + L
    let minus : Module.End ℂ (Fin 4 ⊕ Fin 4 → ℂ) := LinearMap.id - L
    change printed (plus (chartCoords.symm (chartCoords (minus (printed.symm x))))) = x
    rw [chartCoords.symm_apply_apply]
    let y := printed.symm x
    have hzero : L (L y) = 0 :=
      congrArg (fun f : Module.End ℂ (Fin 4 ⊕ Fin 4 → ℂ) ↦ f y) hsq
    have hy : plus (minus y) = y := by
      change (y - L y) + L (y - L y) = y
      rw [map_sub, hzero, sub_zero, sub_add_cancel]
    change printed (plus (minus y)) = x
    exact (congrArg printed hy).trans (printed.apply_symm_apply x)
  change (LinearMap.range ((Matrix.toLin' (head t)).prod (Matrix.toLin' (tail t)))).map
    forward = marked_smoothing_plane (s t) eigenvalue (mark t)
  rw [← hback t]
  change ((marked_smoothing_plane (s t) eigenvalue (mark t)).map inverse).map forward = _
  rw [← Submodule.map_comp, hcancel, Submodule.map_id]

end HodgeLean.Foundations.Program.G34Native

#print axioms HodgeLean.Foundations.Program.G34Native.marked_smoothing_forward_of_inverse_range_aux
