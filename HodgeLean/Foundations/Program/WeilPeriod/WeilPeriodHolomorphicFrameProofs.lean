module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodGraph

@[expose] public section

noncomputable section

open Manifold HodgeLean.Papers
open scoped ContDiff TensorProduct

namespace HodgeLean.Foundations.Program

theorem weil_period_frame_holomorphicOn_aux {n : ℕ} (r : Fin n ⊕ Fin n → ℝ) (i : Fin n ⊕ Fin n) :
    b2_IsHolomorphicOn (Fin (n ^ 2) → ℂ)
      (fun τ : wtr_Domain n ↦ weil_period_frame r (wtr_toMat n τ) i) Set.univ := by
  let coord := b2_coord (ℂ ⊗[ℤ] weil_period_Lattice (Fin n ⊕ Fin n))
  have hentry (a b : Fin n) :
      ContDiff ℂ ω (fun z : Fin (n ^ 2) → ℂ ↦ wtr_toMat n z a b) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n ^ 2) ↦ ℂ)
      (Fin.cast (sq n).symm (finProdFinEquiv (a, b)))).contDiff
  have hsum (z : (Fin (n ^ 2) → ℂ) → Fin n → ℂ)
      (hz : ∀ j, ContDiff ℂ ω fun t ↦ z t j)
      (v : Fin n ⊕ Fin n → ℂ ⊗[ℤ] weil_period_Lattice (Fin n ⊕ Fin n))
      (c : Fin n ⊕ Fin n) (k : Fin n → Fin n ⊕ Fin n) :
      ContDiff ℂ ω (fun t ↦ coord (v c + ∑ j, z t j • v (k j))) := by
    simp only [map_add, map_sum, map_smul]
    exact contDiff_const.add (ContDiff.sum fun j _ ↦ (hz j).smul contDiff_const)
  have hframe : ContDiff ℂ ω (fun z : Fin (n ^ 2) → ℂ ↦ coord (weil_period_frame r (wtr_toMat n z) i)) := by
    cases i with
    | inl a =>
      exact hsum (fun z j ↦ wtr_toMat n z j a) (fun j ↦ hentry j a)
        (weil_period_eigen r (-1)) (Sum.inl a) Sum.inr
    | inr a =>
      exact hsum (fun z j ↦ wtr_toMat n z a j) (hentry a)
        (weil_period_eigen r 1) (Sum.inr a) Sum.inl
  exact (hframe.contMDiff.comp contMDiff_subtype_val).contMDiffOn

#print axioms weil_period_frame_holomorphicOn_aux

end HodgeLean.Foundations.Program
