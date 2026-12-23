module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilChartFiltration
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodFibres
public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodGraphCoordinates

@[expose] public section

open HodgeLean.Papers
open scoped TensorProduct

namespace HodgeLean.Foundations.Program

private theorem weil_period_riemann_map {n : ℕ}
    (d : Fin n ⊕ Fin n → ℤ)
    (g : weil_period_Lattice (Fin n ⊕ Fin n) →ₗ[ℤ] weil_period_Lattice (Fin n ⊕ Fin n))
    (hE : ∀ x y, weil_period_E d (g x) (g y) = weil_period_E d x y)
    (F : Submodule ℂ (ℂ ⊗[ℤ] weil_period_Lattice (Fin n ⊕ Fin n)))
    (hF : b2_IsRiemannForm (weil_period_Lattice (Fin n ⊕ Fin n)) F (weil_period_E d)) :
    b2_IsRiemannForm (weil_period_Lattice (Fin n ⊕ Fin n)) (F.map (g.baseChange ℂ))
      (weil_period_E d) := by
  let Λ := weil_period_Lattice (Fin n ⊕ Fin n)
  let G := g.baseChange ℂ
  have hconj (x : ℂ ⊗[ℤ] Λ) : b2_conj Λ (G x) = G (b2_conj Λ x) := by
    induction x using TensorProduct.inductionOn with
    | tmul c x =>
      change ((starRingEnd ℂ) c ⊗ₜ[ℤ] g x) = ((starRingEnd ℂ) c ⊗ₜ[ℤ] g x)
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  let Q := (weil_period_E d).baseChange ℂ
  have hQ (x y : ℂ ⊗[ℤ] Λ) : Q (G x) (G y) = Q x y := by
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      induction y using TensorProduct.inductionOn with
      | tmul b y =>
        simp only [Q, G, LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, hE]
      | add y z hy hz => simp only [map_add, hy, hz]
    | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  refine ⟨hF.alt, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hQ x y).trans (hF.isotropic x hx y hy)
  · rintro _ ⟨x, hx, rfl⟩ hne
    change 0 < (Complex.I * Q (G x) (b2_conj Λ (G x))).re
    rw [hconj, hQ]
    exact hF.positive x hx (fun h => hne (by rw [h, map_zero]))

private theorem weil_period_eigenspace_map {n : ℕ}
    (G : (ℂ ⊗[ℤ] weil_period_Lattice (Fin n ⊕ Fin n)) ≃ₗ[ℂ]
      (ℂ ⊗[ℤ] weil_period_Lattice (Fin n ⊕ Fin n)))
    (hcomm : ∀ x, G (weil_period_omegaC x) = weil_period_omegaC (G x))
    (c : ℂ) :
    (Module.End.eigenspace weil_period_omegaC c).map G.toLinearMap =
      Module.End.eigenspace weil_period_omegaC c := by
  ext x
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    change weil_period_omegaC (G y) = c • G y
    rw [← hcomm, Module.End.mem_eigenspace_iff.mp hy, map_smul]
  · intro hx
    refine ⟨G.symm x, Module.End.mem_eigenspace_iff.mpr ?_, G.apply_symm_apply x⟩
    apply G.injective
    rw [hcomm, map_smul, G.apply_symm_apply, Module.End.mem_eigenspace_iff.mp hx]

theorem weil_period_image_graph_aux {n : ℕ} [NeZero n]
    (d : Fin n ⊕ Fin n → ℤ) (r : Fin n ⊕ Fin n → ℝ)
    (hr : ∀ i, r i ≠ 0)
    (hnorm : ∀ i, (r i : ℂ) ^ 2 * d i = Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i)
    (g : weil_period_Lattice (Fin n ⊕ Fin n) ≃ₗ[ℤ] weil_period_Lattice (Fin n ⊕ Fin n))
    (hE : ∀ x y, weil_period_E d (g x) (g y) = weil_period_E d x y)
    (hω : ∀ x, g (weil_period_omega x) = weil_period_omega (g x))
    (τ : wtr_Domain n) :
    ∃ σ : wtr_Domain n, weil_period_F r (wtr_toMat n σ) =
      (weil_period_F r (wtr_toMat n τ)).map (g.toLinearMap.baseChange ℂ) := by
  let Λ := weil_period_Lattice (Fin n ⊕ Fin n)
  let G := LinearEquiv.baseChange ℤ ℂ Λ Λ g
  let F := weil_period_F r (wtr_toMat n τ)
  have hcomm (x : ℂ ⊗[ℤ] Λ) : G (weil_period_omegaC x) = weil_period_omegaC (G x) := by
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      simp only [weil_period_omegaC, G, LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, hω]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hrank (P : Submodule ℂ (ℂ ⊗[ℤ] Λ)) :
      Module.finrank ℂ (P.map G.toLinearMap) = Module.finrank ℂ P :=
    (P.equivMapOfInjective G.toLinearMap G.injective).finrank_eq.symm
  have heigRank (c : ℂ) :
      Module.finrank ℂ ↥(F.map G.toLinearMap ⊓ Module.End.eigenspace weil_period_omegaC c) =
        Module.finrank ℂ ↥(F ⊓ Module.End.eigenspace weil_period_omegaC c) := by
    have hmap :
        (F ⊓ Module.End.eigenspace weil_period_omegaC c).map G.toLinearMap =
          F.map G.toLinearMap ⊓ Module.End.eigenspace weil_period_omegaC c := by
      rw [Submodule.map_inf _ G.injective, weil_period_eigenspace_map G hcomm c]
    rw [← hmap, hrank]
  obtain ⟨hpos, hneg⟩ := weil_period_weil_dimensions r hr (wtr_toMat n τ)
  obtain ⟨σ, hσ⟩ := weil_chart_filtration d r hr hnorm (F.map G.toLinearMap)
    ((hrank F).trans (weil_period_F_rank r hr (wtr_toMat n τ)))
    ((heigRank _).trans hneg) ((heigRank _).trans hpos)
    (weil_period_riemann_map d g.toLinearMap hE F (weil_period_riemann d r hnorm τ))
  exact ⟨σ, hσ.symm⟩

theorem weil_period_coordinate_unique_aux {n : ℕ}
    (r : Fin n ⊕ Fin n → ℝ) (hr : ∀ i, r i ≠ 0) :
    Function.Injective (fun τ : wtr_Domain n => weil_period_F r (wtr_toMat n τ)) := by
  intro τ σ h
  have hmat : wtr_toMat n τ = wtr_toMat n σ := weil_period_F_injective r hr h
  apply Subtype.ext
  funext k
  let ij : Fin n × Fin n := finProdFinEquiv.symm (Fin.cast (sq n) k)
  have hentry := congrArg (fun Z : Matrix (Fin n) (Fin n) ℂ => Z ij.1 ij.2) hmat
  simpa only [wtr_toMat, Matrix.of_apply, ij, Prod.mk.eta, Equiv.apply_symm_apply,
    Fin.cast_cast, Fin.cast_eq_self] using hentry

#print axioms weil_period_image_graph_aux
#print axioms weil_period_coordinate_unique_aux

end HodgeLean.Foundations.Program
