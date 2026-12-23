module

public import HodgeLean.Foundations.Program.G34Native.MarkedDiagonalSuppliersDefs

import HodgeLean.Foundations.Program.LimitMixedHodgeBorLimit

@[expose] public section

noncomputable section
open Filter Topology HodgeLean.Papers
open scoped BigOperators Matrix UpperHalfPlane
namespace HodgeLean.Foundations.Program.G34Native

theorem marked_diagonal_integral_vhs_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) :
    let V := marked_diagonal_variation D
    let Λ : Submodule ℤ (V.L.fiber (e1_cover D.reference)) := D.lattice (boundary_cover 17 (fun _ ↦ D.reference))
    V.weight = 1 ∧ (∀ b, V.F 0 b = ⊤) ∧ e1_IsIntegralLattice (e1_T V D.reference) Λ := by
  dsimp only
  refine ⟨D.weight_one, fun b ↦ D.effective _, ?_⟩
  exact boundary_diagonal_lattice D.variation D.weight_one D.effective D.reference
    (D.lattice _) (D.lattice_fg _) (D.lattice_span _) (fun j x hx ↦
      D.lattice_flat _ _ (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j)) x hx)

namespace MarkedDiagonalSuppliersProofs

/-- The marked diagonal parameter tends to the center of the smoothing chart.
Source: `Function.Periodic.norm_qParam` and `e1bor_tendsto_exp_atImInfty`. -/
lemma diagonalParameter_tendsto
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) :
    Tendsto (marked_diagonal_parameter D) UpperHalfPlane.atImInfty (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro j
  change Tendsto (fun z : ℍ ↦ (D.radius : ℂ) * Function.Periodic.qParam 1 z)
    UpperHalfPlane.atImInfty (𝓝 0)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  change Tendsto (fun z : ℍ ↦ ‖(D.radius : ℂ) * Function.Periodic.qParam 1 z‖)
    UpperHalfPlane.atImInfty (𝓝 0)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos D.radius_pos,
    Function.Periodic.norm_qParam, UpperHalfPlane.coe_im]
  exact e1bor_tendsto_exp_atImInfty (m := 1) one_pos D.radius

end MarkedDiagonalSuppliersProofs

private lemma diagonalOmega_ne_neg (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ) :
    ι QuadraticAlgebra.omega ≠ -ι QuadraticAlgebra.omega := by
  have hs : (ι QuadraticAlgebra.omega)^2 = (-3 : ℂ) := by
    rw [sq, ← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp only [map_add, map_mul, map_zero, zero_mul, add_zero, map_neg, map_ofNat]
  intro h
  have hz := CharZero.eq_neg_self_iff.mp h
  rw [hz] at hs
  norm_num at hs

private def diagonalGraphColumn {H : Type*} [AddCommGroup H] [Module ℂ H]
    (mark : (Fin 4 ⊕ Fin 4 → ℂ) →ₗ[ℂ] H)
    (coords : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (Z : Fin (4 ^ 2) → ℂ) (k : Fin 4) : H :=
  mark (coords.symm (Pi.single k 1, Matrix.toLin' (wtr_toMat 4 Z) (Pi.single k 1)))

private lemma diagonalGraphColumn_span {H : Type*} [AddCommGroup H] [Module ℂ H]
    (mark : (Fin 4 ⊕ Fin 4 → ℂ) →ₗ[ℂ] H)
    (coords : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (Z : Fin (4 ^ 2) → ℂ) :
    Submodule.span ℂ (Set.range (diagonalGraphColumn mark coords Z)) =
      (((Matrix.toLin' (wtr_toMat 4 Z)).graph.comap coords.toLinearMap).map mark) := by
  let f := Matrix.toLin' (wtr_toMat 4 Z)
  let g := mark ∘ₗ coords.symm.toLinearMap ∘ₗ (LinearMap.id.prod f)
  have hcol : diagonalGraphColumn mark coords Z = g ∘ Pi.basisFun ℂ (Fin 4) := by
    funext k
    rw [Function.comp_apply, Pi.basisFun_apply]
    rfl
  rw [hcol, Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq, ← LinearMap.range_eq_map,
    Submodule.comap_equiv_eq_map_symm, LinearMap.graph_eq_range_prod, ← LinearMap.range_comp,
    ← LinearMap.range_comp]

private lemma diagonalGraphColumn_independent {H : Type*} [AddCommGroup H] [Module ℂ H]
    (mark : (Fin 4 ⊕ Fin 4 → ℂ) →ₗ[ℂ] H) (hmark : Function.Injective mark)
    (coords : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (Z : Fin (4 ^ 2) → ℂ) :
    LinearIndependent ℂ (diagonalGraphColumn mark coords Z) := by
  let f := Matrix.toLin' (wtr_toMat 4 Z)
  let g := mark ∘ₗ coords.symm.toLinearMap ∘ₗ (LinearMap.id.prod f)
  have hg : Function.Injective g := by
    intro x y hxy
    change mark (coords.symm (x, f x)) = mark (coords.symm (y, f y)) at hxy
    exact congrArg Prod.fst (coords.symm.injective (hmark hxy))
  have hb : LinearIndependent ℂ (fun k : Fin 4 ↦ Pi.single k (1 : ℂ)) := by
    have heq : (fun k : Fin 4 ↦ Pi.single k (1 : ℂ)) = Pi.basisFun ℂ (Fin 4) :=
      funext fun k ↦ (Pi.basisFun_apply ℂ (Fin 4) k).symm
    rw [heq]
    exact (Pi.basisFun ℂ (Fin 4)).linearIndependent
  exact hb.map' g (LinearMap.ker_eq_bot.mpr hg)

private lemma diagonalGraphColumn_continuousAt {H : Type*} [AddCommGroup H] [Module ℂ H]
    [Module.Finite ℂ H]
    (mark : (Fin 4 ⊕ Fin 4 → ℂ) →ₗ[ℂ] H)
    (coords : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    {Z : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ} (hZ : ContinuousAt Z 0) (k : Fin 4) :
    ContinuousAt (fun t ↦ d1_coord H (diagonalGraphColumn mark coords (Z t) k)) 0 := by
  let g := (d1_coord H).toLinearMap ∘ₗ mark ∘ₗ coords.symm.toLinearMap
  have hg : Continuous g := g.continuous_of_finiteDimensional
  have hcol : ContinuousAt (fun t ↦ Matrix.toLin' (wtr_toMat 4 (Z t)) (Pi.single k 1)) 0 := by
    simp only [Matrix.toLin'_apply, Matrix.mulVec_single_one]
    refine continuousAt_pi.mpr fun j ↦ ?_
    change ContinuousAt (fun t ↦ Z t (Fin.cast (sq 4).symm (finProdFinEquiv (j, k)))) 0
    exact (continuous_apply (Fin.cast (sq 4).symm (finProdFinEquiv (j, k)))).continuousAt.comp hZ
  exact hg.continuousAt.comp (continuousAt_const.prodMk hcol)

theorem marked_diagonal_split_frame_aux
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (ι : QuadraticAlgebra ℚ (-3) 0 →+* ℂ)
    (i : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ]
      (marked_diagonal_operator D).eigenspace (ι QuadraticAlgebra.omega))
    (rightMark : (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ]
      (marked_diagonal_operator D).eigenspace (-ι QuadraticAlgebra.omega))
    (chartCoords rightCoords :
      (Fin 4 ⊕ Fin 4 → ℂ) ≃ₗ[ℂ] ((Fin 4 → ℂ) × (Fin 4 → ℂ)))
    (Ψ Ξ : (Fin 17 → ℂ) → Fin (4 ^ 2) → ℂ)
    (hΨ : ContinuousAt Ψ 0) (hΞ : ContinuousAt Ξ 0)
    (hunip : ∀ j, IsNilpotent
      ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1))
    (hframe : ∀ᶠ z in UpperHalfPlane.atImInfty,
      boundary_untwisted D.variation (fun _ ↦ D.reference) (fun _ ↦ z) 1 =
        (((Matrix.toLin' (wtr_toMat 4 (Ψ (marked_diagonal_parameter D z)))).graph.comap
          chartCoords.toLinearMap).map
          (((marked_diagonal_operator D).eigenspace (ι QuadraticAlgebra.omega)).subtype ∘ₗ i.toLinearMap)) ⊔
        (((Matrix.toLin' (wtr_toMat 4 (Ξ (marked_diagonal_parameter D z)))).graph.comap
          rightCoords.toLinearMap).map
          (((marked_diagonal_operator D).eigenspace (-ι QuadraticAlgebra.omega)).subtype ∘ₗ rightMark.toLinearMap))) :
    let V := marked_diagonal_variation D
    let A := marked_diagonal_operator D
    let a₁ := ι QuadraticAlgebra.omega
    let a₂ := -a₁
    let u := marked_diagonal_parameter D
    a₁ ≠ a₂ ∧ Tendsto u UpperHalfPlane.atImInfty (𝓝 0) ∧
    ∃ σ : (Fin 4 ⊕ Fin 4) → (Fin 17 → ℂ) → V.L.cFiber (e1_cover D.reference),
      (∀ k, ContinuousAt (fun t ↦ d1_coord _ (σ k t)) 0) ∧
      LinearIndependent ℂ (fun k ↦ σ k 0) ∧
      (∀ k, σ (Sum.inl k) 0 =
        i (chartCoords.symm (Pi.single k 1, Matrix.toLin' (wtr_toMat 4 (Ψ 0)) (Pi.single k 1)))) ∧
      (∀ k, A (σ (Sum.inr k) 0) = a₂ • σ (Sum.inr k) 0) ∧
      ∀ᶠ z in UpperHalfPlane.atImInfty, e1_untwisted V D.reference z 1 =
        Submodule.span ℂ (Set.range fun k ↦ σ k (u z)) := by
  dsimp only
  let A := marked_diagonal_operator D
  let a := ι QuadraticAlgebra.omega
  let left := (A.eigenspace a).subtype ∘ₗ i.toLinearMap
  let right := (A.eigenspace (-a)).subtype ∘ₗ rightMark.toLinearMap
  let σL := fun t ↦ diagonalGraphColumn left chartCoords (Ψ t)
  let σR := fun t ↦ diagonalGraphColumn right rightCoords (Ξ t)
  let σ : (Fin 4 ⊕ Fin 4) → (Fin 17 → ℂ) → _ :=
    fun k t ↦ Sum.elim (σL t) (σR t) k
  have hne := diagonalOmega_ne_neg ι
  refine ⟨hne, MarkedDiagonalSuppliersProofs.diagonalParameter_tendsto D, σ, ?_, ?_, fun _ ↦ rfl, ?_, ?_⟩
  · rintro (k | k)
    · exact diagonalGraphColumn_continuousAt left chartCoords hΨ k
    · exact diagonalGraphColumn_continuousAt right rightCoords hΞ k
  · refine linearIndependent_sum.mpr ⟨?_, ?_, ?_⟩
    · exact diagonalGraphColumn_independent left (Subtype.val_injective.comp i.injective) _ _
    · exact diagonalGraphColumn_independent right
        (Subtype.val_injective.comp rightMark.injective) _ _
    · have hl : Submodule.span ℂ (Set.range (σL 0)) ≤ A.eigenspace a :=
        Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact (i _).property)
      have hr : Submodule.span ℂ (Set.range (σR 0)) ≤ A.eigenspace (-a) :=
        Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact (rightMark _).property)
      exact (A.eigenspaces_iSupIndep.pairwiseDisjoint hne).mono hl hr
  · intro k
    exact Module.End.mem_eigenspace_iff.mp (rightMark _).property
  · filter_upwards [hframe] with z hz
    rw [← boundary_diagonal_untwisted D.variation D.weight_one D.effective D.reference z hunip 1]
    refine hz.trans ?_
    rw [← diagonalGraphColumn_span left chartCoords, ← diagonalGraphColumn_span right rightCoords,
      ← Submodule.span_union]
    exact congrArg (Submodule.span ℂ) (Set.Sum.elim_range _ _).symm

#print axioms marked_diagonal_integral_vhs_aux
#print axioms marked_diagonal_split_frame_aux

end HodgeLean.Foundations.Program.G34Native
