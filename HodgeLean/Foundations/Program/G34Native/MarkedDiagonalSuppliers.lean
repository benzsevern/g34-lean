module

public import HodgeLean.Foundations.Program.G34Native.MarkedDiagonalSuppliersProofs

/-! Implications from the relative integral VHS of the marked local chart and from the
two extending graphs of its simultaneous untwist. The actual relative VHS and the
simultaneous graph comparisons are geometric inputs. -/

@[expose] public section

noncomputable section
open Filter Topology HodgeLean.Papers
open scoped BigOperators Matrix UpperHalfPlane
namespace HodgeLean.Foundations.Program.G34Native

/-- Restrict the marked relative integral VHS and its lattice to the smoothing diagonal.
Source: Schmid, Invent. Math. 22 (1973), §4; `boundary_diagonalVHS` and `boundary_diagonal_lattice`. -/
theorem marked_diagonal_integral_vhs
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) :
    let V := marked_diagonal_variation D
    let Λ : Submodule ℤ (V.L.fiber (e1_cover D.reference)) := D.lattice (boundary_cover 17 (fun _ ↦ D.reference))
    V.weight = 1 ∧ (∀ b, V.F 0 b = ⊤) ∧ e1_IsIntegralLattice (e1_T V D.reference) Λ :=
  marked_diagonal_integral_vhs_aux D

example
    {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s) :
    let V := marked_diagonal_variation D
    let Λ : Submodule ℤ (V.L.fiber (e1_cover D.reference)) := D.lattice (boundary_cover 17 (fun _ ↦ D.reference))
    V.weight = 1 ∧ (∀ b, V.F 0 b = ⊤) ∧ e1_IsIntegralLattice (e1_T V D.reference) Λ :=
  marked_diagonal_integral_vhs D

/-- Turn the two extending graph charts of the simultaneous untwist into the split
diagonal frame in the same reference fibre. For convergence before the graph
comparisons are available, use `MarkedDiagonalSuppliersProofs.diagonalParameter_tendsto`.
Source: G34 v1.5, Lemma 8.3 and proof of Proposition 8.5; `boundary_diagonal_untwisted`. -/
theorem marked_diagonal_split_frame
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
        Submodule.span ℂ (Set.range fun k ↦ σ k (u z)) :=
  marked_diagonal_split_frame_aux D ι i rightMark chartCoords rightCoords Ψ Ξ hΨ hΞ hunip hframe

example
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
        Submodule.span ℂ (Set.range fun k ↦ σ k (u z)) :=
  marked_diagonal_split_frame D ι i rightMark chartCoords rightCoords Ψ Ξ hΨ hΞ hunip hframe

end HodgeLean.Foundations.Program.G34Native
