module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryActualMonodromy

@[expose] public section


/-! # Deck equivariance in the retained reference marking -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- Equal base fibres and heterogeneously equal path classes induce the
same transported Hodge step, without changing the reference fibre.
Source: Hatcher, Algebraic Topology, §1.1; Schmid, §4, marked filtrations. -/
theorem boundary_actual_map_transport_heq {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (p : ℤ)
    {b b' a : boundary_punctured n} (h : b' = b)
    (c' : Path.Homotopic.Quotient b' a) (c : Path.Homotopic.Quotient b a) (hc : HEq c' c) :
    (V.F p b').map (LinearEquiv.baseChange ℚ ℂ _ _ (V.L.transport c')).toLinearMap =
      (V.F p b).map (LinearEquiv.baseChange ℚ ℂ _ _ (V.L.transport c)).toLinearMap := by
  subst h
  cases eq_of_heq hc
  rfl

#print axioms boundary_actual_map_transport_heq

/-- The actual lifted filtration transforms by inverse coordinate monodromy
under the corresponding deck translation, in the retained reference fibre.
Source: Schmid, Invent. Math. 22 (1973), §4, the lifted period map. -/
theorem boundary_actual_lifted_deck_coordinate {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (z₀ : Fin n → ℍ) (i : Fin n) (z : Fin n → ℍ) (p : ℤ) :
    boundary_lifted V z₀ (boundary_polydiscDeck i z) p =
      (boundary_lifted V z₀ z p).map
        ((boundary_monodromy V z₀ i).symm.toLinearMap.baseChange ℂ) := by
  letI := boundary_cover_simplyConnected n
  set γ := PathConnectedSpace.somePath (boundary_polydiscDeck i z) z₀
  set ρ := PathConnectedSpace.somePath z z₀
  set κ := PathConnectedSpace.somePath z₀ (boundary_polydiscDeck i z₀)
  set c₁ := (Path.Homotopic.Quotient.mk (γ.map (boundary_cover n).continuous)).trans
    (Path.Homotopic.Quotient.mk (boundary_loop z₀ i))
  set c₂ := Path.Homotopic.Quotient.mk (ρ.map (boundary_cover n).continuous)
  have hheq : HEq c₁ c₂ := by
    have h1 : HEq c₁ (Path.Homotopic.Quotient.mk ((γ.trans κ).map (boundary_cover n).continuous)) := by
      rw [show c₁ = Path.Homotopic.Quotient.mk ((γ.map (boundary_cover n).continuous).trans (boundary_loop z₀ i))
        from (Path.Homotopic.Quotient.mk_trans _ _).symm]
      refine Path.Homotopic.hpath_hext fun t ↦ ?_
      simp only [Path.trans_apply, Path.map_coe, Function.comp_apply, boundary_loop, Path.cast_coe]
      split_ifs <;> rfl
    have h2 : Path.Homotopic.Quotient.mk ((γ.trans κ).map (boundary_cover n).continuous) =
        Path.Homotopic.Quotient.mk ((ρ.map (boundary_actual_deck_continuous i)).map (boundary_cover n).continuous) :=
      Quotient.sound ((SimplyConnectedSpace.paths_homotopic _ _).map (boundary_cover n))
    have h3 : HEq (Path.Homotopic.Quotient.mk ((ρ.map (boundary_actual_deck_continuous i)).map (boundary_cover n).continuous)) c₂ :=
      Path.Homotopic.hpath_hext fun t ↦ by
        simp only [Path.map_coe, Function.comp_apply]
        exact boundary_cover_deck i (ρ t)
    exact h1.trans (h2 ▸ h3)
  have hmain : (boundary_lifted V z₀ (boundary_polydiscDeck i z) p).map
      ((boundary_monodromy V z₀ i).toLinearMap.baseChange ℂ) = boundary_lifted V z₀ z p := by
    have hc : ∀ x, V.L.transport c₁ x = boundary_monodromy V z₀ i (boundary_referenceTransport V z₀ _ x) :=
      fun x ↦ e1bor_transport_trans V.L _ _ x
    rw [boundary_lifted, ← Submodule.map_comp]
    have hcomp : (boundary_monodromy V z₀ i).toLinearMap.baseChange ℂ ∘ₗ
        (LinearEquiv.baseChange ℚ ℂ _ _ (boundary_referenceTransport V z₀ (boundary_polydiscDeck i z))).toLinearMap =
        (LinearEquiv.baseChange ℚ ℂ _ _ (V.L.transport c₁)).toLinearMap := by
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a u => simp [hc]
      | add x y hx hy => simp only [map_add, hx, hy]
    change (V.F p (boundary_cover n (boundary_polydiscDeck i z))).map
      ((boundary_monodromy V z₀ i).toLinearMap.baseChange ℂ ∘ₗ
        (LinearEquiv.baseChange ℚ ℂ _ _
          (boundary_referenceTransport V z₀ (boundary_polydiscDeck i z))).toLinearMap) =
      boundary_lifted V z₀ z p
    rw [hcomp, boundary_actual_map_transport_heq V p (boundary_cover_deck i z) c₁ c₂ hheq]
    rfl
  rw [← hmain, ← Submodule.map_comp]
  have hid : (boundary_monodromy V z₀ i).symm.toLinearMap.baseChange ℂ ∘ₗ
      (boundary_monodromy V z₀ i).toLinearMap.baseChange ℂ = LinearMap.id := by
    rw [← LinearMap.baseChange_comp]
    simp
  rw [hid, Submodule.map_id]

#print axioms boundary_actual_lifted_deck_coordinate
end HodgeLean.Foundations.Program
