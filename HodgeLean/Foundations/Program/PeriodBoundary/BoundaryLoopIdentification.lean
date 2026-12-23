module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPolydiscGeometry
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoordinateMonodromy

@[expose] public section


/-! # Coordinate loops in the retained simultaneous cover -/
noncomputable section
open CategoryTheory
open scoped UpperHalfPlane
namespace HodgeLean.Foundations.Program

/-- Coordinatewise identification of the open polydisc with the product of punctured discs.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
def boundary_punctured_homeomorph (n : ℕ) :
    boundary_punctured n ≃ₜ (Fin n → e1_punctured) where
  toFun u j := ⟨u.val j, u.property j⟩
  invFun u := ⟨fun j ↦ (u j).val, fun j ↦ (u j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun j ↦
    ((continuous_apply j).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pi fun j ↦
    continuous_subtype_val.comp (continuous_apply j)).subtype_mk _

/-- The continuous product-coordinate map of the retained open polydisc.
Source: Schmid, Invent. Math. 22 (1973), §4.
-/
def boundary_punctured_product (n : ℕ) :
    C(boundary_punctured n, Fin n → e1_punctured) :=
  ⟨boundary_punctured_homeomorph n, (boundary_punctured_homeomorph n).continuous⟩

/-- Each actual deck loop projects to the one-variable generator in its coordinate,
and to the constant loop in every other coordinate.
Source: Schmid, Invent. Math. 22 (1973), §4; Hatcher, Proposition 1.12.
-/
theorem boundary_loop_product (n : ℕ) (z₀ : Fin n → ℍ) (j : Fin n) :
    (Path.Homotopic.Quotient.mk (boundary_loop z₀ j)).map
        (boundary_punctured_product n) =
      boundary_coordinateLoop (fun k ↦ e1_cover (z₀ k))
        (fun k ↦ Path.Homotopic.Quotient.mk (e1_loop (z₀ k))) j := by
  classical
  rw [← Path.Homotopic.pi_proj
    ((Path.Homotopic.Quotient.mk (boundary_loop z₀ j)).map
      (boundary_punctured_product n))]
  unfold boundary_coordinateLoop
  congr 1
  funext k
  let δ := PathConnectedSpace.somePath z₀ (boundary_polydiscDeck j z₀)
  by_cases hk : k = j
  · subst k
    simp only [ite_true]
    let γ : Path (z₀ j) ((1 : ℝ) +ᵥ z₀ j) :=
      (δ.map (continuous_apply j)).cast rfl (by simp only [boundary_polydiscDeck,
        Function.update_self])
    have hp : HEq
        (Path.Homotopic.proj j ((Path.Homotopic.Quotient.mk (boundary_loop z₀ j)).map
          (boundary_punctured_product n)))
        (Path.Homotopic.Quotient.mk ((γ.map e1_cover.continuous).cast rfl
          (e1_cover_vadd (z₀ j)).symm)) := by
      apply Path.Homotopic.hpath_hext
      intro t
      rfl
    apply eq_of_heq
    exact hp.trans (heq_of_eq (Quotient.sound
      (((SimplyConnectedSpace.paths_homotopic γ
        (PathConnectedSpace.somePath (z₀ j) ((1 : ℝ) +ᵥ z₀ j))).map e1_cover).pathCast rfl
          (e1_cover_vadd (z₀ j)).symm)))
  · simp only [hk, ite_false]
    let γ : Path (z₀ k) (z₀ k) :=
      (δ.map (continuous_apply k)).cast rfl (by simp only [boundary_polydiscDeck,
        Function.update_of_ne hk])
    have hp : HEq
        (Path.Homotopic.proj k ((Path.Homotopic.Quotient.mk (boundary_loop z₀ j)).map
          (boundary_punctured_product n)))
        (Path.Homotopic.Quotient.mk (γ.map e1_cover.continuous)) := by
      apply Path.Homotopic.hpath_hext
      intro t
      rfl
    apply eq_of_heq
    exact hp.trans (heq_of_eq (Quotient.sound
      ((SimplyConnectedSpace.paths_homotopic γ (Path.refl (z₀ k))).map e1_cover)))

end HodgeLean.Foundations.Program
