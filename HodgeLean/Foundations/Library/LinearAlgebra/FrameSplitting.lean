module

public import HodgeLean.Foundations.Library.LinearAlgebra.FrameLeftInverse

@[expose] public section

/-! # A fixed splitting adapted to an injective finite-dimensional frame -/
noncomputable section
namespace HodgeLean.Foundations.Library
variable {𝕜 E P : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [FiniteDimensional 𝕜 P]

/-- A left inverse determines a splitting whose first factor is the given
frame, with no change to its parameterization. -/
def frameSplitting (s : P →ₗ[𝕜] E) (r : E →ₗ[𝕜] P)
    (hr : r.comp s = LinearMap.id) : E ≃ₗ[𝕜] P × LinearMap.ker r where
  toFun x := (r x, ⟨x - s (r x), by
    change r (x - s (r x)) = 0
    rw [map_sub, (show r (s (r x)) = r x from LinearMap.congr_fun hr (r x)), sub_self]⟩)
  invFun x := s x.1 + x.2
  left_inv x := by dsimp; abel
  right_inv x := by
    apply Prod.ext
    · change r (s x.1 + x.2) = x.1
      rw [map_add, (show r (s x.1) = x.1 from LinearMap.congr_fun hr x.1), x.2.property, add_zero]
    · apply Subtype.ext
      change s x.1 + x.2 - s (r (s x.1 + x.2)) = x.2
      rw [map_add, (show r (s x.1) = x.1 from LinearMap.congr_fun hr x.1), x.2.property, add_zero]
      abel
  map_add' x y := by
    apply Prod.ext
    · exact map_add r x y
    · apply Subtype.ext
      change x + y - s (r (x + y)) = (x - s (r x)) + (y - s (r y))
      rw [map_add, map_add]; abel
  map_smul' a x := by
    apply Prod.ext
    · exact map_smul r a x
    · apply Subtype.ext
      change a • x - s (r (a • x)) = a • (x - s (r x))
      rw [map_smul, map_smul, smul_sub]

/-- The splitting sends the literal frame to the first-factor inclusion. -/
theorem frameSplitting_frame (s : P →ₗ[𝕜] E) (r : E →ₗ[𝕜] P)
    (hr : r.comp s = LinearMap.id) (v : P) :
    frameSplitting s r hr (s v) = (v, 0) := by
  apply Prod.ext
  · exact LinearMap.congr_fun hr v
  · apply Subtype.ext
    change s v - s (r (s v)) = 0
    rw [show r (s v) = v from LinearMap.congr_fun hr v, sub_self]

/-- Every injective frame has a fixed continuous splitting adapted to it. -/
theorem exists_frameSplitting (s : P →L[𝕜] E) (hs : Function.Injective s) :
    ∃ r : E →ₗ[𝕜] P, ∃ hr : r.comp s.toLinearMap = LinearMap.id,
      ∃ e : E ≃L[𝕜] P × LinearMap.ker r, ∀ v, e (s v) = (v, 0) := by
  obtain ⟨r, hr⟩ := s.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hs)
  exact ⟨r, hr, (frameSplitting s.toLinearMap r hr).toContinuousLinearEquiv,
    frameSplitting_frame s.toLinearMap r hr⟩

#print axioms frameSplitting
#print axioms frameSplitting_frame
#print axioms exists_frameSplitting
end HodgeLean.Foundations.Library
