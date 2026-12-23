module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryCoverMarking
public import HodgeLean.Foundations.Program.LimitMixedHodgeDefs

@[expose] public section


/-! # The product punctured-disc cover and its retained diagonal -/
noncomputable section
open scoped UpperHalfPlane
namespace HodgeLean.Foundations.Program

/-- The simultaneous exponential cover, using E1's cover in each coordinate.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
def boundary_productCover (ι : Type*) : C((ι → ℍ), (ι → e1_punctured)) :=
  ⟨fun z i ↦ e1_cover (z i), continuous_pi fun i ↦
    e1_cover.continuous.comp (continuous_apply i)⟩

/-- The diagonal disc map, retaining the coordinate ordering.
Source: Schmid, Invent. Math. 22 (1973), §4 (restriction to one parameter).
-/
def boundary_diagonal (ι : Type*) (X : Type*) [TopologicalSpace X] : C(X, ι → X) :=
  ⟨fun x _ ↦ x, continuous_pi fun _ ↦ continuous_id⟩

/-- The product upper half-plane is simply connected.
Source: Hatcher, *Algebraic Topology*, Proposition 1.12; Schmid, §4.
-/
theorem boundary_productCover_simplyConnected (ι : Type*) :
    SimplyConnectedSpace (ι → ℍ) := boundary_simplyConnected_pi (fun _ : ι ↦ ℍ)

/-- The diagonal map commutes with the specified product and disc exponential maps.
Source: Schmid, Invent. Math. 22 (1973), §4.
-/
theorem boundary_diagonal_cover (ι : Type*) :
    (boundary_productCover ι).comp (boundary_diagonal ι ℍ) =
      (boundary_diagonal ι e1_punctured).comp e1_cover := rfl

/-- A single coordinate deck translation of the product cover.
Source: Schmid, Invent. Math. 22 (1973), §4 before (4.12).
-/
def boundary_deck (ι : Type*) [DecidableEq ι] (j : ι) (z : ι → ℍ) : ι → ℍ :=
  Function.update z j ((1 : ℝ) +ᵥ z j)

/-- Each coordinate translation leaves the specified covering map fixed.
Source: Schmid, Invent. Math. 22 (1973), §4.
-/
theorem boundary_productCover_deck (ι : Type*) [DecidableEq ι] (j : ι) (z : ι → ℍ) :
    boundary_productCover ι (boundary_deck ι j z) = boundary_productCover ι z := by
  funext k
  change e1_cover (Function.update z j ((1 : ℝ) +ᵥ z j) k) = e1_cover (z k)
  by_cases h : k = j
  · subst k
    rw [Function.update_self]
    exact e1_cover_vadd (z j)
  · rw [Function.update_of_ne h]


/-- Restricting the simultaneous marking to the diagonal gives the E1 reference marking,
with the same reference fibre and the same direction of path transport.
Source: Schmid, Invent. Math. 22 (1973), §4 (diagonal restriction).
-/
theorem boundary_diagonal_marking (ι : Type*) (L : d1_LocalSystem (ι → e1_punctured))
    (z₀ z : ℍ) :
    letI := boundary_productCover_simplyConnected ι
    boundary_coverMarking L (boundary_productCover ι)
      (boundary_diagonal ι ℍ z₀) (boundary_diagonal ι ℍ z) =
    boundary_coverMarking (L.pullback (boundary_diagonal ι e1_punctured)) e1_cover z₀ z := by
  letI := boundary_productCover_simplyConnected ι
  let δ := PathConnectedSpace.somePath z z₀
  rw [boundary_coverMarking_path L (boundary_productCover ι)
    _ _ (δ.map (boundary_diagonal ι ℍ).continuous),
    boundary_coverMarking_path _ e1_cover _ _ δ,
    d1_LocalSystem.pullback_transport]
  ext x
  rfl

end HodgeLean.Foundations.Program
