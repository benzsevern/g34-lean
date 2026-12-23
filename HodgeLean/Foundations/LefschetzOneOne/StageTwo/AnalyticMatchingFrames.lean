module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticMatching

@[expose] public section

/-! # Frames for analytic matching coordinates -/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
namespace Matching
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] {c : Cocycle X} {V : Open X}

namespace AnalyticMatchingFrames
end AnalyticMatchingFrames
open AnalyticMatchingFrames

theorem AnalyticMatchingFrames.ring_map_map {U V W : Open X} (hUV : U ≤ V) (hVW : V ≤ W)
    (s : (Section X (W))) :
    (analyticRing X).obj.map (homOfLE hUV).op
      ((analyticRing X).obj.map (homOfLE hVW).op s) =
        (analyticRing X).obj.map (homOfLE (hUV.trans hVW)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

namespace AnalyticMatchingFrames
end AnalyticMatchingFrames
open AnalyticMatchingFrames

theorem AnalyticMatchingFrames.value_restrict (i j : c.I) (U W : Open X)
    (hUi : U ≤ c.opens i) (hUj : U ≤ c.opens j) (hWU : W ≤ U) :
    (analyticRing X).obj.map (homOfLE hWU).op (c.value i j U hUi hUj : (Section X (U))) =
      (c.value i j W (hWU.trans hUi) (hWU.trans hUj) : (Section X (W))) := by
  have h := congrArg Units.val (c.restrict i j U W (hWU.trans hUi) (hWU.trans hUj) hUi hUj hWU)
  exact h

/-- Extend a chart coordinate using the given transition units. -/
def chartSection (i : c.I) (h : V ≤ c.opens i) (a : (Section X (V))) : Matching c V where
  value j := (c.value i j (V ⊓ c.opens j) (inf_le_left.trans h) inf_le_right :
    (Section X (V ⊓ c.opens j))) * (analyticRing X).obj.map (homOfLE inf_le_left).op a
  compatible j k := by
    simp only [map_mul, value_restrict, ring_map_map]
    have hc := congrArg Units.val (c.cocycle i j k (V ⊓ c.opens j ⊓ c.opens k)
      (inf_le_left.trans (inf_le_left.trans h)) (inf_le_left.trans inf_le_right)
      inf_le_right)
    simp only [Units.val_mul] at hc
    rw [← hc, ring_map_map, ring_map_map, value_restrict]
    letI := sectionCommRing X (V ⊓ c.opens j ⊓ c.opens k)
    ring

/-- Read the coordinate on a chart containing the entire open. -/
def coordinate (i : c.I) (h : V ≤ c.opens i) (s : Matching c V) : (Section X (V)) :=
  (analyticRing X).obj.map (homOfLE (le_inf le_rfl h)).op (s.value i)

@[simp] theorem coordinate_chartSection (i : c.I) (h : V ≤ c.opens i) (a : (Section X (V))) :
    coordinate i h (chartSection i h a) = a := by
  change (analyticRing X).obj.map (homOfLE (le_inf le_rfl h)).op
    ((c.value i i (V ⊓ c.opens i) (inf_le_left.trans h) inf_le_right : Section X _) *
      (analyticRing X).obj.map (homOfLE inf_le_left).op a) = a
  rw [map_mul, value_restrict, ring_map_map, c.identity]
  simp

@[simp] theorem chartSection_coordinate (i : c.I) (h : V ≤ c.opens i)
    (s : Matching c V) : chartSection i h (coordinate i h s) = s := by
  ext j
  have hs := congrArg (fun a => (analyticRing X).obj.map
    (homOfLE (show V ⊓ c.opens j ≤ V ⊓ c.opens i ⊓ c.opens j from
      le_inf (le_inf inf_le_left (inf_le_left.trans h)) inf_le_right)).op a)
    (s.compatible i j)
  simp only [map_mul, ring_map_map, value_restrict] at hs
  change (c.value i j (V ⊓ c.opens j) (inf_le_left.trans h) inf_le_right : Section X _) *
    (analyticRing X).obj.map (homOfLE inf_le_left).op
      ((analyticRing X).obj.map (homOfLE (le_inf le_rfl h)).op (s.value i)) = s.value j
  rw [ring_map_map]
  rw [ring_map_map] at hs
  exact hs.symm

/-- The chart coordinate is a linear equivalence with the structure ring. -/
def coordinateEquiv (i : c.I) (h : V ≤ c.opens i) : Matching c V ≃ₗ[(Section X (V))] (Section X (V)) where
  toFun := coordinate i h
  invFun := chartSection i h
  left_inv := chartSection_coordinate i h
  right_inv := coordinate_chartSection i h
  map_add' s t := by simp only [coordinate, add_value, map_add]
  map_smul' a s := by
    simp only [coordinate, smul_value, map_mul, RingHom.id_apply]
    rw [ring_map_map]
    simp

theorem coordinate_restrict {W : Open X} (i : c.I) (hV : V ≤ c.opens i)
    (hW : W ≤ c.opens i) (hWV : W ≤ V) (s : Matching c V) :
    coordinate i hW (restrict hWV s) =
      (analyticRing X).obj.map (homOfLE hWV).op (coordinate i hV s) := by
  simp only [coordinate, restrict_value, ring_map_map]

#print axioms coordinateEquiv
#print axioms coordinate_restrict
end Matching
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
