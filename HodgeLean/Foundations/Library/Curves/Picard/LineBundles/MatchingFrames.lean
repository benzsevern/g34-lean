module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.Matching

@[expose] public section

/-! # Frames for matching coordinates

On an open contained in a chart, a matching section is determined by its
coordinate on that chart.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
namespace Matching
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme} {c : Cocycle X} {V : X.Opens}

theorem ring_map_map {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W)
    (s : Γ(X, W)) :
    X.presheaf.map (homOfLE hUV).op
      (X.presheaf.map (homOfLE hVW).op s) =
        X.presheaf.map (homOfLE (hUV.trans hVW)).op s := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem value_restrict (i j : c.I) (U W : X.Opens)
    (hUi : U ≤ c.opens i) (hUj : U ≤ c.opens j) (hWU : W ≤ U) :
    X.presheaf.map (homOfLE hWU).op (c.value i j U hUi hUj : Γ(X, U)) =
      (c.value i j W (hWU.trans hUi) (hWU.trans hUj) : Γ(X, W)) := by
  have h := congrArg Units.val (c.restrict i j U W (hWU.trans hUi) (hWU.trans hUj) hUi hUj hWU)
  exact h

/-- Extend a chart coordinate using the given transition units. -/
def chartSection (i : c.I) (h : V ≤ c.opens i) (a : Γ(X, V)) : Matching c V where
  value j := (c.value i j (V ⊓ c.opens j) (inf_le_left.trans h) inf_le_right :
    Γ(X, V ⊓ c.opens j)) * X.presheaf.map (homOfLE inf_le_left).op a
  compatible j k := by
    simp only [map_mul, value_restrict, ring_map_map]
    have hc := congrArg Units.val (c.cocycle i j k (V ⊓ c.opens j ⊓ c.opens k)
      (inf_le_left.trans (inf_le_left.trans h)) (inf_le_left.trans inf_le_right)
      inf_le_right)
    simp only [Units.val_mul] at hc
    rw [← hc]
    ring

/-- Read the coordinate on a chart containing the entire open. -/
def coordinate (i : c.I) (h : V ≤ c.opens i) (s : Matching c V) : Γ(X, V) :=
  X.presheaf.map (homOfLE (le_inf le_rfl h)).op (s.value i)

@[simp] theorem coordinate_chartSection (i : c.I) (h : V ≤ c.opens i) (a : Γ(X, V)) :
    coordinate i h (chartSection i h a) = a := by
  dsimp [coordinate, chartSection]
  simp only [map_mul, value_restrict, ring_map_map, c.identity, Units.val_one, one_mul]
  simp

@[simp] theorem chartSection_coordinate (i : c.I) (h : V ≤ c.opens i)
    (s : Matching c V) : chartSection i h (coordinate i h s) = s := by
  ext j
  have hs := congrArg (fun a => X.presheaf.map
    (homOfLE (show V ⊓ c.opens j ≤ V ⊓ c.opens i ⊓ c.opens j from
      le_inf (le_inf inf_le_left (inf_le_left.trans h)) inf_le_right)).op a)
    (s.compatible i j)
  simp only [map_mul, ring_map_map, value_restrict] at hs
  dsimp [chartSection, coordinate]
  simp only [ring_map_map]
  simpa using hs.symm

/-- The chart coordinate is a linear equivalence with the structure ring. -/
def coordinateEquiv (i : c.I) (h : V ≤ c.opens i) : Matching c V ≃ₗ[Γ(X, V)] Γ(X, V) where
  toFun := coordinate i h
  invFun := chartSection i h
  left_inv := chartSection_coordinate i h
  right_inv := coordinate_chartSection i h
  map_add' s t := by simp only [coordinate, add_value, map_add]
  map_smul' a s := by
    simp only [coordinate, smul_value, map_mul, ring_map_map, RingHom.id_apply]
    simp

theorem coordinate_restrict {W : X.Opens} (i : c.I) (hV : V ≤ c.opens i)
    (hW : W ≤ c.opens i) (hWV : W ≤ V) (s : Matching c V) :
    coordinate i hW (restrict hWV s) =
      X.presheaf.map (homOfLE hWV).op (coordinate i hV s) := by
  simp only [coordinate, restrict_value, ring_map_map]

end Matching
end HodgeLean.Foundations.Curves.Picard.LineBundles
