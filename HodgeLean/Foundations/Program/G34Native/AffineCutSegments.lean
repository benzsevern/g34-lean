module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Path
public import Mathlib.Tactic

@[expose] public section

/-! # Straight cuts from a point in a complex coordinate chart

The noncollinearity condition is numerical. It gives embedded closed segments
whose only common point is their initial point and whose interiors avoid every mark.
-/
set_option maxHeartbeats 400000
noncomputable section
open Topology
namespace HodgeLean.Foundations.Program.G34Native

/-- The signed area determinant of two vectors in the affine complex chart. -/
def cutDet (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- The straight segment in the coordinate chart, with its actual parametrization. -/
def cutSegment (o b : ℂ) : Path o b where
  toFun t := o + (t : ℝ) • (b - o)
  continuous_toFun := continuous_const.add (continuous_subtype_val.smul continuous_const)
  source' := by simp
  target' := by simp

@[simp] theorem cutSegment_apply (o b : ℂ) (t : unitInterval) :
    cutSegment o b t = o + (t : ℝ) • (b - o) := rfl

/-- Distinct noncollinear segments can intersect only at their common initial point.
Source: elementary affine plane geometry, the two by two determinant criterion. -/
theorem cutSegment_intersection {o b c : ℂ}
    (h : cutDet (b - o) (c - o) ≠ 0) {t u : unitInterval}
    (he : cutSegment o b t = cutSegment o c u) : t = 0 ∧ u = 0 := by
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp only [cutSegment_apply, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul] at hr hi
  have ht : (t : ℝ) * cutDet (b - o) (c - o) = 0 := by
    unfold cutDet
    nlinarith [congrArg (fun x : ℝ => x * (c - o).im) hr,
      congrArg (fun x : ℝ => x * (c - o).re) hi]
  have hu : (u : ℝ) * cutDet (b - o) (c - o) = 0 := by
    unfold cutDet
    nlinarith [congrArg (fun x : ℝ => x * (b - o).im) hr,
      congrArg (fun x : ℝ => x * (b - o).re) hi]
  exact ⟨Subtype.ext ((mul_eq_zero.mp ht).resolve_right h),
    Subtype.ext ((mul_eq_zero.mp hu).resolve_right h)⟩

/-- A nonconstant straight cut is embedded, including its two endpoints.
Source: elementary affine plane geometry; compactness of the closed interval. -/
theorem cutSegment_isClosedEmbedding {o b : ℂ} (h : b ≠ o) :
    IsClosedEmbedding (cutSegment o b) := by
  apply (cutSegment o b).continuous.isClosedEmbedding
  intro t u he
  have he' : (t : ℝ) • (b - o) = (u : ℝ) • (b - o) := add_left_cancel he
  exact Subtype.ext ((smul_left_injective ℝ (sub_ne_zero.mpr h)) he')

/-- A family with nonzero pair determinants supplies embedded cuts with no interior
branch hits. The marks retain their given indices.
Source: elementary affine plane geometry; `cutSegment_intersection`. -/
theorem cutSegments_geometry {J : Type} (b : J → ℂ) (o : ℂ)
    (ho : ∀ i, b i ≠ o)
    (hpair : ∀ i j, i ≠ j → cutDet (b i - o) (b j - o) ≠ 0) :
    (∀ i, IsClosedEmbedding (cutSegment o (b i))) ∧
    (∀ i j t u, i ≠ j → cutSegment o (b i) t = cutSegment o (b j) u →
      t = 0 ∧ u = 0) ∧
    ∀ i t, t ≠ 1 → cutSegment o (b i) t ∉ Set.range b := by
  refine ⟨fun i => cutSegment_isClosedEmbedding (ho i), ?_, ?_⟩
  · intro i j t u hij he
    exact cutSegment_intersection (hpair i j hij) he
  · intro i t ht ⟨j, hj⟩
    by_cases hij : i = j
    · subst j
      have he : cutSegment o (b i) t = cutSegment o (b i) 1 := by
        simpa using hj.symm
      exact ht ((cutSegment_isClosedEmbedding (ho i)).injective he)
    · have he : cutSegment o (b i) t = cutSegment o (b j) 1 := by
        simpa using hj.symm
      have hh := (cutSegment_intersection (hpair i j hij) he).2
      exact zero_ne_one (congrArg Subtype.val hh).symm

#print axioms cutSegment_intersection
#print axioms cutSegment_isClosedEmbedding
#print axioms cutSegments_geometry
end HodgeLean.Foundations.Program.G34Native
