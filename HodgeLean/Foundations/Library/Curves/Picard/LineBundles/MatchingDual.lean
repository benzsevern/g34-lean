module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.MatchingSheaf

@[expose] public section

/-! # Reciprocal transition functions and evaluation

Products of coordinates with reciprocal transitions glue in the structure sheaf.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The reciprocal transitions on the same open cover. -/
abbrev Cocycle.dual {X : Scheme} (c : Cocycle X) : Cocycle X where
  I := c.I
  opens := c.opens
  covers := c.covers
  value i j V hi hj := (c.value i j V hi hj)⁻¹
  restrict i j V W hWi hWj hVi hVj hWV := by
    rw [map_inv, c.restrict]
  identity i V h := by rw [c.identity, inv_one]
  cocycle i j k V hi hj hk := by
    rw [← mul_inv, c.cocycle]

namespace Matching
variable {X : Scheme} {c : Cocycle X} {V : X.Opens}

private theorem res_res {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W)
    (s : Γ(X, W)) :
    X.presheaf.map (homOfLE hUV).op (X.presheaf.map (homOfLE hVW).op s) =
      X.presheaf.map (homOfLE (hUV.trans hVW)).op s := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- The chart intersections cover the open on which coordinates are given. -/
theorem chart_cover (c : Cocycle X) (V : X.Opens) : V ≤ ⨆ i, V ⊓ c.opens i := by
  intro x hx
  obtain ⟨i, hi⟩ := c.covers x
  exact (le_iSup (fun i => V ⊓ c.opens i) i) ⟨hx, hi⟩

/-- Coordinatewise products have no remaining transition multiplier. -/
theorem product_compatible (s : Matching c V) (t : Matching c.dual V) (i j : c.I) :
    X.presheaf.map (homOfLE (inf_le_left :
      (V ⊓ c.opens i) ⊓ (V ⊓ c.opens j) ≤ V ⊓ c.opens i)).op
        (s.value i * t.value i) =
    X.presheaf.map (homOfLE inf_le_right).op (s.value j * t.value j) := by
  let W := (V ⊓ c.opens i) ⊓ (V ⊓ c.opens j)
  have hV : W ≤ V := inf_le_left.trans inf_le_left
  have hi : W ≤ c.opens i := inf_le_left.trans inf_le_right
  have hj : W ≤ c.opens j := inf_le_right.trans inf_le_right
  have hs := compatible_on s i j W hV hi hj
  have ht := compatible_on t i j W hV hi hj
  simp only [Cocycle.dual] at ht
  simp only [map_mul]
  change _ = X.presheaf.map (homOfLE (le_inf hV hj)).op (s.value j) *
    X.presheaf.map (homOfLE (le_inf hV hj)).op (t.value j)
  rw [hs, ht]
  have hu := Units.mul_inv (c.value i j W hi hj)
  symm
  calc
    _ = (c.value i j W hi hj : Γ(X, W)) *
        (↑((c.value i j W hi hj)⁻¹) : Γ(X, W)) *
        (X.presheaf.map (homOfLE (le_inf hV hi)).op (s.value i) *
          X.presheaf.map (homOfLE (le_inf hV hi)).op (t.value i)) := by ring
    _ = _ := by rw [hu, one_mul]

/-- Evaluation is the unique structure section with the coordinatewise products. -/
theorem existsUnique_evaluation (s : Matching c V) (t : Matching c.dual V) :
    ∃! a : Γ(X, V), ∀ i,
      X.presheaf.map (homOfLE inf_le_left).op a = s.value i * t.value i := by
  apply X.sheaf.existsUnique_gluing' (fun i => V ⊓ c.opens i) _
    (fun _ => homOfLE inf_le_left) (chart_cover c V) _
  exact product_compatible s t

/-- The evaluation section of a line in matching coordinates and its reciprocal. -/
def evaluation (s : Matching c V) (t : Matching c.dual V) : Γ(X, V) :=
  (existsUnique_evaluation s t).choose

theorem evaluation_chart (s : Matching c V) (t : Matching c.dual V) (i : c.I) :
    X.presheaf.map (homOfLE inf_le_left).op (evaluation s t) =
      s.value i * t.value i :=
  (existsUnique_evaluation s t).choose_spec.1 i

/-- Structure sections are determined by this chart cover. -/
theorem section_ext {a b : Γ(X, V)}
    (h : ∀ i : c.I, X.presheaf.map (homOfLE (inf_le_left : V ⊓ c.opens i ≤ V)).op a =
      X.presheaf.map (homOfLE inf_le_left).op b) : a = b := by
  apply X.sheaf.eq_of_locally_eq' (fun i => V ⊓ c.opens i) V
    (fun _ => homOfLE inf_le_left) (chart_cover c V)
  exact h

theorem evaluation_add_left (s u : Matching c V) (t : Matching c.dual V) :
    evaluation (s + u) t = evaluation s t + evaluation u t := by
  apply section_ext (c := c)
  intro i
  rw [map_add, evaluation_chart, evaluation_chart, evaluation_chart, add_value, add_mul]

theorem evaluation_add_right (s : Matching c V) (t u : Matching c.dual V) :
    evaluation s (t + u) = evaluation s t + evaluation s u := by
  apply section_ext (c := c)
  intro i
  rw [map_add, evaluation_chart, evaluation_chart, evaluation_chart, add_value, mul_add]

theorem evaluation_smul_left (a : Γ(X, V)) (s : Matching c V) (t : Matching c.dual V) :
    evaluation (a • s) t = a * evaluation s t := by
  apply section_ext (c := c)
  intro i
  rw [map_mul, evaluation_chart, evaluation_chart, smul_value, mul_assoc]

theorem evaluation_smul_right (a : Γ(X, V)) (s : Matching c V) (t : Matching c.dual V) :
    evaluation s (a • t) = a * evaluation s t := by
  apply section_ext (c := c)
  intro i
  rw [map_mul, evaluation_chart, evaluation_chart, smul_value]
  ring

theorem evaluation_restrict {W : X.Opens} (h : W ≤ V)
    (s : Matching c V) (t : Matching c.dual V) :
    evaluation (restrict h s) (restrict h t) =
      X.presheaf.map (homOfLE h).op (evaluation s t) := by
  apply section_ext (c := c)
  intro i
  rw [evaluation_chart, restrict_value, restrict_value, res_res]
  have hh := congrArg (fun a => X.presheaf.map
    (homOfLE (inf_le_inf_right (c.opens i) h)).op a) (evaluation_chart s t i)
  rw [map_mul, res_res] at hh
  exact hh.symm

/-- The coordinate evaluation is bilinear over the actual structure ring. -/
def evaluationLinear (c : Cocycle X) (V : X.Opens) :
    Matching c V →ₗ[Γ(X, V)] Matching c.dual V →ₗ[Γ(X, V)] Γ(X, V) where
  toFun s := {
    toFun := evaluation s
    map_add' := evaluation_add_right s
    map_smul' := fun a t => evaluation_smul_right a s t }
  map_add' s u := by ext t; exact evaluation_add_left s u t
  map_smul' a s := by ext t; exact evaluation_smul_left a s t

end Matching
end HodgeLean.Foundations.Curves.Picard.LineBundles
