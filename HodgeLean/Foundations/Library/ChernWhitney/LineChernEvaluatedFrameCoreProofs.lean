module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.FrameCocycle
public import HodgeLean.Foundations.Library.ChernWhitney.LineChernAnalytificationDefs

/-! # The continuous bundle core of evaluated algebraic frames -/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Curves.Picard.LineBundles

namespace HodgeLean.Foundations.Library.ChernWhitney.LineChernEvaluatedFrameCoreProofs

/-- Evaluate the algebraic frame cocycle as a continuous rank-one bundle core. Source: Bott–Tu,
*Differential Forms in Algebraic Topology* (1982), §6 (citation not checked against the text). -/
theorem exists_evaluatedFrameCore {T : Type} [TopologicalSpace T]
    {Z : Over (Spec ↧ℂ)} (c : Cocycle Z.left) (a : C(T, ComplexPoint Z)) :
    ∃ core : VectorBundleCore ℂ T (Fin 1 → ℂ) c.I,
      (∀ i, core.baseSet i = a ⁻¹' Point.overOpen (c.opens i)) ∧
      (∀ i j t, core.coordChange i j t =
        Point.evaluate (c.opens i ⊓ c.opens j)
          (c.value i j _ inf_le_left inf_le_right : Γ(Z.left, c.opens i ⊓ c.opens j)) (a t) •
          ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) := by
  let transition (i j : c.I) (t : T) : ℂ :=
    Point.evaluate (c.opens i ⊓ c.opens j)
      (c.value i j _ inf_le_left inf_le_right : Γ(Z.left, c.opens i ⊓ c.opens j)) (a t)
  have restrict_transition (i j : c.I) (t : T) (W : Z.left.Opens)
      (hi : W ≤ c.opens i) (hj : W ≤ c.opens j) (ht : a t ∈ Point.overOpen W) :
      transition i j t = Point.evaluate W (c.value i j W hi hj : Γ(Z.left, W)) (a t) := by
    let U := c.opens i ⊓ c.opens j
    let u := c.value i j U inf_le_left inf_le_right
    have hWU : W ≤ U := le_inf hi hj
    have hval : Z.left.presheaf.map (homOfLE hWU).op (u : Γ(Z.left, U)) =
        (c.value i j W hi hj : Γ(Z.left, W)) := by
      have h := c.restrict i j U W hi hj inf_le_left inf_le_right hWU
      exact congrArg (fun s : Γ(Z.left, W)ˣ => s.val) h
    dsimp only [transition]
    calc
      _ = Point.evaluate W (Z.left.presheaf.map (homOfLE hWU).op (u : Γ(Z.left, U))) (a t) :=
        Point.evaluate_res (X := Z) hWU (u : Γ(Z.left, U)) (a t) ht
      _ = _ := congrArg (Point.evaluate W · (a t)) hval
  let core : VectorBundleCore ℂ T (Fin 1 → ℂ) c.I := {
    baseSet i := a ⁻¹' Point.overOpen (c.opens i)
    isOpen_baseSet i := (Point.isOpen_overOpen (c.opens i)).preimage a.continuous
    indexAt t := (c.covers (a t).underlying).choose
    mem_baseSet_at t := (c.covers (a t).underlying).choose_spec
    coordChange i j t := transition i j t • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)
    coordChange_self i t ht v := by
      have h : (a t).underlying ∈ c.opens i ⊓ c.opens i := ⟨ht, ht⟩
      simp only [transition, c.identity, Units.val_one, Point.evaluate, dite_eq_left h, map_one,
        one_smul, ContinuousLinearMap.id_apply]
    continuousOn_coordChange i j := by
      let U := c.opens i ⊓ c.opens j
      let s : Γ(Z.left, U) := c.value i j U inf_le_left inf_le_right
      have he : ContinuousOn (Point.evaluate U s) (Point.overOpen U : Set (ComplexPoint Z)) :=
        (continuousOn_open_iff (Point.isOpen_overOpen U)).2
          (Point.isOpen_overOpen_inter_preimage U s)
      have hc : ContinuousOn (transition i j)
          (a ⁻¹' Point.overOpen (c.opens i) ∩ a ⁻¹' Point.overOpen (c.opens j)) :=
        he.comp a.continuous.continuousOn (fun _ ht => ht)
      exact hc.smul continuousOn_const
    coordChange_comp i j k t ht v := by
      let W := (c.opens i ⊓ c.opens j) ⊓ c.opens k
      have hi : W ≤ c.opens i := inf_le_left.trans inf_le_left
      have hj : W ≤ c.opens j := inf_le_left.trans inf_le_right
      have hk : W ≤ c.opens k := inf_le_right
      have hw : (a t).underlying ∈ W := ht
      have hmul : transition i j t * transition j k t = transition i k t := by
        rw [restrict_transition i j t W hi hj hw, restrict_transition j k t W hj hk hw,
          restrict_transition i k t W hi hk hw]
        have hc := congrArg Units.val (c.cocycle i j k W hi hj hk)
        simp only [Units.val_mul] at hc
        simp only [Point.evaluate, dite_eq_left hw, ← map_mul, hc]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
        mul_comm (transition j k t), hmul] }
  exact ⟨core, fun _ => rfl, fun _ _ _ => rfl⟩

#print axioms exists_evaluatedFrameCore

end HodgeLean.Foundations.Library.ChernWhitney.LineChernEvaluatedFrameCoreProofs
