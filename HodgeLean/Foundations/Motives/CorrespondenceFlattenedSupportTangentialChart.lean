module

public import HodgeLean.Foundations.Motives.CorrespondenceGraphNormalSliceSupport

@[expose] public section

/-! # Actual tangential coordinates on the original flattened support -/
noncomputable section
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Restricting an original flattened chart to its original support gives
an actual tangential chart on that support, with the same coordinates.
Source: Griffiths--Harris, Principles of Algebraic Geometry, §0.4. -/
def flattenedSupportTangentialChart
    {M : Type} [TopologicalSpace M] (r c : ℕ)
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (S : Set M) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (x : M) (hxS : x ∈ S) : OpenPartialHomeomorph S (Fin r → ℂ) := by
  classical
  let T : Set (Fin r → ℂ) := {t | (t, (0 : Fin c → ℂ)) ∈ e.target}
  let invf : (Fin r → ℂ) → S := fun t =>
    if ht : t ∈ T then
      ⟨e.symm (t, 0), (hS _ (e.map_target ht)).mpr (by rw [e.right_inv ht])⟩
    else ⟨x, hxS⟩
  refine
    { toFun := fun y => (e y.1).1
      invFun := invf
      source := {y : S | y.1 ∈ e.source}
      target := T
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := e.open_target.preimage (continuous_id.prodMk continuous_const)
      continuousOn_toFun := (e.continuousOn.comp continuous_subtype_val.continuousOn
        (fun y hy => hy)).fst
      continuousOn_invFun := ?_ }
  · intro y hy
    have hz : (e y.1).2 = 0 := (hS y.1 hy).mp y.2
    change ((e y.1).1, (0 : Fin c → ℂ)) ∈ e.target
    rw [← hz]
    exact e.map_source hy
  · intro t ht
    change (invf t).1 ∈ e.source
    simp only [invf, dif_pos ht]
    exact e.map_target ht
  · intro y hy
    have hz : (e y.1).2 = 0 := (hS y.1 hy).mp y.2
    have ht : (e y.1).1 ∈ T := by
      change ((e y.1).1, (0 : Fin c → ℂ)) ∈ e.target
      rw [← hz]
      exact e.map_source hy
    apply Subtype.ext
    simp only [invf, dif_pos ht]
    rw [← hz]
    exact e.left_inv hy
  · intro t ht
    change (e (invf t).1).1 = t
    simp only [invf, dif_pos ht]
    rw [e.right_inv ht]
  · rw [continuousOn_iff_continuous_domRestrict]
    apply Continuous.subtype_mk
    have hi : Continuous (fun t : T => e.symm (t.1, (0 : Fin c → ℂ))) :=
      e.symm.continuousOn.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        (fun t => t.2)
    exact hi.congr (fun t => by
      change e.symm (t.1, (0 : Fin c → ℂ)) = (invf t.1).1
      dsimp only [invf]
      rw [dif_pos t.2])

end HodgeLean.Foundations.Motives
