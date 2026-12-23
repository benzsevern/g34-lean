module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryFrameGraphRange
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundarySplitPolynomialAction

public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Program
variable {E P Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]

 theorem boundary_frameGraph_center (p : E →L[ℂ] P) (q : E →L[ℂ] Q)
    (X : P →L[ℂ] Q) (t : P →L[ℂ] E) (h : IsUnit (p.comp t)) :
    X + boundary_frameGraph p (q - X.comp p) t = boundary_frameGraph p q t := by
  have hi := Ring.mul_inverse_cancel (p.comp t) h
  ext v
  have hv := congrArg (fun D : P →L[ℂ] P ↦ D v) hi
  change p (t (Ring.inverse (p.comp t) v)) = v at hv
  simp only [boundary_frameGraph, ContinuousLinearMap.comp_apply, add_apply, sub_apply]
  rw [hv]
  abel

 theorem boundary_frameGraph_reparam (p : E →L[ℂ] P) (q : E →L[ℂ] Q)
    (t : P →L[ℂ] E) (A : P →L[ℂ] P) (ht : IsUnit (p.comp t)) (hA : IsUnit A) :
    boundary_frameGraph p q (t.comp A) = boundary_frameGraph p q t := by
  apply boundary_frameGraph_eq_of_range
  · apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact ⟨A v, rfl⟩
    · rintro _ ⟨v, rfl⟩
      refine ⟨Ring.inverse A v, ?_⟩
      have hi := congrArg (fun D : P →L[ℂ] P ↦ D v) (Ring.mul_inverse_cancel A hA)
      change A (Ring.inverse A v) = v at hi
      change t (A (Ring.inverse A v)) = t v
      rw [hi]
  · simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using ht.mul hA
  · exact ht

 theorem boundary_frame_head_unit_of_range [FiniteDimensional ℂ P]
    (p : E →L[ℂ] P) (s t : P →L[ℂ] E)
    (hr : LinearMap.range s.toLinearMap = LinearMap.range t.toLinearMap)
    (hs : Function.Injective s) (ht : IsUnit (p.comp t)) : IsUnit (p.comp s) := by
  have hsur : Function.Surjective (p.comp s) := by
    intro v
    have hm : t (Ring.inverse (p.comp t) v) ∈ LinearMap.range s.toLinearMap := by
      rw [hr]
      exact ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := hm
    refine ⟨w, ?_⟩
    change p (s w) = v
    change s w = t (Ring.inverse (p.comp t) v) at hw
    rw [hw]
    exact congrArg (fun D : P →L[ℂ] P ↦ D v) (Ring.mul_inverse_cancel (p.comp t) ht)
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨LinearMap.injective_iff_surjective.mpr hsur, hsur⟩

 theorem boundary_splitCoordinateAction_frame {C : Type*}
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    (e : E ≃L[ℂ] P × Q) (b : (P →L[ℂ] Q) ≃L[ℂ] C)
    (X : P →L[ℂ] Q) (M : E →L[ℂ] E) (t : P →L[ℂ] E) (s : ℂ)
    (ht : IsUnit (((ContinuousLinearMap.fst ℂ P Q).comp e.toContinuousLinearMap).comp t))
    (hr : IsUnit (((ContinuousLinearMap.fst ℂ P Q).comp e.toContinuousLinearMap).comp
      ((ContinuousLinearMap.id ℂ E + s • M).comp t))) :
    boundary_splitCoordinateAction e b X M (s, b (boundary_frameGraph
      ((ContinuousLinearMap.fst ℂ P Q).comp e.toContinuousLinearMap)
      ((ContinuousLinearMap.snd ℂ P Q).comp e.toContinuousLinearMap) t)) =
    b (boundary_frameGraph
      ((ContinuousLinearMap.fst ℂ P Q).comp e.toContinuousLinearMap)
      ((ContinuousLinearMap.snd ℂ P Q).comp e.toContinuousLinearMap)
      ((ContinuousLinearMap.id ℂ E + s • M).comp t)) := by
  let p := (ContinuousLinearMap.fst ℂ P Q).comp e.toContinuousLinearMap
  let q := (ContinuousLinearMap.snd ℂ P Q).comp e.toContinuousLinearMap
  have hn := boundary_split_frame_normalized e t
    (by simpa only [ContinuousLinearMap.comp_assoc] using ht)
  change e.symm.toContinuousLinearMap.comp (boundary_graphInclusion
    (boundary_frameGraph p q t)) = t.comp (Ring.inverse (p.comp t)) at hn
  dsimp only [boundary_splitCoordinateAction]
  rw [b.symm_apply_apply, hn, ← ContinuousLinearMap.comp_assoc]
  have hi : IsUnit (Ring.inverse (p.comp t)) := ht.ringInverse
  have hu : IsUnit (p.comp (((ContinuousLinearMap.id ℂ E + s • M).comp t).comp
      (Ring.inverse (p.comp t)))) := by
    simpa only [p, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using hr.mul hi
  change b (X + boundary_frameGraph p (q - X.comp p)
    (((ContinuousLinearMap.id ℂ E + s • M).comp t).comp (Ring.inverse (p.comp t)))) = _
  rw [boundary_frameGraph_center _ _ _ _ hu,
    boundary_frameGraph_reparam _ _ _ _ hr hi]

#print axioms boundary_frameGraph_center
#print axioms boundary_frameGraph_reparam
#print axioms boundary_frame_head_unit_of_range
end HodgeLean.Foundations.Program
