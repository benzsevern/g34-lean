module
-- shake: keep-all

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundarySplitFramePatchProofs
import Mathlib.Tactic.NormNum

/-! Implication from a shared range equality in disjoint marked summands to
the two corresponding patch equalities. -/

public section

namespace HodgeLean.Foundations.Program

/-- Recover both signed patch comparisons from the range of one split frame in
the fixed reference marking.
Source: Mathlib, `sup_inf_assoc_of_le` and `Disjoint.eq_bot`. -/
theorem boundary_splitFrame_patch {K M X : Type*}
    [Field K] [AddCommGroup M] [Module K M]
    (Eplus Eminus : Submodule K M) (hdisj : Disjoint Eplus Eminus)
    (H L R : X → Submodule K M) (S : Set X)
    (hL : ∀ x ∈ S, L x ≤ Eplus) (hR : ∀ x ∈ S, R x ≤ Eminus)
    (hSplit : Set.EqOn H (fun x ↦ L x ⊔ R x) S) :
    Set.EqOn (fun x ↦ H x ⊓ Eplus) L S ∧
      Set.EqOn (fun x ↦ H x ⊓ Eminus) R S :=
  boundary_splitFrame_patch_aux Eplus Eminus hdisj H L R S hL hR hSplit

#print axioms boundary_splitFrame_patch

private abbrev Row := ℚ × ℚ
private abbrev Sample := Row × Row

private def sampleRow (slope : ℚ) : ℚ →ₗ[ℚ] Row :=
  LinearMap.id.prod (slope • LinearMap.id)

private def sampleLeft : ℚ →ₗ[ℚ] Sample :=
  (LinearMap.inl ℚ Row Row).comp (sampleRow 2)

private def sampleRight : ℚ →ₗ[ℚ] Sample :=
  (LinearMap.inr ℚ Row Row).comp (sampleRow (-3))

private abbrev L := LinearMap.range sampleLeft
private abbrev R := LinearMap.range sampleRight
private abbrev Eleft := LinearMap.range (LinearMap.inl ℚ Row Row)
private abbrev Eright := LinearMap.range (LinearMap.inr ℚ Row Row)

-- Independently evaluate the two signed columns and the intersections of their sum.
example :
    let p : Sample := ((3, 6), (0, 0))
    let q : Sample := ((0, 0), (5, -15))
    p ∈ (L ⊔ R) ⊓ Eleft ∧ p ∈ L ∧
      q ∈ (L ⊔ R) ⊓ Eright ∧ q ∈ R ∧
      q ∉ (L ⊔ R) ⊓ Eleft ∧ p ∉ (L ⊔ R) ⊓ Eright ∧
      sampleRow 3 5 ≠ (5, -15) := by
  dsimp only
  have hp : sampleLeft 3 = ((3, 6), (0, 0)) := by
    change ((3, (2 : ℚ) * 3), (0, 0)) = ((3, 6), (0, 0))
    norm_num
  have hq : sampleRight 5 = ((0, 0), (5, -15)) := by
    change ((0, 0), (5, (-3 : ℚ) * 5)) = ((0, 0), (5, -15))
    norm_num
  refine ⟨⟨?_, ⟨(3, 6), rfl⟩⟩, ⟨3, hp⟩, ⟨?_, ⟨(5, -15), rfl⟩⟩, ⟨5, hq⟩, ?_, ?_, ?_⟩
  · apply Submodule.mem_sup.mpr
    refine ⟨sampleLeft 3, LinearMap.mem_range_self _ _, sampleRight 0,
      LinearMap.mem_range_self _ _, ?_⟩
    rw [map_zero, add_zero, hp]
  · apply Submodule.mem_sup.mpr
    refine ⟨sampleLeft 0, LinearMap.mem_range_self _ _, sampleRight 5,
      LinearMap.mem_range_self _ _, ?_⟩
    rw [map_zero, zero_add, hq]
  · rintro ⟨_, v, hv⟩
    have h := congrArg (fun w : Sample ↦ w.2.1) hv
    change (0 : ℚ) = 5 at h
    norm_num at h
  · rintro ⟨_, v, hv⟩
    have h := congrArg (fun w : Sample ↦ w.1.1) hv
    change (0 : ℚ) = 3 at h
    norm_num at h
  · change ((5 : ℚ), (3 : ℚ) * 5) ≠ (5, -15)
    intro h
    have htail := congrArg (fun w : Row ↦ w.2) h
    norm_num at htail

end HodgeLean.Foundations.Program
