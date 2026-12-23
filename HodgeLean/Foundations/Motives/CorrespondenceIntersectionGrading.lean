module

public import HodgeLean.Foundations.Motives.CorrespondenceDefs

@[expose] public section

/-! # The Chow product respects codimension
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

theorem chowMul_mem_piece (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (p q : ℕ)
    (a b : a3i_ChowTotal X.left)
    (ha : a ∈ chowPiece X.left (p : ℤ)) (hb : b ∈ chowPiece X.left (q : ℤ)) :
    a3i_chowMul X.left a b ∈ chowPiece X.left ((p + q : ℕ) : ℤ) := by
  classical
  simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at ha hb ⊢
  obtain ⟨α, hα, rfl⟩ := AddSubgroup.mem_map.mp ha
  obtain ⟨β, hβ, rfl⟩ := AddSubgroup.mem_map.mp hb
  obtain ⟨α', hα', hr, hmeet⟩ := a3i_moving X p α β hα
  have heq : cycleQuotient X.left α' = cycleQuotient X.left α :=
    QuotientAddGroup.eq_iff_sub_mem.mpr hr
  rw [← heq]
  change a3i_chowMul X.left (QuotientAddGroup.mk α') (QuotientAddGroup.mk β) ∈ _
  rw [a3i_chowMul_mk X α' β hmeet]
  exact AddSubgroup.mem_map.mpr ⟨a3i_intersect X.left α' β,
    a3i_intersect_mem_codimCycles X.left p q α' β hα' hβ hmeet, rfl⟩

end HodgeLean.Foundations.Motives
