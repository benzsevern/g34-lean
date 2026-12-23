module

public import HodgeLean.Foundations.Motives.CorrespondenceDimensionCycleVanishing
public import HodgeLean.Foundations.Motives.CorrespondenceDimensions
public import HodgeLean.Foundations.Motives.CorrespondenceIntersectionGrading
public import HodgeLean.Foundations.Motives.CorrespondencePushGrading
public import HodgeLean.Foundations.Motives.CorrespondenceFlatPrincipal

@[expose] public section

/-! # Integer degrees in the Chow correspondence calculus
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Flat inverse image sends the zero Chow class to zero.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem flat_zero {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] : flat X Y f 0 = 0 := by
  simpa only [map_zero, IntersectionProductTrans_flatPullback_zero] using
    flat_cycleQuotient f 0

/-- Proper pushforward sends the zero Chow class to zero.
Source: Fulton, Intersection Theory, second edition, §1.4. -/
theorem push_zero {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsProper f.left] : push X Y f 0 = 0 := by
  have hz : a1p_pushforward f.left (0 : AlgebraicCycle X.left ℚ) = 0 :=
    (cyclePushHom f.left).map_zero
  simpa only [map_zero, hz] using push_cycleQuotient f 0

/-- The Chow product vanishes when its first input is zero.
Source: Fulton, Intersection Theory, second edition, §8.3, bilinearity. -/
theorem chowMul_zero_left (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (b : a3i_ChowTotal X.left) : a3i_chowMul X.left 0 b = 0 := by
  have h := a3i_chowMul_add_left X 0 0 b
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- Every negative codimension piece of the total Chow quotient is zero.
Source: Fulton, Intersection Theory, second edition, §8.3. -/
theorem chowPiece_eq_bot_of_neg (X : Scheme) [IsLocallyNoetherian X]
    (p : ℤ) (hp : p < 0) : chowPiece X p = ⊥ := by
  simp only [chowPiece, show ¬ (0 : ℤ) ≤ p by omega, ↓reduceIte]

/-- Flat inverse image preserves every integer Chow piece.
Source: Fulton, Intersection Theory, second edition, §1.7 and §8.3. -/
theorem flat_mem_piece_int {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (p : ℤ) (a : a3i_ChowTotal Y.left)
    (ha : a ∈ chowPiece Y.left p) : flat X Y f a ∈ chowPiece X.left p := by
  by_cases hp : 0 ≤ p
  · lift p to ℕ using hp
    exact flat_mem_piece f p a ha
  · have hz : a = 0 := by
      rw [chowPiece_eq_bot_of_neg Y.left p (by omega)] at ha
      exact AddSubgroup.mem_bot.mp ha
    rw [hz, flat_zero f]
    exact zero_mem _

/-- Multiplication adds arbitrary integer Chow degrees.
Source: Fulton, Intersection Theory, second edition, §8.3. -/
theorem chowMul_mem_piece_int (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p q : ℤ) (a b : a3i_ChowTotal X.left)
    (ha : a ∈ chowPiece X.left p) (hb : b ∈ chowPiece X.left q) :
    a3i_chowMul X.left a b ∈ chowPiece X.left (p + q) := by
  by_cases hp : 0 ≤ p
  · by_cases hq : 0 ≤ q
    · lift p to ℕ using hp
      lift q to ℕ using hq
      simpa only [Nat.cast_add] using chowMul_mem_piece X p q a b ha hb
    · have hz : b = 0 := by
        rw [chowPiece_eq_bot_of_neg X.left q (by omega)] at hb
        exact AddSubgroup.mem_bot.mp hb
      rw [hz, a3i_chowMul_comm X a 0, chowMul_zero_left X a]
      exact zero_mem _
  · have hz : a = 0 := by
      rw [chowPiece_eq_bot_of_neg X.left p (by omega)] at ha
      exact AddSubgroup.mem_bot.mp ha
    rw [hz, chowMul_zero_left X b]
    exact zero_mem _

/-- Proper pushforward shifts every integer Chow piece by the ambient dimension difference.
Source: Fulton, Intersection Theory, second edition, §1.4 and §8.3. -/
theorem push_mem_piece_int {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (p q : ℤ) (hd : p + (nY : ℤ) = q + (nX : ℤ))
    (f : X ⟶ Y) [IsProper f.left] (a : a3i_ChowTotal X.left)
    (ha : a ∈ chowPiece X.left p) : push X Y f a ∈ chowPiece Y.left q := by
  classical
  by_cases hp : 0 ≤ p
  · lift p to ℕ using hp
    by_cases hpmax : p ≤ nX
    · by_cases hq : 0 ≤ q
      · lift q to ℕ using hq
        have hdN : p + nY = q + nX := by exact_mod_cast hd
        have hqmax : q ≤ nY := by omega
        exact push_mem_piece X Y nX nY p q hX hY hpmax hqmax hdN f a ha
      · have hdrop : nY < nX - p := by omega
        simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at ha
        obtain ⟨c, hc, rfl⟩ := AddSubgroup.mem_map.mp ha
        have hdim := a2_pushforward_mem_dimCycles f ℚ (nX - p) c
          (codimCycles_le_dimensionCycles X nX p hX hpmax hc)
        have hz := dimensionCycle_eq_zero_above_dimension Y nY (nX - p) hY hdrop
          (a1p_pushforward f.left c) hdim
        rw [push_cycleQuotient f c, hz, map_zero]
        exact zero_mem _
    · have hz := chowPiece_eq_zero_above_dimension X nX p hX (by omega) a ha
      rw [hz, push_zero f]
      exact zero_mem _
  · have hz : a = 0 := by
      rw [chowPiece_eq_bot_of_neg X.left p (by omega)] at ha
      exact AddSubgroup.mem_bot.mp ha
    rw [hz, push_zero f]
    exact zero_mem _

end HodgeLean.Foundations.Motives
