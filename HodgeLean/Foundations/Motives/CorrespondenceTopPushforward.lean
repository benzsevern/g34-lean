module

public import HodgeLean.Foundations.Motives.CorrespondenceGradedBaseChange
public import HodgeLean.Foundations.Motives.CorrespondenceTopCycles
public import HodgeLean.Foundations.Motives.CorrespondencePairingEndpoints
public import HodgeLean.Adapters.AbelianHomPullback

@[expose] public section

/-! # Proper pushforward in top degree
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Algebraic degree is unchanged by proper pushforward over the complex base.
Source: Fulton, Intersection Theory, second edition, §1.4. -/
theorem degree_pushforward {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsProper f.left] (c : AlgebraicCycle X.left ℚ) :
    AlgebraicCycle.degree Y.hom (a1p_pushforward f.left c) =
      AlgebraicCycle.degree X.hom c := by
  classical
  let z : Spec ↧ℂ := genericPoint (Spec ↧ℂ)
  rw [a2r_degree_eq_pushforward Y.hom _ z, a2r_degree_eq_pushforward X.hom _ z,
    ← a1p_pushforward_comp]
  exact congrArg (fun d : AlgebraicCycle (Spec ↧ℂ) ℚ => d z)
    (a2r_pushforward_congr (Over.w f) c)

/-- The top-degree adjoint equation has solutions, and each solution has the source trace.
Source: Hatcher, Algebraic Topology, §3.3, Poincaré duality. -/
theorem top_adjoint_exists_trace {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY k : ℕ) (hk : k = 0) (hdX : nX + k = nX) (hdY : nY + k = nY)
    (hY : dim Y.left = nY) (f : X ⟶ Y) (a : HQ X (2 * nX)) :
    (∃ b : HQ Y (2 * nY), ∀ c : HQ Y (2 * k),
      pairing Y nY nY k hdY b c =
        pairing X nX nX k hdX a (homPullback f (2 * k) c)) ∧
    ∀ b : HQ Y (2 * nY),
      (∀ c : HQ Y (2 * k), pairing Y nY nY k hdY b c =
        pairing X nX nX k hdX a (homPullback f (2 * k) c)) →
      trace Y nY b = trace X nX a := by
  subst k
  let l : HQ Y 0 →ₗ[ℚ] ℚ := (trace X nX).comp
    (((cupProductOf X).cup (Nat.add_zero (2 * nX)) a).comp (homPullback f 0))
  constructor
  · simpa only [Nat.mul_zero, pairing, l, LinearMap.comp_apply] using
      (perfect_pairing_right_zero Y nY hY l).exists
  · intro b hb
    have hb0 : ∀ c : HQ Y 0, pairing Y nY nY 0 hdY b c =
        pairing X nX nX 0 hdX a (homPullback f 0 c) := by
      simpa only [Nat.mul_zero] using hb
    have ht := hb0 (cupUnit Y)
    change trace Y nY (((cupProductOf Y).cup (Nat.add_zero (2 * nY))) b (cupUnit Y)) =
      trace X nX (((cupProductOf X).cup (Nat.add_zero (2 * nX))) a
        (homPullback f 0 (cupUnit Y))) at ht
    have huY : ((cupProductOf Y).cup (Nat.add_zero (2 * nY))) b (cupUnit Y) = b :=
      (cupProductOf Y).cup_one b
    have huX : ((cupProductOf X).cup (Nat.add_zero (2 * nX))) a (cupUnit X) = a :=
      (cupProductOf X).cup_one a
    rw [huY, spec_homPullback_unit, huX] at ht
    exact ht

/-- Integration in top degree preserves the normalized trace.
Source: Fulton, Intersection Theory, second edition, §19.1. -/
theorem trace_gysin_top {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hY : dim Y.left = nY) (f : X ⟶ Y)
    (a : HQ X (2 * nX)) :
    trace Y nY (gysin f nX nY nX nY le_rfl (by omega) a) = trace X nX a := by
  have h := top_adjoint_exists_trace nX nY (nY - nY) (Nat.sub_self nY)
    (by omega) (by omega) hY f a
  exact h.2 _ (Classical.epsilon_spec h.1)

/-- Proper pushforward realizes as adjoint integration on zero-cycles.
Source: Fulton, Intersection Theory, second edition, §§1.4, 19.1. -/
theorem proper_realize_top {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (f : X ⟶ Y) [IsProper f.left] (a : a3i_ChowTotal X.left)
    (ha : a ∈ chowPiece X.left (nX : ℤ)) :
    realize Y nY (push X Y f a) =
      gysin f nX nY nX nY le_rfl (by omega) (realize X nX a) := by
  classical
  simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at ha
  obtain ⟨c, hc, rfl⟩ := AddSubgroup.mem_map.mp ha
  rw [push_cycleQuotient f c, realize_representative_top Y nY hY,
    realize_representative_top X nX hX]
  apply trace_injective Y nY hY
  rw [trace_gysin_top nX nY hY f,
    trace_cycleClass_eq_degree X nX hX c hc,
    trace_cycleClass_eq_degree Y nY hY _
      (proper_pushforward_mem_codimCycles nX nY nX nY hX hY le_rfl le_rfl
        (by omega) f c hc)]
  exact degree_pushforward f c

end HodgeLean.Foundations.Motives
