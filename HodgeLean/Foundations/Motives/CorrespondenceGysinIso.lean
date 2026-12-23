module

public import HodgeLean.Foundations.Motives.CorrespondenceTraceIso
public import HodgeLean.Foundations.Motives.CorrespondencePerfectPairingProof
public import HodgeLean.Adapters.AbelianHomPullbackDegrees

@[expose] public section

/-! # The actual adjoint integration map of an isomorphism
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The retained Gysin map of an isomorphism is the actual inverse pullback.
Source: Fulton, Intersection Theory, §19.1; Hatcher, Algebraic Topology, §3.3. -/
theorem gysin_iso_eq_inverse_pullback {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [IsIso f] (n p : ℕ)
    (hX : TopologicalSpace.dim X.left = n) (hY : TopologicalSpace.dim Y.left = n)
    (hp : p ≤ n) (a : HQ X (2 * p)) :
    gysin f n n p p hp (by omega) a = homPullback (inv f) (2 * p) a := by
  let s := homPullback (inv f) (2 * p) a
  have hcomp : homPullback f (2 * p) s = a := by
    change homPullback f (2 * p) (homPullback (inv f) (2 * p) a) = a
    rw [← LinearMap.comp_apply, ← spec_homPullback_comp, IsIso.hom_inv_id,
      spec_homPullback_id, LinearMap.id_apply]
  have hs : ∀ b : HQ Y (2 * (n - p)),
      pairing Y n p (n - p) (by omega) s b =
        pairing X n p (n - p) (by omega) a (homPullback f (2 * (n - p)) b) := by
    intro b
    unfold pairing
    rw [← trace_homPullback_iso f n hX hY, spec_homPullback_cup, hcomp]
  let l : HQ Y (2 * (n - p)) →ₗ[ℚ] ℚ := (trace X n).comp
    (((cupProductOf X).cup (by omega) a).comp (homPullback f (2 * (n - p))))
  have hg : ∀ b : HQ Y (2 * (n - p)),
      pairing Y n p (n - p) (by omega) (gysin f n n p p hp (by omega) a) b = l b :=
    Classical.epsilon_spec (show ∃ s' : HQ Y (2 * p),
      ∀ b : HQ Y (2 * (n - p)), pairing Y n p (n - p) (by omega) s' b = l b from ⟨s, hs⟩)
  exact (perfect_pairing_projective Y n p (n - p) hY (by omega) l).unique hg hs

#print axioms gysin_iso_eq_inverse_pullback
end HodgeLean.Foundations.Motives
