module

public import HodgeLean.Foundations.Motives.CorrespondenceGraphIntersection

@[expose] public section

/-! # Local quotients along smooth embedded varieties
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- The local quotient along an embedded smooth integral variety is Cohen–Macaulay.
Source: Hartshorne, Algebraic Geometry, II.5 and II.8; Matsumura,
Commutative Ring Theory, Theorem 17.8. -/
theorem embedded_smooth_stalk_isCMQuotient (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (P : Scheme)
    (G : X.left ⟶ P) [IsClosedImmersion G] (x : X.left) :
    a3i_IsCMQuotient (a3i_stalkIdeal P (G x) (G (genericPoint X.left))) := by
  have hker : RingHom.ker (G.stalkMap x).hom =
      a3i_stalkIdeal P (G x) (G (genericPoint X.left)) := by
    have h := a3y_comap_stalkIdeal G
      ((genericPoint_spec X.left).specializes (Set.mem_univ x))
    rw [a3c_stalkIdeal_genericPoint] at h
    exact h
  let e := (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (G.stalkMap_surjective x))
  letI : IsRegularLocalRing (X.left.presheaf.stalk x) := a3c_isRegularLocalRing_stalk X x
  letI : IsRegularLocalRing
      (P.presheaf.stalk (G x) ⧸ a3i_stalkIdeal P (G x) (G (genericPoint X.left))) :=
    IsRegularLocalRing.of_ringEquiv e.symm
  exact a3c_isCMQuotient_of_isRegularLocalRing _

end HodgeLean.Foundations.Motives
