module

public import HodgeLean.Foundations.Motives.CorrespondencePrimePushTrace
public import HodgeLean.Foundations.Motives.CorrespondenceCycleLinear
public import HodgeLean.Foundations.Motives.CorrespondenceRepresentativeProofs
public import HodgeLean.Foundations.Motives.CorrespondenceDescent

@[expose] public section

/-! # Finite rational assembly of the prime proper trace comparison
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The coefficient-one prime trace comparison extends to every pure rational cycle. -/
theorem cycle_pushforward_trace (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hp : p ≤ nX) (hq : q ≤ nY)
    (hd : p + nY = q + nX) (f : X ⟶ Y) [IsProper f.left]
    (c : AlgebraicCycle X.left ℚ) (hc : c ∈ a3i_codimCycles X.left ℚ p)
    (b : HQ Y (2 * (nY - q))) :
    pairing Y nY q (nY - q) (by omega) (ccm3_cycleClass Y q (a1p_pushforward f.left c)) b =
      pairing X nX p (nY - q) (by omega) (ccm3_cycleClass X p c)
        (homPullback f (2 * (nY - q)) b) := by
  classical
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  let LY : HQ Y (2 * q) →ₗ[ℚ] ℚ :=
    (trace Y nY).comp (((cupProductOf Y).cup (by omega)).flip b)
  let LX : HQ X (2 * p) →ₗ[ℚ] ℚ :=
    (trace X nX).comp (((cupProductOf X).cup (by omega)).flip
      (homPullback f (2 * (nY - q)) b))
  let F := LY.toAddMonoidHom.comp ((cycleClassAddHom Y q).comp (a2_pushforwardHom f.left ℚ))
  let G := LX.toAddMonoidHom.comp (cycleClassAddHom X p)
  have hfin : (Function.support fun z : X.left =>
      (Function.locallyFinsuppWithin.single z (c z) : AlgebraicCycle X.left ℚ)).Finite :=
    c.finite_support.subset (fun z hz hcz => hz (by
      simp only [hcz, Function.locallyFinsuppWithin.single_zero]))
  have hfg (z : X.left) : F (Function.locallyFinsuppWithin.single z (c z)) =
      G (Function.locallyFinsuppWithin.single z (c z)) := by
    by_cases hcz : c z = 0
    · simp only [hcz, Function.locallyFinsuppWithin.single_zero, map_zero]
    have hz : Order.coheight z = p := hc z hcz
    change LY (ccm3_cycleClass Y q (a1p_pushforward f.left
      (Function.locallyFinsuppWithin.single z (c z)))) =
      LX (ccm3_cycleClass X p (Function.locallyFinsuppWithin.single z (c z)))
    rw [a3i_single_eq_smul z (c z), a3i_pushforward_smul]
    have hYscale : ccm3_cycleClass Y q (a3m_smul (c z)
        (a1p_pushforward f.left (Function.locallyFinsuppWithin.single z 1))) =
        c z • ccm3_cycleClass Y q
          (a1p_pushforward f.left (Function.locallyFinsuppWithin.single z 1)) :=
      (ccm6_cycleClass_linear_aux Y q (c z) _ 0).2
    have hXscale : ccm3_cycleClass X p
        (a3m_smul (c z) (Function.locallyFinsuppWithin.single z 1)) =
        c z • ccm3_cycleClass X p (Function.locallyFinsuppWithin.single z 1) :=
      (ccm6_cycleClass_linear_aux X p (c z) _ 0).2
    rw [hYscale, hXscale, map_smul, map_smul]
    apply congrArg (fun v : ℚ => c z • v)
    change pairing Y nY q (nY - q) (by omega) _ b =
      pairing X nX p (nY - q) (by omega) _ (homPullback f (2 * (nY - q)) b)
    rw [cycleClass_single X p z hz 1, one_smul]
    exact prime_pushforward_trace X Y nX nY p q hX hY hp hq hd f z hz b
  change F c = G c
  rw [a2g_eq_finsum_single c c.finite_support, map_finsum F hfin, map_finsum G hfin]
  exact finsum_congr hfg

/-- Trace adjunction identifies the realized proper image of every pure cycle. -/
theorem cycle_pushforward_gysin (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hp : p ≤ nX) (hq : q ≤ nY)
    (hd : p + nY = q + nX) (f : X ⟶ Y) [IsProper f.left]
    (c : AlgebraicCycle X.left ℚ) (hc : c ∈ a3i_codimCycles X.left ℚ p) :
    ccm3_cycleClass Y q (a1p_pushforward f.left c) =
      gysin f nX nY p q hq hd (ccm3_cycleClass X p c) := by
  apply integration_eq_of_pairing f nX nY p q hY hq hd
  intro b
  exact cycle_pushforward_trace X Y nX nY p q hX hY hp hq hd f c hc b

/-- The prime trace comparison passes to the original total Chow quotient. -/
theorem proper_realize_from_prime_trace (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hp : p ≤ nX) (hq : q ≤ nY)
    (hd : p + nY = q + nX) (f : X ⟶ Y) [IsProper f.left]
    (a : a3i_ChowTotal X.left) (ha : a ∈ chowPiece X.left (p : ℤ)) :
    realize Y q (push X Y f a) = gysin f nX nY p q hq hd (realize X p a) := by
  classical
  simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at ha
  obtain ⟨c, hc, rfl⟩ := AddSubgroup.mem_map.mp ha
  rw [push_cycleQuotient, realize_representative_aux, realize_representative_aux]
  exact cycle_pushforward_gysin X Y nX nY p q hX hY hp hq hd f c hc

end HodgeLean.Foundations.Motives
