module

public import HodgeLean.Foundations.Motives.CorrespondenceComponentBaseChange
public import HodgeLean.Foundations.Motives.CorrespondencePushGrading
public import HodgeLean.Foundations.Motives.CorrespondenceFlatGrading
public import HodgeLean.Foundations.Motives.CorrespondenceFlatStalks

@[expose] public section

/-! # Flat base change on graded rational cycles
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false in
/-- Proper and flat base change commute on a prime cycle with positive pushforward degree.
Source: Fulton, Intersection Theory, second edition, Proposition 1.7. -/
theorem positive_degree_flat_base_change_prime
    {X Y X' Y' : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom]
    [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom]
    (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    [IsProper f.left] [IsProper f'.left] [Flat g.left]
    (hs : IsPullback g'.left f'.left f.left g.left) (z : X.left)
    (hd : 0 < a1p_degree f.left z) :
    ccm3_flatPullback g.left
        (a1p_pushforward f.left (by classical exact Function.locallyFinsuppWithin.single z (1 : ℚ))) =
      a1p_pushforward f'.left
        (ccm3_flatPullback g'.left (by classical exact Function.locallyFinsuppWithin.single z (1 : ℚ))) := by
  classical
  obtain ⟨h, hcomm⟩ := a2r_exists_restrict f z
  have hdim : Order.height (genericPoint (a2r_component Y (f.left z)).left) =
      Order.height (genericPoint (a2r_component X z).left) := by
    change Order.height (genericPoint (cycleComponent Y.left (f.left z))) =
      Order.height (genericPoint (cycleComponent X.left z))
    rw [a2r_height_cycleComponent_genericPoint, a2r_height_cycleComponent_genericPoint]
    exact (a1p_degree_pos_iff f z).mp hd
  have hh := generically_finite_flat_base_change_subscheme f g g' f' hs
    (ccm3_primeIdeal X.left z) (ccm3_primeIdeal Y.left (f.left z)) h.left hcomm
    (component_map_genericPoint f.left z h.left hcomm) (generic_fibre_finite h hdim)
  simpa only [a2g_fundCycle_of_isIntegral, a2g_primeIdeal_genericPoint] using hh

/-- Proper pushforward sends a pure codimension cycle to the codimension specified by the dimension equation.
Source: Fulton, Intersection Theory, second edition, §1.4. -/
theorem proper_pushforward_mem_codimCycles {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (nX nY p q : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (hp : p ≤ nX) (hq : q ≤ nY) (hd : p + nY = q + nX)
    (f : X ⟶ Y) [IsProper f.left] (c : AlgebraicCycle X.left ℚ)
    (hc : c ∈ a3i_codimCycles X.left ℚ p) :
    a1p_pushforward f.left c ∈ a3i_codimCycles Y.left ℚ q := by
  apply dimensionCycles_le_codimCycles Y nY q hY hq
  have h := a2_pushforward_mem_dimCycles f ℚ (nX - p) c
    (codimCycles_le_dimensionCycles X nX p hX hp hc)
  have he : nX - p = nY - q := by omega
  rwa [he] at h

/-- A zero-degree prime image has codimension strictly above the pushforward index fixed by the ambient dimension equation.
Source: Fulton, Intersection Theory, second edition, §1.4; dimension equals transcendence degree. -/
theorem zero_degree_image_coheight_gt {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (nX nY p q : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (hd : p + nY = q + nX) (f : X ⟶ Y) (z : X.left)
    (hz : Order.coheight z = p) (hdeg : a1p_degree f.left z = 0) :
    (q : ℕ∞) < Order.coheight (f.left z) := by
  haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  obtain ⟨_, a, ha, _⟩ := a1d_height_eq_trdeg z
  obtain ⟨_, b, hb, _⟩ := a1d_height_eq_trdeg (f.left z)
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (a3c_coheight_ne_top Y.left (f.left z))
  have hsX := height_add_coheight_eq_dimension X z
  have hsY := height_add_coheight_eq_dimension Y (f.left z)
  rw [ha, hz, hX] at hsX
  rw [hb, ← hr, hY] at hsY
  have heX : a + p = nX := by exact_mod_cast hsX
  have heY : b + r = nY := by exact_mod_cast hsY
  have hle := height_image_le f z
  rw [ha, hb] at hle
  have hba : b ≤ a := by exact_mod_cast hle
  have hne : b ≠ a := by
    intro he
    have hheight : Order.height (f.left z) = Order.height z := by rw [ha, hb, he]
    have hp := (a1p_degree_pos_iff f z).mpr hheight
    rw [hdeg] at hp
    exact Nat.lt_irrefl 0 hp
  have hqr : q < r := by omega
  rw [← hr]
  exact_mod_cast hqr

/-- Under the two ambient grading equations, the flat inverse image of a zero-degree prime has zero proper pushforward.
Source: Fulton, Intersection Theory, second edition, Proposition 1.7, the dimension-drop case. -/
theorem zero_degree_pushforward_flatPullbackPrime
    {X Y X' Y' : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral X'.left] [Smooth X'.hom] [IsProjective X'.hom]
    [IsIntegral Y'.left] [Smooth Y'.hom] [IsProjective Y'.hom]
    (nX nY nX' nY' p q : ℕ)
    (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (hX' : dim X'.left = nX') (hY' : dim Y'.left = nY')
    (hp' : p ≤ nX') (hq' : q ≤ nY')
    (hd : p + nY = q + nX) (hd' : p + nY' = q + nX')
    (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    [IsProper f'.left] [Flat g.left]
    (hs : IsPullback g'.left f'.left f.left g.left)
    (z : X.left) (hz : Order.coheight z = p) (hdeg : a1p_degree f.left z = 0) :
    a1p_pushforward f'.left (ccm3_flatPullbackPrime g'.left z) = 0 := by
  haveI : Flat g'.left := MorphismProperty.of_isPullback hs.flip (inferInstance : Flat g.left)
  haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  haveI : IsLocallyNoetherian Y'.left := LocallyOfFiniteType.isLocallyNoetherian Y'.hom
  let c := ccm3_flatPullbackPrime g'.left z
  have hc : c ∈ a3i_codimCycles X'.left ℚ p := by
    intro x' hx'
    exact ccm3_flatPullbackPrime_codimension g' p z hz x' hx'
  have hpush := proper_pushforward_mem_codimCycles nX' nY' p q hX' hY' hp' hq' hd' f' c hc
  ext y'
  change a1p_pushforward f'.left c y' = 0
  by_contra hn
  obtain ⟨x', hfx, hcx⟩ := a2r_exists_of_pushforward_ne_zero f'.left c y' hn
  have hsource := IntersectionProductScaf_flatPullbackPrime_image g' z x' hcx
  have hpoint := congrArg (fun k => k x') hs.w
  change f.left (g'.left x') = g.left (f'.left x') at hpoint
  rw [hsource, hfx] at hpoint
  have hle := flat_coheight_image_le g.left y'
  rw [← hpoint, hpush y' hn] at hle
  exact (not_lt_of_ge hle) (zero_degree_image_coheight_gt nX nY p q hX hY hd f z hz hdeg)

/-- Proper and flat base change commute on every pure codimension cycle with the prescribed ambient gradings.
Source: Fulton, Intersection Theory, second edition, Proposition 1.7. -/
theorem graded_flat_base_change_cycles
    {X Y X' Y' : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral X'.left] [Smooth X'.hom] [IsProjective X'.hom]
    [IsIntegral Y'.left] [Smooth Y'.hom] [IsProjective Y'.hom]
    (nX nY nX' nY' p q : ℕ)
    (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (hX' : dim X'.left = nX') (hY' : dim Y'.left = nY')
    (hp' : p ≤ nX') (hq' : q ≤ nY')
    (hd : p + nY = q + nX) (hd' : p + nY' = q + nX')
    (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    [IsProper f.left] [IsProper f'.left] [Flat g.left]
    (hs : IsPullback g'.left f'.left f.left g.left)
    (a : AlgebraicCycle X.left ℚ) (ha : a ∈ a3i_codimCycles X.left ℚ p) :
    ccm3_flatPullback g.left (a1p_pushforward f.left a) =
      a1p_pushforward f'.left (ccm3_flatPullback g'.left a) := by
  classical
  haveI : Flat g'.left := MorphismProperty.of_isPullback hs.flip (inferInstance : Flat g.left)
  let L := (IntersectionProductTrans_flatPullbackHom g).comp (cyclePushHom f.left)
  let R := (cyclePushHom f'.left).comp (IntersectionProductTrans_flatPullbackHom g')
  have hpoint (z : X.left) (hz : Order.coheight z = p) :
      L (Function.locallyFinsuppWithin.single z (1 : ℚ)) =
        R (Function.locallyFinsuppWithin.single z (1 : ℚ)) := by
    change ccm3_flatPullback g.left
        (a1p_pushforward f.left (Function.locallyFinsuppWithin.single z (1 : ℚ))) =
      a1p_pushforward f'.left
        (ccm3_flatPullback g'.left (Function.locallyFinsuppWithin.single z (1 : ℚ)))
    by_cases hdeg : a1p_degree f.left z = 0
    · rw [a1p_pushforward_single, hdeg, Nat.cast_zero, mul_zero,
        Function.locallyFinsuppWithin.single_zero, IntersectionProductTrans_flatPullback_zero g,
        IntersectionProductScaf_flatPullback_single]
      exact (zero_degree_pushforward_flatPullbackPrime nX nY nX' nY' p q hX hY hX' hY'
        hp' hq' hd hd' f g g' f' hs z hz hdeg).symm
    · exact positive_degree_flat_base_change_prime f g g' f' hs z (Nat.pos_of_ne_zero hdeg)
  let s := a.finite_support.toFinset
  have hsupp : ∀ z ∉ s, a z = 0 := by
    intro z hz
    by_contra hn
    exact hz (a.finite_support.mem_toFinset.mpr hn)
  have hdcyc := a3m_eq_sum_single a s hsupp
  have hl : L a = ∑ z ∈ s, L (a3m_smul (a z) (Function.locallyFinsuppWithin.single z 1)) :=
    (congrArg L hdcyc).trans (map_sum L _ _)
  have hr : R a = ∑ z ∈ s, R (a3m_smul (a z) (Function.locallyFinsuppWithin.single z 1)) :=
    (congrArg R hdcyc).trans (map_sum R _ _)
  change L a = R a
  rw [hl, hr]
  apply Finset.sum_congr rfl
  intro z hz
  change ccm3_flatPullback g.left
      (a1p_pushforward f.left (a3m_smul (a z) (Function.locallyFinsuppWithin.single z 1))) =
    a1p_pushforward f'.left
      (ccm3_flatPullback g'.left (a3m_smul (a z) (Function.locallyFinsuppWithin.single z 1)))
  rw [a3i_pushforward_smul, IntersectionProductTrans_flatPullback_smul,
    IntersectionProductTrans_flatPullback_smul, a3i_pushforward_smul]
  exact congrArg (a3m_smul (a z))
    (hpoint z (ha z (a.finite_support.mem_toFinset.mp hz)))

end HodgeLean.Foundations.Motives
