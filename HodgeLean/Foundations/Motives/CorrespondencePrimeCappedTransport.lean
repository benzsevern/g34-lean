module

public import HodgeLean.Foundations.Motives.CorrespondenceProperLocalCapDegree
public import HodgeLean.Foundations.Motives.CorrespondenceCycleHomologyTransport
public import HodgeLean.Foundations.Motives.CorrespondencePrimePushTraceTop
public import HodgeLean.Foundations.Motives.CorrespondencePrimeTraceIso
public import HodgeLean.Foundations.Motives.CorrespondencePrimeTraceConstant
public import HodgeLean.Foundations.Motives.CorrespondencePrimeTraceFiniteFlatZero
public import HodgeLean.Foundations.Motives.CorrespondenceFiniteFlatDimension
public import HodgeLean.Foundations.Motives.CorrespondenceClosedImagePrimeDegree
public import HodgeLean.Foundations.Motives.CorrespondenceClosedImagePrimeHomology
public import HodgeLean.Foundations.Motives.CorrespondenceLowerDimensionalFactor
public import HodgeLean.Foundations.Motives.CorrespondencePrimeTraceContracted
public import HodgeLean.Foundations.Motives.CorrespondencePrimeTraceProperDominantZero
public import HodgeLean.Foundations.Motives.CorrespondencePrimePushGeometry

@[expose] public section

/-! # Global transport of the actual capped prime class
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Classical
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Proper transport of the actual capped prime class has the original generic
residue-field degree, including the zero-degree branch.
Source: Fulton, Intersection Theory, second edition, §§1.4, 19.1. -/
theorem primeCappedClass_transport (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hp : p ≤ nX) (hq : q ≤ nY)
    (hd : p + nY = q + nX) (f : X ⟶ Y) [IsProper f.left]
    (z : X.left) (hz : Order.coheight z = p) :
    (a1p_degree f.left z : ℚ) •
        rationalCycleHomologyClass Y nY q (nY - q) hY (by omega)
          (Function.locallyFinsuppWithin.single (f.left z) (1 : ℚ)) =
      homologyMap ℚ (2 * (nY - q)) (TopCat.ofHom (Point.continuousMap f))
        (rationalCycleHomologyClass X nX p (nY - q) hX (by omega)
          (Function.locallyFinsuppWithin.single z (1 : ℚ))) := by
  by_cases hfac : ∃ (Z : Over (Spec ↧ℂ)) (_ : IsIntegral Z.left)
      (_ : Smooth Z.hom) (_ : IsProjective Z.hom) (t : X ⟶ Z) (s : Z ⟶ Y),
      QuasiCompact t.left ∧ QuasiCompact s.left ∧ f = t ≫ s ∧
        TopologicalSpace.dim Z.left < nX - p
  · obtain ⟨Z, hI, hS, hP, t, s, ht, hs, rfl, hsmall⟩ := hfac
    letI : IsIntegral Z.left := hI
    letI : Smooth Z.hom := hS
    letI : IsProjective Z.hom := hP
    letI : QuasiCompact t.left := ht
    letI : QuasiCompact s.left := hs
    exact (prime_pushforward_trace_iff_homology_degree X Y nX nY p q hX hY hp hq
      hd (t ≫ s) z hz).mp (fun b =>
        prime_pushforward_trace_through_lower_dimension t s nX nY p q hX hp hq hd
          hsmall z hz b)
  · by_cases he : p = 0 ∧ IsFinite f.left ∧ Flat f.left
    · rcases he with ⟨rfl, hfin, het⟩
      letI : IsFinite f.left := hfin
      letI : Flat f.left := het
      have hn : nX = nY := hX.symm.trans ((finite_flat_dimension_eq X Y f).trans hY)
      cases hn
      have hq0 : q = 0 := by omega
      subst q
      apply (prime_pushforward_trace_iff_homology_degree X Y nX nX 0 0 hX hY hp hq
        hd f z hz).mp
      intro b
      simpa only [Nat.sub_zero] using
        prime_pushforward_trace_finite_flat_zero X Y nX hX hY f z hz b
    · by_cases htop : p = nX
      · subst p
        have hqeq : q = nY := by omega
        subst q
        exact (prime_pushforward_trace_iff_homology_degree X Y nX nY nX nY hX hY hp hq
          hd f z hz).mp (fun b => prime_pushforward_trace_top X Y nX nY hX hY f z hz b)
      · by_cases hclosed : IsClosed ({f.left z} : Set Y.left)
        · have hlt : p < nX := by omega
          rw [prime_degree_eq_zero_of_closed_image X Y nX p hX hlt f z hz hclosed,
            Nat.cast_zero, zero_smul]
          symm
          exact primeCappedClass_pushforward_eq_zero_of_closed_image X Y nX p (nY - q)
            hX (by omega) (by omega) f z hz hclosed
        · by_cases hf : IsIso f
          · letI : IsIso f := hf
            letI : IsIso f.left := by
              change IsIso ((Over.forget (Spec ↧ℂ)).map f)
              infer_instance
            have hdim : TopologicalSpace.dim X.left = TopologicalSpace.dim Y.left := by
              unfold TopologicalSpace.dim
              rw [IsHomeomorph.topologicalKrullDim_eq f.left f.left.homeomorph.isHomeomorph]
            have hn : nX = nY := hX.symm.trans (hdim.trans hY)
            cases hn
            have hpq : p = q := by omega
            cases hpq
            exact (prime_pushforward_trace_iff_homology_degree X Y nX nX p p hX hY hp hq
              hd f z hz).mp (fun b => prime_pushforward_trace_iso f nX p hX hY hp z hz b)
          · by_cases hc : ∃ (t : X ⟶ ccm16_point) (s : ccm16_point ⟶ Y), f = t ≫ s
            · rcases hc with ⟨t, s, rfl⟩
              exact (prime_pushforward_trace_iff_homology_degree X Y nX nY p q hX hY hp hq
                hd (t ≫ s) z hz).mp (fun b =>
                  prime_pushforward_trace_through_point t s nX nY p q hX (by omega) hq hd z hz b)
            · by_cases hcontract : a1p_degree f.left z = 0
              · exact (prime_pushforward_trace_iff_homology_degree X Y nX nY p q hX hY hp hq
                  hd f z hz).mp (fun b =>
                    prime_pushforward_trace_contracted X Y nX nY p q hX hY hp hq hd
                      f z hz hcontract b)
              · by_cases hzdim : p = 0 ∧ nX = nY
                · obtain ⟨rfl, hn⟩ := hzdim
                  cases hn
                  have hq0 : q = 0 := by omega
                  subst q
                  have hheight : Order.coheight (f.left z) = 0 :=
                    prime_push_nonzero_degree_coheight X Y nX nX 0 0 hX hY hp hq hd f z hz hcontract
                  have hgen : f.left (genericPoint X.left) = genericPoint Y.left := by
                    have hxgen := eq_genericPoint_of_coheight_zero z hz
                    have hygen := eq_genericPoint_of_coheight_zero (f.left z) hheight
                    rw [← hxgen]
                    exact hygen
                  exact (prime_pushforward_trace_iff_homology_degree X Y nX nX 0 0 hX hY hp hq
                    hd f z hz).mp (fun b => by
                      simpa only [Nat.sub_zero] using
                        prime_pushforward_trace_proper_dominant_zero X Y nX hX hY f hgen z hz b)
                · apply (prime_pushforward_trace_iff_homology_degree
                    X Y nX nY p q hX hY hp hq hd f z hz).mp
                  intro b
                  rw [← integration_pairing f nX nY p q hY hq hd]
                  rw [proper_prime_gysin_degree X Y nX nY p q hX hY hp hq hd f z hz
                    hcontract, prime_pushforward_cycleClass_formula
                    X Y nX nY p q hX hY hp hq hd f z hz]
                  rw [dif_pos (prime_push_nonzero_degree_coheight
                    X Y nX nY p q hX hY hp hq hd f z hz hcontract)]


end HodgeLean.Foundations.Motives
