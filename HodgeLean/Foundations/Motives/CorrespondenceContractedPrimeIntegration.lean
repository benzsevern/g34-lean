module

public import HodgeLean.Foundations.Motives.CorrespondencePrimeIntegrationGraphFactor
public import HodgeLean.Foundations.Motives.CorrespondenceProjectionSchemeSupportVanishing
public import HodgeLean.Foundations.Motives.CorrespondenceContractedPrimeCodimension
public import HodgeLean.Foundations.Motives.CorrespondencePrimeSupportMap
public import HodgeLean.Foundations.Motives.CorrespondencePrimeDeRhamComparison
public import HodgeLean.Foundations.Motives.CorrespondenceSingularCupComparisonInverse

@[expose] public section

/-! # Original adjoint integration annihilates every contracted prime class
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.RealDefs HodgeLean.Adapters
open AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Zero original generic residue degree annihilates actual prime integration,
including every singular positive-dimensional reduced image.
Source: Fulton, Intersection Theory, §§1.4 and 19.1. -/
theorem contracted_prime_integration_eq_zero (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (hp : p ≤ nX) (hq : q ≤ nY) (hd : p + nY = q + nX)
    (f : X ⟶ Y) (z : X.left) (hz : Order.coheight z = p)
    (hdeg : a1p_degree f.left z = 0) :
    gysin f nX nY p q hq hd (cycleComponentSheafClass X z hz) = 0 := by
  let P := gagam_product X Y
  let G := a2_graph f
  let S : P ⟶ Y := CartesianMonoidalCategory.snd X Y
  let w := G.left z
  let γ : AlgebraicCycle Y.left ℚ := Function.locallyFinsuppWithin.single (f.left z) 1
  let k := (Order.coheight (f.left z)).toNat
  have hkheight : Order.coheight (f.left z) = (k : ℕ∞) :=
    (ENat.coe_toNat (a3m_coheight_ne_top Y.left (f.left z))).symm
  have hqk : q < k := by
    have h := contracted_prime_image_coheight_gt X Y nX nY p q hX hY hp hd f z hz hdeg
    rw [hkheight] at h
    exact_mod_cast h
  have hk : ∀ ξ ∈ γ.support, (k : ℕ∞) ≤ Order.coheight ξ := by
    intro ξ hξ
    have heq : ξ = f.left z := by
      by_contra hne
      exact hξ (by simp only [γ, Function.locallyFinsuppWithin.single_apply, hne, ite_false])
    subst ξ
    rw [hkheight]
  have hw : Order.coheight w = p + nY := by
    simpa only [w, G, hz, Nat.cast_add] using graph_coheight_apply X Y nX nY hX hY f z
  obtain ⟨β, hβ, hD⟩ := normalized_prime_deRham_representative P (p + nY) w hw
  have hb := normalized_prime_absolute_field_comparison P (p + nY) w hw β hβ
  let c := ccm3_cycleClass P (p + nY) (Function.locallyFinsuppWithin.single w (1 : ℚ))
  have hc : c = cycleComponentSheafClass P w hw :=
    (cycleClass_single P (p + nY) w hw 1).trans (one_smul _ _)
  have hβabs : relativeCohomologyToAbsolute ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint P))
        (a3b4_cycleSupport P.hom (Function.locallyFinsuppWithin.single w (1 : ℚ)))ᶜ)
        (2 * (p + nY)) β = cupComparison P (2 * (p + nY)) c := by
    let (U : Opens (ComplexPoint P)) : ParacompactSpace U := openParacompactSpace P U
    rw [hc]
    apply (spec_singularToFieldCohomology_bijective ℚ P (2 * (p + nY))).injective
    rw [singularToFieldCohomology_cupComparison]
    exact hb
  have hGS : G ≫ S = f := CartesianMonoidalCategory.lift_snd _ _
  have hpoint : S.left w = f.left z := congrArg (fun t : X ⟶ Y => t.left z) hGS
  have hsupport : ∀ a ∈ a3b4_cycleSupport P.hom
      (Function.locallyFinsuppWithin.single w (1 : ℚ)),
      Point.map S a ∈ a3b4_cycleSupport Y.hom γ := by
    simpa only [γ, hpoint] using prime_cycle_support_maps_into_image P Y S w
  have hzero := projection_integration_eq_zero_of_supported_scheme_class X Y
    nX nY q (p + nY) k hX hY hq (by omega) γ hk hqk
    (a3b4_cycleSupport P.hom (Function.locallyFinsuppWithin.single w (1 : ℚ)))
    hsupport c β hβabs
  rw [prime_integration_factors_through_graph X Y nX nY p q hX hY hp hq hd f z hz]
  exact hzero

end HodgeLean.Foundations.Motives
