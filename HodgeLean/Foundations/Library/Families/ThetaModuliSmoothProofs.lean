module

public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformLineLift
import HodgeLean.Foundations.Library.Families.AbelianDeformResiduePoint
import HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized
import HodgeLean.Foundations.Library.Families.AbelianDeformZeroRing
import HodgeLean.Foundations.Library.Families.FLTAbelianSchemeAdapter
import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothPolarisedLift
import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothVeryAmpleSteps
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerRank

/-! # G34 HMOD.4, S1: proofs

Bodies of the statements in `ThetaModuliSmooth.lean`: the polarised abelian scheme from an abelian lift
(S1-D2p), and the abelian scheme and line bundle lifts (S1-A1, S1-A2, together the C-chain output at `O = ℤ`). Their
statements are the targets of `ThetaModuliSmoothDefs`, unchanged.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

/-- S1-C4b, the very-ampleness input to the polarised lift.
Source: Grothendieck, EGA IV₃ (1966), §8.11, 8.11.5 (citation not checked against the text). -/
theorem closedImmersionBySections_of_small_lift_aux : closedImmersionBySections_of_small_lift_target := by
  -- The composition of `closedImmersionBySections_of_small_lift_target_of_steps`
  -- (`ThetaModuliSmoothVeryAmpleStepsOpenChecks.lean`), with the same body.
  intro g d n T' _ _ _ I hI X Z hZ polY hpolY he hH
  obtain ⟨e⟩ := he
  obtain ⟨N, 𝔓, h𝔓⟩ := X.pol_veryAmple
  choose σ hσ using fun i ↦
    ThetaModuliSmoothVeryAmple.sections_restrict_surjective_of_HSucc_subsingleton
      I hI X Z hZ polY hpolY e hH (𝔓.σ i)
  obtain ⟨𝔓', -, h𝔓'⟩ :=
    ThetaModuliSmoothVeryAmple.closedImmersionBySections_of_lifted_sections
      I hI X Z hZ polY hpolY e 𝔓 h𝔓 σ hσ
  exact ⟨N, 𝔓', h𝔓'⟩

/-- Proof of `polarisedAbelianScheme_lift_of_abelian_lift`. Source: Lan, *Arithmetic compactifications of
PEL-type Shimura varieties* (2021), Lemma 2.2.2.1, Cor. 2.2.2.2 and Prop. 2.2.2.5 (citation not checked against
the text); Sernesi, *Deformations of Algebraic Schemes* (2006), Thm. 4.2.5 (citation not checked against the
text). -/
theorem polarisedAbelianScheme_lift_of_abelian_lift_aux : polarisedAbelianScheme_lift_of_abelian_lift_target := by
  exact polarisedAbelianScheme_lift_of_abelian_lift_of_C4b closedImmersionBySections_of_small_lift_aux

/-- Proof of `abelianScheme_smallLift`. Source: Lan, *Arithmetic compactifications of PEL-type Shimura
varieties* (2021), Prop. 2.2.4.1 (checked against source), rows W4-C1c to W4-C2c. -/
theorem abelianScheme_smallLift_aux (g d n : ℕ) : abelianScheme_smallLift_target g d n := by
  intro T' T _ _ _ _ _ _ π hπ hres hsmall X
  by_cases hT : Nontrivial T
  · letI : Nontrivial T := hT
    obtain ⟨ρ, hρ⟩ := AbelianDeformResiduePoint.exists_residuePoint_of_small π hπ hres
    have hsmall' : RingHom.ker (π : T' →+* T) * RingHom.ker (ρ.comp π : T' →+* ℂ) = ⊥ := by
      rw [AlgHom.comp_toRingHom, hρ]
      exact hsmall
    letI := X.L.grpObjOverMk
    letI : IsCommMonObj (Over.mk X.f) := X.L.isCommMonObj_grpObjOverMk X.comm
    letI : Smooth (Over.mk X.f).hom := X.bundle.smooth
    letI : IsProper (Over.mk X.f).hom := X.bundle.proper
    letI : GeometricallyIntegral (Over.mk X.f).hom := X.bundle.geometricallyIntegral_of_ring
    obtain ⟨L, hp⟩ :=
      AbelianDeformUnpolarized.exists_smooth_proper_lift_of_abelianScheme π ρ hπ hsmall' (Over.mk X.f)
    exact ⟨L.Y, L.g, L.reduction, L.pullback, L.smooth, hp⟩
  · letI : Subsingleton T := not_nontrivial_iff_subsingleton.mp hT
    obtain ⟨hpb, hsm, hpr, -⟩ := AbelianDeformZeroRing.zeroRing_smallLift (π : T' →+* T) X.f
    exact ⟨Spec (CommRingCat.of T'), 𝟙 _, X.f ≫ Spec.map (CommRingCat.ofHom (π : T' →+* T)),
      hpb, hsm, hpr⟩

#print axioms abelianScheme_smallLift_aux

/-- Proof of `lineBundle_smallLift`. Source: Lan, *Arithmetic compactifications of PEL-type Shimura varieties*
(2021), Prop. 2.2.4.4 and Cor. 2.2.4.5 (checked against source), rows W4-C3a to W4-C3e. -/
theorem lineBundle_smallLift_aux (g d n : ℕ) : lineBundle_smallLift_target g d n := by
  intro T' T _ _ _ _ _ _ π hπ hres hsmall X _
  by_cases hT : Nontrivial T
  · have : Nontrivial T := hT
    obtain ⟨A, hproper, L', hL', hiso⟩ :=
      AbelianDeformLine.exists_line_lift_of_smallExtension π hπ hres hsmall X.f X.L X.comm X.bundle
        X.pol X.pol_isInvertible
        (WeilModuliSmallLiftStabilizerRank.isAmpleBySections_of_closedImmersionBySections
          X.pol_veryAmple)
    exact ⟨A.Y, A.g, A.reduction, A.pullback, A.smooth, hproper, L', hL', hiso⟩
  · have : Subsingleton T := not_nontrivial_iff_subsingleton.mp hT
    obtain ⟨hpb, hsm, hpr, hline⟩ := AbelianDeformZeroRing.zeroRing_smallLift (π : T' →+* T) X.f
    obtain ⟨N, hN, hiso⟩ := hline X.pol
    exact ⟨Spec (CommRingCat.of T'), 𝟙 _, X.f ≫ Spec.map (CommRingCat.ofHom (π : T' →+* T)),
      hpb, hsm, hpr, N, hN, hiso⟩

#print axioms lineBundle_smallLift_aux

#print axioms closedImmersionBySections_of_small_lift_aux
#print axioms polarisedAbelianScheme_lift_of_abelian_lift_aux

end HodgeLean.Foundations.Library.Families.ThetaModuliSmooth
