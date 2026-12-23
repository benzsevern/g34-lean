module

public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyTransitions
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamily
public import HodgeLean.Foundations.Library.Families.RelativeAmpleCocycle
public import HodgeLean.Foundations.Library.Families.RelativeAmpleCocycleTools

@[expose] public section

/-! # Statement: an ample cocycle on the glued scheme (HM-A2P-pol, step E2′)

Body of step E2′ (`SatisfyingGluedFamilyAmpleCocycle.lean`), from which the body of step E2
(`exists_isImmersion_glued_of_locIsoOnBase_aux`) is built with FLT's quasi-projectivity criterion
`Scheme.exists_isImmersion_proj_of_affineCover_cocycle_basicOpen_eq_of_locallyOfFiniteType`. The body assembles
an ample cocycle on `M` (`RelativeAmpleCocycle.exists_affineCover_cocycle_of_isImmersion_proj`), relative very
ampleness of `𝓛` over each affine open of `M` (`RelativeAmpleCocycle.closedImmersionBySections_of_locIsoOnBase`),
the ample twist (`RelativeAmpleCocycle.exists_isFrameOn_affineCover_of_closedImmersionBySections`) and
the cocycle identity of its frames (`RelativeAmpleCocycle.affineCover_cocycle_of_isFrameOn`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open HodgeLean.Foundations.Library.Hilbert

namespace HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

/-- Proof of `SatisfyingUniversalFamily.exists_affineCover_cocycle_glued_of_locIsoOnBase`, with body from
the steps of `RelativeAmpleCocycle.lean` and the tools of `RelativeAmpleCocycleTools.lean`.
Source: EGA II (1961), Cor. 4.6.13(ii) (a relatively ample sheaf twisted by a power of an ample sheaf of a
quasi-compact base is ample) and Thm. 4.5.2 (an ample sheaf has sections whose non-vanishing loci are affine and cover;
citation not checked against the text); FLT port of anthropics/fermats-last-theorem at 6e837e75,
`Scheme.exists_isImmersion_proj_of_affineCover_cocycle_basicOpen_eq_of_locallyOfFiniteType` (the cocycle form of
quasi-projectivity; checked against source). -/
theorem exists_affineCover_cocycle_glued_of_locIsoOnBase_aux {g d n : ℕ} (hn : 3 ≤ n)
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hn' : IsUnit ((n : ℕ) : ℂ)) {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    {K : ℕ} (ι : M ⟶ (degreeProjectiveSpace K).left) (hι : IsImmersion ι)
    (hιπ : ι ≫ (degreeProjectiveSpace K).hom = πM)
    (𝓛 : (gluingData hn hQ hn' hM).glued.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (hloc : ∀ U : M.affineOpens, Polarisation.LocIsoOnBase (piece hM U).val.f
      ((Scheme.Modules.pullback (colimit.ι (gluingData hn hQ hn' hM).functor U)).obj 𝓛)
      (piece hM U).val.pol) :
    ∃ (r : ℕ) (V : Fin r → (gluingData hn hQ hn' hM).glued.Opens) (_ : ∀ i, IsAffineOpen (V i))
      (_ : (⨆ i, V i) = ⊤) (w : ∀ i : Fin r, Fin r → Γ((gluingData hn hQ hn' hM).glued, V i)),
      (∀ i, w i i = 1) ∧
      (∀ i j k : Fin r,
        (gluingData hn hQ hn' hM).glued.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (w i k) =
          (gluingData hn hQ hn' hM).glued.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (w i j) *
            (gluingData hn hQ hn' hM).glued.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op
              (w j k)) ∧
      (∀ i j : Fin r, (gluingData hn hQ hn' hM).glued.basicOpen (w i j) = V i ⊓ V j) := by
  have : IsProper (gluingData hn hQ hn' hM).toBase :=
    (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM).proper
  obtain ⟨r, V, hVaff, hcov, u, hu1, hu2, hu3⟩ :=
    RelativeAmpleCocycle.exists_affineCover_cocycle_of_isImmersion_proj ℂ (m := K) ι hι
  have hample : ∀ a : Fin r, Scheme.Modules.ClosedImmersionBySections
      ((Scheme.Modules.pullback (colimit.ι (gluingData hn hQ hn' hM).functor ⟨V a, hVaff a⟩)).obj 𝓛)
      (piece hM ⟨V a, hVaff a⟩).val.f := fun a =>
    RelativeAmpleCocycle.closedImmersionBySections_of_locIsoOnBase (piece hM ⟨V a, hVaff a⟩).val.f
      (piece hM ⟨V a, hVaff a⟩).val.bundle.proper (h𝓛.pullback _) (hloc ⟨V a, hVaff a⟩)
      (piece hM ⟨V a, hVaff a⟩).val.pol_veryAmple
  obtain ⟨E, q, W, hWaff, hWcov, s, w, hs, hsw, hw3⟩ :=
    RelativeAmpleCocycle.exists_isFrameOn_affineCover_of_closedImmersionBySections
      (gluingData hn hQ hn' hM).toBase V hVaff hcov u hu1 hu2 hu3
      (fun a => (piece hM ⟨V a, hVaff a⟩).val.A)
      (fun a => colimit.ι (gluingData hn hQ hn' hM).functor ⟨V a, hVaff a⟩)
      (fun a => (piece hM ⟨V a, hVaff a⟩).val.f)
      (fun a => (gluingData hn hQ hn' hM).isPullback_natTrans_ι_toBase ⟨V a, hVaff a⟩)
      𝓛 h𝓛 hample
  obtain ⟨hw1, hw2⟩ := RelativeAmpleCocycle.affineCover_cocycle_of_isFrameOn W s w hs hsw
  exact ⟨q, W, hWaff, hWcov, w, hw1, hw2, hw3⟩

end HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily
