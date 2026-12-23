module

public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyTransitions
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import HodgeLean.Foundations.Library.Families.SatisfyingFineModuliUnique
public import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamily
public import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamilyAmpleCocycle
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_ProjSpace_locallyOfFinitePresentation_pi
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_exists_isImmersion_proj_of_affineCover_cocycle_basicOpen_eq_of_locallyOfFiniteType
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_thetaTypeLocally_quasiProjective
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_thetaTypeLocally_of_isPullback
public import HodgeLean.Foundations.Library.Families.ModulesGlueLocallyDirected
public import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamilyRigidifiedPol

@[expose] public section

/-! # Statement: three steps of the polarization block of the glued family (HM-A2P-pol)

Bodies of the steps P, E1 and E2 (`SatisfyingGluedFamilyPolarizationSteps.lean`), from which the body of
`gluedFamily_polarizationBlock_aux` is built (with `RelativePolarizationBlock.nonempty_of_isImmersion`). Step E1 has
a body (FLT's A1 theorem and `IsFineModuli.exists_iso`); step E2 has a body from step E2′
(`SatisfyingGluedFamilyAmpleCocycle`) and FLT's quasi-projectivity criterion; step P has a body from FLT's
rigidification and rigidity over affine bases and the Library gluing statements of
`ModulesGlueLocallyDirected.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open HodgeLean.Foundations.Library.Hilbert

namespace HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

/-- Proof of `SatisfyingUniversalFamily.exists_isInvertible_locIsoOnBase_piece`, with body: the rigidified
polarizations of the pieces satisfy the hypotheses of `ModulesGlueLocallyDirected.exists_glue_of_rigidified` on
`gluingData` (`exists_rigidifiedPol_gluingData`, no open input), so they glue to an invertible sheaf whose restriction
to each piece is isomorphic to the rigidified polarization, hence locally isomorphic over the base to the
polarization. Source: Mumford, *Geometric Invariant Theory*, 3rd ed. (1994), §0.5(d) and Prop. 6.1 (rigidified line
bundles on an abelian scheme; citation not checked against the text); Mumford, *Abelian Varieties*, 2nd ed. (1974),
§5, Cor. 6 (seesaw; citation not checked against the text); FLT port of anthropics/fermats-last-theorem at 6e837e75,
`PolarisedAbelianScheme` field `pol` and `SatisfyingUniversalFamily.IsLocalPullbackHom` (last clause; checked against
source). -/
theorem exists_isInvertible_locIsoOnBase_piece_aux {g d n : ℕ} (hn : 3 ≤ n)
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {𝒪 : Type} [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt) :
    ∃ 𝓛 : (gluingData hn hQ hn' hM).glued.Modules, Scheme.Modules.IsInvertible 𝓛 ∧
      ∀ U : M.affineOpens, Polarisation.LocIsoOnBase (piece hM U).val.f
        ((Scheme.Modules.pullback (colimit.ι (gluingData hn hQ hn' hM).functor U)).obj 𝓛)
        (piece hM U).val.pol := by
  obtain ⟨e, N, he, hβ, hrig, hN, hNe, hNh, hNloc⟩ := exists_rigidifiedPol_gluingData hn hQ hn' hM
  obtain ⟨Ng, hNg, hNgU⟩ := ModulesGlueLocallyDirected.exists_glue_of_rigidified
    (gluingData hn hQ hn' hM).functor (fun U ↦ Γ(M, U.1)) e (fun U ↦ (piece hM U).val.f) he
    (fun {U V} h ↦ Spec.map (M.presheaf.map (homOfLE (show U.1 ≤ V.1 from leOfHom h)).op)) hβ hrig N hN hNe hNh
  refine ⟨Ng, hNg, fun U ↦ ?_⟩
  obtain ⟨φ⟩ := hNgU U
  exact (Polarisation.LocIsoOnBase.equivalence _).trans (locIsoOnBase_of_iso _ φ) (hNloc U)

/-- Proof of `SatisfyingUniversalFamily.exists_isImmersion_base`, with body: the theta type forces
`∏ δ = N + 1` (`IsFineModuli.prod_eq_of_thetaTypeLocally`), FLT's A1 theorem gives a quasi-projective fine
moduli scheme `M₀`, and `IsFineModuli.exists_iso` identifies `M` with `M₀` over `ℂ`. Source: FLT port of
anthropics/fermats-last-theorem at 6e837e75, P3 layer 52
`Satisfying.exists_isFineModuli_thetaTypeLocally_quasiProjective` and
`PolarisedAbelianScheme.thetaTypeLocally_of_isPullback` (checked against source); Mumford, *Geometric
Invariant Theory*, 3rd ed. (1994), §5.1, Def. 5.6 (uniqueness of a fine moduli scheme; citation not
checked against the text). -/
theorem exists_isImmersion_base_aux {g N n : ℕ} (hn : 3 ≤ n) (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt) :
    ∃ (K : ℕ) (ι : M ⟶ (degreeProjectiveSpace K).left),
      IsImmersion ι ∧ ι ≫ (degreeProjectiveSpace K).hom = πM := by
  have hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → PolarisedAbelianScheme.ThetaTypeLocally δ S u →
        PolarisedAbelianScheme.ThetaTypeLocally δ S' u' :=
    fun _ _ _ _ φ u u' h hu ↦ PolarisedAbelianScheme.thetaTypeLocally_of_isPullback δ φ u u' h hu
  have hδd : ∏ i, δ i = N + 1 :=
    PolarisedAbelianScheme.Satisfying.IsFineModuli.prod_eq_of_thetaTypeLocally δ hM
  have hn' : IsUnit ((n : ℕ) : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hd : IsUnit ((N + 1 : ℕ) : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  obtain ⟨M₀, πM₀, pt₀, hM₀, -, -, -, -, qpn, qpι, hqpι, hqpπ⟩ :=
    PolarisedAbelianScheme.Satisfying.exists_isFineModuli_thetaTypeLocally_quasiProjective g N n δ hδd hn ℂ
      hn' hd
  obtain ⟨e, he⟩ := PolarisedAbelianScheme.Satisfying.IsFineModuli.exists_iso hQ hM hM₀
  have := hqpι
  refine ⟨qpn, e.hom ≫ qpι, inferInstance, ?_⟩
  rw [Category.assoc]
  exact (congrArg (e.hom ≫ ·) hqpπ).trans he

/-- Proof of `SatisfyingUniversalFamily.exists_isImmersion_glued_of_locIsoOnBase`, with body: step E2′
(`exists_affineCover_cocycle_glued_of_locIsoOnBase`) and FLT's quasi-projectivity criterion; the glued scheme
is of finite type over `ℂ` because it is proper over `M` and `M` has an immersion into `ℙᴷ_ℂ`. Source: EGA II
(1961), Cor. 4.6.13(ii) (a relatively ample sheaf twisted by a power of an ample sheaf of a quasi-compact base is
ample) and Prop. 4.5.10 (finite type over a field with an ample sheaf is quasi-projective); Hartshorne, *Algebraic
Geometry* (1977), Thm. II.7.6 and Ex. II.7.14 (none of these citations checked against the text). -/
theorem exists_isImmersion_glued_of_locIsoOnBase_aux {g d n : ℕ} (hn : 3 ≤ n)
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
    ∃ (D : ℕ) (j : (gluingData hn hQ hn' hM).glued ⟶ (degreeProjectiveSpace D).left),
      IsImmersion j ∧ j ≫ (degreeProjectiveSpace D).hom = (gluingData hn hQ hn' hM).toBase ≫ πM := by
  obtain ⟨r, V, hVaff, hcov, w, hw1, hw2, hw3⟩ :=
    exists_affineCover_cocycle_glued_of_locIsoOnBase hn hQ hn' hM ι hι hιπ 𝓛 h𝓛 hloc
  have : IsProper (gluingData hn hQ hn' hM).toBase :=
    (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn hQ hn' hM).proper
  have := hι
  have : LocallyOfFinitePresentation (degreeProjectiveSpace K).hom :=
    ProjSpace.locallyOfFinitePresentation_pi ℂ K
  have : LocallyOfFiniteType πM := by
    rw [← hιπ]
    infer_instance
  exact Scheme.exists_isImmersion_proj_of_affineCover_cocycle_basicOpen_eq_of_locallyOfFiniteType ℂ _
    ((gluingData hn hQ hn' hM).toBase ≫ πM) r V hVaff hcov w hw1 hw2 hw3

end HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily
