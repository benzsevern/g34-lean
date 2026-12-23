module

public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyTransitions
public import HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamilyGroup
public import HodgeLean.Foundations.Library.Families.RigidifyLocIsoOnBase
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_of_locally_of_pullback_section_trivial
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_iso_eq_of_pullback_section_map_eq_of_surjective_appTop
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_surjective_appTop_and_pullback_snd_away

@[expose] public section

/-! # The rigidified polarizations of A2u-2P's pieces (HM-A2P-pol, step P; no open input)

`exists_rigidifiedPol_gluingData`: on the pieces of `gluingData`, the polarizations rigidified along the unit sections
(FLT `Scheme.Modules.rigidify`) satisfy every hypothesis of `ModulesGlueLocallyDirected.exists_glue_of_rigidified`:
the unit sections are sections of the structure maps and commute with the transitions over the restriction maps of
`M`; isomorphisms of invertible sheaves on a piece are determined by their pullback along the unit section (FLT,
global functions of an abelian scheme come from the base); the rigidified polarizations are invertible, trivial
along the unit sections, locally isomorphic over the base to the polarizations, and carried to each other by the
transitions up to isomorphism (FLT: rigidified sheaves locally isomorphic over an affine base are isomorphic).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

/-- **The rigidified polarizations of the pieces form gluing data.** For a fine moduli scheme `M` of `Satisfying`
objects with level `n ≥ 3`, the unit sections `e U` of the pieces and the rigidified polarizations `N U` satisfy:
`e U` is a section of the piece's structure map; `e U` commutes with the transitions over the restriction maps;
isomorphisms of invertible sheaves on a piece are determined along `e U`; each `N U` is invertible, trivial along
`e U`, locally isomorphic over the base to the piece's polarization, and the transitions pull `N V` back to `N U` up
to isomorphism. Source: Mumford, *Geometric Invariant Theory*, 3rd ed. (1994), §0.5(d) (rigidified line bundles;
citation not checked against the text); FLT port of anthropics/fermats-last-theorem at 6e837e75,
`Scheme.Modules.IsInvertible.rigidify`,
`Scheme.Modules.IsInvertible.nonempty_iso_of_locally_of_pullback_section_trivial`,
`Scheme.Modules.IsInvertible.iso_eq_of_pullback_section_map_eq_of_surjective_appTop` and
`AbelianSchemePropertyBundle.surjective_appTop_and_pullback_snd_away` (checked against source). -/
theorem exists_rigidifiedPol_gluingData {g d n : ℕ} (hn : 3 ≤ n)
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {𝒪 : Type} [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt) :
    ∃ (e : ∀ U : M.affineOpens, Spec (CommRingCat.of Γ(M, U.1)) ⟶ (piece hM U).val.A)
      (N : ∀ U : M.affineOpens, (piece hM U).val.A.Modules),
      (∀ U : M.affineOpens, e U ≫ (piece hM U).val.f = 𝟙 _) ∧
      (∀ {U V : M.directedAffineCover.I₀} (h : U ⟶ V), e U ≫ (gluingData hn hQ hn' hM).functor.map h =
        Spec.map (M.presheaf.map (homOfLE (show U.1 ≤ V.1 from leOfHom h)).op) ≫ e V) ∧
      (∀ (U : M.directedAffineCover.I₀) (L L' : ((gluingData hn hQ hn' hM).functor.obj U).Modules),
        Scheme.Modules.IsInvertible L → ∀ φ ψ : L ≅ L',
          (Scheme.Modules.pullback (e U)).map φ.hom = (Scheme.Modules.pullback (e U)).map ψ.hom → φ = ψ) ∧
      (∀ U : M.affineOpens, Scheme.Modules.IsInvertible (N U)) ∧
      (∀ U : M.affineOpens, Nonempty ((Scheme.Modules.pullback (e U)).obj (N U) ≅
        SheafOfModules.unit (Spec (CommRingCat.of Γ(M, U.1))).ringCatSheaf)) ∧
      (∀ {U V : M.directedAffineCover.I₀} (h : U ⟶ V),
        Nonempty ((Scheme.Modules.pullback ((gluingData hn hQ hn' hM).functor.map h)).obj (N V) ≅ N U)) ∧
      ∀ U : M.affineOpens, Polarisation.LocIsoOnBase (piece hM U).val.f (N U) (piece hM U).val.pol := by
  let e : ∀ U : M.affineOpens, Spec (CommRingCat.of Γ(M, U.1)) ⟶ (piece hM U).val.A :=
    fun U ↦ ((piece hM U).val.L.one (𝟙 _)).1
  have he : ∀ U : M.affineOpens, e U ≫ (piece hM U).val.f = 𝟙 _ :=
    fun U ↦ ((piece hM U).val.L.one (𝟙 _)).2
  have hΓ := fun U : M.affineOpens ↦
    GoodReductionJacobian.AbelianSchemePropertyBundle.surjective_appTop_and_pullback_snd_away
      (piece hM U).val.bundle
  let N : ∀ U : M.affineOpens, (piece hM U).val.A.Modules :=
    fun U ↦ Scheme.Modules.rigidify (e U) (piece hM U).val.f (piece hM U).val.pol
  have hNr := fun U : M.affineOpens ↦
    Scheme.Modules.IsInvertible.rigidify (he U) (piece hM U).val.pol_isInvertible
  have hNloc : ∀ U : M.affineOpens, Polarisation.LocIsoOnBase (piece hM U).val.f (N U) (piece hM U).val.pol :=
    fun U ↦ RigidifyLocIsoOnBase.locIsoOnBase_rigidify _ _ (piece hM U).val.pol_isInvertible
  let β : ∀ {U V : M.directedAffineCover.I₀}, (U ⟶ V) →
      (Spec (CommRingCat.of Γ(M, U.1)) ⟶ Spec (CommRingCat.of Γ(M, V.1))) :=
    fun {U V} h ↦ Spec.map (M.presheaf.map (homOfLE (show U.1 ≤ V.1 from leOfHom h)).op)
  have hβ : ∀ {U V : M.directedAffineCover.I₀} (h : U ⟶ V),
      e U ≫ (gluingData hn hQ hn' hM).functor.map h = β h ≫ e V := by
    intro U V h
    have h1 := one_comp_of_isLocalPullbackHom (transition_spec hQ hM (show U.1 ≤ V.1 from leOfHom h)) (𝟙 _)
    have h2 := (piece hM V).val.L.one_natural (𝟙 _) (𝟙 _ ≫ β h) (β h) (by simp)
    exact h1.trans (congrArg Subtype.val h2).symm
  have hNh : ∀ {U V : M.directedAffineCover.I₀} (h : U ⟶ V),
      Nonempty ((Scheme.Modules.pullback ((gluingData hn hQ hn' hM).functor.map h)).obj (N V) ≅ N U) := by
    intro U V h
    obtain ⟨hsq, -, -, hpol⟩ := transition_spec hQ hM (show U.1 ≤ V.1 from leOfHom h)
    obtain ⟨ρV⟩ := (hNr V).2
    have hLe : Nonempty ((Scheme.Modules.pullback (e U)).obj
        ((Scheme.Modules.pullback ((gluingData hn hQ hn' hM).functor.map h)).obj (N V)) ≅
          SheafOfModules.unit (Spec (CommRingCat.of Γ(M, U.1))).ringCatSheaf) :=
      ⟨(Scheme.Modules.pullbackComp (e U) ((gluingData hn hQ hn' hM).functor.map h)).app (N V) ≪≫
        (Scheme.Modules.pullbackCongr (hβ h)).app (N V) ≪≫
        ((Scheme.Modules.pullbackComp (β h) (e V)).app (N V)).symm ≪≫
        (Scheme.Modules.pullback (β h)).mapIso ρV ≪≫ Scheme.Modules.pullbackUnitIso (β h)⟩
    have hloc : Polarisation.LocIsoOnBase (piece hM U).val.f
        ((Scheme.Modules.pullback ((gluingData hn hQ hn' hM).functor.map h)).obj (N V)) (N U) :=
      (Polarisation.LocIsoOnBase.equivalence _).trans
        (Polarisation.LocIsoOnBase.pullback_of_comp_eq (piece hM U).val.f _ (β h) hsq.w (hNloc V))
        ((Polarisation.LocIsoOnBase.equivalence _).trans hpol
          ((Polarisation.LocIsoOnBase.equivalence _).symm (hNloc U)))
    exact Scheme.Modules.IsInvertible.nonempty_iso_of_locally_of_pullback_section_trivial
      (piece hM U).val.f (e U) (he U) (hΓ U).2 _ _ ((hNr V).1.pullback _) (hNr U).1 hLe (hNr U).2 hloc
  have hrig : ∀ (U : M.directedAffineCover.I₀)
      (L L' : ((gluingData hn hQ hn' hM).functor.obj U).Modules), Scheme.Modules.IsInvertible L →
      ∀ φ ψ : L ≅ L', (Scheme.Modules.pullback (e U)).map φ.hom = (Scheme.Modules.pullback (e U)).map ψ.hom →
        φ = ψ :=
    fun U L L' hL φ ψ h ↦
      Scheme.Modules.IsInvertible.iso_eq_of_pullback_section_map_eq_of_surjective_appTop
        (piece hM U).val.f (e U) (he U) (hΓ U).1 L L' hL φ ψ h
  exact ⟨e, N, he, hβ, hrig, fun U ↦ (hNr U).1, fun U ↦ (hNr U).2, hNh, hNloc⟩

end HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily
