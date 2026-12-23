module

public import HodgeLean.Foundations.Library.BaseChange.FibreHSuccVanishing
public import HodgeLean.Foundations.Library.BaseChange.CechSchemeIsoTransport
public import HodgeLean.Foundations.Library.BaseChange.PullbackCoverFiniteModel
public import HodgeLean.Foundations.Library.BaseChange.OrderedAffineCoverComparison
public import HodgeLean.Foundations.Library.BaseChange.PushforwardCochains
public import HodgeLean.Foundations.Library.BaseChange.NativeVanishing
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveFibreHSuccVanishingDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafCocycle
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Cover
public import HodgeLean.Foundations.Library.BaseChange.ProjectiveLineTwistNegTwoH1

/-! # Statement: positive-degree vanishing from fibres for a projective flat family

Four statements for `ProjectiveFibreHSuccVanishing`.

* `cech_HSucc_subsingleton_of_pullback_iso_aux`, transport of positive Čech vanishing across
  an isomorphism of schemes `e : Y' ≅ Y` and an isomorphism `e^* N ≅ N'`. Route: `e.hom` is
  affine, so `pushforwardHSuccEquiv` (`PushforwardCochains.lean:57`) identifies the positive
  cohomology of `e_* N'` on `K` with that of `N'` on `K.affinePullback e.hom` over the
  coefficient map `e.hom ≫ g`; the unit `N ⟶ e_* e^* N` is an isomorphism for an
  isomorphism `e`, and `HSuccEquivOfIso` (`ModuleSheafCohomologyIso.lean:68`) moves along it
  and along `φ`. The coefficient rings play no role in `Subsingleton`: the cochain groups and
  differentials do not depend on them (the argument of `native_positive_vanishing_transfer`,
  `NativeVanishing.lean:16`).
* `projective_flat_HSucc_baseChange_zero_of_fibres_aux`, vanishing after every base change
  `A`. Route: the finite projective model `P` of
  `projective_flat_finite_model_on_pullback_cover` (`PullbackCoverFiniteModel.lean:22`); the
  fibre hypothesis at `A = κ(𝔭)` gives fibre vanishing of `P`
  (`FibreHSuccVanishingConsumer`, the same translation); unit 3's
  `finite_projective_complex_HSucc_baseChange_zero_of_fibre_HSucc_zero` gives vanishing of
  `H^{q+1}(P ⊗ A)`, hence on the pulled-back cover of the base change; cover independence
  (`orderedAffineCover_positive_cohomology_equiv`, `OrderedAffineCoverComparison.lean:53`;
  a projective morphism is proper, so separated, and so is its base change) moves it to `L`.
* `projective_flat_HSucc_zero_of_fibres_aux`, vanishing on `X` itself. Route: the same model
  at `A = R` (the compiled example of `FibreHSuccVanishingConsumer`) gives vanishing on the
  cover `K.affinePullback (pullback.fst f (specMap R R))`; `pullback.fst` is an isomorphism
  because `specMap R R` is the identity of `Spec R`, so the first target with `e = asIso fst`,
  `N = M`, `φ = Iso.refl` gives vanishing on `K`; cover independence on `X` gives every `L`.
* `projectiveLine_twistNegTwo_HSucc_zero_not_subsingleton_aux`, the non-vacuity witness:
  `H¹` of `𝒪(-2)` on `ℙ¹_ℚ`, on the standard two-chart cover, is nonzero. The sheaf is glued
  from the reversed square of main's `𝒪(1)` cocycle, so a section over `T` is a family
  `x i ∈ Γ(T ⊓ U i)` with `x i = (X i / X j)^2 x j`. Route: a Čech `1`-cocycle is one section
  over `U 0 ⊓ U 1`; take the one whose `U 0` component is `X 0 / X 1`, that is the degree `-2`
  fraction `1 / (X 0 X 1)`, and show it is not `x 1 - x 0` for sections `x 0`, `x 1` over the
  charts: in the coordinate `t = X 1 / X 0` the coboundaries are `ℚ[t] + t⁻² ℚ[t⁻¹]` inside
  `ℚ[t, t⁻¹]` and miss `t⁻¹ = X 0 / X 1` (its class is the generator, Hartshorne III.5.1(c)).
-/

@[expose] public section

noncomputable section
open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules
universe u

/-- Positive Čech vanishing on `Y'` for `N'` on the pulled-back cover gives it on `Y` for `N`,
when `e : Y' ≅ Y` and `e^* N ≅ N'`. -/
theorem cech_HSucc_subsingleton_of_pullback_iso_aux
    {A B : Type u} [CommRing A] [CommRing B] {Y Y' : Scheme.{u}}
    (g : Y ⟶ Spec (.of A)) (g' : Y' ⟶ Spec (.of B)) (e : Y' ≅ Y)
    (N : Y.Modules) (N' : Y'.Modules) (φ : (pullback e.hom).obj N ≅ N')
    (K : Y.OrderedAffineCover) (q : ℕ)
    (h : Subsingleton ((toOModulePresheaf g' N').HSucc (K.affinePullback e.hom) q)) :
    Subsingleton ((toOModulePresheaf g N).HSucc K q) := by
  have h1 : Subsingleton ((toOModulePresheaf (e.hom ≫ g) N').HSucc (K.affinePullback e.hom) q) :=
    CechSchemeIsoTransport.hSucc_subsingleton_of_coefficient (e.hom ≫ g) g' N' _ q h
  have h2 : Subsingleton ((toOModulePresheaf g ((pushforward e.hom).obj N')).HSucc K q) :=
    @Equiv.subsingleton _ _ (pushforwardHSuccEquiv e.hom g N' K q).toEquiv h1
  exact CechSchemeIsoTransport.hSucc_subsingleton_of_iso g
    (CechSchemeIsoTransport.isoPushforwardOfPullbackIso e N φ) K q h2

section TotalSpace

attribute [local instance] Scheme.TwoAffineOpenCover.isAffineHom_fst

/-- Positive fibre Čech vanishing at every prime gives positive Čech vanishing of every base
change of a flat coherent sheaf on a projective family over a Noetherian ring. -/
theorem projective_flat_HSucc_baseChange_zero_of_fibres_aux
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f] (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U))
    (hfib : ∀ (𝔭 : PrimeSpectrum R)
      (K : (Limits.pullback f
        (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)).OrderedAffineCover)
      (q : ℕ), Subsingleton ((toOModulePresheaf
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
        ((pullback (Limits.pullback.fst f
          (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M)).HSucc K q)) :
    ∀ (A : Type u) [CommRing A] [Algebra R A]
      [((pullback (Limits.pullback.fst f
        (Scheme.TwoAffineOpenCover.specMap R A))).obj M).IsQuasicoherent]
      (L : (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R A)).OrderedAffineCover)
      (q : ℕ), Subsingleton ((toOModulePresheaf
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A))
        ((pullback (Limits.pullback.fst f
          (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).HSucc L q) := by
  intro A iA iAlg iQ L q
  obtain ⟨K, P, e, he, hP, hbd, hA⟩ := projective_flat_finite_model_on_pullback_cover f M hflat
  have hfibP : ∀ (𝔭 : PrimeSpectrum R) (q : ℕ), Subsingleton
      (LinearMap.ker ((e (q + 1)).baseChange 𝔭.asIdeal.ResidueField) ⧸
        (LinearMap.range ((e q).baseChange 𝔭.asIdeal.ResidueField)).comap
          (LinearMap.ker ((e (q + 1)).baseChange 𝔭.asIdeal.ResidueField)).subtype) := by
    intro 𝔭 q
    obtain ⟨φ⟩ := (hA 𝔭.asIdeal.ResidueField).2 q
    haveI := hfib 𝔭 (K.affinePullback (Limits.pullback.fst f
      (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))) q
    exact φ.toEquiv.subsingleton
  have hR := HodgeLean.Foundations.Library.BaseChange.finite_projective_complex_HSucc_baseChange_zero_of_fibre_HSucc_zero
    P e he hP hbd hfibP A
  have hK : Subsingleton ((toOModulePresheaf
      (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A))
      ((pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).HSucc
        (K.affinePullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))) q) := by
    obtain ⟨φ⟩ := (hA A).2 q
    haveI := hR q
    exact φ.symm.toEquiv.subsingleton
  obtain ⟨φ⟩ := orderedAffineCover_positive_cohomology_equiv
    (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A))
    ((pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj M)
    (K.affinePullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))) L q
  exact φ.symm.toEquiv.subsingleton

/-- Positive fibre Čech vanishing at every prime gives positive Čech vanishing on the total
space, on every ordered affine cover. -/
theorem projective_flat_HSucc_zero_of_fibres_aux
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f] (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U))
    (hfib : ∀ (𝔭 : PrimeSpectrum R)
      (K : (Limits.pullback f
        (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)).OrderedAffineCover)
      (q : ℕ), Subsingleton ((toOModulePresheaf
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
        ((pullback (Limits.pullback.fst f
          (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))).obj M)).HSucc K q)) :
    ∀ (L : X.OrderedAffineCover) (q : ℕ),
      Subsingleton ((toOModulePresheaf f M).HSucc L q) := by
  intro L q
  obtain ⟨K, P, e, he, hP, hbd, hA⟩ := projective_flat_finite_model_on_pullback_cover f M hflat
  have hfibP : ∀ (𝔭 : PrimeSpectrum R) (q : ℕ), Subsingleton
      (LinearMap.ker ((e (q + 1)).baseChange 𝔭.asIdeal.ResidueField) ⧸
        (LinearMap.range ((e q).baseChange 𝔭.asIdeal.ResidueField)).comap
          (LinearMap.ker ((e (q + 1)).baseChange 𝔭.asIdeal.ResidueField)).subtype) := by
    intro 𝔭 q
    obtain ⟨φ⟩ := (hA 𝔭.asIdeal.ResidueField).2 q
    haveI := hfib 𝔭 (K.affinePullback (Limits.pullback.fst f
      (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))) q
    exact φ.toEquiv.subsingleton
  have hR := HodgeLean.Foundations.Library.BaseChange.finite_projective_complex_HSucc_baseChange_zero_of_fibre_HSucc_zero
    P e he hP hbd hfibP R
  have hid : Scheme.TwoAffineOpenCover.specMap R R = 𝟙 _ := by
    rw [Scheme.TwoAffineOpenCover.specMap, Algebra.algebraMap_self, CommRingCat.ofHom_id,
      Spec.map_id]
  haveI : IsIso (Scheme.TwoAffineOpenCover.specMap R R) := by
    rw [hid]
    infer_instance
  have hK : Subsingleton ((toOModulePresheaf f M).HSucc K q) := by
    obtain ⟨φ⟩ := (hA R).2 q
    haveI := hR q
    exact cech_HSucc_subsingleton_of_pullback_iso_aux f
      (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R R))
      (asIso (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R R))) M
      ((pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R R))).obj M)
      (Iso.refl _) K q φ.symm.toEquiv.subsingleton
  obtain ⟨φ⟩ := orderedAffineCover_positive_cohomology_equiv f M K L q
  exact φ.symm.toEquiv.subsingleton

end TotalSpace

section Witness

attribute [local instance] MvPolynomial.gradedAlgebra

/-- `H¹(ℙ¹_ℚ, 𝒪(-2))` on the standard two-chart cover is nonzero; `𝒪(-2)` is glued from the
reversed square of the `𝒪(1)` cocycle. -/
theorem projectiveLine_twistNegTwo_HSucc_zero_not_subsingleton_aux :
    ¬ Subsingleton ((toOModulePresheaf (ProjSpace.π ℚ 1)
      (glueOfCocycle ((ProjSpace.twistingCocycle ℚ 1).mul
        (ProjSpace.twistingCocycle ℚ 1)).reversed)).HSucc (ProjSpace.stdCover ℚ 1) 0) :=
  ProjectiveLineTwistNegTwoH1.not_subsingleton

end Witness

end AlgebraicGeometry.Scheme.Modules
