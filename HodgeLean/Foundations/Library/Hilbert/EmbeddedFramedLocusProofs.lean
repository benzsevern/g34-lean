module

public import HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocusDefs
import HodgeLean.Foundations.Library.Hilbert.GrassmannianKernelIdeal
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlattening
import HodgeLean.Foundations.Library.BaseChange.ProjectivePullbackSnd
import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus

namespace EmbeddedFramedLocusProofs

private theorem coefficientSpecMap_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T] (a : R →ₐ[ℂ] S) (b : S →ₐ[ℂ] T) :
    coefficientSpecMap b ≫ coefficientSpecMap a = coefficientSpecMap (b.comp a) := by
  apply Over.OverMorphism.ext
  exact (Spec.map_comp (CommRingCat.ofHom a.toRingHom) (CommRingCat.ofHom b.toRingHom)).symm

private theorem away_evaluations_detect {R W : Type} [CommRing R] [Algebra ℂ R]
    (q : W → R →ₐ[ℂ] ℂ) (s : R)
    (hdetect : ∀ r : R, (∀ w : W, q w r = 0) → r = 0)
    (q' : {w : W // q w s ≠ 0} → Localization.Away s →ₐ[ℂ] ℂ)
    (hq : EvaluationsOver (IsScalarTower.toAlgHom ℂ R (Localization.Away s))
      (fun w ↦ q w.val) q') :
    ∀ x : Localization.Away s, (∀ w, q' w x = 0) → x = 0 := by
  intro x hx
  obtain ⟨⟨r, t⟩, ht⟩ := IsLocalization.surj (Submonoid.powers s) x
  have hr (w : {w : W // q w s ≠ 0}) : q w.val r = 0 := by
    have hw : q' w (algebraMap R (Localization.Away s) r) = q w.val r :=
      DFunLike.congr_fun (hq w) r
    rw [← hw, ← ht, map_mul, hx w, zero_mul]
  -- A retained evaluation kills the numerator. Each discarded evaluation kills s.
  have hsr : s * r = 0 := hdetect _ fun w ↦ by
    rw [map_mul]
    by_cases hs : q w s = 0
    · rw [hs, zero_mul]
    · rw [hr ⟨w, hs⟩, mul_zero]
  have hnum : algebraMap R (Localization.Away s) r = 0 := by
    have hsr' := congrArg (algebraMap R (Localization.Away s)) hsr
    rw [map_mul, map_zero] at hsr'
    exact (IsLocalization.Away.algebraMap_isUnit s).mul_left_cancel
      (hsr'.trans (mul_zero _).symm)
  rw [hnum] at ht
  exact (IsLocalization.map_units (Localization.Away s) t).mul_right_cancel
    (ht.trans (zero_mul _).symm)

private theorem affineIdeal_eq_bot_of_evaluations {R W : Type} [CommRing R] [Algebra ℂ R]
    (q : W → R →ₐ[ℂ] ℂ) (hdetect : ∀ r : R, (∀ w, q w r = 0) → r = 0)
    (I : (Spec ↧R).IdealSheafData)
    (hI : ∀ w, I ≤ (coefficientSpecMap (q w)).left.ker) : I = ⊥ := by
  apply le_bot_iff.mp
  apply Scheme.IdealSheafData.le_of_isAffine
  intro a ha
  let e := Scheme.ΓSpecIso (CommRingCat.of R)
  have hz : e.hom a = 0 := by
    apply hdetect
    intro w
    let f := CommRingCat.ofHom (q w).toRingHom
    have hker := ((coefficientSpecMap (q w)).left.ideal_ker_le _) (hI w _ ha)
    change (Spec.map f).appTop a = 0 at hker
    have hn := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality f) a
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply, hker, map_zero] at hn
    exact hn.symm
  let eR := e.commRingCatIsoToRingEquiv
  have haZero : a = 0 := eR.injective (hz.trans eR.map_zero.symm)
  exact (Ideal.mem_bot.mpr haZero : a ∈ (⊥ : Ideal Γ(Spec ↧R, ⊤)))

private theorem fixedFamily_at_evaluation (n : ℕ) (P : Polynomial ℚ)
    (J : (Product (degreeProjectiveSpace n) (coefficientSpec ℂ)).IdealSheafData)
    (hpoly : HasGeometricHilbertPolynomial (degreeProjectiveSpace n) (coefficientSpec ℂ)
      (projectiveDegreeTwist n) P J) :
    IsFixedHilbertFamily (degreeProjectiveSpace n) (coefficientSpec ℂ)
      (projectiveDegreeTwist n) P J := by
  let X := degreeProjectiveSpace n
  let q := pullback.snd X.hom (coefficientSpec ℂ).hom
  let p := J.subschemeι ≫ q
  have : IsProjective X.hom :=
    HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
  have : IsProjective q := BaseChange.projective_pullback_snd _ _
  have : IsProper q := IsProjective.isProper
  have : Subsingleton (coefficientSpec ℂ).left := inferInstanceAs (Subsingleton (Spec ↧ℂ))
  have : IsIntegral (coefficientSpec ℂ).left := inferInstanceAs (IsIntegral (Spec ↧ℂ))
  have : IsLocallyNoetherian (coefficientSpec ℂ).left :=
    inferInstanceAs (IsLocallyNoetherian (Spec ↧ℂ))
  have hfp : LocallyOfFinitePresentation p :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact ⟨inferInstanceAs (Flat p), hfp, inferInstanceAs (QuasiCompact p),
    inferInstanceAs (QuasiSeparated p), hpoly⟩

private theorem factor_through_stratum {R W : Type} [CommRing R] [Algebra ℂ R]
    (q : W → R →ₐ[ℂ] ℂ) (hdetect : ∀ r : R, (∀ w, q w r = 0) → r = 0)
    {Y : Scheme} {V : Y.Opens} (I : V.toScheme.IdealSheafData) (l : Spec ↧R ⟶ V.toScheme)
    (hfield : ∀ w, ∃ h : Spec ↧ℂ ⟶ I.subscheme,
      h ≫ I.subschemeι ≫ V.ι = (coefficientSpecMap (q w)).left ≫ l ≫ V.ι) :
    ∃ h : Spec ↧R ⟶ I.subscheme, h ≫ I.subschemeι = l := by
  -- Pull the closed-stratum ideal to the affine test so its global sections detect it.
  have hbot : I.comap l = ⊥ := by
    apply affineIdeal_eq_bot_of_evaluations q hdetect
    intro w
    obtain ⟨f, hf⟩ := hfield w
    have hf' : f ≫ I.subschemeι = (coefficientSpecMap (q w)).left ≫ l := by
      apply (cancel_mono V.ι).mp
      simpa only [Category.assoc] using hf
    rw [← Scheme.IdealSheafData.map_bot, ← Scheme.IdealSheafData.le_map_iff_comap_le,
      Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.map_ker, ← hf']
    exact I.ker_subschemeι.symm.trans_le (Scheme.Hom.le_ker_comp _ _)
  have hle : I ≤ l.ker := by
    rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le, hbot]
  have hle' : I.subschemeι.ker ≤ l.ker := I.ker_subschemeι.trans_le hle
  exact ⟨IsClosedImmersion.lift I.subschemeι l hle',
    IsClosedImmersion.lift_fac I.subschemeι l hle'⟩

theorem exists_hilbertChartIdeal_flat_aux
    {R W : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    {n d k : ℕ} (hd : 0 < d) (P : Polynomial ℚ)
    (i : coefficientSpec R ⟶ projectiveDegreeGrassmannian n d k)
    (q : W → R →ₐ[ℂ] ℂ) (w₀ : W)
    (hdetect : ∀ r : R, (∀ w : W, q w r = 0) → r = 0)
    (hpoly : ∀ w : W, HasGeometricHilbertPolynomial
      (degreeProjectiveSpace n) (coefficientSpec ℂ) (projectiveDegreeTwist n) P
      (grassmannianLocusDegreeIdeal (coefficientSpecMap (q w) ≫ i))) :
    ∃ (s : R) (_ : q w₀ s ≠ 0)
      (J : (Product (degreeProjectiveSpace n)
        (coefficientSpec (Localization.Away s))).IdealSheafData)
      (q' : {w : W // q w s ≠ 0} → Localization.Away s →ₐ[ℂ] ℂ),
      J = grassmannianLocusDegreeIdeal
        (coefficientSpecMap (IsScalarTower.toAlgHom ℂ R (Localization.Away s)) ≫ i) ∧
      Flat (J.subschemeι ≫
        pullback.snd (degreeProjectiveSpace n).hom (coefficientSpec (Localization.Away s)).hom) ∧
      EvaluationsOver (IsScalarTower.toAlgHom ℂ R (Localization.Away s)) (fun w ↦ q w.val) q' ∧
      ∀ w, J.comap (productMap (degreeProjectiveSpace n) (coefficientSpecMap (q' w))) =
        grassmannianLocusDegreeIdeal (coefficientSpecMap (q w.val) ≫ i) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  have : IsLocallyNoetherian (coefficientSpec R).left :=
    inferInstanceAs (IsLocallyNoetherian (Spec ↧R))
  have : IsLocallyNoetherian (coefficientSpec ℂ).left :=
    inferInstanceAs (IsLocallyNoetherian (Spec ↧ℂ))
  have : CompactSpace (coefficientSpec R).left := inferInstanceAs (CompactSpace (Spec ↧R))
  let J := grassmannianLocusDegreeIdeal i
  obtain ⟨_, _, _, V, I, hstratum⟩ := projectiveFlatteningStratum_factor n J P
  have hfield (w : W) : ∃ h : Spec ↧ℂ ⟶ I.subscheme,
      h ≫ I.subschemeι ≫ V.ι = (coefficientSpecMap (q w)).left := by
    have h := (hstratum _ (coefficientSpecMap (q w))).1.mpr (by
      rw [grassmannianKernelIdeal_pullback hd]
      exact fixedFamily_at_evaluation n P _ (hpoly w))
    exact h.exists
  let centre : PrimeSpectrum R :=
    (coefficientSpecMap (q w₀)).left (IsLocalRing.closedPoint ℂ)
  obtain ⟨f, hf⟩ := hfield w₀
  have hcentre : centre ∈ V := by
    have h : V.ι (I.subschemeι (f (IsLocalRing.closedPoint ℂ))) = centre :=
      congrArg (fun g : Spec ↧ℂ ⟶ Spec ↧R ↦ g (IsLocalRing.closedPoint ℂ)) hf
    exact h ▸ (I.subschemeι (f (IsLocalRing.closedPoint ℂ))).property
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hs, hV⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hcentre V.isOpen
  have hpoint : (IsLocalRing.closedPoint ℂ).asIdeal = ⊥ :=
    (Ideal.eq_bot_or_top _).resolve_right (IsLocalRing.closedPoint ℂ).isPrime.ne_top
  have hs₀ : q w₀ s ≠ 0 := by
    intro hz
    apply (PrimeSpectrum.mem_basicOpen s centre).mp hs
    change q w₀ s ∈ (IsLocalRing.closedPoint ℂ).asIdeal
    rw [hpoint, Ideal.mem_bot]
    exact hz
  let A := Localization.Away s
  let a := IsScalarTower.toAlgHom ℂ R A
  let l := coefficientSpecMap a
  let q' (w : {w : W // q w s ≠ 0}) : A →ₐ[ℂ] ℂ :=
    IsLocalization.Away.liftAlgHom s (isUnit_iff_ne_zero.mpr w.property)
  have hq : EvaluationsOver a (fun w ↦ q w.val) q' := by
    intro w
    exact AlgHom.ext (IsLocalization.Away.lift_eq s (isUnit_iff_ne_zero.mpr w.property))
  have hlq (w : {w : W // q w s ≠ 0}) :
      coefficientSpecMap (q' w) ≫ l = coefficientSpecMap (q w.val) :=
    (coefficientSpecMap_comp a (q' w)).trans (congrArg coefficientSpecMap (hq w))
  have : IsOpenImmersion l.left := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R A)))
    infer_instance
  have hsub : Set.range l.left ⊆ Set.range V.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hRange : l.left.opensRange = PrimeSpectrum.basicOpen s :=
      Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of R) s
    have hy : l.left y ∈ l.left.opensRange := ⟨y, rfl⟩
    rw [hRange] at hy
    exact hV hy
  let v := IsOpenImmersion.lift V.ι l.left hsub
  have hv : v ≫ V.ι = l.left := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨g, hg⟩ := factor_through_stratum q' (away_evaluations_detect q s hdetect q' hq) I v (by
    intro w
    rw [hv, ← Over.comp_left, hlq w]
    exact hfield w.val)
  have hfact : ∃! g : (coefficientSpec A).left ⟶ I.subscheme,
      g ≫ I.subschemeι ≫ V.ι = l.left := by
    have hg' : g ≫ I.subschemeι ≫ V.ι = l.left := by rw [← Category.assoc, hg, hv]
    refine ⟨g, hg', fun g' hg'' ↦ ?_⟩
    rw [← cancel_mono (I.subschemeι ≫ V.ι), hg'', hg']
  have hflat := ((hstratum _ l).1.mp hfact).1
  have : IsNoetherianRing A :=
    IsLocalization.isNoetherianRing (Submonoid.powers s) A inferInstance
  have : IsLocallyNoetherian (coefficientSpec A).left :=
    inferInstanceAs (IsLocallyNoetherian (Spec ↧A))
  rw [grassmannianKernelIdeal_pullback hd] at hflat
  refine ⟨s, hs₀, grassmannianLocusDegreeIdeal (l ≫ i), q', rfl, hflat, hq, ?_⟩
  intro w
  rw [grassmannianKernelIdeal_pullback hd, ← Category.assoc, hlq w]

#print axioms exists_hilbertChartIdeal_flat_aux

end EmbeddedFramedLocusProofs

end HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus
