module

public import HodgeLean.Foundations.Library.Families.ForgetFrameEtaleDefs
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-! # A2-W unit U5 (S2): étaleness of the forget-frame map from two one-step targets (bodies)

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150, lem:locus l.354-360.

- `etale_pullback_snd_of_isIso_sigmaDesc` (generic): if `f : X ⟶ Y` has maps `a γ : X ⟶ X` over `Y` with
  `∐_Γ X ≅ X ×_Y X` through `(a γ, 𝟙)`, and `f` has a section `s` over `u : W ⟶ Y`, then the base change of `f` along
  `u` is étale.
- `forgetFrame_flatLocalEtale_of_targets`: U5a (`forgetFrame_flatLocalEtale_target`) from its two steps,
  `forgetFrame_isTorsor_target` and `forgetFrame_flatLocalSection_target`.
- `forgetFrame_etale_of_target`: the statement of the base's open `forgetFrame_etale_aux`
  from U5a, by Mathlib's flat descent of `Etale`.
- `etale_pullback_snd_of_faithfullyFlat_section`, `etale_of_isIso_sigmaDesc_of_faithfullyFlat_sections` (generic): a
  torsor `f : X ⟶ Y` whose maps from affine schemes lift to `X` after faithfully flat extensions is étale (Zariski
  locality on the target, then flat descent over each affine).
- `forgetFrame_etale_of_isTorsor_of_affineLocalSection`: the statement of `forgetFrame_etale_aux` from
  `forgetFrame_isTorsor_target` and `forgetFrame_affineLocalSection_target`, without a global flat cover of `M`.
- `forgetFrame_isTorsor_of_targets`: `forgetFrame_isTorsor_target` from `forgetFrame_pointAction_target` and the
  generic `isIso_sigmaDesc_of_free_of_locallyTransitive_target`.

Claimed: implications only (from the targets of `ForgetFrameEtaleDefs`).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

universe u

/-- **A torsor with a section after base change is étale after that base change.** Let `f : X ⟶ Y`, maps
`a γ : X ⟶ X` over `Y` (`γ : Γ`) such that the map `∐_Γ X ⟶ X ×_Y X` that is `(a γ, 𝟙)` on the `γ`-th copy is an
isomorphism, and `s : W ⟶ X` with `s ≫ f = u`. Then `pullback.snd f u : X ×_Y W ⟶ W` is étale: it is the base change
along `s` of the second projection `X ×_Y X ⟶ X`, which is `∐_Γ X ⟶ X`, the identity on each copy.
Source: Mathlib `AlgebraicGeometry.IsZariskiLocalAtSource.sigmaDesc`, `CategoryTheory.Limits.pullbackLeftPullbackSndIso`
and the base-change instance of `AlgebraicGeometry.Etale`. -/
theorem etale_pullback_snd_of_isIso_sigmaDesc {X Y W : Scheme.{u}} (f : X ⟶ Y) (u : W ⟶ Y) (s : W ⟶ X)
    (hs : s ≫ f = u) {Γ : Type u} (a : Γ → (X ⟶ X)) (ha : ∀ γ, a γ ≫ f = 𝟙 X ≫ f)
    (hiso : IsIso (Sigma.desc fun γ ↦ pullback.lift (a γ) (𝟙 X) (ha γ))) :
    Etale (pullback.snd f u) := by
  -- instance search misses these two in HodgeLean modules; both are passed by name
  have : IsZariskiLocalAtSource @Etale.{u} :=
    @HasRingHomProperty.instIsZariskiLocalAtSource @Etale.{u} @RingHom.Etale inferInstance
  have : MorphismProperty.RespectsIso @Etale.{u} := MorphismProperty.IsStableUnderBaseChange.respectsIso
  subst hs
  have hσ : (Sigma.desc fun γ ↦ pullback.lift (a γ) (𝟙 X) (ha γ)) ≫ pullback.snd f f =
      Sigma.desc fun _ : Γ ↦ 𝟙 X := by
    ext γ
    simp
  have h1 : Etale (Sigma.desc fun _ : Γ ↦ 𝟙 X) :=
    IsZariskiLocalAtSource.sigmaDesc fun _ ↦ inferInstance
  have h2 : Etale (pullback.snd f f) := by
    have hsnd : pullback.snd f f =
        inv (Sigma.desc fun γ ↦ pullback.lift (a γ) (𝟙 X) (ha γ)) ≫ Sigma.desc fun _ : Γ ↦ 𝟙 X := by
      rw [IsIso.eq_inv_comp, hσ]
    rw [hsnd]
    infer_instance
  have h3 : Etale (pullback.snd (pullback.snd f f) s) := inferInstance
  rw [← pullbackLeftPullbackSndIso_hom_snd f f s] at h3
  exact (MorphismProperty.cancel_left_of_respectsIso @Etale.{u} _ _).mp h3

/-- **A torsor with a section after a faithfully flat extension is étale over that affine.** Let `f : X ⟶ Y` and
`a γ : X ⟶ X` over `Y` with `∐_Γ X ≅ X ×_Y X` through `(a γ, 𝟙)`, `m : Spec R ⟶ Y`, `R → R'` faithfully flat and
`y : Spec R' ⟶ X` with `y ≫ f = Spec.map (R → R') ≫ m`. Then `pullback.snd f m : X ×_Y Spec R ⟶ Spec R` is étale: its
base change along `Spec R' ⟶ Spec R` is étale by `etale_pullback_snd_of_isIso_sigmaDesc`, and `Etale` descends along
surjective flat quasi-compact maps.
Source: Mathlib `AlgebraicGeometry.flat_and_surjective_SpecMap_iff`,
`CategoryTheory.MorphismProperty.of_pullback_snd_of_descendsAlong` with the instance
`DescendsAlong @Etale (@Surjective ⊓ @Flat ⊓ @QuasiCompact)` (`LocalFlatDescent.lean`) and
`CategoryTheory.Limits.pullbackLeftPullbackSndIso`. -/
theorem etale_pullback_snd_of_faithfullyFlat_section {X Y : Scheme.{u}} (f : X ⟶ Y) {Γ : Type u}
    (a : Γ → (X ⟶ X)) (ha : ∀ γ, a γ ≫ f = 𝟙 X ≫ f)
    (hiso : IsIso (Sigma.desc fun γ ↦ pullback.lift (a γ) (𝟙 X) (ha γ)))
    {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] [Module.FaithfullyFlat R R']
    (m : Spec (CommRingCat.of R) ⟶ Y) (y : Spec (CommRingCat.of R') ⟶ X)
    (hy : y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ m) :
    Etale (pullback.snd f m) := by
  -- instance search misses this one in HodgeLean modules; it is passed by name
  have : MorphismProperty.RespectsIso @Etale.{u} := MorphismProperty.IsStableUnderBaseChange.respectsIso
  obtain ⟨hfl, hsu⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R R'))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have hQ : (@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u} : MorphismProperty Scheme.{u})
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    ⟨⟨hsu, hfl⟩, inferInstance⟩
  refine MorphismProperty.of_pullback_snd_of_descendsAlong (P := @Etale)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hQ ?_
  rw [← pullbackLeftPullbackSndIso_hom_snd f m (Spec.map (CommRingCat.ofHom (algebraMap R R')))]
  exact (MorphismProperty.cancel_left_of_respectsIso @Etale.{u} _ _).mpr
    (etale_pullback_snd_of_isIso_sigmaDesc f _ y hy a ha hiso)

/-- **A torsor with faithfully flat local sections is étale.** Let `f : X ⟶ Y` and `a γ : X ⟶ X` over `Y` with
`∐_Γ X ≅ X ×_Y X` through `(a γ, 𝟙)`. If every `m : Spec R ⟶ Y` lifts to `X` after a faithfully flat extension
`R → R'` (`y ≫ f = Spec.map (R → R') ≫ m`), then `f` is étale. `Etale` is local on the target, and over each member
of an affine open cover of `Y` this is `etale_pullback_snd_of_faithfullyFlat_section`. No finiteness of `Y` is used.
Source: Mathlib `AlgebraicGeometry.IsZariskiLocalAtTarget.of_openCover` and `AlgebraicGeometry.Scheme.affineOpenCover`;
`etale_pullback_snd_of_faithfullyFlat_section`. -/
theorem etale_of_isIso_sigmaDesc_of_faithfullyFlat_sections {X Y : Scheme.{u}} (f : X ⟶ Y) {Γ : Type u}
    (a : Γ → (X ⟶ X)) (ha : ∀ γ, a γ ≫ f = 𝟙 X ≫ f)
    (hiso : IsIso (Sigma.desc fun γ ↦ pullback.lift (a γ) (𝟙 X) (ha γ)))
    (hsec : ∀ (R : Type u) [CommRing R] (m : Spec (CommRingCat.of R) ⟶ Y),
      ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R'), Module.FaithfullyFlat R R' ∧
        ∃ y : Spec (CommRingCat.of R') ⟶ X, y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ m) :
    Etale f := by
  -- instance search misses this one in HodgeLean modules; it is passed by name
  have : IsZariskiLocalAtTarget @Etale.{u} :=
    @HasRingHomProperty.instIsZariskiLocalAtTarget @Etale.{u} @RingHom.Etale inferInstance
  refine IsZariskiLocalAtTarget.of_openCover Y.affineOpenCover.openCover fun i ↦ ?_
  change Etale (pullback.snd f (Y.affineOpenCover.f i))
  obtain ⟨R', _, _, hff, y, hy⟩ := hsec (Y.affineOpenCover.X i) (Y.affineOpenCover.f i)
  exact etale_pullback_snd_of_faithfullyFlat_section (R := Y.affineOpenCover.X i) (R' := R') f a ha hiso
    (Y.affineOpenCover.f i) y hy

/-- **U5a from its two steps.** The forget-frame map is étale after a surjective flat quasi-compact base change of
`M` (`forgetFrame_flatLocalEtale_target`), given that it is a torsor (`forgetFrame_isTorsor_target`) and has a
section after such a base change (`forgetFrame_flatLocalSection_target`). `etale_pullback_snd_of_isIso_sigmaDesc`. -/
theorem forgetFrame_flatLocalEtale_of_targets (hT : forgetFrame_isTorsor_target)
    (hL : forgetFrame_flatLocalSection_target) : forgetFrame_flatLocalEtale_target := by
  intro g N n hn δ _ e H πH ptH hH Hθ ι hιc hιθ M πM pt hM c hc
  obtain ⟨Γ, a, ha, hiso⟩ := hT hn δ e hH ι hιc hιθ hM c hc
  obtain ⟨W, u, s, hsu, hfl, hqc, hs⟩ := hL hn δ e hH ι hιc hιθ hM c hc
  exact ⟨W, u, hsu, hfl, hqc, etale_pullback_snd_of_isIso_sigmaDesc c.left u s hs a ha hiso⟩

/-- U5b (body): the statement `forgetFrame_etale_aux` (`ForgetFrameCoverSmoothProofs.lean:44`, same binders) from
U5a by Mathlib's flat descent of `Etale` (`LocalFlatDescent.lean:46`). Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`),
§2.2 subsec:moduli l.150 (checked against source); Mathlib
`CategoryTheory.MorphismProperty.of_pullback_snd_of_descendsAlong`. -/
theorem forgetFrame_etale_of_target (hS2 : forgetFrame_flatLocalEtale_target)
    {g N n : ℕ} (hn : 3 ≤ n) (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH}
    (hH : FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH)
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H) (hιc : IsClosedImmersion ι)
    (hιθ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S),
      X.IsThetaAdapted δ e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1)
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt)
    (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1) :
    Etale c.left := by
  obtain ⟨W, u, hs, hf, hq, he⟩ := hS2 hn δ e hH ι hιc hιθ hM c hc
  exact MorphismProperty.of_pullback_snd_of_descendsAlong (P := @Etale)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) ⟨⟨hs, hf⟩, hq⟩ he


/-- **The forget-frame map is étale, from the torsor step and affine-local frames.** At the binders of the base's
`forgetFrame_etale_aux`: if `c.left : Hθ ⟶ M` is a torsor (`forgetFrame_isTorsor_target`) and every `Spec R ⟶ M` lifts
to `Hθ` after a faithfully flat extension of `R` (`forgetFrame_affineLocalSection_target`), then `c.left` is étale.
This route does not pass through a global flat cover of `M`, so it uses no quasi-compactness of `M`. The argument is
made over each affine open of `M`; `etale_of_isIso_sigmaDesc_of_faithfullyFlat_sections`. -/
theorem forgetFrame_etale_of_isTorsor_of_affineLocalSection (hT : forgetFrame_isTorsor_target)
    (hA : forgetFrame_affineLocalSection_target)
    {g N n : ℕ} (hn : 3 ≤ n) (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH}
    (hH : FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH)
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H) (hιc : IsClosedImmersion ι)
    (hιθ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S),
      X.IsThetaAdapted δ e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1)
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt)
    (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1) :
    Etale c.left := by
  obtain ⟨Γ, a, ha, hiso⟩ := hT hn δ e hH ι hιc hιθ hM c hc
  exact etale_of_isIso_sigmaDesc_of_faithfullyFlat_sections c.left a ha hiso (hA hn δ e hH ι hιc hιθ hM c hc)

/-- **The torsor step from its two halves.** `forgetFrame_isTorsor_target` from FLT's point action
(`forgetFrame_pointAction_target`: maps `a γ : Hθ ⟶ Hθ` over `M`, free and Zariski-locally transitive on affine points)
and the generic criterion `isIso_sigmaDesc_of_free_of_locallyTransitive_target` at `f := c.left`. G34 v1.5
(`weil-qsqrt3-v1.5.tex`), §2.2 subsec:moduli l.150 (checked against source). -/
theorem forgetFrame_isTorsor_of_targets (hI : isIso_sigmaDesc_of_free_of_locallyTransitive_target.{0})
    (hP : forgetFrame_pointAction_target) : forgetFrame_isTorsor_target := by
  intro g N n hn δ _ e H πH ptH hH Hθ ι hιc hιθ M πM pt hM c hc
  obtain ⟨Γ, a, ha, hfree, htrans⟩ := hP hn δ e hH ι hιc hιθ hM c hc
  exact ⟨Γ, a, ha, hI c.left a ha hfree htrans⟩

end HodgeLean.Foundations.Library.Families.ThetaModuliSmooth
