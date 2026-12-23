module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentification
public import HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputsChecks
public import HodgeLean.Foundations.Library.Curves.Picard.Families.PullbackHelpers

/-! # Fibre identification for the twisted Hilbert sheaves

The three statements of `HilbertFibreIdentification` applied to a complex
Hilbert family: projective space `ℙⁿ_T` over an affine test base `T`, a
closed subscheme `J` flat over `T`, a point `y` of `T` with residue family
`Ty = Spec κ(y)`, the restricted subscheme `Jy = J.comap a_y` along
`a_y = productMap fy`, the twisted restrictions `q`, `qy` and their kernels.
These are the fibre data of steps 2-4 of `uniformHilbertTwistKernelDegree`: item 2a
(`hilbertFibre_specResidueField_iso`), item 2b
(`hilbertTwistRestriction_residue_iso`) and item 2c
(`hilbertTwistKernel_residue_iso`). The final example is the application
toward unit 4: the fibre module of the kernel on
`pullback f (specMap Γ(T, ⊤) κ(𝔭))` is the consumer's `kernel qy`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap productMap_isPullback)

namespace HodgeLean.Foundations.Library.Hilbert

/-- Unit 2a: the residue fibre of the Hilbert family over `y`, the scheme
`ℙⁿ ×_ℂ Spec κ(y)` on which the consumer states its fibre hypotheses, is the
fibre of `f : ℙⁿ_T ⟶ Spec Γ(T, ⊤)` over `κ(𝔭)` on which the finite
projective Čech model is stated, compatibly with `a_y = productMap fy` and,
through `Spec ε`, with the projections to the residue fields.
Source: Hartshorne, Algebraic Geometry (GTM 52, Springer 1977),
II.2.5(a) and II §3 (fibres, after
II.3.3), III §12 (the fibre `X_y`); Stacks Project, Tag 01JO. -/
theorem hilbertFibre_specResidueField_iso (n : ℕ) (T : Over (Spec ↧ℂ)) [IsAffine T.left]
    (y : T.left) (𝔭 : PrimeSpectrum Γ(T.left, ⊤)) (h𝔭 : T.left.isoSpec.hom y = 𝔭) :
    let f := pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom
    let Ty := Over.mk (T.left.fromSpecResidueField y ≫ T.hom)
    let fy : Ty ⟶ T := Over.homMk (T.left.fromSpecResidueField y) rfl
    ∃ (ε : 𝔭.asIdeal.ResidueField ≃+* T.left.residueField y)
      (e : pullback (degreeProjectiveSpace n).hom Ty.hom ≅
        pullback f (Scheme.TwoAffineOpenCover.specMap Γ(T.left, ⊤) 𝔭.asIdeal.ResidueField)),
      e.hom ≫ pullback.fst _ _ = productMap (degreeProjectiveSpace n) fy ∧
      e.hom ≫ pullback.snd _ _ = pullback.snd (degreeProjectiveSpace n).hom Ty.hom ≫
        Spec.map (CommRingCat.ofHom (ε : _ →+* T.left.residueField y)) := by
  intro f Ty fy
  obtain ⟨ε, e₁, h₁, h₂⟩ := residueFibre_specResidueField_iso
    (pullback.snd (degreeProjectiveSpace n).hom T.hom) y 𝔭 h𝔭
  have h₀ : IsPullback (productMap (degreeProjectiveSpace n) fy)
      (pullback.snd (degreeProjectiveSpace n).hom Ty.hom)
      (pullback.snd (degreeProjectiveSpace n).hom T.hom) (T.left.fromSpecResidueField y) :=
    productMap_isPullback (degreeProjectiveSpace n) fy
  refine ⟨ε, h₀.isoPullback ≪≫ e₁, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans
      ((congrArg (h₀.isoPullback.hom ≫ ·) h₁).trans h₀.isoPullback_hom_fst)
  · rw [Iso.trans_hom, Category.assoc, h₂, ← Category.assoc, h₀.isoPullback_hom_snd]
    rfl

/-- Unit 2b: the pullback along `a_y` of the restriction `F = i_* i^* M` of
the twist `M = pr₁^* 𝒪(d)` is the restriction `Fy` of the fibre's twist, and
the identification carries `a_y^* q` to the fibre's twisted restriction
`qy`.
Source: Stacks Project, Tag 02KG; Hartshorne, Algebraic Geometry (GTM 52, Springer 1977),
II.5.8(a)(c); Mathlib, `Scheme.IdealSheafData.comapIso` (the restricted
subscheme is the fibre product). -/
theorem hilbertTwistRestriction_residue_iso (n d : ℕ) (T : Over (Spec ↧ℂ)) [IsAffine T.left]
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (hflat : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom))
    (y : T.left) :
    let Ty := Over.mk (T.left.fromSpecResidueField y ≫ T.hom)
    let fy : Ty ⟶ T := Over.homMk (T.left.fromSpecResidueField y) rfl
    let Jy := J.comap (productMap (degreeProjectiveSpace n) fy)
    let a := productMap (degreeProjectiveSpace n) fy
    let M := (Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
      (projectiveDegreeTwist n d)
    let My := (Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom Ty.hom)).obj
      (projectiveDegreeTwist n d)
    ∃ (φ : (Scheme.Modules.pullback a).obj M ≅ My)
      (e : (Scheme.Modules.pullback a).obj ((Scheme.Modules.pushforward J.subschemeι).obj
          ((Scheme.Modules.pullback J.subschemeι).obj M)) ≅
        (Scheme.Modules.pushforward Jy.subschemeι).obj
          ((Scheme.Modules.pullback Jy.subschemeι).obj My)),
      (Scheme.Modules.pullback a).map (hilbertTwistRestriction J (projectiveDegreeTwist n d)) ≫
          e.hom =
        φ.hom ≫ hilbertTwistRestriction Jy (projectiveDegreeTwist n d) := by
  intro Ty fy Jy a M My
  obtain ⟨⟨hMq, -, -⟩, -⟩ := hilbertTwistRestriction_flatSections n d T J hflat
  haveI := hMq
  let i := J.subschemeι
  let i' := Jy.subschemeι
  let c := (J.comapIso a).hom ≫ pullback.snd a i
  have sq : IsPullback c i' i a := by
    have h : IsPullback (J.comapIso a).hom i' (pullback.fst a i) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by
        rw [Category.comp_id]
        exact J.comapIso_hom_fst a⟩
    simpa only [c, Category.id_comp] using h.paste_horiz (IsPullback.of_hasPullback a i).flip
  obtain ⟨e₀, he₀⟩ := affineRestriction_pullback_iso i i' c a sq.flip M
  have ha : a ≫ pullback.fst (degreeProjectiveSpace n).hom T.hom =
      pullback.fst (degreeProjectiveSpace n).hom Ty.hom := by
    simp [a, productMap]
  let φ : (Scheme.Modules.pullback a).obj M ≅ My :=
    (Scheme.Modules.pullbackComp a (pullback.fst (degreeProjectiveSpace n).hom T.hom) ≪≫
      Scheme.Modules.pullbackCongr ha).app (projectiveDegreeTwist n d)
  let adj' := Scheme.Modules.pullbackPushforwardAdjunction i'
  refine ⟨φ, e₀ ≪≫ (Scheme.Modules.pushforward i').mapIso
    ((Scheme.Modules.pullback i').mapIso φ), ?_⟩
  calc (Scheme.Modules.pullback a).map (hilbertTwistRestriction J (projectiveDegreeTwist n d)) ≫
        (e₀ ≪≫ (Scheme.Modules.pushforward i').mapIso
          ((Scheme.Modules.pullback i').mapIso φ)).hom
      = ((Scheme.Modules.pullback a).map
          ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) ≫ e₀.hom) ≫
          (Scheme.Modules.pushforward i').map ((Scheme.Modules.pullback i').map φ.hom) :=
        (Category.assoc _ _ _).symm
    _ = adj'.unit.app ((Scheme.Modules.pullback a).obj M) ≫
          (Scheme.Modules.pushforward i').map ((Scheme.Modules.pullback i').map φ.hom) :=
        congrArg (· ≫ (Scheme.Modules.pushforward i').map
          ((Scheme.Modules.pullback i').map φ.hom)) he₀
    _ = φ.hom ≫ adj'.unit.app My := (adj'.unit.naturality φ.hom).symm
    _ = φ.hom ≫ hilbertTwistRestriction Jy (projectiveDegreeTwist n d) := rfl

/-- Unit 2c: the pullback along `a_y` of the kernel `G = ker q` of the
twisted restriction of a Hilbert family flat over an affine test base is the
kernel of the fibre's twisted restriction `qy`.
Source: Hartshorne, Algebraic Geometry (GTM 52, Springer 1977),
III.9.1A and III §9 (flatness over
the base), III §12 (the fibre `X_y`); Atiyah-Macdonald, Introduction to
Commutative Algebra, Proposition 2.19 and Exercise 2.25. -/
theorem hilbertTwistKernel_residue_iso (n d : ℕ) (T : Over (Spec ↧ℂ)) [IsAffine T.left]
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (hflat : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom))
    (y : T.left) :
    let Ty := Over.mk (T.left.fromSpecResidueField y ≫ T.hom)
    let fy : Ty ⟶ T := Over.homMk (T.left.fromSpecResidueField y) rfl
    let Jy := J.comap (productMap (degreeProjectiveSpace n) fy)
    let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
    let qy := hilbertTwistRestriction Jy (projectiveDegreeTwist n d)
    Nonempty ((Scheme.Modules.pullback (productMap (degreeProjectiveSpace n) fy)).obj (kernel q) ≅
      kernel qy) := by
  intro Ty fy Jy q qy
  obtain ⟨⟨hMq, -, -⟩, ⟨hFq, -, hFflat⟩⟩ := hilbertTwistRestriction_flatSections n d T J hflat
  haveI := hMq
  haveI := hFq
  haveI : Epi q := HilbertCohomologyInputsChecks.twistRestriction_epi (d := d) J
  obtain ⟨φ, e, he⟩ := hilbertTwistRestriction_residue_iso n d T J hflat y
  have h₀ := (productMap_isPullback (degreeProjectiveSpace n) fy).flip
  have h₁ : IsPullback (pullback.snd (degreeProjectiveSpace n).hom Ty.hom)
      (productMap (degreeProjectiveSpace n) fy)
      (T.left.fromSpecResidueField y ≫ T.left.isoSpec.hom)
      (pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom) :=
    h₀.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) T.left.isoSpec (by simp) (by simp)
      (by simp [fy]) (by simp)
  haveI hTy : IsAffine Ty.left :=
    inferInstanceAs (IsAffine (Spec (T.left.residueField y)))
  haveI := @kernel_pullback_isIso_of_flatTarget Γ(T.left, ⊤) _ _ _ _ hTy
    (pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom)
    (pullback.snd (degreeProjectiveSpace n).hom Ty.hom) (productMap (degreeProjectiveSpace n) fy)
    (T.left.fromSpecResidueField y ≫ T.left.isoSpec.hom) h₁ _ _ hMq hFq q _ hFflat
  exact ⟨asIso (kernelComparison q (Scheme.Modules.pullback (productMap _ fy))) ≪≫
    kernel.mapIso _ _ φ e he⟩

/-- Application toward unit 4: for a Hilbert family flat over an affine test
base, the fibre module of the kernel `G` on `pullback f (specMap Γ(T, ⊤) κ(𝔭))`,
where unit 4 states its fibre hypothesis, becomes the consumer's `kernel qy`
on `ℙⁿ ×_ℂ Spec κ(y)` after pulling back along the identification of unit 2a. -/
example (n d : ℕ) (T : Over (Spec ↧ℂ)) [IsAffine T.left]
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (hflat : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom))
    (y : T.left) (𝔭 : PrimeSpectrum Γ(T.left, ⊤)) (h𝔭 : T.left.isoSpec.hom y = 𝔭) :
    let f := pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom
    let Ty := Over.mk (T.left.fromSpecResidueField y ≫ T.hom)
    let fy : Ty ⟶ T := Over.homMk (T.left.fromSpecResidueField y) rfl
    let Jy := J.comap (productMap (degreeProjectiveSpace n) fy)
    let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
    let qy := hilbertTwistRestriction Jy (projectiveDegreeTwist n d)
    let g := Scheme.TwoAffineOpenCover.specMap Γ(T.left, ⊤) 𝔭.asIdeal.ResidueField
    ∃ (ε : 𝔭.asIdeal.ResidueField ≃+* T.left.residueField y)
      (e : pullback (degreeProjectiveSpace n).hom Ty.hom ≅ pullback f g),
      e.hom ≫ pullback.snd _ _ = pullback.snd (degreeProjectiveSpace n).hom Ty.hom ≫
        Spec.map (CommRingCat.ofHom (ε : _ →+* T.left.residueField y)) ∧
      Nonempty ((Scheme.Modules.pullback e.hom).obj
        ((Scheme.Modules.pullback (pullback.fst f g)).obj (kernel q)) ≅ kernel qy) := by
  intro f Ty fy Jy q qy g
  obtain ⟨ε, e, h₁, h₂⟩ := hilbertFibre_specResidueField_iso n T y 𝔭 h𝔭
  obtain ⟨ι⟩ := hilbertTwistKernel_residue_iso n d T J hflat y
  refine ⟨ε, e, h₂, ⟨?_⟩⟩
  refine (Scheme.Modules.pullbackComp e.hom (pullback.fst f g)).app (kernel q) ≪≫ ?_
  refine (Scheme.Modules.pullbackCongr h₁).app (kernel q) ≪≫ ?_
  exact ι

/-- Falsification check for unit 2c: `ℤ/2` is not flat over `ℤ`, so the
flatness hypothesis of `kernel_pullback_isIso_of_flatTarget` is a real
restriction. For `X = Spec ℤ`, `q : 𝒪 ⟶ i_* 𝒪` the restriction to the closed
point `i : Spec 𝔽₂ ⟶ Spec ℤ` and the base change `b = i`, the target has
sections `ℤ/2`; the pulled-back kernel `(2) ⊗ 𝔽₂ ≅ 𝔽₂` is not zero, while
`i^* q` is an isomorphism with zero kernel. -/
theorem zmodTwo_not_flat : ¬ Module.Flat ℤ (ZMod 2) := by
  intro h
  have hreg : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero two_ne_zero)
  have h1 : (1 : ZMod 2) = 0 :=
    hreg (show (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2) by decide)
  exact absurd h1 (by decide)

open scoped TensorProduct in
/-- Falsification check for unit 2c, at the level of modules: dropping the
flatness of the target breaks the conclusion. For `R = ℤ`, the sequence
`0 → (2) → ℤ → ℤ/2 → 0` has target `ℤ/2`, which is not flat over `ℤ`, and
after `⊗_ℤ 𝔽₂` the inclusion `(2) ⊗ 𝔽₂ ⟶ ℤ ⊗ 𝔽₂` is not injective: the
generator `2 ⊗ 1` of `(2) ⊗ 𝔽₂ ≅ 𝔽₂` is not zero, while its image
`2 ⊗ 1 = 1 ⊗ 2 = 0` is zero. On `Spec ℤ` with the affine base change
`Spec 𝔽₂ ⟶ Spec ℤ`, this is the statement that `a^* (ker q) ⟶ ker (a^* q)`
fails to be injective, so it is not an isomorphism. -/
theorem twoIdeal_rTensor_zmodTwo_not_injective :
    ¬ Function.Injective ((Ideal.span {(2 : ℤ)}).subtype.rTensor (ZMod 2)) := by
  intro hinj
  let x : Submodule.span ℤ {(2 : ℤ)} := ⟨2, Submodule.mem_span_singleton_self 2⟩
  let e : (Submodule.span ℤ {(2 : ℤ)}) ⊗[ℤ] ZMod 2 ≃ₗ[ℤ] ZMod 2 :=
    ((LinearEquiv.toSpanNonzeroSingleton ℤ ℤ (2 : ℤ) two_ne_zero).symm.rTensor (ZMod 2)).trans
      (TensorProduct.lid ℤ (ZMod 2))
  have h1 : (LinearEquiv.toSpanNonzeroSingleton ℤ ℤ (2 : ℤ) two_ne_zero).symm x = 1 := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.toSpanNonzeroSingleton_one]
  have he : e (x ⊗ₜ[ℤ] (1 : ZMod 2)) = 1 := by
    first
    | (simp [e, h1]; done)
    | (show TensorProduct.lid ℤ (ZMod 2)
          ((LinearEquiv.toSpanNonzeroSingleton ℤ ℤ (2 : ℤ) two_ne_zero).symm x ⊗ₜ[ℤ]
            (1 : ZMod 2)) = 1
       rw [h1, TensorProduct.lid_tmul, one_smul])
  have hx : x ⊗ₜ[ℤ] (1 : ZMod 2) ≠ 0 := by
    intro h0
    have h2 := congrArg e h0
    rw [he, LinearEquiv.map_zero] at h2
    exact absurd h2 (by decide)
  apply hx
  apply hinj
  rw [map_zero, LinearMap.rTensor_tmul, Submodule.subtype_apply]
  change (2 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2) = 0
  rw [show (2 : ℤ) = (2 : ℤ) • (1 : ℤ) by simp, TensorProduct.smul_tmul,
    show (2 : ℤ) • (1 : ZMod 2) = 0 by decide, TensorProduct.tmul_zero]

#print axioms hilbertFibre_specResidueField_iso
#print axioms hilbertTwistRestriction_residue_iso
#print axioms hilbertTwistKernel_residue_iso
#print axioms zmodTwo_not_flat
#print axioms twoIdeal_rTensor_zmodTwo_not_injective

end HodgeLean.Foundations.Library.Hilbert
