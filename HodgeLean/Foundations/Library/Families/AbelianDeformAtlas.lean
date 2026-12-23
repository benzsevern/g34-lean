module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeLean.Foundations.Library.Families.AbelianDeformAffine
import HodgeLean.Foundations.Library.Families.AbelianDeformAtlasAffine
import HodgeLean.Foundations.Library.Families.AbelianDeformChartReduce
import HodgeLean.Ported.Hironaka.Scheme.Smooth.SmoothAmbientLift
import HodgeLean.Ported.Hironaka.Scheme.Smooth.StandardChart
import HodgeLean.Ported.Hironaka.Scheme.IdealSheaf.Derivative.BaseChange
import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-! Finite affine charts for square-zero lifts of smooth schemes. -/

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformAtlas

universe u

variable {R' R : Type u} [CommRing R'] [CommRing R]
variable {X : Scheme.{u}}

open AbelianDeformGluing

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)

private theorem exists_standardSmooth_cover
    (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [QuasiCompact f] :
    ∃ K : X.OrderedAffineCover, ∀ i,
      (f.appLE ⊤ (K.U i) le_top).hom.IsStandardSmooth := by
  classical
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have H (x : X) : ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧
      (f.appLE ⊤ V le_top).hom.IsStandardSmooth := by
    obtain ⟨V, hV, hx, _⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) (x := x)
      (by trivial)
    have e : V ≤ f ⁻¹ᵁ ⊤ := by rw [Scheme.Hom.preimage_top]; exact le_top
    obtain ⟨t, ht, hstd⟩ :=
      exists_basicOpen_isStandardSmooth_appLE f (isAffineOpen_top _) hV e hx
    exact ⟨X.basicOpen t, hV.basicOpen t, ht, hstd⟩
  choose V hV hx hstd using H
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).2) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let order := Fintype.equivFin (↥s)
  refine ⟨{
    ι := ↥s
    instLinearOrder := LinearOrder.lift' order order.injective
    U := fun i => V i
    isAffineOpen := fun i => hV i
    iSup_eq_top := top_unique ?_
  }, fun i => hstd i⟩
  intro x _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨his, hix⟩ := Set.mem_iUnion.mp hi
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, his⟩, hix⟩

private theorem exists_chartLift
    (π : R' →+* R) (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    {U : X.Opens} (hU : IsAffineOpen U)
    (hstd : (f.appLE ⊤ U le_top).hom.IsStandardSmooth) :
    Nonempty (ChartLift f π U) := by
  let R₀ := Spec (CommRingCat.of R)
  let R₁ := Spec (CommRingCat.of R')
  let b : R₀ ⟶ R₁ := σ[π]
  haveI : IsClosedImmersion b := IsClosedImmersion.spec_of_surjective _ hπ
  have hker : RingHom.ker π ≤ nilradical R' := by
    intro a ha
    refine ⟨2, ?_⟩
    rw [pow_two]
    exact Ideal.mem_bot.mp (hI ▸ Ideal.mul_mem_mul ha ha)
  haveI : Surjective b := ⟨(PrimeSpectrum.isHomeomorph_comap π
    (fun y => ⟨1, Nat.one_pos, by rw [pow_one]; exact RingHom.mem_range.mpr (hπ y)⟩) hker).surjective⟩
  have hb : b ⁻¹ᵁ (⊤ : R₁.Opens) = (⊤ : R₀.Opens) := b.preimage_top
  have e : U ≤ f ⁻¹ᵁ (b ⁻¹ᵁ (⊤ : R₁.Opens)) := by
    rw [hb, f.preimage_top]
    exact le_top
  have hstd' : (f.appLE (b ⁻¹ᵁ (⊤ : R₁.Opens)) U e).hom.IsStandardSmooth := by
    change (f.appLE ⊤ U le_top).hom.IsStandardSmooth
    exact hstd
  obtain ⟨Y, hY, g, hg, _, j, hj, sq⟩ :=
    exists_affine_ambient f b (isAffineOpen_top R₁) hU e hstd'
  let g' : Y ⟶ R₁ := g ≫ (⊤ : R₁.Opens).ι
  haveI : Smooth g := hg
  have hbottom : IsPullback (b.resLE ⊤ (b ⁻¹ᵁ (⊤ : R₁.Opens)) le_rfl)
      (b ⁻¹ᵁ (⊤ : R₁.Opens)).ι (⊤ : R₁.Opens).ι b := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    exact isPullback_morphismRestrict b ⊤
  have sq' : IsPullback j (U.ι ≫ f) g' b := by
    simpa only [g', Scheme.Hom.resLE_comp_ι] using sq.paste_vert hbottom
  haveI : Surjective j :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective) sq'.flip inferInstance
  let φ : (U : Scheme.{u}) ≃ₜ Y :=
    (Equiv.ofBijective j ⟨j.isClosedEmbedding.injective, j.surjective⟩)
      |>.toHomeomorphOfContinuousClosed j.continuous j.isClosedEmbedding.isClosedMap
  refine ⟨{
    lift := ⟨Y, g', j, sq', inferInstance⟩
    affine := hY
    liftOpen := {
      toFun := fun W => φ.opensCongr (U.ι ⁻¹ᵁ W.val)
      monotone' := fun _ _ h => φ.opensCongr.monotone (U.ι.preimage_mono h)
    }
    liftOpen_top := ?_
    liftOpen_reduce := ?_
  }⟩
  · change φ.opensCongr (U.ι ⁻¹ᵁ U) = ⊤
    rw [Scheme.Opens.ι_preimage_self, OrderIso.map_top]
  · intro W h
    exact φ.opensCongr.symm_apply_apply (U.ι ⁻¹ᵁ W)

variable {π : R' →+* R} {f : X ⟶ Spec (CommRingCat.of R)}
variable {U W : X.Opens} (C : ChartLift f π U) (h : W ≤ U)

private theorem isAffineOpen_liftOpen_of_squareZero_aux
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (hW : IsAffineOpen W) : IsAffineOpen (C.liftOpen ⟨W, h⟩) := by
  have hker : RingHom.ker π ≤ nilradical R' := by
    intro a ha
    refine ⟨2, ?_⟩
    rw [pow_two]
    exact Ideal.mem_bot.mp (hI ▸ Ideal.mul_mem_mul ha ha)
  haveI : Surjective σ[π] := ⟨(PrimeSpectrum.isHomeomorph_comap π
    (fun y => ⟨1, Nat.one_pos, by rw [pow_one]; exact RingHom.mem_range.mpr (hπ y)⟩)
    hker).surjective⟩
  haveI : IsAffine C.lift.Y := C.affine
  haveI : IsClosedImmersion σ[π] := IsClosedImmersion.spec_of_surjective _ hπ
  haveI : IsClosedImmersion C.lift.reduction :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
      C.lift.pullback.flip inferInstance
  haveI : Surjective C.lift.reduction :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
      C.lift.pullback.flip inferInstance
  apply AbelianDeformAtlasAffine.isAffineOpen_of_surjective_closedImmersion C.lift.reduction
  rw [C.liftOpen_reduce]
  have himage : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr h]
  apply U.ι.isAffineOpen_iff_of_isOpenImmersion.mp
  rwa [himage]

/-- The open of a square-zero thickening corresponding to an affine open is affine.
Source: Stacks Project, Lemma 37.2.3 (Tag 06AD, checked against source). -/
theorem isAffineOpen_liftOpen_of_squareZero
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (hW : IsAffineOpen W) : IsAffineOpen (C.liftOpen ⟨W, h⟩) :=
  isAffineOpen_liftOpen_of_squareZero_aux C h hπ hI hW

private theorem subopenReduction_sections_pushout
    (hV : IsAffineOpen (C.liftOpen ⟨W, h⟩)) :
    IsPushout (CommRingCat.ofHom π)
      ((Scheme.ΓSpecIso (.of R')).inv ≫ C.lift.g.appLE ⊤ (C.liftOpen ⟨W, h⟩) le_top)
      ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ W le_top) (C.reduce h) := by
  let V := C.liftOpen ⟨W, h⟩
  haveI : IsAffine (V : Scheme.{u}) := hV
  exact (isPushout_appTop_of_isPullback (ChartLift.reduceOpen_isPullback C h)).flip.of_iso
    (Scheme.ΓSpecIso (.of R')) (Scheme.ΓSpecIso (.of R)) V.topIso W.topIso
    (Scheme.ΓSpecIso_naturality _) (by
      rw [Iso.hom_inv_id_assoc]
      exact Scheme.Opens.ι_comp_appTop_topIso_hom C.lift.g V)
    (by
      rw [Iso.hom_inv_id_assoc]
      exact Scheme.Opens.ι_comp_appTop_topIso_hom f W)
    (ChartLift.reduceOpen_appTop C h)

private theorem exists_idealCoefficient {T B S : Type u} [CommRing T] [CommRing B] [CommRing S]
    [Algebra T B] [Algebra T S] [Module.Flat T B] (I : Ideal T) (hI : I * I = ⊥)
    (q : B →ₐ[T] S) (hq : Function.Surjective q)
    (hk : RingHom.ker (q : B →+* S) = I.map (algebraMap T B)) :
    ∃ coeff : S ⊗[T] I →ₗ[T] B,
      (∀ x a, coeff (q x ⊗ₜ[T] a) = x * algebraMap T B a.val) ∧
      Function.Injective coeff ∧ Set.range coeff = (RingHom.ker (q : B →+* S) : Set B) := by
  let lig := (TensorProduct.lid T B).toLinearMap.comp (I.subtype.rTensor B)
  let τ := TensorProduct.comm T B I
  let m := lig.comp τ.toLinearMap
  have hm (x : B) (a : I) : m (x ⊗ₜ[T] a) = x * algebraMap T B a.val := by
    change (a.val • x) = _
    rw [Algebra.smul_def, mul_comm]
  have hmi : Function.Injective m := (TensorProduct.lid T B).injective.comp
    ((Module.Flat.rTensor_preserves_injective_linearMap _ I.injective_subtype).comp τ.injective)
  have hzero (x : LinearMap.ker q.toLinearMap) (a : I) :
      m (x.val ⊗ₜ[T] a) = 0 := by
    rw [hm]
    have hx : x.val ∈ I.map (algebraMap T B) := hk ▸ x.property
    have ha := Ideal.mem_map_of_mem (algebraMap T B) a.property
    have hmul := Ideal.mul_mem_mul hx ha
    rwa [← Ideal.map_mul, hI, Ideal.map_bot, Ideal.mem_bot] at hmul
  have hqti : Function.Injective (q.toLinearMap.rTensor I) := by
    rw [← LinearMap.ker_eq_bot, (rTensor_exact I q.toLinearMap.exact_subtype_ker_map
      hq).linearMap_ker_eq, LinearMap.range_eq_bot]
    apply LinearMap.ext
    intro x
    apply hmi
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | tmul x a => simpa only [LinearMap.rTensor_tmul, Submodule.subtype_apply, map_zero,
        LinearMap.zero_apply] using hzero x a
    | add x y hx hy =>
      simp only [map_add, LinearMap.zero_apply] at hx hy ⊢
      rw [hx, hy]
  let e := LinearEquiv.ofBijective (q.toLinearMap.rTensor I)
    ⟨hqti, LinearMap.rTensor_surjective I hq⟩
  refine ⟨m.comp e.symm.toLinearMap, fun x a => ?_, hmi.comp e.symm.injective, ?_⟩
  · exact (congrArg m (e.symm_apply_apply (x ⊗ₜ[T] a))).trans (hm x a)
  · have hr : Set.range e.symm = Set.univ := Set.range_eq_univ.mpr e.symm.surjective
    rw [LinearMap.coe_comp, LinearEquiv.coe_coe, Set.range_comp, hr, Set.image_univ]
    change (LinearMap.range m : Set B) = _
    have hmrange : LinearMap.range m = (RingHom.ker (q : B →+* S)).restrictScalars T := by
      dsimp only [m, lig]
      rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr τ.surjective),
        LinearMap.range_comp, Submodule.map_range_rTensor_subtype_lid, Ideal.smul_top_eq_map, hk]
    exact congrArg (fun M : Submodule T B => (M : Set B)) hmrange

local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

private theorem exists_subopenBaseChange
    (hV : IsAffineOpen (C.liftOpen ⟨W, h⟩)) :
    letI := π.toAlgebra
    letI := sectionAlg C.lift.g (C.liftOpen ⟨W, h⟩)
    letI := sectionAlg f W
    ∃ e : (R ⊗[R'] Γ(C.lift.Y, C.liftOpen ⟨W, h⟩)) ≃ₐ[R] Γ(X, W),
      ∀ b, e (1 ⊗ₜ[R'] b) = (C.reduce h).hom b := by
  let B := Γ(C.lift.Y, C.liftOpen ⟨W, h⟩)
  let S := Γ(X, W)
  letI := π.toAlgebra
  letI := sectionAlg C.lift.g (C.liftOpen ⟨W, h⟩)
  letI := sectionAlg f W
  have H := subopenReduction_sections_pushout C h hV
  have Htensor := CommRingCat.isPushout_tensorProduct R' R B
  let e := Htensor.isoIsPushout _ _ H
  have he₁ := IsPushout.inl_isoIsPushout_hom (CommRingCat.of R) B Htensor H
  have he₂ := IsPushout.inr_isoIsPushout_hom (CommRingCat.of R) B Htensor H
  refine ⟨{
    __ := e.commRingCatIsoToRingEquiv
    commutes' := fun r => congrArg (fun a : CommRingCat.of R ⟶ S => a.hom r) he₁
  }, fun b => congrArg (fun a : B ⟶ S => a.hom b) he₂⟩

private theorem ownBase_smooth (hV : IsAffineOpen (C.liftOpen ⟨W, h⟩)) :
    letI := sectionAlg C.lift.g (C.liftOpen ⟨W, h⟩)
    Algebra.Smooth R' Γ(C.lift.Y, C.liftOpen ⟨W, h⟩) := by
  letI := sectionAlg C.lift.g (C.liftOpen ⟨W, h⟩)
  exact (RingHom.smooth_algebraMap).mp (RingHom.Smooth.respectsIso.2 _
    (Scheme.ΓSpecIso (CommRingCat.of R')).symm.commRingCatIsoToRingEquiv
    (Smooth.smooth_appLE C.lift.g (isAffineOpen_top _) hV le_top))

private theorem reduction_commutes (hV : IsAffineOpen (C.liftOpen ⟨W, h⟩)) :
    letI := sectionAlg C.lift.g (C.liftOpen ⟨W, h⟩)
    letI := sectionAlg (f ≫ σ[π]) W
    ∀ r : R', (C.reduce h).hom (algebraMap R' _ r) = algebraMap R' Γ(X, W) r := by
  letI := sectionAlg C.lift.g (C.liftOpen ⟨W, h⟩)
  letI := sectionAlg (f ≫ σ[π]) W
  have hbase :
      (Scheme.ΓSpecIso (CommRingCat.of R')).inv ≫ (f ≫ σ[π]).appLE ⊤ W le_top =
        CommRingCat.ofHom π ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ W le_top := by
    rw [← Scheme.Hom.appLE_comp_appLE f σ[π] ⊤ ⊤ W le_top le_top, ← Category.assoc]
    change (Scheme.ΓSpecIso (CommRingCat.of R')).inv ≫ (σ[π]).appTop ≫
      f.appLE ⊤ W le_top = _
    rw [Scheme.ΓSpecIso_inv_naturality_assoc]
  intro r
  change (((Scheme.ΓSpecIso (CommRingCat.of R')).inv ≫ C.lift.g.appLE ⊤
    (C.liftOpen ⟨W, h⟩) le_top) ≫ C.reduce h).hom r = _
  exact congrArg (fun a : CommRingCat.of R' ⟶ Γ(X, W) => a.hom r)
    ((subopenReduction_sections_pushout C h hV).w.symm.trans hbase.symm)

/-- Affine opens of a lifted chart identify the base ideal tensor with the reduction kernel.
Source: Stacks Project, Lemma 10.39.5 (Tag 00HD, checked against source). -/
theorem nonempty_idealSections_of_affine_liftOpen
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (hV : IsAffineOpen (C.liftOpen ⟨W, h⟩)) :
    Nonempty (IdealSections C h) := by
  let B := Γ(C.lift.Y, C.liftOpen ⟨W, h⟩)
  let S := Γ(X, W)
  let I := RingHom.ker π
  letI := π.toAlgebra
  letI := sectionAlg f W
  letI := sectionAlg (f ≫ σ[π]) W
  letI := sectionAlg C.lift.g (C.liftOpen ⟨W, h⟩)
  let q : B →ₐ[R'] S := {
    __ := (C.reduce h).hom
    commutes' := reduction_commutes C h hV
  }
  haveI : Algebra.Smooth R' B := ownBase_smooth C h hV
  haveI : Module.Flat R' B := Algebra.Smooth.flat R' B
  obtain ⟨e, he⟩ := exists_subopenBaseChange C h hV
  let e₀ : (R' ⧸ I) ≃ₐ[R'] R := {
    __ := π.quotientKerEquivOfSurjective hπ
    commutes' := fun _ => rfl
  }
  let e₁ : (B ⧸ I.map (algebraMap R' B)) ≃+* S :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toRingEquiv.trans
      ((Algebra.TensorProduct.congr e₀ (AlgEquiv.refl : B ≃ₐ[R'] B)).toRingEquiv.trans e.toRingEquiv)
  have he₁ (b : B) : e₁ (Ideal.Quotient.mk _ b) = q b := by
    change e (Algebra.TensorProduct.congr e₀ (AlgEquiv.refl : B ≃ₐ[R'] B)
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I (Ideal.Quotient.mk _ b))) = _
    rw [Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul]
    change e (e₀ 1 ⊗ₜ[R'] b) = q b
    rw [map_one]
    exact he b
  have hq : Function.Surjective q := fun s => by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (e₁.symm s)
    exact ⟨b, by rw [← he₁, hb, e₁.apply_symm_apply]⟩
  have hk : RingHom.ker (q : B →+* S) = I.map (algebraMap R' B) := by
    ext b
    rw [RingHom.mem_ker]
    change q b = 0 ↔ _
    rw [← he₁, ← e₁.map_zero, e₁.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨coeff, hm, hi, hr⟩ := exists_idealCoefficient I hI q hq hk
  exact ⟨⟨hq, coeff, hm, hi, hr⟩⟩

/-- A finite ordered affine cover whose charts have marked smooth affine lifts.
Source: Kollár, *Lectures on Resolution of Singularities* (2007), Lemma 41 Unit 2. -/
theorem exists_finite_chartLifts
    (π : R' →+* R) (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [QuasiCompact f] :
    ∃ K : X.OrderedAffineCover, Nonempty (∀ i, ChartLift f π (K.U i)) := by
  classical
  obtain ⟨K, hK⟩ := exists_standardSmooth_cover f
  exact ⟨K, ⟨fun i => (exists_chartLift π hπ hI f (K.isAffineOpen i) (hK i)).some⟩⟩

private theorem subopenReduction_surjective
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥) :
    Function.Surjective (C.reduceOpen h) := by
  have hker : RingHom.ker π ≤ nilradical R' := by
    intro a ha
    refine ⟨2, ?_⟩
    rw [pow_two]
    exact Ideal.mem_bot.mp (hI ▸ Ideal.mul_mem_mul ha ha)
  haveI : Surjective σ[π] := ⟨(PrimeSpectrum.isHomeomorph_comap π
    (fun y => ⟨1, Nat.one_pos, by rw [pow_one]; exact RingHom.mem_range.mpr (hπ y)⟩)
    hker).surjective⟩
  haveI : Surjective (C.reduceOpen h) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
      (ChartLift.reduceOpen_isPullback C h).flip inferInstance
  exact (C.reduceOpen h).surjective

private noncomputable def sectionsIso {Y Z : Scheme.{u}} {V : Y.Opens} {T : Z.Opens}
    (e : (V : Scheme.{u}) ≅ (T : Scheme.{u})) : Γ(Z, T) ≅ Γ(Y, V) :=
  T.topIso.symm ≪≫ Scheme.Γ.mapIso e.op ≪≫ V.topIso

private theorem sectionsIso_hom {Y Z : Scheme.{u}} {V : Y.Opens} {T : Z.Opens}
    (e : (V : Scheme.{u}) ≅ (T : Scheme.{u})) :
    (sectionsIso e).hom = T.topIso.inv ≫ e.hom.appTop ≫ V.topIso.hom :=
  rfl

private noncomputable def isoOfSections {Y Z : Scheme.{u}} {V : Y.Opens} {T : Z.Opens}
    (hV : IsAffineOpen V) (hT : IsAffineOpen T) (r : Γ(Z, T) ≅ Γ(Y, V)) :
    (V : Scheme.{u}) ≅ (T : Scheme.{u}) :=
  hV.isoSpec ≪≫ Scheme.Spec.mapIso r.op ≪≫ hT.isoSpec.symm

private theorem sectionsIso_isoOfSections_hom
    {Y Z : Scheme.{u}} {V : Y.Opens} {T : Z.Opens}
    (hV : IsAffineOpen V) (hT : IsAffineOpen T) (r : Γ(Z, T) ≅ Γ(Y, V)) :
    (sectionsIso (isoOfSections hV hT r)).hom = r.hom := by
  let e := isoOfSections hV hT r
  have he : e.hom ≫ T.toSpecΓ = V.toSpecΓ ≫ Spec.map r.hom := by
    change (hV.isoSpec.hom ≫ (Spec.map r.hom ≫ hT.isoSpec.inv)) ≫
      hT.isoSpec.hom = _
    simp only [Category.assoc, IsAffineOpen.isoSpec_hom,
      IsAffineOpen.isoSpec_inv_toSpecΓ, Category.comp_id]
  have he' := congrArg (fun a : (V : Scheme.{u}) ⟶ Spec Γ(Z, T) => a.appTop) he
  simp only [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop,
    Category.assoc, Scheme.ΓSpecIso_naturality_assoc] at he'
  rw [cancel_epi] at he'
  rw [sectionsIso_hom, ← Category.assoc, he', Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

private theorem overlapIso_of_squareZero {U' : X.Opens} (D : ChartLift f π U')
    (k : W ≤ U') (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (hW : IsAffineOpen W) :
    ∃ e : (C.liftOpen ⟨W, h⟩ : Scheme.{u}) ≅ (D.liftOpen ⟨W, k⟩ : Scheme.{u}),
      e.hom ≫ (D.liftOpen ⟨W, k⟩).ι ≫ D.lift.g = (C.liftOpen ⟨W, h⟩).ι ≫ C.lift.g ∧
      C.reduceOpen h ≫ e.hom = D.reduceOpen k := by
  let V := C.liftOpen ⟨W, h⟩
  let T := D.liftOpen ⟨W, k⟩
  have hV : IsAffineOpen V := isAffineOpen_liftOpen_of_squareZero C h hπ hI hW
  have hT : IsAffineOpen T := isAffineOpen_liftOpen_of_squareZero D k hπ hI hW
  letI := π.toAlgebra
  letI := sectionAlg C.lift.g V
  letI := sectionAlg D.lift.g T
  letI := sectionAlg f W
  letI : Algebra.Smooth R' Γ(C.lift.Y, V) := ownBase_smooth C h hV
  letI : Algebra.Smooth R' Γ(D.lift.Y, T) := ownBase_smooth D k hT
  obtain ⟨eV, heV⟩ := exists_subopenBaseChange C h hV
  obtain ⟨eT, heT⟩ := exists_subopenBaseChange D k hT
  obtain ⟨r, hr⟩ := AbelianDeformAffine.exists_affine_overlap_lift_iso_of_squareZero
    hπ hI (eT.trans eV.symm)
  let rIso : Γ(D.lift.Y, T) ≅ Γ(C.lift.Y, V) := r.toRingEquiv.toCommRingCatIso
  let e := isoOfSections hV hT rIso
  have he := sectionsIso_isoOfSections_hom hV hT rIso
  rw [sectionsIso_hom] at he
  have he' : e.hom.appTop ≫ V.topIso.hom = T.topIso.hom ≫ rIso.hom := by
    rw [← he, Iso.hom_inv_id_assoc]
  have hbase : D.lift.g.appLE ⊤ T le_top ≫ rIso.hom = C.lift.g.appLE ⊤ V le_top := by
    rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of R')).inv, ← Category.assoc]
    apply CommRingCat.Hom.ext
    exact RingHom.ext r.commutes
  have hred : rIso.hom ≫ C.reduce h = D.reduce k := by
    apply CommRingCat.Hom.ext
    apply RingHom.ext
    intro x
    have hx := congrArg eV (hr x)
    change eV (eV.symm (eT (1 ⊗ₜ[R'] x))) = eV (1 ⊗ₜ[R'] r x) at hx
    rw [AlgEquiv.apply_symm_apply, heT, heV] at hx
    exact hx.symm
  refine ⟨e, ?_, ?_⟩
  · apply AlgebraicGeometry.ext_of_isAffine
    rw [← cancel_mono V.topIso.hom, Scheme.Hom.comp_appTop, Category.assoc, he',
      ← Category.assoc, Scheme.Opens.ι_comp_appTop_topIso_hom,
      Scheme.Opens.ι_comp_appTop_topIso_hom, hbase]
  · haveI : IsAffine (T : Scheme.{u}) := hT
    apply AlgebraicGeometry.ext_of_isAffine
    rw [← cancel_mono W.topIso.hom, Scheme.Hom.comp_appTop, Category.assoc,
      ChartLift.reduceOpen_appTop D k, ChartLift.reduceOpen_appTop C h,
      ← Category.assoc, he', Category.assoc, hred]

private theorem subopenReduction_homOfLE {V : X.Opens} (e : V ≤ W) :
    C.reduceOpen (e.trans h) ≫ C.lift.Y.homOfLE (C.liftOpen.monotone e) =
      X.homOfLE e ≫ C.reduceOpen h := by
  rw [← cancel_mono (C.liftOpen ⟨W, h⟩).ι, Category.assoc, Scheme.homOfLE_ι,
    ChartLift.reduceOpen_ι, Category.assoc, ChartLift.reduceOpen_ι, ← Category.assoc]
  congr 1
  rw [← cancel_mono U.ι, Scheme.homOfLE_ι, Category.assoc,
    Scheme.homOfLE_ι, Scheme.homOfLE_ι]

private theorem range_comp_surj {Y Z T : Scheme.{u}} (a : Y ⟶ Z) (b : Z ⟶ T)
    (ha : Function.Surjective a) : Set.range (a ≫ b) = Set.range b := by
  change Set.range (b ∘ a) = Set.range b
  rw [Set.range_comp, Set.range_eq_univ.mpr ha, Set.image_univ]

private theorem exists_restrictionIso {U' : X.Opens} (D : ChartLift f π U') (k : W ≤ U')
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (E : (C.liftOpen ⟨W, h⟩ : Scheme.{u}) ≅ (D.liftOpen ⟨W, k⟩ : Scheme.{u}))
    (hr : C.reduceOpen h ≫ E.hom = D.reduceOpen k)
    {V : X.Opens} (e : V ≤ W) :
    ∃ E' : (C.liftOpen ⟨V, e.trans h⟩ : Scheme.{u}) ≅
        (D.liftOpen ⟨V, e.trans k⟩ : Scheme.{u}),
      E'.hom ≫ D.lift.Y.homOfLE (D.liftOpen.monotone e) =
        C.lift.Y.homOfLE (C.liftOpen.monotone e) ≫ E.hom := by
  let i : (C.liftOpen ⟨V, e.trans h⟩ : Scheme.{u}) ⟶ (C.liftOpen ⟨W, h⟩ : Scheme.{u}) :=
    C.lift.Y.homOfLE (C.liftOpen.monotone e)
  let j : (D.liftOpen ⟨V, e.trans k⟩ : Scheme.{u}) ⟶ (D.liftOpen ⟨W, k⟩ : Scheme.{u}) :=
    D.lift.Y.homOfLE (D.liftOpen.monotone e)
  have hi : C.reduceOpen (e.trans h) ≫ (i ≫ E.hom) =
      D.reduceOpen (e.trans k) ≫ j := by
    rw [← Category.assoc, subopenReduction_homOfLE C h e, Category.assoc, hr,
      ← subopenReduction_homOfLE D k e]
  have hrange : Set.range (i ≫ E.hom) = Set.range j := by
    rw [← range_comp_surj _ _ (subopenReduction_surjective C (e.trans h) hπ hI),
      hi, range_comp_surj _ _ (subopenReduction_surjective D (e.trans k) hπ hI)]
  haveI : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (C.lift.Y.homOfLE _))
  haveI : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (D.lift.Y.homOfLE _))
  exact ⟨IsOpenImmersion.isoOfRangeEq _ _ hrange, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩

private theorem topIso_restrict {Y : Scheme.{u}} {U V : Y.Opens} (e : V ≤ U) :
    U.topIso.hom ≫ Y.presheaf.map (homOfLE e).op = (Y.homOfLE e).appTop ≫ V.topIso.hom := by
  let q : ⊤ ≤ Y.homOfLE e ⁻¹ᵁ ⊤ := le_of_eq (Y.homOfLE e).preimage_top.symm
  let k : V.ι ''ᵁ ⊤ ≤ U.ι ''ᵁ ⊤ :=
    (V.ι.image_mono q).trans (Y.ι_image_homOfLE_le_ι_image e ⊤)
  have happ : (Y.homOfLE e).appTop = (Y.homOfLE e).appLE ⊤ ⊤ q :=
    Scheme.Hom.app_eq_appLE _
  have hmap : (Y.homOfLE e).appTop = Y.presheaf.map (homOfLE k).op :=
    happ.trans (Scheme.homOfLE_appLE e ⊤ ⊤ q)
  let a := (eqToIso U.ι_image_top.symm).op.hom
  let b := (eqToIso V.ι_image_top.symm).op.hom
  let m := (homOfLE e).op
  let n := (homOfLE k).op
  calc
    _ = Y.presheaf.map a ≫ Y.presheaf.map m := rfl
    _ = Y.presheaf.map (a ≫ m) := (Y.presheaf.map_comp a m).symm
    _ = Y.presheaf.map (n ≫ b) := congrArg (fun c : op (U.ι ''ᵁ ⊤) ⟶ op V =>
      Y.presheaf.map c) (Subsingleton.elim _ _)
    _ = Y.presheaf.map n ≫ Y.presheaf.map b := Y.presheaf.map_comp n b
    _ = _ := congrArg (fun c => c ≫ V.topIso.hom) hmap.symm

/-- Pairwise affine overlap isomorphisms give compatible section maps on all subopens.
Source: Stacks Project, Lemma 37.2.3 (Tag 06AD, checked against source). -/
theorem nonempty_transitions_of_squareZero
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    [IsSeparated f] {K : X.OrderedAffineCover} (A : LiftAtlas π f K) :
    Nonempty A.Transitions := by
  classical
  let overlap (i j : K.ι) := K.U i ⊓ K.U j
  have hO (i j : K.ι) : IsAffineOpen (overlap i j) :=
    Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated f (K.isAffineOpen i) (K.isAffineOpen j)
  choose E hbase hred using fun i j => overlapIso_of_squareZero (A.chart i)
    (inf_le_left : overlap i j ≤ K.U i) (A.chart j) inf_le_right hπ hI (hO i j)
  let inc (i : K.ι) {V W : X.Opens} (e : V ≤ W) (h : W ≤ K.U i) :
      ((A.chart i).liftOpen ⟨V, e.trans h⟩ : Scheme.{u}) ⟶
        ((A.chart i).liftOpen ⟨W, h⟩ : Scheme.{u}) :=
    (A.chart i).lift.Y.homOfLE ((A.chart i).liftOpen.monotone e)
  have inc_ι (a : K.ι) {V W : X.Opens} (e : V ≤ W) (h : W ≤ K.U a) :
      inc a e h ≫ ((A.chart a).liftOpen ⟨W, h⟩).ι =
        ((A.chart a).liftOpen ⟨V, e.trans h⟩).ι :=
    Scheme.homOfLE_ι _ ((A.chart a).liftOpen.monotone e)
  have inc_ι_assoc (a : K.ι) {V W : X.Opens} (e : V ≤ W) (h : W ≤ K.U a)
      {Z : Scheme.{u}} (g : (A.chart a).lift.Y ⟶ Z) :
      inc a e h ≫ ((A.chart a).liftOpen ⟨W, h⟩).ι ≫ g =
        ((A.chart a).liftOpen ⟨V, e.trans h⟩).ι ≫ g :=
    Scheme.homOfLE_ι_assoc _ ((A.chart a).liftOpen.monotone e) g
  choose F hF using fun i j (W : X.Opens) (hi : W ≤ K.U i) (hj : W ≤ K.U j) =>
    exists_restrictionIso (A.chart i) inf_le_left (A.chart j) inf_le_right
      hπ hI (E i j) (hred i j) (le_inf hi hj)
  have fac (i j : K.ι) (W : X.Opens) (hi : W ≤ K.U i) (hj : W ≤ K.U j) :
      (F i j W hi hj).hom ≫ inc j (le_inf hi hj) inf_le_right =
        inc i (le_inf hi hj) inf_le_left ≫ (E i j).hom :=
    hF i j W hi hj
  refine ⟨{
    app := fun i j W hi hj => sectionsIso (F i j W hi hj)
    overBase := ?_
    reduce := ?_
    restrict := ?_
  }⟩
  · intro i j W hi hj
    let V := (A.chart i).liftOpen ⟨W, hi⟩
    let T := (A.chart j).liftOpen ⟨W, hj⟩
    let O := (A.chart j).liftOpen ⟨overlap i j, inf_le_right⟩
    have hb : (F i j W hi hj).hom ≫ T.ι ≫ (A.chart j).lift.g =
        V.ι ≫ (A.chart i).lift.g := by
      calc
        _ = (F i j W hi hj).hom ≫ inc j (le_inf hi hj) inf_le_right ≫
            O.ι ≫ (A.chart j).lift.g := by
          rw [inc_ι_assoc j (le_inf hi hj) inf_le_right]
        _ = _ := by
          rw [← Category.assoc, fac i j W hi hj, Category.assoc, hbase i j,
            inc_ι_assoc i (le_inf hi hj) inf_le_left]
    rw [sectionsIso_hom, ← Scheme.Opens.ι_comp_appTop_topIso_hom _ T,
      ← Scheme.Opens.ι_comp_appTop_topIso_hom _ V, Category.assoc, Iso.hom_inv_id_assoc,
      ← Scheme.Hom.comp_appTop_assoc, hb]
  · intro i j W hi hj
    let V := (A.chart i).liftOpen ⟨W, hi⟩
    let T := (A.chart j).liftOpen ⟨W, hj⟩
    have hh : (A.chart i).reduceOpen hi ≫ (F i j W hi hj).hom =
        (A.chart j).reduceOpen hj := by
      rw [← cancel_mono (inc j (le_inf hi hj) inf_le_right), Category.assoc, fac i j W hi hj,
        ← Category.assoc]
      change ((A.chart i).reduceOpen hi ≫
        (A.chart i).lift.Y.homOfLE _) ≫ (E i j).hom =
          (A.chart j).reduceOpen hj ≫ (A.chart j).lift.Y.homOfLE _
      rw [subopenReduction_homOfLE (A.chart i) inf_le_left (le_inf hi hj),
        Category.assoc, hred i j,
        subopenReduction_homOfLE (A.chart j) inf_le_right (le_inf hi hj)]
    rw [sectionsIso_hom, Category.assoc, Category.assoc,
      ← ChartLift.reduceOpen_appTop (A.chart i) hi, ← Scheme.Hom.comp_appTop_assoc, hh,
      ChartLift.reduceOpen_appTop (A.chart j) hj, Iso.inv_hom_id_assoc]
  · intro i j V W e hi hj
    let b := e.trans (le_inf hi hj)
    have inc_comp (a : K.ι) (h : overlap i j ≤ K.U a) :
        inc a e ((le_inf hi hj).trans h) ≫ inc a (le_inf hi hj) h = inc a b h := by
      rw [← cancel_mono ((A.chart a).liftOpen ⟨overlap i j, h⟩).ι, Category.assoc]
      rw [inc_ι a (le_inf hi hj) h, inc_ι a e ((le_inf hi hj).trans h), inc_ι a b h]
    have hr : inc i e hi ≫ (F i j W hi hj).hom =
        (F i j V (e.trans hi) (e.trans hj)).hom ≫ inc j e hj := by
      rw [← cancel_mono (inc j (le_inf hi hj) inf_le_right), Category.assoc,
        fac i j W hi hj, ← Category.assoc, inc_comp, Category.assoc, inc_comp]
      exact (fac i j V (e.trans hi) (e.trans hj)).symm
    let T := (A.chart j).liftOpen ⟨W, hj⟩
    let T' := (A.chart j).liftOpen ⟨V, e.trans hj⟩
    let V' := (A.chart i).liftOpen ⟨V, e.trans hi⟩
    have hJ : T.topIso.inv ≫ (inc j e hj).appTop = A.res j e hj ≫ T'.topIso.inv := by
      rw [← cancel_epi T.topIso.hom, ← cancel_mono T'.topIso.hom]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
      exact (topIso_restrict ((A.chart j).liftOpen.monotone e)).symm
    rw [sectionsIso_hom, sectionsIso_hom]
    calc
      _ = T.topIso.inv ≫ (inc i e hi ≫ (F i j W hi hj).hom).appTop ≫ V'.topIso.hom := by
        rw [Category.assoc, Category.assoc, LiftAtlas.res, topIso_restrict,
          Scheme.Hom.comp_appTop_assoc] <;> rfl
      _ = _ := by
        rw [hr, Scheme.Hom.comp_appTop_assoc, ← Category.assoc, hJ, Category.assoc]

#print axioms nonempty_idealSections_of_affine_liftOpen
#print axioms exists_finite_chartLifts
#print axioms isAffineOpen_liftOpen_of_squareZero
#print axioms nonempty_transitions_of_squareZero

end HodgeLean.Foundations.Library.Families.AbelianDeformAtlas
