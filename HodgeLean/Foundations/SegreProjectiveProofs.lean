module

import HodgeLean.Foundations.ProjCoordinateReindexDefs
public import HodgeLean.Foundations.SegreProjectiveSupplierProofs
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import HodgeLean.Adapters.AbelianPower

@[expose] public section

/-! # Projectivity of fibre products (the Segre embedding): proof obligations

One `_aux` theorem per statement of `SegreProjective.lean`, all open.
-/

noncomputable section

namespace HodgeLean.Foundations

open CategoryTheory Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization
open AlgebraicGeometry.ComplexProjectiveSpace ProjectiveSpace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Part B: index bookkeeping and base change to `T` -/

theorem spec_g3c_nonempty_proj_iso_of_equiv_aux {ι ι' : Type} (e : ι ≃ ι') :
    Nonempty (Proj (homogeneousSubmodule ι (ULift.{0} ℤ)) ≅
      Proj (homogeneousSubmodule ι' (ULift.{0} ℤ))) :=
  ⟨projCoordinateReindex e⟩

theorem spec_g3c_pullback_projectiveSpace_iso_aux (T : Scheme.{0}) (n m : ℕ) :
    ∃ e : pullback (toBase (Fin (n + 1)) T) (toBase (Fin (m + 1)) T) ≅
        pullback (terminal.from T) (terminal.from (g3c_prod n m)),
      e.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ toBase (Fin (n + 1)) T := by
  let L := pullback (toBase (Fin (n + 1)) T) (toBase (Fin (m + 1)) T)
  let R := pullback (terminal.from T) (terminal.from (g3c_prod n m))
  let toProd : L ⟶ g3c_prod n m := pullback.lift
    (pullback.fst _ _ ≫ pullback.snd _ _)
    (pullback.snd _ _ ≫ pullback.snd _ _)
    (terminal.hom_ext _ _)
  let hom : L ⟶ R := pullback.lift
    (pullback.fst _ _ ≫ pullback.fst _ _) toProd (terminal.hom_ext _ _)
  let toPn : R ⟶ ℙ(Fin (n + 1); T) := pullback.lift
    (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _) (terminal.hom_ext _ _)
  let toPm : R ⟶ ℙ(Fin (m + 1); T) := pullback.lift
    (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd _ _) (terminal.hom_ext _ _)
  let inv : R ⟶ L := pullback.lift toPn toPm (by
    simp [toPn, toPm, ProjectiveSpace.toBase])
  have hom_inv : hom ≫ inv = 𝟙 L := by
    apply pullback.hom_ext
    · apply pullback.hom_ext <;> simp [hom, inv, toPn, toProd, L, R]
    · apply pullback.hom_ext
      · simpa [hom, inv, toPm, toProd, L, R, ProjectiveSpace.toBase] using
          (pullback.condition
            (f := toBase (Fin (n + 1)) T) (g := toBase (Fin (m + 1)) T))
      · simp [hom, inv, toPm, toProd, L, R]
  have inv_hom : inv ≫ hom = 𝟙 R := by
    apply pullback.hom_ext
    · simp [hom, inv, toPn, L, R]
    · apply pullback.hom_ext <;> simp [hom, inv, toPn, toPm, toProd, L, R]
  let e : L ≅ R := ⟨hom, inv, hom_inv, inv_hom⟩
  refine ⟨e, ?_⟩
  simp [e, hom, L, ProjectiveSpace.toBase]

theorem spec_g3c_segre_over_aux (T : Scheme.{0}) (n m : ℕ) :
    ∃ s : pullback (toBase (Fin (n + 1)) T) (toBase (Fin (m + 1)) T) ⟶
        ℙ(Fin (n * m + n + m + 1); T),
      IsClosedImmersion s ∧
        s ≫ toBase (Fin (n * m + n + m + 1)) T =
          pullback.fst _ _ ≫ toBase (Fin (n + 1)) T :=
  ⟨HodgeLean.Papers.YunG2.Draft.SegreSupplier.g3c_relativeSegre T n m,
    HodgeLean.Papers.YunG2.Draft.SegreSupplier.SegreSupplierProofs.spec_g3c_segre_over_aux T n m⟩

/-! ### Part C: the power `A^r` -/

theorem spec_g3c_isProjective_power_aux (A : Over (Spec ↧ℂ)) [IsProjective A.hom] (r : ℕ) :
    IsProjective (HodgeLean.Adapters.g3_power A r).hom := by
  induction r with
  | zero => exact HodgeLean.Adapters.spec_g3_isProjective_power_zero A
  | succ r ih =>
      exact spec_g3c_isProjective_pullback_aux A.hom
        (HodgeLean.Adapters.g3_power A r).hom

/-! ### Degenerate checks and falsification -/

set_option maxHeartbeats 400000 in
theorem spec_g3c_isIso_terminal_from_P_zero_aux : IsIso (terminal.from (g3c_P 0)) := by
  let G := homogeneousSubmodule (Fin 1) (ULift.{0} ℤ)
  let x : MvPolynomial (Fin 1) (ULift.{0} ℤ) := X 0
  let A := HomogeneousLocalization.Away G x
  let α : G 0 →+* A := HomogeneousLocalization.fromZeroRingHom G (Submonoid.powers x)
  have hα_surj : Function.Surjective α := by
    intro z
    have hgen := HomogeneousLocalization.Away.adjoin_mk_prod_pow_eq_top
      (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 1))
      (Fin 1) (fun j ↦ MvPolynomial.X j)
      (adjoin_coordinates_eq_top 0) (fun _ ↦ (1 : ℕ))
      (fun j ↦ MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) j)
    have hbot : (⊥ : Subalgebra (G 0) A) = ⊤ := by
      rw [← hgen]
      apply le_antisymm bot_le
      rw [Algebra.adjoin_le_iff]
      rintro y ⟨a, ai, hai, hai_le, rfl⟩
      have hai' : ∑ j, ai j = a := by simpa using hai
      rw [chartGenerator_eq_prod (0 : Fin 1) ai hai']
      have hone : ∏ j, chartCoordinate (0 : Fin 1) j ^ ai j = (1 : A) := by
        rw [Fin.prod_univ_one]
        simp only [chartCoordinate_self, one_pow]
      rw [hone]
      exact one_mem _
    have hz : z ∈ (⊥ : Subalgebra (G 0) A) := by
      rw [hbot]
      trivial
    rw [Algebra.mem_bot] at hz
    simpa [α, G, A, HomogeneousLocalization.algebraMap_eq] using hz
  have hα_inj : Function.Injective α := by
    have hpow : Submonoid.powers x ≤
        nonZeroDivisors (MvPolynomial (Fin 1) (ULift.{0} ℤ)) := by
      intro y hy
      obtain ⟨k, rfl⟩ := hy
      exact (MvPolynomial.isRegular_X_pow
        (R := ULift.{0} ℤ) (n := (0 : Fin 1)) k).mem_nonZeroDivisors
    intro a b hab
    apply Subtype.ext
    exact IsLocalization.injective (Localization (Submonoid.powers x)) hpow
      (congrArg HomogeneousLocalization.val hab)
  let e : G 0 ≃+* A := RingEquiv.ofBijective α ⟨hα_inj, hα_surj⟩
  have hterminal0 : IsTerminal (Spec ↧(G 0)) :=
    IsTerminal.ofIso specULiftZIsTerminal
      (Scheme.Spec.mapIso
        (ProjectiveSpace.degreeZeroEquiv (Fin 1) (ULift.{0} ℤ)).toCommRingCatIso.op)
  have hterminalA : IsTerminal (Spec ↧A) :=
    hterminal0.ofIso (Scheme.Spec.mapIso e.toCommRingCatIso.op).symm
  let j : Spec ↧A ⟶ g3c_P 0 := Proj.awayι G x
    (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 1)) zero_lt_one
  have hjrange : j.opensRange = ⊤ := by
    rw [show j.opensRange = Proj.basicOpen G x by
      exact Proj.opensRange_awayι G x _ _]
    simpa [G, x] using iSup_coordinateBasicOpen_eq_top 0
  letI : IsIso j := isIso_of_isOpenImmersion_of_opensRange_eq_top j hjrange
  have hterminalP : IsTerminal (g3c_P 0) := hterminalA.ofIso (asIso j)
  exact isIso_of_isTerminal hterminalP terminalIsTerminal _

section D2General
universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

theorem g3c_d2_bijective_away {X : Scheme.{u}} (f : A →+* Γ(X, ⊤))
    (hf : Function.Surjective f) {t : A} (ht : t ∈ 𝒜 1) (h1 : f t = 1)
    (hinj : ∀ (k : ℕ) (a : A), a ∈ 𝒜 k → f a = 0 → a = 0)
    (φ : Away 𝒜 t →+* Localization.Away (f t))
    (hφ : ∀ (i : ℕ) (x : A) (hx : x ∈ 𝒜 (i • 1)),
      φ (Away.mk 𝒜 ht i x hx) = algebraMap _ _ (f x)) :
    Function.Bijective φ := by
  classical
  refine ⟨(injective_iff_map_eq_zero φ).mpr fun z hz => ?_, fun z => ?_⟩
  · obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective 𝒜 ht z
    rw [hφ] at hz
    have hinj1 : Function.Injective (algebraMap Γ(X, ⊤) (Localization.Away (f t))) :=
      IsLocalization.injective _ (M := Submonoid.powers (f t)) (by
        rw [h1, Submonoid.powers_one]; exact bot_le)
    have : f a = 0 := hinj1 (by rw [hz, map_zero])
    have ha0 := hinj _ a ha this
    subst ha0
    rw [HomogeneousLocalization.ext_iff_val]
    simp only [Away.val_mk, val_zero]
    exact Localization.mk_zero _
  · obtain ⟨⟨y, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (f t)) z
    obtain ⟨a, rfl⟩ := hf y
    have hk : (⟨f t ^ k, k, rfl⟩ : Submonoid.powers (f t)) = 1 := Subtype.ext (by simp [h1])
    rw [hk]
    dsimp only
    rw [IsLocalization.mk'_one, ← DirectSum.sum_support_decompose 𝒜 a, map_sum, map_sum]
    refine ⟨∑ i ∈ (DirectSum.decompose 𝒜 a).support,
      Away.mk 𝒜 ht i (DirectSum.decompose 𝒜 a i)
        (by rw [smul_eq_mul, mul_one]; exact (DirectSum.decompose 𝒜 a i).2), ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hφ _ _ _

theorem g3c_d2_isIso_toBasicOpenOfGlobalSections {X : Scheme.{u}} [IsAffine X]
    (f : A →+* Γ(X, ⊤)) (hf : Function.Surjective f) {t : A} (ht : t ∈ 𝒜 1) (h1 : f t = 1)
    (hinj : ∀ (k : ℕ) (a : A), a ∈ 𝒜 k → f a = 0 → a = 0) :
    IsIso (Proj.toBasicOpenOfGlobalSections 𝒜 f rfl zero_lt_one ht) := by
  unfold Proj.toBasicOpenOfGlobalSections
  simp only [Category.assoc]
  change MorphismProperty.isomorphisms _ _
  rw [MorphismProperty.cancel_left_of_respectsIso (MorphismProperty.isomorphisms _),
    MorphismProperty.cancel_left_of_respectsIso (MorphismProperty.isomorphisms _),
    MorphismProperty.cancel_left_of_respectsIso (MorphismProperty.isomorphisms _),
    MorphismProperty.cancel_right_of_respectsIso (MorphismProperty.isomorphisms _)]
  change IsIso _
  rw [isIso_SpecMap_iff]
  refine g3c_d2_bijective_away 𝒜 f hf ht h1 hinj _ fun i x hx => ?_
  simp only [CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
    HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk', IsLocalization.map_mk']
  rw [IsLocalization.mk'_eq_iff_eq_mul]
  simp [h1]

theorem g3c_d2_isIso_fromOfGlobalSections_restrict {X : Scheme.{u}} [IsAffine X]
    (f : A →+* Γ(X, ⊤)) (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
    (hsurj : Function.Surjective f) {t : A} (ht : t ∈ 𝒜 1) (h1 : f t = 1)
    (hinj : ∀ (k : ℕ) (a : A), a ∈ 𝒜 k → f a = 0 → a = 0) :
    IsIso (Proj.fromOfGlobalSections 𝒜 f hf ∣_ Proj.basicOpen 𝒜 t) := by
  rw [Proj.fromOfGlobalSections_morphismRestrict _ _ _ zero_lt_one ht]
  have := g3c_d2_isIso_toBasicOpenOfGlobalSections 𝒜 f hsurj ht h1 hinj
  infer_instance

end D2General

theorem g3c_d2_isIso_morphismRestrict_of_opensRange {X Y Z : Scheme.{0}} (f : X ⟶ Y)
    (U : Y.Opens) (ι : Z ⟶ X) [IsOpenImmersion ι] (hι : ι.opensRange = f ⁻¹ᵁ U)
    (h : IsIso ((ι ≫ f) ∣_ U)) : IsIso (f ∣_ U) := by
  have : IsIso (ι ∣_ (f ⁻¹ᵁ U)) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstance, ⟨fun y => ?_⟩⟩
    obtain ⟨z, hz⟩ : y.1 ∈ Set.range ι := by
      change y.1 ∈ ι.opensRange
      rw [hι]
      exact y.2
    refine ⟨⟨z, ?_⟩, Subtype.ext ?_⟩
    · change ι z ∈ f ⁻¹ᵁ U
      rw [hz]
      exact y.2
    · rw [morphismRestrict_base_coe]
      exact hz
  rw [morphismRestrict_comp] at h
  exact IsIso.of_isIso_comp_left (ι ∣_ (f ⁻¹ᵁ U)) _

theorem g3c_d2_irrelevant_le_span (n m : ℕ) :
    (HomogeneousIdeal.irrelevant (g3c_segreGrading n m)).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X :
        Fin (n + 1) × Fin (m + 1) → MvPolynomial (Fin (n + 1) × Fin (m + 1)) (ULift.{0} ℤ))) := by
  rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
  intro r hr
  simp only [Set.mem_iUnion] at hr
  obtain ⟨d, hd0, hr⟩ := hr
  have hrpow : r ∈ Ideal.span (Set.range (MvPolynomial.X :
      Fin (n + 1) × Fin (m + 1) → MvPolynomial (Fin (n + 1) × Fin (m + 1)) (ULift.{0} ℤ))) ^ d := by
    rw [Ideal.span_pow_eq_map_homogeneousSubmodule]
    exact ⟨MvPolynomial.map MvPolynomial.C r, hr.map _, by simp⟩
  exact Ideal.pow_le_self hd0.ne' hrpow

set_option backward.isDefEq.respectTransparency true in
theorem spec_g3c_segre_isIso_right_zero_aux (n : ℕ) (s : g3c_prod n 0 ⟶ g3c_segreTarget n 0)
    (hs : ∀ i j, g3c_prodChartι n 0 i j ≫ s = g3c_chartMap n 0 i j) : IsIso s := by
  change MorphismProperty.isomorphisms _ s
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms _) _
    (Proj.iSup_basicOpen_eq_top _ _ (g3c_d2_irrelevant_le_span n 0))]
  rintro ⟨i, j⟩
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  refine g3c_d2_isIso_morphismRestrict_of_opensRange s _ (g3c_prodChartι n 0 i 0)
    (spec_g3c_segre_preimage_basicOpen_aux n 0 s hs i 0).symm ?_
  rw [hs, g3c_chartMap]
  exact g3c_d2_isIso_fromOfGlobalSections_restrict _ _ _
    (spec_g3c_chartSections_surjective_aux n 0 i 0) (isHomogeneous_X _ (i, 0))
    (g3c_chartSections_X_self n 0 i 0) (g3c_d2_chartSections_inj n i)

theorem spec_g3c_isEmpty_proj_fin_zero_aux :
    IsEmpty (Proj (homogeneousSubmodule (Fin 0) (ULift.{0} ℤ))) := by
  constructor
  intro x
  apply x.not_irrelevant_le
  intro p hp
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hp
  have hhom : p.IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_of_isEmpty (σ := Fin 0) (ULift.{0} ℤ) p
  have hproj : GradedRing.proj (homogeneousSubmodule (Fin 0) (ULift.{0} ℤ)) 0 p = p := by
    exact DirectSum.decompose_of_mem_same _
      (show p ∈ homogeneousSubmodule (Fin 0) (ULift.{0} ℤ) 0 from hhom)
  rw [hproj] at hp
  simp [hp]

theorem spec_g3c_isProjective_of_isEmpty_aux {X T : Scheme.{0}} [IsEmpty X] (f : X ⟶ T) :
    IsProjective f := by
  refine ⟨⟨{
    ambientDimension := 0
    immersion := isInitialOfIsEmpty.to _
    immersion_toBase := isInitialOfIsEmpty.hom_ext _ _ }⟩⟩

private theorem g3c_not_isProper_affineLine :
    ¬ IsProper (𝔸(Fin 1; Spec ↧ℂ) ↘ Spec ↧ℂ) := by
  intro hproper
  have haffine : IsAffineHom (𝔸(Fin 1; Spec ↧ℂ) ↘ Spec ↧ℂ) := inferInstance
  have hfinite : IsFinite (𝔸(Fin 1; Spec ↧ℂ) ↘ Spec ↧ℂ) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hproper, haffine⟩
  letI : IsFinite (𝔸(Fin 1; Spec ↧ℂ) ↘ Spec ↧ℂ) := hfinite
  have hcomp : IsFinite ((AffineSpace.SpecIso (Fin 1) ↧ℂ).inv ≫
      (𝔸(Fin 1; Spec ↧ℂ) ↘ Spec ↧ℂ)) := inferInstance
  rw [AffineSpace.SpecIso_inv_over] at hcomp
  have hr := (IsFinite.SpecMap_iff _).mp hcomp
  have hint := hr.to_isIntegral (MvPolynomial.X (0 : Fin 1))
  have hint' : IsAlgebraic ℂ
      (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) := by
    obtain ⟨p, hp, hroot⟩ := hint
    refine ⟨p, hp.ne_zero, ?_⟩
    change Polynomial.eval₂ (algebraMap ℂ (MvPolynomial (Fin 1) ℂ))
      (MvPolynomial.X (0 : Fin 1)) p = 0
    simpa only [CommRingCat.hom_ofHom, MvPolynomial.algebraMap_eq] using hroot
  exact (MvPolynomial.transcendental_X ℂ (0 : Fin 1)) hint'

theorem spec_g3c_not_isProjective_affineLine_aux :
    ¬ IsProjective (𝔸(Fin 1; Spec ↧ℂ) ↘ Spec ↧ℂ) := by
  intro hp
  letI : IsProjective (𝔸(Fin 1; Spec ↧ℂ) ↘ Spec ↧ℂ) := hp
  exact g3c_not_isProper_affineLine inferInstance

private theorem g3c_projectiveLine_toBase_surjective :
    Surjective (toBase (Fin 2) (Spec ↧ℂ)) := by
  let v : ComplexProjectiveSpace.CoordinateSpace 1 := fun _ => 1
  have hv : v ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [v] at this
  let sec := ComplexProjectiveSpace.vectorToProjectiveSpace v hv
  have hs : sec ≫ toBase (Fin 2) (Spec ↧ℂ) = 𝟙 _ := by
    exact ComplexProjectiveSpace.vectorToProjectiveSpace_toBase v hv
  letI : Surjective (sec ≫ toBase (Fin 2) (Spec ↧ℂ)) := hs ▸ inferInstance
  exact Surjective.of_comp sec (toBase (Fin 2) (Spec ↧ℂ))

theorem spec_g3c_not_isProjective_affineLine_prod_aux :
    ¬ IsProjective (pullback.fst (𝔸(Fin 1; Spec ↧ℂ) ↘ Spec ↧ℂ) (toBase (Fin 2) (Spec ↧ℂ)) ≫
      (𝔸(Fin 1; Spec ↧ℂ) ↘ Spec ↧ℂ)) := by
  intro hp
  let f := (𝔸(Fin 1; Spec ↧ℂ) ↘ Spec ↧ℂ)
  let g := toBase (Fin 2) (Spec ↧ℂ)
  let p := pullback.fst f g
  letI : IsProjective (p ≫ f) := hp
  letI : UniversallyClosed (p ≫ f) := inferInstance
  letI : Surjective g := by
    dsimp [g]
    exact g3c_projectiveLine_toBase_surjective
  letI : Surjective p := by dsimp [p]; infer_instance
  letI : UniversallyClosed f := UniversallyClosed.of_comp_surjective p f
  have hproper : IsProper f := by constructor
  exact g3c_not_isProper_affineLine hproper

end HodgeLean.Foundations
