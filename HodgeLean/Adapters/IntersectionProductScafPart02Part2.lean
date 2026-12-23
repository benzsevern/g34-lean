module

public import HodgeLean.Adapters.IntersectionProductScafPart02Part1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Order
open AlgebraicGeometry.ComplexProjectiveSpace HodgeLean.Foundations

namespace HodgeLean.Adapters

local instance IntersectionProductScafPart02Part2.instDecidableEq (A : Type*) : DecidableEq A := Classical.decEq A


section ParameterLengths
universe u

section AffineRegularity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-- Affine sections of a scheme with regular stalks form a regular ring. -/
theorem IntersectionProductScaf_affine_regularRing
    (Y : Scheme.{0}) [IsLocallyNoetherian Y] (U : Y.affineOpens)
    (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) :
    IsRegularRing Γ(Y, U.1) := by
  have : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  apply isRegularRing_iff.mpr
  intro P hP
  let := TopCat.Presheaf.algebra_section_stalk Y.presheaf
    ⟨U.2.fromSpec ⟨P, hP⟩, (U.2.isoSpec.inv _).2⟩
  have : IsLocalization.AtPrime (Y.presheaf.stalk (U.2.fromSpec ⟨P, hP⟩)) P :=
    U.2.isLocalization_stalk' ⟨P, hP⟩ (U.2.isoSpec.inv _).2
  have := hreg (U.2.fromSpec ⟨P, hP⟩)
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv P.primeCompl (Y.presheaf.stalk (U.2.fromSpec ⟨P, hP⟩))
      (Localization.AtPrime P)).toRingEquiv
#print axioms IntersectionProductScaf_affine_regularRing

/-- A finite surjection between smooth integral complex schemes is flat. -/
theorem IntersectionProductScaf_finite_smooth_flat
    (Y Z : Over (Spec ↧ℂ)) [IsIntegral Y.left] [IsIntegral Z.left]
    [Smooth Y.hom] [Smooth Z.hom] (f : Y ⟶ Z)
    [IsFinite f.left] [Surjective f.left] : Flat f.left := by
  have : IsSchemeTheoreticallyDominant f.left := .of_isDominant f.left
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @Flat) _
    (iSup_affineOpens_eq_top Z.left)]
  intro U
  let V := f.left ⁻¹ᵁ U.1
  let g := f.left ∣_ U.1
  letI : IsAffine U.1.toScheme := U.2
  letI : IsAffine V.toScheme := U.2.preimage f.left
  cases isEmpty_or_nonempty V.toScheme with
  | inl h => exact inferInstance
  | inr h =>
    have : Nonempty U.1.toScheme := Nonempty.map g h
    have : IsIntegral V.toScheme := inferInstance
    have : IsIntegral U.1.toScheme := inferInstance
    have : Surjective g := MorphismProperty.of_isPullback
      (P := @Surjective) (isPullback_morphismRestrict f.left U.1).flip inferInstance
    have : IsSchemeTheoreticallyDominant g := .of_isDominant g
    letI := g.appTop.hom.toAlgebra
    have : Module.Finite Γ(U.1.toScheme, ⊤) Γ(V.toScheme, ⊤) := g.finite_appTop
    have : FaithfulSMul Γ(U.1.toScheme, ⊤) Γ(V.toScheme, ⊤) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr (g.app_injective ⊤)
    have : IsRegularRing Γ(U.1.toScheme, ⊤) :=
      IntersectionProductScaf_affine_regularRing _ ⟨⊤, isAffineOpen_top _⟩
        (fun x => @a3c_isRegularLocalRing_stalk (Over.mk (U.1.ι ≫ Z.hom))
          ‹IsIntegral U.1.toScheme› (inferInstanceAs (Smooth (U.1.ι ≫ Z.hom))) x)
    have : IsRegularRing Γ(V.toScheme, ⊤) :=
      IntersectionProductScaf_affine_regularRing _ ⟨⊤, isAffineOpen_top _⟩
        (fun x => @a3c_isRegularLocalRing_stalk (Over.mk (V.ι ≫ Y.hom))
          ‹IsIntegral V.toScheme› (inferInstanceAs (Smooth (V.ι ≫ Y.hom))) x)
    have hnormal := zmtiso_normal_of_smooth U.1.toScheme (U.1.ι ≫ Z.hom)
    have : IsIntegrallyClosed Γ(U.1.toScheme, ⊤) := by
      refine IsIntegrallyClosed.of_localization_maximal fun P _ hP => ?_
      let W := isAffineOpen_top U.1.toScheme
      let := TopCat.Presheaf.algebra_section_stalk U.1.toScheme.presheaf
        ⟨W.fromSpec ⟨P, hP.isPrime⟩, (W.isoSpec.inv _).2⟩
      have : IsLocalization.AtPrime
          (U.1.toScheme.presheaf.stalk (W.fromSpec ⟨P, hP.isPrime⟩)) P :=
        W.isLocalization_stalk' ⟨P, hP.isPrime⟩ (W.isoSpec.inv _).2
      exact (hnormal _).2.of_equiv
        (IsLocalization.algEquiv P.primeCompl
          (U.1.toScheme.presheaf.stalk (W.fromSpec ⟨P, hP.isPrime⟩))
          (Localization.AtPrime P)).toRingEquiv
    have := IntersectionProductScaf_finite_regular_domains_flat
      Γ(U.1.toScheme, ⊤) Γ(V.toScheme, ⊤)
    exact (HasRingHomProperty.iff_of_isAffine (P := @Flat) (f := g)).mpr this
#print axioms IntersectionProductScaf_finite_smooth_flat

/-- The finite linear projection in matching dimension is flat. -/
theorem IntersectionProductScaf_projection_flat
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {n : ℕ} {a : Fin (n + 1) × Fin (a3s_N X + 1) → ℂ}
    (hfin : ((Ideal.Quotient.mk (a3s_IX X)).comp
      (a3r_lin (a3r_mat a)).toRingHom).Finite)
    (hn : height (genericPoint X.left) = n) : Flat (a3h_πO X hfin).left := by
  have := IntersectionProductScaf_projectionTarget_integral X hfin hn
  have : Smooth (a3h_PnO n).hom := IntersectionProductScaf_projective_smooth n
  have : Surjective (a3h_πO X hfin).left :=
    ⟨a3h_π_surjective X hfin (a3h_dim_cone X n hn)⟩
  exact IntersectionProductScaf_finite_smooth_flat X (a3h_PnO n) (a3h_πO X hfin)
#print axioms IntersectionProductScaf_projection_flat

end AffineRegularity

/-- A flat algebra preserves nonzerodivisors on an extended prime quotient. -/
theorem IntersectionProductScaf_flat_map_prime_regular
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
    (P : Ideal A) [P.IsPrime] (r : A) (hr : r ∉ P) :
    IsSMulRegular (B ⧸ P.map (algebraMap A B)) (algebraMap A B r) := by
  have : Module.Flat (A ⧸ P) (B ⧸ P.map (algebraMap A B)) :=
    Module.Flat.of_linearEquiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B P).toLinearEquiv
  have h := (show IsSMulRegular (A ⧸ P) (Ideal.Quotient.mk P r) from
    IsSMulRegular.of_ne_zero (Ideal.Quotient.eq_zero_iff_mem.not.mpr hr)).of_flat
    (S := B ⧸ P.map (algebraMap A B))
  exact h
#print axioms IntersectionProductScaf_flat_map_prime_regular

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A flat affine inverse image preserves a parameter outside a prime ideal. -/
theorem IntersectionProductScaf_flat_affine_comap_regular
    {Y Z : Scheme} [IsAffine Y] [IsAffine Z] (f : Y ⟶ Z) [Flat f]
    (K : Z.IdealSheafData)
    [((Scheme.IdealSheafData.equivOfIsAffine K) : Ideal Γ(Z, ⊤)).IsPrime]
    (r : Γ(Z, ⊤)) (hr : r ∉ Scheme.IdealSheafData.equivOfIsAffine K) :
    IsSMulRegular (Γ(Y, ⊤) ⧸ Scheme.IdealSheafData.equivOfIsAffine (K.comap f))
      (f.appTop r) := by
  rw [IntersectionProductScaf_affine_comap_ideal]
  let := f.appTop.hom.toAlgebra
  have : Module.Flat Γ(Z, ⊤) Γ(Y, ⊤) := f.flat_appTop
  exact IntersectionProductScaf_flat_map_prime_regular
    (Scheme.IdealSheafData.equivOfIsAffine K) r hr
#print axioms IntersectionProductScaf_flat_affine_comap_regular

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A parameter outside an affine prime remains regular at every stalk of its flat inverse image. -/
theorem IntersectionProductScaf_flat_affine_comap_stalk_regular
    {Y Z : Scheme} [IsAffine Y] [IsAffine Z] (f : Y ⟶ Z) [Flat f]
    (K : Z.IdealSheafData)
    [((Scheme.IdealSheafData.equivOfIsAffine K) : Ideal Γ(Z, ⊤)).IsPrime]
    (r : Γ(Z, ⊤)) (hr : r ∉ Scheme.IdealSheafData.equivOfIsAffine K)
    (x : (K.comap f).subscheme) :
    IsSMulRegular ((K.comap f).subscheme.presheaf.stalk x)
      ((K.comap f).subschemeι.stalkMap x
        (Y.presheaf.germ ⊤ ((K.comap f).subschemeι x) (by trivial) (f.appTop r))) := by
  exact IntersectionProductScaf_affine_equation_stalk_regular (K.comap f)
    ⟨⊤, isAffineOpen_top Y⟩ (f.appTop r)
    (IntersectionProductScaf_flat_affine_comap_regular f K r hr) x (by trivial)
#print axioms IntersectionProductScaf_flat_affine_comap_stalk_regular

/-- The induced morphism on inverse-image subschemes of a flat morphism is flat. -/
theorem IntersectionProductScaf_comap_subschemeMap_flat
    {Y Z : Scheme} (f : Y ⟶ Z) [Flat f] (I : Z.IdealSheafData) :
    Flat (Scheme.IdealSheafData.subschemeMap (I.comap f) I f (I.le_map_comap f)) := by
  rw [← Scheme.IdealSheafData.comapIso_hom_snd]
  infer_instance
#print axioms IntersectionProductScaf_comap_subschemeMap_flat

/-- A flat stalk map preserves a regular element. -/
theorem IntersectionProductScaf_flat_stalk_regular
    {Y Z : Scheme} (f : Y ⟶ Z) [Flat f] (x : Y)
    (r : Z.presheaf.stalk (f x)) (hr : IsSMulRegular (Z.presheaf.stalk (f x)) r) :
    IsSMulRegular (Y.presheaf.stalk x) (f.stalkMap x r) := by
  let := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (Z.presheaf.stalk (f x)) (Y.presheaf.stalk x) := Flat.stalkMap f x
  exact hr.of_flat
#print axioms IntersectionProductScaf_flat_stalk_regular

/-- Regular parameters on a subscheme remain regular in its flat inverse image. -/
theorem IntersectionProductScaf_comap_stalk_regular
    {Y Z : Scheme} (f : Y ⟶ Z) [Flat f] (I : Z.IdealSheafData)
    (x : (I.comap f).subscheme)
    (r : I.subscheme.presheaf.stalk
      (Scheme.IdealSheafData.subschemeMap (I.comap f) I f (I.le_map_comap f) x))
    (hr : IsSMulRegular (I.subscheme.presheaf.stalk
      (Scheme.IdealSheafData.subschemeMap (I.comap f) I f (I.le_map_comap f) x)) r) :
    IsSMulRegular ((I.comap f).subscheme.presheaf.stalk x)
      ((Scheme.IdealSheafData.subschemeMap (I.comap f) I f
        (I.le_map_comap f)).stalkMap x r) := by
  have := IntersectionProductScaf_comap_subschemeMap_flat f I
  exact IntersectionProductScaf_flat_stalk_regular _ x r hr
#print axioms IntersectionProductScaf_comap_stalk_regular

/-- A localized inclusion of a finitely generated ideal has one common denominator. -/
theorem IntersectionProductScaf_localized_ideal_denominator
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (M : Submonoid R) [IsLocalization M A] (I J : Ideal R) (hI : I.FG)
    (h : I.map (algebraMap R A) ≤ J.map (algebraMap R A)) :
    ∃ s : M, ∀ x ∈ I, (s : R) * x ∈ J := by
  classical
  obtain ⟨S, hS⟩ := hI
  have hd : ∀ x ∈ S, ∃ s : M, (s : R) * x ∈ J := by
    intro x hx
    have hxI : x ∈ I := hS ▸ Ideal.subset_span hx
    have hxJ := h (Ideal.mem_map_of_mem (algebraMap R A) hxI)
    obtain ⟨s, hs, hsm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M A J x).mp hxJ
    exact ⟨⟨s, hs⟩, hsm⟩
  choose s hs using hd
  let d : M := ∏ x : S, s x.val x.property
  refine ⟨d, ?_⟩
  intro x hx
  rw [← hS] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    have hdiv : s y hy ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨y, hy⟩ : S))
    obtain ⟨t, ht⟩ := hdiv
    have hdt : (d : R) = (s y hy : R) * (t : R) := congrArg Subtype.val ht
    rw [hdt, mul_right_comm, mul_comm _ (t : R)]
    exact J.mul_mem_left _ (hs y hy)
  | zero => simp
  | add a b ha hb ia ib => simpa [mul_add] using J.add_mem ia ib
  | smul a b hb ib => simpa [smul_eq_mul, mul_left_comm] using J.mul_mem_left a ib
#print axioms IntersectionProductScaf_localized_ideal_denominator

/-- A principal localized ideal has a numerator in the original ideal that generates it. -/
theorem IntersectionProductScaf_localized_principal_numerator
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (M : Submonoid R) [IsLocalization M A] (I : Ideal R)
    (r : A) (hr : I.map (algebraMap R A) = Ideal.span {r}) :
    ∃ a ∈ I, I.map (algebraMap R A) = Ideal.span {algebraMap R A a} := by
  have hm : r ∈ I.map (algebraMap R A) := hr ▸ Ideal.mem_span_singleton_self r
  obtain ⟨⟨a, s⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff M A).mp hm
  refine ⟨a, a.property, ?_⟩
  rw [← he, Ideal.span_singleton_mul_right_unit (IsLocalization.map_units A s), hr]
#print axioms IntersectionProductScaf_localized_principal_numerator

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A principal stalk ideal on a locally Noetherian scheme is principal on an affine neighborhood. -/
theorem IntersectionProductScaf_principal_affine_neighborhood
    (Y : Scheme) [IsLocallyNoetherian Y] (K : Y.IdealSheafData)
    (U : Y.affineOpens) (x : Y) (hx : x ∈ U.1)
    (r : Y.presheaf.stalk x)
    (hr : (K.ideal U).map (Y.presheaf.germ U.1 x hx).hom = Ideal.span {r}) :
    ∃ V : Y.affineOpens, x ∈ V.1 ∧ V.1 ≤ U.1 ∧
      ∃ a : Γ(Y, V), K.ideal V = Ideal.span {a} := by
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨x, hx⟩ : U.1)
  let P := (U.2.primeIdealOf ⟨x, hx⟩).asIdeal
  have := U.2.isLocalization_stalk ⟨x, hx⟩
  have := IsLocallyNoetherian.component_noetherian U
  obtain ⟨a, ha, hea⟩ := IntersectionProductScaf_localized_principal_numerator
    P.primeCompl (K.ideal U) r hr
  have hle : (K.ideal U).map (algebraMap Γ(Y, U) (Y.presheaf.stalk x)) ≤
      (Ideal.span {a}).map (algebraMap Γ(Y, U) (Y.presheaf.stalk x)) := by
    rw [Ideal.map_span, Set.image_singleton, hea]
  obtain ⟨s, hs⟩ := IntersectionProductScaf_localized_ideal_denominator
    P.primeCompl (K.ideal U) (Ideal.span {a}) (IsNoetherian.noetherian _) hle
  let V : Y.affineOpens := ⟨Y.basicOpen (s : Γ(Y, U)), U.2.basicOpen _⟩
  have hxV : x ∈ V.1 := (Y.mem_basicOpen _ x hx).mpr
    (IsLocalization.map_units (Y.presheaf.stalk x) s)
  let f := (Y.presheaf.map (homOfLE (Y.basicOpen_le (s : Γ(Y, U)))).op).hom
  refine ⟨V, hxV, Y.basicOpen_le _, f a, ?_⟩
  have hmap : (K.ideal U).map f = K.ideal V := K.map_ideal (U := V) (V := U) (Y.basicOpen_le (s : Γ(Y, U)))
  rw [← hmap, ← Set.image_singleton, ← Ideal.map_span]
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    have hsm : f (s : Γ(Y, U)) * f b ∈ (Ideal.span {a}).map f := by
      rw [← map_mul]
      exact Ideal.mem_map_of_mem f (hs b hb)
    have hu : IsUnit (f (s : Γ(Y, U))) := Y.toRingedSpace.isUnit_res_basicOpen _
    exact (Ideal.unit_mul_mem_iff_mem _ hu).mp hsm
  · exact Ideal.map_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))
#print axioms IntersectionProductScaf_principal_affine_neighborhood

/-- A section is regular if its germ is regular at every point of its domain. -/
theorem IntersectionProductScaf_section_regular_of_stalks
    (Y : Scheme) (U : Y.Opens) (r : Γ(Y, U))
    (hr : ∀ x (hx : x ∈ U), IsSMulRegular (Y.presheaf.stalk x) (Y.presheaf.germ U x hx r)) :
    IsSMulRegular Γ(Y, U) r := by
  intro a b hab
  apply TopCat.Presheaf.section_ext Y.sheaf U a b
  intro x hx
  apply hr x hx
  change Y.presheaf.germ U x hx r * Y.presheaf.germ U x hx a =
    Y.presheaf.germ U x hx r * Y.presheaf.germ U x hx b
  change r * a = r * b at hab
  simpa only [map_mul] using congrArg (Y.presheaf.germ U x hx) hab
#print axioms IntersectionProductScaf_section_regular_of_stalks
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Regularity in all subscheme stalks implies regularity in its affine coordinate quotient. -/
theorem IntersectionProductScaf_affine_quotient_regular_of_stalks
    {Y : Scheme} (I : Y.IdealSheafData) (U : Y.affineOpens) (r : Γ(Y, U))
    (hr : ∀ x (hx : I.subschemeι x ∈ U.1),
      IsSMulRegular (I.subscheme.presheaf.stalk x)
        (I.subschemeι.stalkMap x (Y.presheaf.germ U.1 _ hx r))) :
    IsSMulRegular (Γ(Y, U) ⧸ I.ideal U) r := by
  have hreg : IsSMulRegular Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U.1) (I.subschemeι.app U r) := by
    apply IntersectionProductScaf_section_regular_of_stalks
    intro x hx
    simpa only [Scheme.Hom.germ_stalkMap_apply] using hr x hx
  rw [← I.ker_subschemeι_app U]
  let e := RingHom.quotientKerEquivOfSurjective (I.subschemeι_app_surjective U)
  apply (Equiv.isSMulRegular_congr (e := e.toEquiv) (s := I.subschemeι.app U r) ?_).mpr hreg
  intro a
  change e (Ideal.Quotient.mk _ r * a) = I.subschemeι.app U r * e a
  rw [map_mul]
  rfl
#print axioms IntersectionProductScaf_affine_quotient_regular_of_stalks
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Every affine generator of a subscheme with regular local equations is regular. -/
theorem IntersectionProductScaf_affine_generator_regular
    {Y : Scheme} (K : Y.IdealSheafData)
    (hreg : ∀ z : K.subscheme, ∃ r : Y.presheaf.stalk (K.subschemeι z),
      IsSMulRegular (Y.presheaf.stalk (K.subschemeι z)) r ∧
      RingHom.ker (K.subschemeι.stalkMap z).hom = Ideal.span {r})
    (U : Y.affineOpens) (r : Γ(Y, U)) (hK : K.ideal U = Ideal.span {r}) :
    IsSMulRegular Γ(Y, U) r := by
  apply IntersectionProductScaf_section_regular_of_stalks
  intro x hx
  by_cases hk : x ∈ (K.support : Set Y)
  · let z : K.subscheme := ⟨x, hk⟩
    have hh := hreg z
    change ∃ s : Y.presheaf.stalk x, IsSMulRegular (Y.presheaf.stalk x) s ∧
      RingHom.ker (K.subschemeι.stalkMap z).hom = Ideal.span {s} at hh
    obtain ⟨s, hs, hker⟩ := hh
    have he := a3l_ker_stalkMap_subschemeι K z U hx
    rw [hK, Ideal.map_span, Set.image_singleton, hker] at he
    change Ideal.span {s} = Ideal.span {Y.presheaf.germ U.1 x hx r} at he
    have hmem : s ∈ Ideal.span {Y.presheaf.germ U.1 x hx r} :=
      he ▸ Ideal.mem_span_singleton_self s
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
    rw [← ha] at hs
    exact hs.of_mul
  · have hn : x ∉ Y.zeroLocus (U := U.1) (K.ideal U) :=
      fun h => hk ((K.mem_support_iff_of_mem hx).mpr h)
    rw [hK, Y.zeroLocus_span, Y.zeroLocus_singleton] at hn
    have hu : IsUnit (Y.presheaf.germ U.1 x hx r) :=
      (Y.mem_basicOpen r x hx).mp (not_not.mp hn)
    exact hu.isSMulRegular (M := Y.presheaf.stalk x)
#print axioms IntersectionProductScaf_affine_generator_regular
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- An affine principal equation remains regular on the image subscheme when its inverse image has regular local equations. -/
theorem IntersectionProductScaf_image_regular_equation_on_chart
    {U V : Scheme} (j : U ⟶ V) [QuasiCompact j]
    (I : U.IdealSheafData) (K : V.IdealSheafData)
    (W : V.affineOpens) (hW : IsAffineOpen (j ⁻¹ᵁ W.1)) (r : Γ(V, W))
    (hK : K.ideal W = Ideal.span {r})
    (hreg : let J := (K.comap j).comap I.subschemeι
      ∀ z : J.subscheme, ∃ s : I.subscheme.presheaf.stalk (J.subschemeι z),
        IsSMulRegular (I.subscheme.presheaf.stalk (J.subschemeι z)) s ∧
        RingHom.ker (J.subschemeι.stalkMap z).hom = Ideal.span {s})
    (x : (K.comap (I.map j).subschemeι).subscheme)
    (hx : (I.map j).subschemeι ((K.comap (I.map j).subschemeι).subschemeι x) ∈ W.1) :
    ∃ s : (I.map j).subscheme.presheaf.stalk ((K.comap (I.map j).subschemeι).subschemeι x),
      IsSMulRegular ((I.map j).subscheme.presheaf.stalk
        ((K.comap (I.map j).subschemeι).subschemeι x)) s ∧
      RingHom.ker ((K.comap (I.map j).subschemeι).subschemeι.stalkMap x).hom = Ideal.span {s} := by
  let WU : U.affineOpens := ⟨j ⁻¹ᵁ W.1, hW⟩
  let WI : I.subscheme.affineOpens := ⟨I.subschemeι ⁻¹ᵁ WU.1, hW.preimage I.subschemeι⟩
  have hgen : ((K.comap j).comap I.subschemeι).ideal WI =
      Ideal.span {I.subschemeι.app WU (j.app W r)} := by
    rw [IntersectionProductScaf_closed_comap_ideal I.subschemeι (K.comap j) WU,
      IntersectionProductScaf_comap_ideal_affine_charts j K W WU le_rfl,
      Scheme.Hom.appLE_eq_app, hK, Ideal.map_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton]
  have hs := IntersectionProductScaf_affine_generator_regular _ hreg WI _ hgen
  have hquot : IsSMulRegular (Γ(U, WU) ⧸ I.ideal WU) (j.app W r) := by
    rw [← I.ker_subschemeι_app WU]
    let e := RingHom.quotientKerEquivOfSurjective (I.subschemeι_app_surjective WU)
    apply (Equiv.isSMulRegular_congr (e := e.toEquiv)
      (s := I.subschemeι.app WU (j.app W r)) ?_).mpr hs
    intro a
    change e (Ideal.Quotient.mk _ (j.app W r) * a) = _
    rw [map_mul]
    rfl
  refine ⟨(I.map j).subschemeι.stalkMap _ (V.presheaf.germ W.1 _ hx r),
    IntersectionProductScaf_extended_equation_stalk_regular j I W hW r hquot _ hx, ?_⟩
  rw [IntersectionProductScaf_closed_comap_stalk_kernel (I.map j).subschemeι K x W hx,
    hK, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
#print axioms IntersectionProductScaf_image_regular_equation_on_chart

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- An affine image preserves regular equations of a locally principal ambient subscheme. -/
theorem IntersectionProductScaf_image_regular_equation
    {U V : Scheme} [IsLocallyNoetherian V] (j : U ⟶ V) [IsAffineHom j]
    (I : U.IdealSheafData) (K : V.IdealSheafData)
    (hprincipal : ∀ z : K.subscheme, ∃ r : V.presheaf.stalk (K.subschemeι z),
      RingHom.ker (K.subschemeι.stalkMap z).hom = Ideal.span {r})
    (hreg : let J := (K.comap j).comap I.subschemeι
      ∀ z : J.subscheme, ∃ s : I.subscheme.presheaf.stalk (J.subschemeι z),
        IsSMulRegular (I.subscheme.presheaf.stalk (J.subschemeι z)) s ∧
        RingHom.ker (J.subschemeι.stalkMap z).hom = Ideal.span {s})
    (x : (K.comap (I.map j).subschemeι).subscheme) :
    ∃ s : (I.map j).subscheme.presheaf.stalk ((K.comap (I.map j).subschemeι).subschemeι x),
      IsSMulRegular ((I.map j).subscheme.presheaf.stalk
        ((K.comap (I.map j).subschemeι).subschemeι x)) s ∧
      RingHom.ker ((K.comap (I.map j).subschemeι).subschemeι.stalkMap x).hom = Ideal.span {s} := by
  let y := (I.map j).subschemeι ((K.comap (I.map j).subschemeι).subschemeι x)
  have hy : y ∈ (K.support : Set V) := by
    have hx := x.property
    change (K.comap (I.map j).subschemeι).subschemeι x ∈
      ((K.comap (I.map j).subschemeι).support : Set (I.map j).subscheme) at hx
    rw [Scheme.IdealSheafData.support_comap] at hx
    exact hx
  let z : K.subscheme := ⟨y, hy⟩
  have hh := hprincipal z
  change ∃ r : V.presheaf.stalk y,
    RingHom.ker (K.subschemeι.stalkMap z).hom = Ideal.span {r} at hh
  obtain ⟨r, hr⟩ := hh
  obtain ⟨_, ⟨W, hW, rfl⟩, hyW, -⟩ := V.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ y) isOpen_univ
  have he := a3l_ker_stalkMap_subschemeι K z ⟨W, hW⟩ hyW
  rw [hr] at he
  change Ideal.span {r} = (K.ideal ⟨W, hW⟩).map (V.presheaf.germ W y hyW).hom at he
  obtain ⟨W', hyW', -, a, ha⟩ := IntersectionProductScaf_principal_affine_neighborhood
    V K ⟨W, hW⟩ y hyW r he.symm
  exact IntersectionProductScaf_image_regular_equation_on_chart j I K W'
    (W'.2.preimage j) a ha hreg x hyW'
#print axioms IntersectionProductScaf_image_regular_equation


set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Flat pullback preserves regular principal equations of subschemes. -/
theorem IntersectionProductScaf_flat_comap_regular_equation
    {Y Z : Scheme} (f : Y ⟶ Z) [Flat f] (K : Z.IdealSheafData)
    (hreg : ∀ z : K.subscheme, ∃ r : Z.presheaf.stalk (K.subschemeι z),
      IsSMulRegular (Z.presheaf.stalk (K.subschemeι z)) r ∧
      RingHom.ker (K.subschemeι.stalkMap z).hom = Ideal.span {r})
    (x : (K.comap f).subscheme) :
    ∃ r : Y.presheaf.stalk ((K.comap f).subschemeι x),
      IsSMulRegular (Y.presheaf.stalk ((K.comap f).subschemeι x)) r ∧
      RingHom.ker ((K.comap f).subschemeι.stalkMap x).hom = Ideal.span {r} := by
  let y := (K.comap f).subschemeι x
  have hy : f y ∈ (K.support : Set Z) := by
    have hx := x.property
    change y ∈ ((K.comap f).support : Set Y) at hx
    rw [Scheme.IdealSheafData.support_comap] at hx
    exact hx
  let z : K.subscheme := ⟨f y, hy⟩
  have hh := hreg z
  change ∃ r : Z.presheaf.stalk (f y), IsSMulRegular (Z.presheaf.stalk (f y)) r ∧
    RingHom.ker (K.subschemeι.stalkMap z).hom = Ideal.span {r} at hh
  obtain ⟨r, hr, he⟩ := hh
  refine ⟨f.stalkMap y r, IntersectionProductScaf_flat_stalk_regular f y r hr, ?_⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f y)) isOpen_univ
  have hk := a3l_ker_stalkMap_subschemeι K z ⟨U, hU⟩ hzU
  rw [he] at hk
  change Ideal.span {r} = (K.ideal ⟨U, hU⟩).map
    (Z.presheaf.germ U (f y) hzU).hom at hk
  rw [IntersectionProductScaf_comap_stalk_kernel f K x ⟨U, hU⟩ hzU,
    ← hk, Ideal.map_span, Set.image_singleton]
#print axioms IntersectionProductScaf_flat_comap_regular_equation

/-- Flat extension from a prime quotient preserves regularity of an element outside the prime. -/
theorem IntersectionProductScaf_flat_primeQuotient_regular
    {A B : Type u} [CommRing A] (P : Ideal A) [P.IsPrime] (r : A) (hr : r ∉ P)
    [CommRing B] [Algebra (A ⧸ P) B] [Module.Flat (A ⧸ P) B] :
    IsSMulRegular B (algebraMap (A ⧸ P) B (Ideal.Quotient.mk P r)) := by
  have hreg : IsSMulRegular (A ⧸ P) (Ideal.Quotient.mk P r) := by
    intro x y hxy
    have hrp : Ideal.Quotient.mk P r ≠ 0 := by
      simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hr
    exact mul_left_cancel₀ hrp hxy
  exact hreg.of_flat

#print axioms IntersectionProductScaf_flat_primeQuotient_regular

/-- The same flat-extension regularity, viewed through the original ring's scalar action. -/
theorem IntersectionProductScaf_flat_primeQuotient_regular_restrictScalars
    {A B : Type u} [CommRing A] (P : Ideal A) [P.IsPrime] (r : A) (hr : r ∉ P)
    [CommRing B] [Algebra (A ⧸ P) B] [Algebra A B]
    [IsScalarTower A (A ⧸ P) B] [Module.Flat (A ⧸ P) B] :
    IsSMulRegular B r := by
  have hreg := IntersectionProductScaf_flat_primeQuotient_regular P r hr (B := B)
  have he : algebraMap A B r =
      algebraMap (A ⧸ P) B (Ideal.Quotient.mk P r) := by
    rw [← Ideal.Quotient.algebraMap_eq]
    exact IsScalarTower.algebraMap_apply A (A ⧸ P) B r
  intro x y hxy
  have hxy' : algebraMap A B r * x = algebraMap A B r * y := by
    simpa only [Algebra.smul_def] using hxy
  rw [he] at hxy'
  exact hreg hxy'

#print axioms IntersectionProductScaf_flat_primeQuotient_regular_restrictScalars

/-- Avoiding every associated prime is enough for a parameter to act regularly. -/
theorem IntersectionProductScaf_regular_of_not_mem_associatedPrimes
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (N : Type u) [AddCommGroup N] [Module A N] (r : A)
    (hr : ∀ P ∈ associatedPrimes A N, r ∉ P) : IsSMulRegular N r := by
  have hmem : r ∉ ⋃ P ∈ associatedPrimes A N, (P : Set A) := by
    simp only [Set.mem_iUnion, not_exists]
    exact hr
  rw [biUnion_associatedPrimes_eq_compl_regular] at hmem
  simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] using hmem

#print axioms IntersectionProductScaf_regular_of_not_mem_associatedPrimes

/-- Every associated prime of a finite module belongs to its support. -/
theorem IntersectionProductScaf_associatedPrime_mem_support
    {A : Type u} [CommRing A] (N : Type u) [AddCommGroup N] [Module A N]
    [Module.Finite A N] (P : Ideal A) (hP : IsAssociatedPrime P N) :
    (⟨P, hP.isPrime⟩ : PrimeSpectrum A) ∈ Module.support A N := by
  rw [Module.mem_support_iff_of_finite]
  rw [← Submodule.annihilator_top]
  exact hP.annihilator_le

#print axioms IntersectionProductScaf_associatedPrime_mem_support

/-- A parameter avoiding the support of a finite module acts regularly on it. -/
theorem IntersectionProductScaf_regular_of_not_mem_support
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (N : Type u) [AddCommGroup N] [Module A N] [Module.Finite A N] (r : A)
    (hr : ∀ p ∈ Module.support A N, r ∉ p.asIdeal) : IsSMulRegular N r := by
  apply IntersectionProductScaf_regular_of_not_mem_associatedPrimes N r
  intro P hP
  exact hr ⟨P, hP.isPrime⟩
    (IntersectionProductScaf_associatedPrime_mem_support N P hP)

#print axioms IntersectionProductScaf_regular_of_not_mem_support

/-- Controlling all associated primes by a finite component set gives parameter regularity. -/
theorem IntersectionProductScaf_regular_of_associatedPrimes_subset
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (N : Type u) [AddCommGroup N] [Module A N] (r : A)
    (Φ : Finset (PrimeSpectrum A))
    (hΦr : ∀ p ∈ Φ, r ∉ p.asIdeal)
    (hN : ∀ (P : Ideal A) (hP : P ∈ associatedPrimes A N),
      (⟨P, hP.isPrime⟩ : PrimeSpectrum A) ∈ Φ) :
    IsSMulRegular N r := by
  apply IntersectionProductScaf_regular_of_not_mem_associatedPrimes N r
  intro P hP
  exact hΦr ⟨P, hP.isPrime⟩ (hN P hP)

#print axioms IntersectionProductScaf_regular_of_associatedPrimes_subset

/-- A regular parameter's fibre length is the sum of its component fibre lengths weighted by
the generic module lengths. -/
theorem IntersectionProductScaf_parameter_length
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (r : A) (Φ : Finset (PrimeSpectrum A))
    (hΦm : ∀ p ∈ Φ, p ≠ IsLocalRing.closedPoint A)
    (hΦdim : ∀ p ∈ Φ, ∀ q : PrimeSpectrum A, p < q → q = IsLocalRing.closedPoint A)
    (hΦr : ∀ p ∈ Φ, r ∉ p.asIdeal)
    (N : Type u) [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hN : Module.support A N ⊆ insert (IsLocalRing.closedPoint A) (Φ : Set (PrimeSpectrum A)))
    (hr : IsSMulRegular N r) :
    (Module.length A (QuotSMulTop r N)).toNat =
      ∑ p ∈ Φ, (a3e_locLen p N).toNat *
        (Module.length A (QuotSMulTop r (A ⧸ p.asIdeal))).toNat := by
  have h := (a3e_herbrand_eq_sum r Φ hΦm hΦdim hΦr N hN).1
  rw [IntersectionProductScaf_herbrand_of_regular r N hr] at h
  have hp : ∀ p ∈ Φ, a3e_herbrand r (A ⧸ p.asIdeal) =
      ((Module.length A (QuotSMulTop r (A ⧸ p.asIdeal))).toNat : ℤ) := by
    intro p hmem
    let : p.asIdeal.IsPrime := p.isPrime
    exact IntersectionProductScaf_herbrand_of_regular r _
      (IntersectionProductScaf_primeQuotient_regular p.asIdeal r (hΦr p hmem))
  have hs : (∑ p ∈ Φ, ((a3e_locLen p N).toNat : ℤ) * a3e_herbrand r (A ⧸ p.asIdeal)) =
      ∑ p ∈ Φ, ((a3e_locLen p N).toNat : ℤ) *
        ((Module.length A (QuotSMulTop r (A ⧸ p.asIdeal))).toNat : ℤ) := by
    exact Finset.sum_congr rfl fun p hp' => by rw [hp p hp']
  rw [hs] at h
  exact_mod_cast h

#print axioms IntersectionProductScaf_parameter_length

/-- A regular parameter with finite-length quotient bounds the local dimension by one. -/
theorem IntersectionProductScaf_dimension_le_one_of_parameter
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (r : A) (hr : IsSMulRegular A r) (hm : r ∈ IsLocalRing.maximalIdeal A)
    (hlen : Module.length A (QuotSMulTop r A) ≠ ⊤) :
    ringKrullDim A ≤ 1 := by
  have hf := Module.length_ne_top_iff.mp hlen
  have : IsArtinian A (QuotSMulTop r A) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hf).2
  have : IsArtinianRing (QuotSMulTop r A) := isArtinian_of_tower A inferInstance
  have hd : ringKrullDim (QuotSMulTop r A) ≤ 0 := Ring.krullDimLE_iff.mp inferInstance
  rw [← ringKrullDim_quotSMulTop_succ_eq_ringKrullDim hr hm]
  simpa [add_comm] using add_le_add_right hd 1
#print axioms IntersectionProductScaf_dimension_le_one_of_parameter

/-- The local fibre length is the sum over all minimal primes, with generic-length weights. -/
theorem IntersectionProductScaf_parameter_length_minimalPrimes
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (r : A) (hr : IsSMulRegular A r) (hm : r ∈ IsLocalRing.maximalIdeal A)
    (hlen : Module.length A (QuotSMulTop r A) ≠ ⊤) :
    (Module.length A (QuotSMulTop r A)).toNat =
      ∑ p ∈ (PrimeSpectrum.finite_setOfPred_isMin A).toFinset,
        (a3e_locLen p A).toNat *
          (Module.length A (QuotSMulTop r (A ⧸ p.asIdeal))).toNat := by
  classical
  have hd := IntersectionProductScaf_dimension_le_one_of_parameter r hr hm hlen
  have hmin : ∀ p : PrimeSpectrum A, p ≠ IsLocalRing.closedPoint A → IsMin p :=
    Order.krullDim_le_one_iff_forall_isMin.mp hd
  have havoid : ∀ p : PrimeSpectrum A, IsMin p → r ∉ p.asIdeal := by
    intro p hp
    apply hr.notMem_of_mem_minimalPrimes
    have ha : Module.annihilator A A = ⊥ := Module.annihilator_eq_bot.mpr inferInstance
    rw [ha]
    exact PrimeSpectrum.isMin_iff.mp hp
  apply IntersectionProductScaf_parameter_length
  · intro p hp he
    have hp' : IsMin p := by simpa using hp
    exact havoid p hp' (he ▸ hm)
  · intro p hp q hpq
    by_contra hq
    exact (hmin q hq).not_lt hpq
  · intro p hp
    exact havoid p (by simpa using hp)
  · intro p hp
    by_cases he : p = IsLocalRing.closedPoint A
    · exact Set.mem_insert_iff.mpr (Or.inl he)
    · exact Set.mem_insert_of_mem _ (by simpa using hmin p he)
  · exact hr
#print axioms IntersectionProductScaf_parameter_length_minimalPrimes

/-- The regular-parameter length formula with coefficients in the cycle field. -/
theorem IntersectionProductScaf_parameter_length_rat
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (r : A) (Φ : Finset (PrimeSpectrum A))
    (hΦm : ∀ p ∈ Φ, p ≠ IsLocalRing.closedPoint A)
    (hΦdim : ∀ p ∈ Φ, ∀ q : PrimeSpectrum A, p < q → q = IsLocalRing.closedPoint A)
    (hΦr : ∀ p ∈ Φ, r ∉ p.asIdeal)
    (N : Type u) [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hN : Module.support A N ⊆ insert (IsLocalRing.closedPoint A) (Φ : Set (PrimeSpectrum A)))
    (hr : IsSMulRegular N r) :
    ((Module.length A (QuotSMulTop r N)).toNat : ℚ) =
      ∑ p ∈ Φ, ((a3e_locLen p N).toNat : ℚ) *
        ((Module.length A (QuotSMulTop r (A ⧸ p.asIdeal))).toNat : ℚ) := by
  exact_mod_cast IntersectionProductScaf_parameter_length r Φ hΦm hΦdim hΦr N hN hr

#print axioms IntersectionProductScaf_parameter_length_rat

/-- Scaling a fibre coefficient commutes with its component-length expansion. -/
theorem IntersectionProductScaf_parameter_length_rat_smul
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (r : A) (Φ : Finset (PrimeSpectrum A))
    (hΦm : ∀ p ∈ Φ, p ≠ IsLocalRing.closedPoint A)
    (hΦdim : ∀ p ∈ Φ, ∀ q : PrimeSpectrum A, p < q → q = IsLocalRing.closedPoint A)
    (hΦr : ∀ p ∈ Φ, r ∉ p.asIdeal)
    (N : Type u) [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hN : Module.support A N ⊆ insert (IsLocalRing.closedPoint A) (Φ : Set (PrimeSpectrum A)))
    (hr : IsSMulRegular N r) (q : ℚ) :
    q * ((Module.length A (QuotSMulTop r N)).toNat : ℚ) =
      ∑ p ∈ Φ, q * ((a3e_locLen p N).toNat : ℚ) *
        ((Module.length A (QuotSMulTop r (A ⧸ p.asIdeal))).toNat : ℚ) := by
  rw [IntersectionProductScaf_parameter_length_rat r Φ hΦm hΦdim hΦr N hN hr,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

#print axioms IntersectionProductScaf_parameter_length_rat_smul

/-- The component-length expansion for a finite flat algebra over a prime quotient. -/
theorem IntersectionProductScaf_parameter_length_flat_primeQuotient
    {A B : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (P : Ideal A) [P.IsPrime] (r : A) (hr : r ∉ P)
    [CommRing B] [Algebra (A ⧸ P) B] [Algebra A B]
    [IsScalarTower A (A ⧸ P) B] [Module.Flat (A ⧸ P) B] [Module.Finite A B]
    (Φ : Finset (PrimeSpectrum A))
    (hΦm : ∀ p ∈ Φ, p ≠ IsLocalRing.closedPoint A)
    (hΦdim : ∀ p ∈ Φ, ∀ q : PrimeSpectrum A, p < q → q = IsLocalRing.closedPoint A)
    (hΦr : ∀ p ∈ Φ, r ∉ p.asIdeal)
    (hB : Module.support A B ⊆ insert (IsLocalRing.closedPoint A) (Φ : Set (PrimeSpectrum A)))
    (q : ℚ) :
    q * ((Module.length A (QuotSMulTop r B)).toNat : ℚ) =
      ∑ p ∈ Φ, q * ((a3e_locLen p B).toNat : ℚ) *
        ((Module.length A (QuotSMulTop r (A ⧸ p.asIdeal))).toNat : ℚ) := by
  exact IntersectionProductScaf_parameter_length_rat_smul r Φ hΦm hΦdim hΦr B hB
    (IntersectionProductScaf_flat_primeQuotient_regular_restrictScalars P r hr) q

#print axioms IntersectionProductScaf_parameter_length_flat_primeQuotient

end ParameterLengths

end HodgeLean.Adapters
