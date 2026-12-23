module

public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.KrullDimension.Basic

import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
import Mathlib.AlgebraicGeometry.FunctionField
import HodgeLean.Ported.Hironaka.Algebra.Proj.Dehomogenize
import Mathlib.Algebra.Polynomial.Laurent
import HodgeConjecture.Mathlib.Algebra.PolynomialCatenary
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.NoetherNormalization

/-! # Proof targets for projective cone chart dimensions -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace

namespace HodgeLean.Foundations.Library.Hilbert

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra

-- The existing finite-type dimension theorem is specialized to Type 0.
private theorem finiteType_dimension_and_trdeg
    (K : Type u) (A : Type v) [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] :
    ∃ d : ℕ, ringKrullDim A = d ∧ Algebra.trdeg K A = d := by
  obtain ⟨d, f, hf, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin d) K
  letI : Algebra P A := f.toAlgebra
  letI : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hf
  letI : Algebra.IsIntegral P A := ⟨hint⟩
  letI : IsScalarTower K P A := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  refine ⟨d, ?_, ?_⟩
  · rw [PolynomialCatenary.ringKrullDim_eq_of_isIntegral_of_injective hf,
      MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    simp
  · have h := lift_trdeg_add_eq K P A
    have hzero : Algebra.trdeg P A = 0 := trdeg_eq_zero
    rw [hzero, Cardinal.lift_zero, add_zero] at h
    have hp : Algebra.trdeg K P = d := by
      rw [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast]
    apply Cardinal.lift_injective.{u, v}
    simpa only [hp, Cardinal.lift_natCast] using h.symm

/-- Dimension is unchanged by inverting a nonzero element of a finite type domain.
Source: Stacks Project, Lemma 10.116.1 (Tag 00P0). -/
theorem ringKrullDim_away_eq_of_finiteType_domain_aux
    (K R : Type*) [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    [Algebra.FiniteType K R] (x : R) (hx : x ≠ 0) :
    ringKrullDim (Localization.Away x) = ringKrullDim R := by
  let S := Localization.Away x
  letI : IsDomain S := Localization.Away.isDomain hx
  letI : FaithfulSMul K R :=
    (faithfulSMul_iff_algebraMap_injective K R).mpr (algebraMap K R).injective
  letI : FaithfulSMul R S :=
    (faithfulSMul_iff_algebraMap_injective R S).mpr
      (IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hx))
  letI : Algebra.IsAlgebraic R S := IsLocalization.isAlgebraic S (Submonoid.powers x)
  obtain ⟨d, hd, htd⟩ := finiteType_dimension_and_trdeg K R
  obtain ⟨e, he, hte⟩ := finiteType_dimension_and_trdeg K S
  have ht := trdeg_add_eq K R (A := S)
  rw [trdeg_eq_zero (R := R) (A := S), add_zero, htd, hte] at ht
  have hde : d = e := by exact_mod_cast ht
  rw [he, hd, hde]

private noncomputable def functionFieldBaseMap
    {K : Type u} [Field K] {Z : Scheme.{u}} [IsIntegral Z]
    (f : Z ⟶ Spec (CommRingCat.of K)) : K →+* Z.functionField :=
  ((Z.germToFunctionField ⊤).hom.comp
    (f.appLE ⊤ ⊤ (by simp)).hom).comp
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom

private theorem affineOpen_dimension_and_functionField_trdeg
    {K : Type u} [Field K] {Z : Scheme.{u}} [IsIntegral Z]
    (f : Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]
    (U : Z.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI : Algebra K Z.functionField := (functionFieldBaseMap f).toAlgebra
    ∃ d : ℕ, topologicalKrullDim U = d ∧ Algebra.trdeg K Z.functionField = d := by
  let S := CommRingCat.of K
  have hle : U ≤ f ⁻¹ᵁ (⊤ : (Spec S).Opens) := by simp
  let φ := (f.appLE ⊤ U hle).hom.comp (Scheme.ΓSpecIso S).inv.hom
  letI : Algebra K Γ(Z, U) := φ.toAlgebra
  letI : Algebra K Z.functionField := (functionFieldBaseMap f).toAlgebra
  letI : Algebra.FiniteType K Γ(Z, U) :=
    (f.finiteType_appLE (isAffineOpen_top (Spec S)) hU hle).comp
      (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso S).inv).2)
  letI : IsScalarTower K Γ(Z, U) Z.functionField := IsScalarTower.of_algebraMap_eq' (by
    have hg :
        f.appLE ⊤ U hle ≫ Z.germToFunctionField U =
          f.appLE ⊤ ⊤ (by simp) ≫ Z.germToFunctionField ⊤ := by
      rw [← f.appLE_map (V := ⊤) (V' := U) (by simp) (homOfLE le_top).op,
        Category.assoc, Z.presheaf.germ_res]
    ext r
    exact (ConcreteCategory.congr_hom hg ((Scheme.ΓSpecIso S).inv r)).symm)
  letI : FaithfulSMul K Γ(Z, U) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap K Γ(Z, U)).injective
  letI : IsFractionRing Γ(Z, U) Z.functionField :=
    functionField_isFractionRing_of_isAffineOpen Z U hU
  letI : Algebra.IsAlgebraic Γ(Z, U) Z.functionField :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors Γ(Z, U))
  obtain ⟨d, hd, ht⟩ := finiteType_dimension_and_trdeg K Γ(Z, U)
  refine ⟨d, ?_, ?_⟩
  · calc
      topologicalKrullDim U = Order.krullDim U :=
        Scheme.topologicalKrullDim_eq_orderKrullDim U.toScheme
      _ = ringKrullDim Γ(Z, U) := orderKrullDim_affineOpen_eq_ringKrullDim U hU
      _ = d := hd
  · have h := trdeg_add_eq K Γ(Z, U) (A := Z.functionField)
    rw [trdeg_eq_zero (R := Γ(Z, U)) (A := Z.functionField), add_zero, ht] at h
    exact h.symm

private theorem affineOpen_dimension_eq
    {K : Type u} [Field K] {Z : Scheme.{u}} [IsIntegral Z]
    (f : Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]
    (U : Z.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    topologicalKrullDim U = topologicalKrullDim Z := by
  letI : Algebra K Z.functionField := (functionFieldBaseMap f).toAlgebra
  obtain ⟨d, hd, ht⟩ := affineOpen_dimension_and_functionField_trdeg f U hU
  have hV (V : Z.Opens) (hV' : IsAffineOpen V) [Nonempty V] :
      topologicalKrullDim V = (d : WithBot ℕ∞) := by
    obtain ⟨e, he, hte⟩ := affineOpen_dimension_and_functionField_trdeg f V hV'
    have hde : d = e := by exact_mod_cast ht.symm.trans hte
    rw [he, hde]
  refine le_antisymm (topologicalKrullDim_subspace_le _ _) ?_
  rw [hd, Scheme.topologicalKrullDim_eq_orderKrullDim]
  apply Z.orderKrullDim_le_of_exists_open_orderKrullDim_le d
  intro x
  obtain ⟨_, ⟨V, hV', rfl⟩, hx, _⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  letI : Nonempty V := ⟨⟨x, hx⟩⟩
  refine ⟨V, hx, ?_⟩
  exact (Scheme.topologicalKrullDim_eq_orderKrullDim
    (show Z.Opens from V).toScheme).symm.le.trans (hV V hV').le

/-- A coordinate chart through the generic point has the dimension of its closure.
Source: Stacks Project, Lemma 33.20.3 (Tag 0A21). -/
theorem projectiveClosure_basicOpen_krullDim_eq_aux
    {K : Type*} [Field K] {n : ℕ}
    (y : Proj (homogeneousSubmodule (Fin (n + 1)) K))
    (i : Fin (n + 1)) (hi : X i ∉ y.asHomogeneousIdeal.toIdeal) :
    topologicalKrullDim {z : closure ({y} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) K))) //
        X i ∉ z.val.asHomogeneousIdeal.toIdeal} =
      topologicalKrullDim (closure ({y} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) K)))) := by
  let P := Proj (homogeneousSubmodule (Fin (n + 1)) K)
  let Z := cycleComponent P y
  let ι := cycleComponentι P y
  let f : Z ⟶ Spec (CommRingCat.of K) := ι ≫ ProjSpace.π K n
  let U := Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) K) (X i)
  have hU : IsAffineOpen U :=
    Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one K n i) one_pos
  letI : IsClosedImmersion ι := inferInstanceAs (IsClosedImmersion (cycleComponentι P y))
  letI : IsIntegral Z := inferInstanceAs (IsIntegral (cycleComponent P y))
  letI : LocallyOfFiniteType f :=
    inferInstanceAs (LocallyOfFiniteType (ι ≫ ProjSpace.π K n))
  have hW : IsAffineOpen (ι ⁻¹ᵁ U) := hU.preimage ι
  letI : Nonempty (ι ⁻¹ᵁ U) := ⟨⟨⟨y, subset_closure (Set.mem_singleton y)⟩, hi⟩⟩
  exact affineOpen_dimension_eq f (ι ⁻¹ᵁ U) hW

private theorem projectiveChart_quotient_dimension
    {K : Type u} [Field K] {n : ℕ}
    (y : Proj (homogeneousSubmodule (Fin (n + 1)) K))
    (i : Fin (n + 1)) (hi : X i ∉ y.asHomogeneousIdeal.toIdeal) :
    let G := homogeneousSubmodule (Fin (n + 1)) K
    let e := TopCat.homeoOfIso (projIsoSpecTopComponent (𝒜 := G) (ProjSpace.X_mem_one K n i) one_pos)
    ringKrullDim (HomogeneousLocalization.Away G (X i) ⧸ (e ⟨y, hi⟩).asIdeal) =
      topologicalKrullDim {z : closure ({y} : Set (Proj G)) //
        X i ∉ z.val.asHomogeneousIdeal.toIdeal} := by
  classical
  dsimp only
  let G := homogeneousSubmodule (Fin (n + 1)) K
  let U := ProjectiveSpectrum.basicOpen G (X i)
  let e : U ≃ₜ PrimeSpectrum (HomogeneousLocalization.Away G (X i)) :=
    TopCat.homeoOfIso (projIsoSpecTopComponent (𝒜 := G) (ProjSpace.X_mem_one K n i) one_pos)
  let yU : U := ⟨y, hi⟩
  let q := (e yU).asIdeal
  let v : U → Proj G := Subtype.val
  have hv : IsOpenMap v := U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  have hvpre : v ⁻¹' ({y} : Set (Proj G)) = {yU} := by
    ext x
    exact ⟨fun hx ↦ Subtype.ext hx, fun hx ↦ congrArg v (Set.mem_singleton_iff.mp hx)⟩
  have hc : v ⁻¹' closure ({y} : Set (Proj G)) = closure ({yU} : Set U) := by
    rw [hv.preimage_closure_eq_closure_preimage continuous_subtype_val, hvpre]
  let S := v ⁻¹' closure ({y} : Set (Proj G))
  let T := {z : closure ({y} : Set (Proj G)) // X i ∉ z.val.asHomogeneousIdeal.toIdeal}
  let swap : T ≃ₜ S :=
    { toFun := fun z ↦ ⟨⟨z.val.val, z.property⟩, z.val.property⟩
      invFun := fun z ↦ ⟨⟨z.val.val, z.property⟩, z.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by
        change Continuous (fun z : T ↦ (⟨⟨z.val.val, z.property⟩, z.val.property⟩ : S))
        exact ((continuous_subtype_val.subtype_val : Continuous (fun z : T ↦ z.val.val)).subtype_mk
          (fun z ↦ z.property)).subtype_mk (fun z ↦ z.val.property)
      continuous_invFun := by
        change Continuous (fun z : S ↦ (⟨⟨z.val.val, z.property⟩, z.val.property⟩ : T))
        exact ((continuous_subtype_val.subtype_val : Continuous (fun z : S ↦ z.val.val)).subtype_mk
          (fun z ↦ z.property)).subtype_mk (fun z ↦ z.val.property) }
  have he : e ⁻¹' PrimeSpectrum.zeroLocus q = S := by
    change e ⁻¹' PrimeSpectrum.zeroLocus (e yU).asIdeal = _
    rw [← PrimeSpectrum.closure_singleton (e yU), e.preimage_closure]
    have hs : e ⁻¹' {e yU} = {yU} := by
      ext x
      exact ⟨fun hx ↦ e.injective hx, fun hx ↦ congrArg e (Set.mem_singleton_iff.mp hx)⟩
    rw [hs]
    exact hc.symm
  let f := Ideal.Quotient.mk q
  have hsurj : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hf := PrimeSpectrum.isEmbedding_comap_of_surjective _ f hsurj
  have hr : Set.range (PrimeSpectrum.comap f) = PrimeSpectrum.zeroLocus q := by
    rw [range_comap_of_surjective _ f hsurj]
    rw [Ideal.mk_ker]
  let eqv := (hf.toHomeomorph.trans (Homeomorph.setCongr hr)).trans
    ((e.subtype (fun x ↦ Iff.symm (Set.ext_iff.mp he x))).symm.trans swap.symm)
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm.trans
    (eqv.isHomeomorph.topologicalKrullDim_eq _)

section ConeLaurent

open scoped AlgebraicGeometry.Proj

variable {K : Type u} [Field K] {n : ℕ}
  (y : Proj (homogeneousSubmodule (Fin (n + 1)) K))
  (i : Fin (n + 1)) (hi : X i ∉ y.asHomogeneousIdeal.toIdeal)

local notation "R" => MvPolynomial (Fin (n + 1)) K
local notation "G" => homogeneousSubmodule (Fin (n + 1)) K
local notation "A" => HomogeneousLocalization.Away G (X i)
local notation "p" => y.asHomogeneousIdeal.toIdeal
local notation "q" => (ProjIsoSpecTopComponent.ToSpec.carrier (𝒜 := G)
  (f := X i) (Subtype.mk y hi))
local notation "B" => A ⧸ q

private noncomputable def normalizedCoordinateMap : R →+* B :=
  (Ideal.Quotient.mk q).comp (aeval (Proj.mkX K i (X i) rfl)).toRingHom

private theorem normalizedCoordinateMap_homogeneous
    {F : R} {d : ℕ} (hF : F.IsHomogeneous d) :
    normalizedCoordinateMap y i hi F = 0 ↔ F ∈ p := by
  change Ideal.Quotient.mk q (aeval (Proj.mkX K i (X i) rfl) F) = 0 ↔ _
  have hdeg : F ∈ G d := (mem_homogeneousSubmodule d F).mpr hF
  have hchart := Proj.aeval_mkX_of_mem K i (X i) rfl hdeg
  exact Ideal.Quotient.eq_zero_iff_mem.trans
    ((Iff.of_eq (congrArg (fun z : A ↦ z ∈ q) hchart)).trans
      (ProjIsoSpecTopComponent.ToSpec.mk_mem_carrier ⟨y, hi⟩ _))

private theorem exists_normalizedCoordinateMap (b : B) :
    ∃ (F : R) (d : ℕ), F.IsHomogeneous d ∧ normalizedCoordinateMap y i hi F = b := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨d, F, hF, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective G (ProjSpace.X_mem_one K n i) a
  have hdeg : F ∈ G d := by simpa only [Nat.nsmul_eq_mul, mul_one] using hF
  exact ⟨F, d, (mem_homogeneousSubmodule _ _).mp hdeg,
    congrArg (Ideal.Quotient.mk q) (Proj.aeval_mkX_of_mem K i (X i) rfl hdeg)⟩

private noncomputable def coneRescaling : R →+* LaurentPolynomial B :=
  eval₂Hom (LaurentPolynomial.C.comp
    ((normalizedCoordinateMap y i hi).comp MvPolynomial.C))
    (fun j ↦ LaurentPolynomial.C (normalizedCoordinateMap y i hi (X j)) *
      LaurentPolynomial.T 1)

private theorem coneRescaling_homogeneous
    {F : R} {d : ℕ} (hF : F.IsHomogeneous d) :
    coneRescaling y i hi F = LaurentPolynomial.C (normalizedCoordinateMap y i hi F) *
      LaurentPolynomial.T d := by
  simp only [coneRescaling, coe_eval₂Hom]
  rw [Proj.eval₂_mul_right_of_isHomogeneous K _ _ _ hF, LaurentPolynomial.T_pow,
    mul_one, mul_comm (LaurentPolynomial.C (normalizedCoordinateMap y i hi F))]
  congr 1
  exact (RingHom.congr_fun ((MvPolynomial.ringHom_ext
    (fun c ↦ eval₂Hom_C _ _ c)
    (fun j ↦ eval₂Hom_X' _ _ j)) :
    eval₂Hom (LaurentPolynomial.C.comp
      ((normalizedCoordinateMap y i hi).comp MvPolynomial.C))
      (fun j ↦ LaurentPolynomial.C (normalizedCoordinateMap y i hi (X j))) =
        LaurentPolynomial.C.comp (normalizedCoordinateMap y i hi)) F)

private theorem coneRescaling_ker : RingHom.ker (coneRescaling y i hi) = p := by
  classical
  ext F
  rw [RingHom.mem_ker]
  have he : coneRescaling y i hi F =
      ∑ d ∈ Finset.range (F.totalDegree + 1),
        AddMonoidAlgebra.single (d : ℤ)
          (normalizedCoordinateMap y i hi (homogeneousComponent d F)) := by
    conv_lhs => rw [← sum_homogeneousComponent F, map_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [coneRescaling_homogeneous y i hi (homogeneousComponent_isHomogeneous d F),
      LaurentPolynomial.single_eq_C_mul_T]
  constructor
  · intro hF
    have hsum := congrArg (fun f : LaurentPolynomial B ↦ f.coeff) (he.symm.trans hF)
    simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_zero] at hsum
    rw [← sum_homogeneousComponent F]
    apply Ideal.sum_mem
    intro d hd
    apply (normalizedCoordinateMap_homogeneous y i hi
      (homogeneousComponent_isHomogeneous d F)).mp
    have hc := DFunLike.congr_fun hsum (d : ℤ)
    rw [Finset.sum_apply', Finset.sum_eq_single_of_mem d hd, Finsupp.single_eq_same,
      Finsupp.zero_apply] at hc
    · exact hc
    · intro e _ hed
      exact Finsupp.single_eq_of_ne' (fun h ↦ hed (Int.ofNat.inj h))
  · intro hF
    rw [he]
    apply Finset.sum_eq_zero
    intro d _
    rw [(normalizedCoordinateMap_homogeneous y i hi
      (homogeneousComponent_isHomogeneous d F)).mpr
      (homogeneousComponent_mem_of_mem y.asHomogeneousIdeal.isHomogeneous hF d),
      AddMonoidAlgebra.single_zero]

local notation "Q" => R ⧸ p
local notation "x" => Ideal.Quotient.mk p (X i)
local notation "L" => Localization.Away x

private theorem coneRescaling_coordinate : coneRescaling y i hi (X i) = LaurentPolynomial.T 1 := by
  rw [coneRescaling, eval₂Hom_X']
  have h : normalizedCoordinateMap y i hi (X i) = 1 := by
    change Ideal.Quotient.mk q (aeval (Proj.mkX K i (X i) rfl) (X i)) = 1
    rw [aeval_X, Proj.mkX_self, map_one]
  rw [h, map_one, one_mul]

private noncomputable def coneLaurentHom : L →+* LaurentPolynomial B :=
  let f := Ideal.Quotient.lift p (coneRescaling y i hi) (coneRescaling_ker y i hi).ge
  IsLocalization.Away.lift x (g := f) (by
    change IsUnit (coneRescaling y i hi (X i))
    rw [coneRescaling_coordinate]
    exact LaurentPolynomial.isUnit_T 1)

private theorem coneLaurentHom_base (F : R) :
    coneLaurentHom y i hi (algebraMap Q L (Ideal.Quotient.mk p F)) =
      coneRescaling y i hi F := by
  unfold coneLaurentHom
  rw [IsLocalization.Away.lift_eq]
  rfl

private theorem coneLaurentHom_injective : Function.Injective (coneLaurentHom y i hi) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers x) z
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hm := congrArg (coneLaurentHom y i hi) (IsLocalization.mk'_spec L (Ideal.Quotient.mk p F) s)
  rw [map_mul, hz, zero_mul, coneLaurentHom_base] at hm
  have hp : F ∈ p := by
    rw [← coneRescaling_ker y i hi, RingHom.mem_ker]
    exact hm.symm
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, IsLocalization.mk'_zero]

private theorem coneLaurentHom_surjective : Function.Surjective (coneLaurentHom y i hi) := by
  let f := coneLaurentHom y i hi
  let t : L := algebraMap Q L x
  let v : L := IsLocalization.Away.invSelf x
  have ht : f t = LaurentPolynomial.T 1 :=
    (coneLaurentHom_base y i hi _).trans (coneRescaling_coordinate y i hi)
  have hv : f v = LaurentPolynomial.T (-1) := by
    have htv : t * v = 1 := IsLocalization.Away.mul_invSelf x
    have h := congrArg f htv
    rw [map_mul, ht, map_one] at h
    have hu : IsUnit (LaurentPolynomial.T 1 : LaurentPolynomial B) := LaurentPolynomial.isUnit_T 1
    apply hu.mul_left_cancel
    rw [h, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hc (b : B) : LaurentPolynomial.C b ∈ f.range := by
    obtain ⟨F, d, hg, hNorm⟩ := exists_normalizedCoordinateMap y i hi b
    refine ⟨algebraMap Q L (Ideal.Quotient.mk p F) * v ^ d, ?_⟩
    change coneLaurentHom y i hi _ = _
    rw [map_mul, map_pow, show coneLaurentHom y i hi v = _ from hv, coneLaurentHom_base,
      coneRescaling_homogeneous y i hi hg, hNorm, LaurentPolynomial.T_pow, mul_neg_one,
      mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
  intro w
  refine LaurentPolynomial.induction_on w hc (fun ha hb ↦ f.range.add_mem ha hb) ?_ ?_
  · intro d b hb
    rw [LaurentPolynomial.T_add, ← mul_assoc]
    exact f.range.mul_mem hb ⟨t, ht⟩
  · intro d b hb
    rw [sub_eq_add_neg, LaurentPolynomial.T_add, ← mul_assoc]
    exact f.range.mul_mem hb ⟨v, hv⟩

private theorem coneLaurent_dimension : ringKrullDim L = ringKrullDim B + 1 := by
  letI : Ideal.IsPrime q := ProjIsoSpecTopComponent.ToSpec.isPrime_carrier ⟨y, hi⟩
  letI : IsDomain B := Ideal.Quotient.isDomain q
  let g := normalizedCoordinateMap y i hi
  let k := g.comp (algebraMap K R)
  have hg : g.FiniteType := RingHom.FiniteType.of_surjective g (fun b ↦ by
    obtain ⟨F, _, _, hF⟩ := exists_normalizedCoordinateMap y i hi b
    exact ⟨F, hF⟩)
  have hk : k.FiniteType := hg.comp (RingHom.finiteType_algebraMap.mpr
    (inferInstanceAs (Algebra.FiniteType K R)))
  letI : Algebra K B := k.toAlgebra
  letI : Algebra.FiniteType K B := hk
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  let e := RingEquiv.ofBijective (coneLaurentHom y i hi)
    ⟨coneLaurentHom_injective y i hi, coneLaurentHom_surjective y i hi⟩
  let e' := IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : Polynomial B))
    (LaurentPolynomial B) (Localization.Away (Polynomial.X : Polynomial B))
  calc
    ringKrullDim L = ringKrullDim (LaurentPolynomial B) := ringKrullDim_eq_of_ringEquiv e
    _ = ringKrullDim (Localization.Away (Polynomial.X : Polynomial B)) :=
      ringKrullDim_eq_of_ringEquiv e'.toRingEquiv
    _ = ringKrullDim (Polynomial B) :=
      ringKrullDim_away_eq_of_finiteType_domain_aux K (Polynomial B) _ Polynomial.X_ne_zero
    _ = ringKrullDim B + 1 := Polynomial.ringKrullDim_of_isNoetherianRing

end ConeLaurent

/-- The localized cone has one more dimension than the corresponding projective chart.
Source: Stacks Project, Sections 27.8 (Tag 01M3) and 37.51 (Tag 0EKF), and Lemma 10.116.1 (Tag 00P0). -/
theorem projectiveCone_away_ringKrullDim_eq_aux
    {K : Type*} [Field K] {n : ℕ}
    (y : Proj (homogeneousSubmodule (Fin (n + 1)) K))
    (i : Fin (n + 1)) (hi : X i ∉ y.asHomogeneousIdeal.toIdeal) :
    ringKrullDim (Localization.Away
      (Ideal.Quotient.mk y.asHomogeneousIdeal.toIdeal (X i))) =
      topologicalKrullDim {z : closure ({y} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) K))) //
        X i ∉ z.val.asHomogeneousIdeal.toIdeal} + 1 := by
  exact (coneLaurent_dimension y i hi).trans
    (congrArg (· + 1) (projectiveChart_quotient_dimension y i hi))

end HodgeLean.Foundations.Library.Hilbert
