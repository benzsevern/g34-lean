module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningGradedStepsDefs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningChartCover
import HodgeLean.Foundations.Library.Hilbert.ProjectiveGradedSectionMap
import HodgeLean.Foundations.Library.Hilbert.ProjectiveGradedSectionSurjectiveProofs
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Localization.Ideal

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveFlatteningGradedSteps

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private def coordinateSaturation {R : Type} [CommRing R] (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) R)) :
    Ideal (MvPolynomial (Fin (n + 1)) R) where
  carrier := {a | ∀ j : Fin (n + 1), ∃ k : ℕ, X j ^ k * a ∈ I}
  zero_mem' := fun j => ⟨0, by rw [mul_zero]; exact I.zero_mem⟩
  add_mem' := by
    intro a b ha hb j
    obtain ⟨r, hr⟩ := ha j
    obtain ⟨s, hs⟩ := hb j
    refine ⟨r + s, ?_⟩
    have h := I.add_mem (I.mul_mem_left (X j ^ s) hr) (I.mul_mem_left (X j ^ r) hs)
    convert h using 1 <;> ring
  smul_mem' := by
    intro c a ha j
    obtain ⟨k, hk⟩ := ha j
    refine ⟨k, ?_⟩
    have h := I.mul_mem_left c hk
    convert h using 1 <;> ring

private theorem coordinateSaturation_homogeneous {R : Type} [CommRing R] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) R))
    (hhom : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) R)) :
    (coordinateSaturation n I).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) R) := by
  intro d a ha j
  obtain ⟨k, hk⟩ := ha j
  refine ⟨k, ?_⟩
  have hpow : (X j ^ k : MvPolynomial (Fin (n + 1)) R).IsHomogeneous k := by
    simpa only [Nat.one_mul] using (isHomogeneous_X R j).pow k
  have hc := hhom (k + d) hk
  rw [DirectSum.coe_decompose_mul_of_left_mem_of_le
    (homogeneousSubmodule (Fin (n + 1)) R) hpow (Nat.le_add_right k d),
    Nat.add_sub_cancel_left] at hc
  exact hc

private theorem saturation_finite_homogeneous_generators {R : Type} [CommRing R] [IsNoetherianRing R] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) R))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) R)) :
    ∃ F : Finset (MvPolynomial (Fin (n + 1)) R),
      I = Ideal.span (F : Set _) ∧
      ∀ a ∈ F, a ∈ I ∧ ∃ d : ℕ, a.IsHomogeneous d := by
  classical
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists
    (homogeneousSubmodule (Fin (n + 1)) R) I).mp hI
  have hfg : (Ideal.span ((fun b : SetLike.homogeneousSubmonoid
      (homogeneousSubmodule (Fin (n + 1)) R) => b.1) '' S)).FG := by
    rw [← hS]
    exact I.fg_of_isNoetherianRing
  obtain ⟨F, hF, hspan⟩ := Submodule.fg_span_iff_fg_span_finset_subset _ |>.mp hfg
  refine ⟨F, hS.trans hspan, fun a ha => ?_⟩
  obtain ⟨b, hb, rfl⟩ := hF ha
  exact ⟨hS ▸ Ideal.subset_span ⟨b, hb, rfl⟩, b.2⟩

private theorem homogeneous_mem_irrelevant_pow {R : Type} [CommRing R] (n d : ℕ)
    (b : homogeneousSubmodule (Fin (n + 1)) R d) :
    b.1 ∈ (Ideal.span (Set.range (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R))) ^ d := by
  let J : Ideal (MvPolynomial (Fin (n + 1)) R) := Ideal.span (Set.range X)
  have hle : homogeneousSubmodule (Fin (n + 1)) R 1 ≤ J.restrictScalars R := by
    rw [homogeneousSubmodule_one_eq_span_X]
    exact Submodule.span_le.mpr (fun a ha => Ideal.subset_span ha)
  have hh : ∀ d, homogeneousSubmodule (Fin (n + 1)) R d ≤ (J ^ d).restrictScalars R := by
    intro d
    induction d with
    | zero =>
      intro a ha
      rw [pow_zero]
      simpa only [Ideal.one_eq_top, Submodule.restrictScalars_top] using
        (show a ∈ (⊤ : Submodule R (MvPolynomial (Fin (n + 1)) R)) from trivial)
    | succ d ih =>
      rw [← homogeneousSubmodule_one_pow (R := R) (σ := Fin (n + 1)) (d + 1),
        pow_succ]
      intro a ha
      refine Submodule.mul_induction_on ha (fun r hr s hs => ?_) (fun r s hr hs => ?_)
      · exact Ideal.mul_mem_mul (ih (by
          rwa [← homogeneousSubmodule_one_pow (R := R) (σ := Fin (n + 1)) d])) (hle hs)
      · exact (J ^ (d + 1)).add_mem hr hs
  exact hh d b.2

private theorem exists_degree_mul_mem_of_coordinate_powers {R : Type} [CommRing R] [IsNoetherianRing R] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) R))
    (a : MvPolynomial (Fin (n + 1)) R)
    (ha : ∀ j : Fin (n + 1), ∃ k : ℕ, X j ^ k * a ∈ I) :
    ∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) R d, b.1 * a ∈ I := by
  let K := I.colon (Ideal.span {a})
  let J : Ideal (MvPolynomial (Fin (n + 1)) R) := Ideal.span (Set.range X)
  have hJK : J ≤ K.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := ha j
    exact ⟨k, Ideal.mem_colon_span_singleton.mpr hk⟩
  obtain ⟨d, hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg_radical hJK
    K.radical.fg_of_isNoetherianRing
  refine ⟨d, fun b => Ideal.mem_colon_span_singleton.mp (hd ?_)⟩
  exact homogeneous_mem_irrelevant_pow n d b

private theorem degree_annihilation_mono {R : Type} [CommRing R] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) R))
    (a : MvPolynomial (Fin (n + 1)) R) (d e : ℕ) (hde : d ≤ e)
    (ha : ∀ b : homogeneousSubmodule (Fin (n + 1)) R d, b.1 * a ∈ I) :
    ∀ b : homogeneousSubmodule (Fin (n + 1)) R e, b.1 * a ∈ I := by
  let H := homogeneousSubmodule (Fin (n + 1)) R
  have hH : H e = H (e - d) * H d := by
    dsimp only [H]
    rw [← homogeneousSubmodule_one_pow (R := R) (σ := Fin (n + 1)) e,
      ← homogeneousSubmodule_one_pow (R := R) (σ := Fin (n + 1)) (e - d),
      ← homogeneousSubmodule_one_pow (R := R) (σ := Fin (n + 1)) d, ← pow_add,
      Nat.sub_add_cancel hde]
  intro b
  have hb : b.1 ∈ H (e - d) * H d := hH ▸ b.2
  refine Submodule.mul_induction_on hb (fun r hr s hs => ?_) (fun r s hr hs => ?_)
  · simpa only [mul_assoc] using I.mul_mem_left r (ha ⟨s, hs⟩)
  · simpa only [add_mul] using I.add_mem hr hs

private theorem saturation_individual_annihilation {R : Type} [CommRing R] [IsNoetherianRing R] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) R)) :
    ∃ d : ℕ, ∀ a ∈ coordinateSaturation n I,
      ∀ b : homogeneousSubmodule (Fin (n + 1)) R d, b.1 * a ∈ I := by
  classical
  obtain ⟨F, hF⟩ := (coordinateSaturation n I).fg_of_isNoetherianRing
  have hmem : ∀ f : F, f.1 ∈ coordinateSaturation n I := by
    intro f
    rw [← hF]
    exact Ideal.subset_span f.2
  choose d hd using fun f : F =>
    exists_degree_mul_mem_of_coordinate_powers n I f.1 (hmem f)
  let N := Finset.univ.sup d
  have hgen : ∀ f ∈ F, ∀ b : homogeneousSubmodule (Fin (n + 1)) R N, b.1 * f ∈ I := by
    intro f hf
    exact degree_annihilation_mono n I f (d ⟨f, hf⟩) N
      (Finset.le_sup (Finset.mem_univ _)) (hd ⟨f, hf⟩)
  refine ⟨N, fun a ha => ?_⟩
  rw [← hF] at ha
  induction ha using Submodule.span_induction with
  | mem a ha => exact hgen a ha
  | zero => intro b; rw [mul_zero]; exact I.zero_mem
  | add a c _ _ ha hc =>
    intro b
    rw [mul_add]
    exact I.add_mem (ha b) (hc b)
  | smul c a _ ha =>
    intro b
    change b.1 * (c * a) ∈ I
    have h := I.mul_mem_left c (ha b)
    convert h using 1 <;> ring

theorem gradedSaturationEventually_aux (n : ℕ) {R : Type} [CommRing R] [IsNoetherianRing R]
    (I : Ideal (MvPolynomial (Fin (n + 1)) R))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ p : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d,
      (∀ i : Fin (n + 1), ∃ k : ℕ, MvPolynomial.X i ^ k * p.val ∈ I) ↔ p.val ∈ I := by
  classical
  let H := homogeneousSubmodule (Fin (n + 1)) R
  let J := coordinateSaturation n I
  obtain ⟨F, hspan, hF⟩ :=
    saturation_finite_homogeneous_generators n J (coordinateSaturation_homogeneous n I hI)
  obtain ⟨N, hN⟩ := saturation_individual_annihilation n I
  choose k hk using fun a : F => (hF a a.2).2
  let m := Finset.univ.sup k
  refine ⟨m + N, fun d hd p => ⟨?_, ?_⟩⟩
  · intro hp
    have hproj : ∀ a ∈ Ideal.span (F : Set (MvPolynomial (Fin (n + 1)) R)), ∀ r,
        (DirectSum.decompose H (r * a) d : MvPolynomial (Fin (n + 1)) R) ∈ I := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem a ha =>
        intro r
        have hkm : k ⟨a, ha⟩ ≤ m := Finset.le_sup (Finset.mem_univ _)
        have hkd : k ⟨a, ha⟩ ≤ d := by omega
        rw [DirectSum.coe_decompose_mul_of_right_mem_of_le H (hk ⟨a, ha⟩) hkd]
        exact degree_annihilation_mono n I a N (d - k ⟨a, ha⟩) (by omega)
          (hN a (hF a ha).1) (DirectSum.decompose H r (d - k ⟨a, ha⟩))
      | zero =>
        intro r
        rw [mul_zero, DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]
        exact I.zero_mem
      | add a b _ _ ha hb =>
        intro r
        rw [mul_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
        exact I.add_mem (ha r) (hb r)
      | smul c a _ ha =>
        intro r
        change (DirectSum.decompose H (r * (c * a)) d : MvPolynomial (Fin (n + 1)) R) ∈ I
        rw [← mul_assoc]
        exact ha (r * c)
    have hpJ : p.val ∈ J := hp
    have h := hproj p.val (hspan ▸ hpJ) 1
    rw [one_mul, DirectSum.decompose_of_mem_same H p.property] at h
    exact h
  · intro hp i
    exact ⟨0, by simpa only [pow_zero, one_mul] using hp⟩

#print axioms gradedSaturationEventually_aux

theorem gradedSectionsSurjective_aux (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (I : Ideal (MvPolynomial (Fin (n + 1)) Γ(S.left, ⊤)))
    (hIJ : ProjectiveGradedPresents n I J) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ u : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤) d →ₗ[Γ(S.left, ⊤)]
          Γ(projectiveFlatteningSections n J d, ⊤),
        Function.Surjective u ∧
          ∀ p, u p = 0 ↔ ∀ i : Fin (n + 1), ∃ k : ℕ, MvPolynomial.X i ^ k * p.val ∈ I := by
  letI : IsNoetherianRing Γ(S.left, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  have hP := hIJ
  obtain ⟨_, e, hfst, hsnd, _⟩ := hP
  open ProjectiveGradedSectionSurjectiveProofs in
  have hres := projSpace_subscheme_restriction_surjective_eventually_aux Γ(S.left, ⊤) n
    (J.comap e.hom)
  obtain ⟨c, hc⟩ := hres
  open ProjectiveGradedSectionSurjectiveProofs in
  exact ⟨c, fun d hd => ⟨projectiveGradedSectionMap n J d,
    projectiveGradedSectionMap_surjective_of_restriction_aux n J e hfst hsnd d (hc d hd),
    fun p => projectiveGradedSectionMap_eq_zero_iff n J I hIJ d p⟩⟩

#print axioms gradedSectionsSurjective_aux

theorem gradedChartCover_aux (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (I : Ideal (MvPolynomial (Fin (n + 1)) Γ(S.left, ⊤)))
    (hIJ : ProjectiveGradedPresents n I J)
    (A : Type) [CommRing A] [Algebra Γ(S.left, ⊤) A] :
    let X := degreeProjectiveSpace n
    let f := Spec.map (CommRingCat.ofHom (algebraMap Γ(S.left, ⊤) A)) ≫ S.left.isoSpec.inv
    let T := Over.mk (f ≫ S.hom)
    let g : T ⟶ S := Over.homMk f rfl
    let IA := Ideal.map (MvPolynomial.map (algebraMap Γ(S.left, ⊤) A)) I
    let K := J.comap (productMap X g)
    let U := fun i : Fin (n + 1) =>
      (K.subschemeι ≫ pullback.fst X.hom T.hom) ⁻¹ᵁ ProjSpace.standardOpen ℂ n i
    IsOpenCover U ∧ ∀ i,
      ∃ e : (U i).toScheme ≅ Spec (CommRingCat.of (gradedChartQuotient n IA i)),
        e.hom ≫ Spec.map (CommRingCat.ofHom (gradedChartMap n IA i)) =
          (U i).ι ≫ K.subschemeι ≫ pullback.snd X.hom T.hom :=
  ProjectiveFlatteningChartCover.gradedChartCover_of_presents n J I hIJ A

#print axioms gradedChartCover_aux

section ChartFlatness

open HomogeneousLocalization
open scoped BigOperators

variable {A : Type} [CommRing A] {n : ℕ} (i : Fin (n + 1))

local notation "H" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A
local notation "x" => MvPolynomial.X (R := A) i
local notation "P" => Submonoid.powers x
local notation "L" => HomogeneousLocalization.Away H x

private def chartStage (d : ℕ) : H d →ₗ[A] L where
  toFun p := Away.mk H (ProjSpace.X_mem_one A n i) d p.val (by simpa using p.property)
  map_add' p q := by
    apply HomogeneousLocalization.val_injective
    rw [val_add, Away.val_mk, Away.val_mk, Away.val_mk, Localization.add_mk_self]
    rfl
  map_smul' a p := by
    apply HomogeneousLocalization.val_injective
    simp only [RingHom.id_apply, Algebra.smul_def (R := A) (A := L), val_mul,
      ProjSpace.val_algebraMap]
    change (Away.mk H (ProjSpace.X_mem_one A n i) d _ _).val =
      algebraMap (MvPolynomial (Fin (n + 1)) A) (Localization P) (MvPolynomial.C a) *
        (Away.mk H (ProjSpace.X_mem_one A n i) d _ _).val
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul]
    congr 1
    exact MvPolynomial.smul_eq_C_mul p.val a

private def chartAdvance (d k : ℕ) (p : H d) : H (d + k) :=
  ⟨x ^ k * p.val, by
    have hx : (x ^ k).IsHomogeneous k := by
      simpa only [Nat.one_mul] using (isHomogeneous_X A i).pow k
    have hp : p.val.IsHomogeneous d := p.property
    apply (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    simpa only [Nat.add_comm] using hx.mul hp⟩

private theorem chartStage_advance (d k : ℕ) (p : H d) :
    chartStage i (d + k) (chartAdvance i d k p) = chartStage i d p := by
  apply HomogeneousLocalization.val_injective
  change (Away.mk H (ProjSpace.X_mem_one A n i) (d + k) _ _).val =
    (Away.mk H (ProjSpace.X_mem_one A n i) d _ _).val
  rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq]
  congr 1
  change x ^ d * (x ^ k * p.val) = x ^ (d + k) * p.val
  rw [pow_add, mul_assoc]

private theorem chartStage_zero_iff (I : Ideal (MvPolynomial (Fin (n + 1)) A))
    (d : ℕ) (p : H d) :
    (Ideal.Quotient.mk _ (chartStage i d p) : gradedChartQuotient n I i) = 0 ↔
      ∃ k : ℕ, x ^ k * p.val ∈ I := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change (Away.mk H (ProjSpace.X_mem_one A n i) d p.val _).val ∈
    Ideal.map (algebraMap (MvPolynomial (Fin (n + 1)) A) (Localization P)) I ↔ _
  rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_mem_map_algebraMap_iff]
  constructor
  · rintro ⟨a, ⟨k, rfl⟩, ha⟩
    exact ⟨k, ha⟩
  · rintro ⟨k, hk⟩
    exact ⟨x ^ k, ⟨k, rfl⟩, hk⟩

private def chartQuotientStage (I : Ideal (MvPolynomial (Fin (n + 1)) A)) (d : ℕ) :
    projectiveGradedQuotient n I d →ₗ[A] gradedChartQuotient n I i :=
  ((I.restrictScalars A).comap (H d).subtype).liftQ
    (((Ideal.Quotient.mkₐ A _).toLinearMap).comp (chartStage i d)) (by
      intro p hp
      change (Ideal.Quotient.mk _ (chartStage i d p) : gradedChartQuotient n I i) = 0
      exact (chartStage_zero_iff i I d p).mpr ⟨0, by
        simpa only [pow_zero, one_mul] using (show p.val ∈ I from hp)⟩)

private theorem chartQuotientStage_mk (I : Ideal (MvPolynomial (Fin (n + 1)) A))
    (d : ℕ) (p : H d) :
    chartQuotientStage i I d (Submodule.Quotient.mk p) =
      Ideal.Quotient.mk _ (chartStage i d p) := rfl

end ChartFlatness

theorem gradedChartRingFlat_aux (n : ℕ) {A : Type} [CommRing A]
    (I : Ideal (MvPolynomial (Fin (n + 1)) A)) (D : ℕ)
    (h : ∀ d ≥ D, Module.Flat A (projectiveGradedQuotient n I d)) (i : Fin (n + 1)) :
    (gradedChartMap n I i).Flat := by
  classical
  let H := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A
  let Q := gradedChartQuotient n I i
  change (algebraMap A Q).Flat
  apply RingHom.flat_algebraMap_iff.mpr
  apply Module.Flat.of_forall_isTrivialRelation
  intro l f b hb
  have hrep : ∀ j, ∃ d, ∃ p : H d, Ideal.Quotient.mk _ (chartStage i d p) = b j := by
    intro j
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (b j)
    obtain ⟨d, p, hp, he⟩ :=
      HomogeneousLocalization.Away.mk_surjective H (ProjSpace.X_mem_one A n i) a
    refine ⟨d, ⟨p, by simpa using hp⟩, ?_⟩
    exact (congrArg (Ideal.Quotient.mk _) he).trans ha
  choose d p hp using hrep
  let m := max D (Finset.univ.sup d)
  have hdm (j : Fin l) : d j ≤ m :=
    (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
  have hadvance (e t k : ℕ) (he : e + t = k) (v : H e) :
      chartStage i k (he ▸ chartAdvance i e t v) = chartStage i e v := by
    subst k
    exact chartStage_advance i e t v
  let q (j : Fin l) : H m :=
    (Nat.add_sub_of_le (hdm j)) ▸ chartAdvance i (d j) (m - d j) (p j)
  have hq (j : Fin l) : (Ideal.Quotient.mk _ (chartStage i m (q j)) : Q) = b j :=
    (congrArg (Ideal.Quotient.mk _) (hadvance (d j) (m - d j) m (Nat.add_sub_of_le (hdm j)) (p j))).trans (hp j)
  let S : H m →ₗ[A] Q := (Ideal.Quotient.mkₐ A _).toLinearMap.comp (chartStage i m)
  have hSq (j : Fin l) : S (q j) = b j := hq j
  have hsum : S (∑ j, f j • q j) = 0 := by
    simpa only [map_sum, map_smul, hSq] using hb
  obtain ⟨k, hk⟩ := (chartStage_zero_iff i I m _).mp hsum
  let z (j : Fin l) := chartAdvance i m k (q j)
  let W := (I.restrictScalars A).comap (H (m + k)).subtype
  let y (j : Fin l) : projectiveGradedQuotient n I (m + k) := W.mkQ (z j)
  have hy : ∑ j, f j • y j = 0 := by
    simp only [y, ← map_smul, ← map_sum]
    apply (Submodule.Quotient.mk_eq_zero W).mpr
    change ((∑ j, f j • z j : H (m + k)) : MvPolynomial (Fin (n + 1)) A) ∈ I
    simpa only [Submodule.coe_sum, Submodule.coe_smul, z, chartAdvance,
      Finset.mul_sum, mul_smul_comm] using hk
  letI := h (m + k) ((le_max_left D _).trans (Nat.le_add_right m k))
  obtain ⟨r, a, v, hv, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hy
  let F := chartQuotientStage i I (m + k)
  refine ⟨r, a, fun j => F (v j), fun j => ?_, ha⟩
  have hFy : F (y j) = b j :=
    (chartQuotientStage_mk i I _ _).trans
      ((congrArg (Ideal.Quotient.mk _) (chartStage_advance i m k (q j))).trans (hq j))
  simpa only [hFy, map_sum, map_smul] using congrArg F (hv j)

#print axioms gradedChartRingFlat_aux

end ProjectiveFlatteningGradedSteps

end HodgeLean.Foundations.Library.Hilbert
