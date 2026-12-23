module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningGradedStepsDefs
import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceBaseChange
import HodgeLean.Foundations.Library.BaseChange.ProjectiveChartMapGeometry
import HodgeLean.Foundations.Program.SchoenTowerL1bAffineIdeal
import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafHomogeneousRatios
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.RingTheory.Localization.Ideal

/-! # Standard charts of a graded presentation after coefficient extension

The standard open where a coordinate is invertible, on the closed subscheme
obtained by extending the coefficients of a graded presentation, is the spectrum
of the degree-zero localization modulo the contracted localized ideal.
Source: Stacks Project (2026), Tag 01M3, Lemma 27.8.1 and §27.8, and Tag 01O3,
Lemma 27.16.10 (checked against source).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveFlatteningChartCover

open MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

section Algebra

variable (n : ℕ) (i : Fin (n + 1))

/-- The contraction of the localized ideal to the degree-zero chart ring.
Source: Stacks Project (2026), Tag 01M3, Lemma 27.8.1 and §27.8 (checked against source). -/
abbrev chartIdeal {B : Type} [CommRing B] (I : Ideal (MvPolynomial (Fin (n + 1)) B)) :
    Ideal (Away (homogeneousSubmodule (Fin (n + 1)) B) (X i : MvPolynomial (Fin (n + 1)) B)) :=
  Ideal.comap (algebraMap (Away (homogeneousSubmodule (Fin (n + 1)) B)
      (X i : MvPolynomial (Fin (n + 1)) B))
    (Localization.Away (X i : MvPolynomial (Fin (n + 1)) B)))
    (Ideal.map (algebraMap (MvPolynomial (Fin (n + 1)) B)
      (Localization.Away (X i : MvPolynomial (Fin (n + 1)) B))) I)

/-- The degree-zero fraction of a homogeneous polynomial over the matching coordinate power. -/
private abbrev stage {B : Type} [CommRing B] (d : ℕ) (p : homogeneousSubmodule (Fin (n + 1)) B d) :
    Away (homogeneousSubmodule (Fin (n + 1)) B) (X i : MvPolynomial (Fin (n + 1)) B) :=
  Away.mk (homogeneousSubmodule (Fin (n + 1)) B) (ProjSpace.X_mem_one B n i) d p.val
    (by simpa only [smul_eq_mul, mul_one] using p.property)

/-- A degree-zero fraction lies in the chart ideal iff a coordinate power multiple of its
numerator lies in the ideal.
Source: Stacks Project (2026), Tag 01M3, Lemma 27.8.1 and §27.8 (checked against source). -/
theorem awayMk_mem_chartIdeal_iff {B : Type} [CommRing B]
    (I : Ideal (MvPolynomial (Fin (n + 1)) B)) (d : ℕ) (g : MvPolynomial (Fin (n + 1)) B) (hg) :
    Away.mk (homogeneousSubmodule (Fin (n + 1)) B) (ProjSpace.X_mem_one B n i) d g hg ∈
        chartIdeal n i I ↔ ∃ k : ℕ, X i ^ k * g ∈ I := by
  change (Away.mk _ (ProjSpace.X_mem_one B n i) d g hg).val ∈ Ideal.map _ I ↔ _
  rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_mem_map_algebraMap_iff]
  constructor
  · rintro ⟨a, ⟨k, rfl⟩, ha⟩
    exact ⟨k, ha⟩
  · rintro ⟨k, hk⟩
    exact ⟨X i ^ k, ⟨k, rfl⟩, hk⟩

private theorem stage_congr {B : Type} [CommRing B] (d : ℕ)
    (p q : homogeneousSubmodule (Fin (n + 1)) B d) (h : p.val = q.val) :
    stage n i d p = stage n i d q := by
  rw [Subtype.ext h]

private theorem stage_eq_zero {B : Type} [CommRing B] (d : ℕ)
    (p : homogeneousSubmodule (Fin (n + 1)) B d) (h : p.val = 0) :
    stage n i d p = 0 := by
  dsimp only [stage]
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, HomogeneousLocalization.val_zero, h, Localization.mk_zero]

private theorem stage_add {B : Type} [CommRing B] (d : ℕ)
    (p q : homogeneousSubmodule (Fin (n + 1)) B d) :
    stage n i d (p + q) = stage n i d p + stage n i d q := by
  dsimp only [stage]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_add, Away.val_mk, Away.val_mk, Away.val_mk,
    Localization.add_mk_self]
  rfl

private theorem stage_mul {B : Type} [CommRing B] (a b : ℕ)
    (p : homogeneousSubmodule (Fin (n + 1)) B a) (q : homogeneousSubmodule (Fin (n + 1)) B b)
    (r : homogeneousSubmodule (Fin (n + 1)) B (a + b)) (hr : r.val = p.val * q.val) :
    stage n i (a + b) r = stage n i a p * stage n i b q := by
  dsimp only [stage]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, Away.val_mk, Away.val_mk, Away.val_mk,
    Localization.mk_mul, hr]
  congr 1
  apply Subtype.ext
  exact pow_add (X i : MvPolynomial (Fin (n + 1)) B) a b

private theorem stage_advance {B : Type} [CommRing B] (d k : ℕ) (g : MvPolynomial (Fin (n + 1)) B)
    (hg) (r : homogeneousSubmodule (Fin (n + 1)) B (k + d)) (hr : r.val = X i ^ k * g) :
    stage n i (k + d) r =
      Away.mk (homogeneousSubmodule (Fin (n + 1)) B) (ProjSpace.X_mem_one B n i) d g hg := by
  dsimp only [stage]
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq, hr]
  congr 1
  change X i ^ d * (X i ^ k * g) = X i ^ (k + d) * g
  ring

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]

local notation "𝒜A" => homogeneousSubmodule (Fin (n + 1)) A

/-- Extension of coefficients on the degree-zero chart rings. -/
private abbrev chartCoeff :
    Away (homogeneousSubmodule (Fin (n + 1)) R) (X i : MvPolynomial (Fin (n + 1)) R) →+*
      Away (homogeneousSubmodule (Fin (n + 1)) A) (X i : MvPolynomial (Fin (n + 1)) A) :=
  HomogeneousLocalization.map (ProjSpace.mvMapGraded R A n) (by
    rintro _ ⟨k, rfl⟩
    exact ⟨k, by simp only [map_pow, ProjSpace.mvMapGraded_X]⟩)

private theorem chartCoeff_stage (d : ℕ) (p : homogeneousSubmodule (Fin (n + 1)) R d) :
    chartCoeff n i R A (stage n i d p) =
      stage n i d ⟨MvPolynomial.map (algebraMap R A) p.val,
        (ProjSpace.mvMapGraded R A n).map_mem p.property⟩ := by
  apply HomogeneousLocalization.val_injective
  simp only [chartCoeff, stage, Away.mk, HomogeneousLocalization.map_mk,
    HomogeneousLocalization.val_mk]
  congr 1
  apply Subtype.ext
  change (ProjSpace.mvMapGraded R A n) (X i ^ d) = X i ^ d
  rw [map_pow, ProjSpace.mvMapGraded_X]

/-- The chart contraction of the extended ideal is generated by the extended chart contraction. -/
private theorem chartIdeal_map (I : Ideal (MvPolynomial (Fin (n + 1)) R))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) R)) :
    (chartIdeal n i I).map (chartCoeff n i R A) =
      chartIdeal n i (I.map (MvPolynomial.map (algebraMap R A))) := by
  classical
  let IA := I.map (MvPolynomial.map (algebraMap R A))
  let J' := (chartIdeal n i I).map (chartCoeff n i R A)
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    obtain ⟨d, g, hg, rfl⟩ :=
      Away.mk_surjective (homogeneousSubmodule (Fin (n + 1)) R) (ProjSpace.X_mem_one R n i) z
    obtain ⟨k, hk⟩ := (awayMk_mem_chartIdeal_iff n i I d g hg).mp hz
    have hg' : g ∈ homogeneousSubmodule (Fin (n + 1)) R d := by
      simpa only [smul_eq_mul, mul_one] using hg
    change chartCoeff n i R A (stage n i d ⟨g, hg'⟩) ∈ chartIdeal n i IA
    rw [chartCoeff_stage]
    refine (awayMk_mem_chartIdeal_iff n i IA d _ _).mpr ⟨k, ?_⟩
    have h := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap R A)) hk
    simpa only [map_mul, map_pow, MvPolynomial.map_X] using h
  · -- The ideal of polynomials all of whose components give chart elements of `J'`.
    let G : Ideal (MvPolynomial (Fin (n + 1)) A) :=
      { carrier := {q | ∀ m, stage n i m (DirectSum.decompose 𝒜A q m) ∈ J'}
        zero_mem' := by
          intro m
          rw [stage_eq_zero n i m (DirectSum.decompose 𝒜A (0 : MvPolynomial (Fin (n + 1)) A) m)
            (by simp only [DirectSum.decompose_zero, DirectSum.zero_apply,
              ZeroMemClass.coe_zero])]
          exact J'.zero_mem
        add_mem' := by
          intro a b ha hb m
          rw [stage_congr n i m (DirectSum.decompose 𝒜A (a + b) m)
            (DirectSum.decompose 𝒜A a m + DirectSum.decompose 𝒜A b m)
            (by simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]),
            stage_add]
          exact J'.add_mem (ha m) (hb m)
        smul_mem' := by
          intro c q hq m
          change stage n i m (DirectSum.decompose 𝒜A (c * q) m) ∈ J'
          have hterm : ∀ e, stage n i m (DirectSum.decompose 𝒜A
              ((DirectSum.decompose 𝒜A c e : MvPolynomial (Fin (n + 1)) A) * q) m) ∈ J' := by
            intro e
            by_cases he : e ≤ m
            · obtain ⟨t, rfl⟩ : ∃ t, m = e + t := ⟨m - e, by omega⟩
              rw [stage_mul n i e t (DirectSum.decompose 𝒜A c e) (DirectSum.decompose 𝒜A q t)
                (DirectSum.decompose 𝒜A
                  ((DirectSum.decompose 𝒜A c e : MvPolynomial (Fin (n + 1)) A) * q) (e + t))
                (by rw [DirectSum.coe_decompose_mul_of_left_mem_of_le 𝒜A
                  (DirectSum.decompose 𝒜A c e).property he, Nat.add_sub_cancel_left])]
              exact J'.mul_mem_left _ (hq t)
            · rw [stage_eq_zero n i m (DirectSum.decompose 𝒜A
                  ((DirectSum.decompose 𝒜A c e : MvPolynomial (Fin (n + 1)) A) * q) m)
                (DirectSum.coe_decompose_mul_of_left_mem_of_not_le 𝒜A
                  (DirectSum.decompose 𝒜A c e).property he)]
              exact J'.zero_mem
          have hsum : ∀ s : Finset ℕ, stage n i m (DirectSum.decompose 𝒜A
              ((∑ e ∈ s, (DirectSum.decompose 𝒜A c e : MvPolynomial (Fin (n + 1)) A)) * q) m) =
              ∑ e ∈ s, stage n i m (DirectSum.decompose 𝒜A
                ((DirectSum.decompose 𝒜A c e : MvPolynomial (Fin (n + 1)) A) * q) m) := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              rw [Finset.sum_empty, Finset.sum_empty, zero_mul]
              exact stage_eq_zero n i m
                (DirectSum.decompose 𝒜A (0 : MvPolynomial (Fin (n + 1)) A) m)
                (by simp only [DirectSum.decompose_zero, DirectSum.zero_apply,
                  ZeroMemClass.coe_zero])
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, add_mul,
                stage_congr n i m (DirectSum.decompose 𝒜A
                    ((DirectSum.decompose 𝒜A c a : MvPolynomial (Fin (n + 1)) A) * q +
                      (∑ x ∈ s, (DirectSum.decompose 𝒜A c x : MvPolynomial (Fin (n + 1)) A)) *
                        q) m)
                  (DirectSum.decompose 𝒜A
                      ((DirectSum.decompose 𝒜A c a : MvPolynomial (Fin (n + 1)) A) * q) m +
                    DirectSum.decompose 𝒜A
                      ((∑ x ∈ s, (DirectSum.decompose 𝒜A c x : MvPolynomial (Fin (n + 1)) A)) *
                        q) m)
                  (by simp only [DirectSum.decompose_add, DirectSum.add_apply,
                    Submodule.coe_add]),
                stage_add]
          have hc : (∑ e ∈ (DirectSum.decompose 𝒜A c).support,
              (DirectSum.decompose 𝒜A c e : MvPolynomial (Fin (n + 1)) A)) = c :=
            DirectSum.sum_support_decompose 𝒜A c
          rw [← hc, hsum]
          exact J'.sum_mem fun e _ => hterm e }
    have hIA : IA ≤ G := by
      obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists
        (homogeneousSubmodule (Fin (n + 1)) R) I).mp hI
      change I.map (MvPolynomial.map (algebraMap R A)) ≤ G
      rw [hS, Ideal.map_span]
      apply Ideal.span_le.mpr
      rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      obtain ⟨e, he⟩ := b.2
      have hbI : (b : MvPolynomial (Fin (n + 1)) R) ∈ I := by
        rw [hS]
        exact Ideal.subset_span ⟨b, hb, rfl⟩
      have heA : MvPolynomial.map (algebraMap R A) (b : MvPolynomial (Fin (n + 1)) R) ∈ 𝒜A e :=
        (ProjSpace.mvMapGraded R A n).map_mem he
      change ∀ m, stage n i m (DirectSum.decompose 𝒜A
        (MvPolynomial.map (algebraMap R A) (b : MvPolynomial (Fin (n + 1)) R)) m) ∈ J'
      intro m
      by_cases hm : e = m
      · subst hm
        rw [stage_congr n i e (DirectSum.decompose 𝒜A
            (MvPolynomial.map (algebraMap R A) (b : MvPolynomial (Fin (n + 1)) R)) e)
          ⟨MvPolynomial.map (algebraMap R A) (b : MvPolynomial (Fin (n + 1)) R), heA⟩
          (DirectSum.decompose_of_mem_same 𝒜A heA), ← chartCoeff_stage n i R A e ⟨_, he⟩]
        apply Ideal.mem_map_of_mem
        exact (awayMk_mem_chartIdeal_iff n i I e _ _).mpr
          ⟨0, by simpa only [pow_zero, one_mul] using hbI⟩
      · rw [stage_eq_zero n i m (DirectSum.decompose 𝒜A
            (MvPolynomial.map (algebraMap R A) (b : MvPolynomial (Fin (n + 1)) R)) m)
          (DirectSum.decompose_of_mem_ne 𝒜A heA hm)]
        exact J'.zero_mem
    intro z hz
    obtain ⟨d, g, hg, rfl⟩ :=
      Away.mk_surjective (homogeneousSubmodule (Fin (n + 1)) A) (ProjSpace.X_mem_one A n i) z
    obtain ⟨k, hk⟩ := (awayMk_mem_chartIdeal_iff n i IA d g hg).mp hz
    have hg' : g ∈ 𝒜A d := by simpa only [smul_eq_mul, mul_one] using hg
    have hxk : (X i ^ k : MvPolynomial (Fin (n + 1)) A) ∈ 𝒜A k := by
      simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded k (ProjSpace.X_mem_one A n i)
    have hprod : X i ^ k * g ∈ 𝒜A (k + d) := SetLike.mul_mem_graded hxk hg'
    have h := hIA hk (k + d)
    rw [stage_advance n i d k g hg _ (DirectSum.decompose_of_mem_same 𝒜A hprod)] at h
    exact h

end Algebra

section Scheme

private theorem appLE_isIso_of_eq {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (U : Y.Opens)
    (V : X.Opens) (hV : V = f ⁻¹ᵁ U) : IsIso (f.appLE U V hV.le) := by
  subst hV
  rw [← Scheme.Hom.app_eq_appLE]
  infer_instance

/-- Chart sections commute with coefficient extension. -/
private theorem awayToSection_comp_appLE_of_eq (n : ℕ) (i : Fin (n + 1)) (R A : Type)
    [CommRing R] [CommRing A] [Algebra R A]
    (h : ProjSpace.standardOpen A n i ≤ ProjSpace.map R A n ⁻¹ᵁ ProjSpace.standardOpen R n i) :
    Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i) ≫
        (ProjSpace.map R A n).appLE (ProjSpace.standardOpen R n i)
          (ProjSpace.standardOpen A n i) h =
      CommRingCat.ofHom (chartCoeff n i R A) ≫
        Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i) := by
  have key : ∀ (t : MvPolynomial (Fin (n + 1)) A)
      (ht : ProjSpace.mvMapGraded R A n (MvPolynomial.X i) = t)
      (h' : Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) A) t ≤
        ProjSpace.map R A n ⁻¹ᵁ ProjSpace.standardOpen R n i),
      Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i) ≫
          (ProjSpace.map R A n).appLE (ProjSpace.standardOpen R n i) _ h' =
        CommRingCat.ofHom (HomogeneousLocalization.map (ProjSpace.mvMapGraded R A n)
          (P := Submonoid.powers (MvPolynomial.X i)) (Q := Submonoid.powers t) (by
            rintro _ ⟨k, rfl⟩
            exact ⟨k, by rw [map_pow, ht]⟩)) ≫
          Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) A) t := by
    intro t ht h'
    subst ht
    exact Proj.awayToSection_comp_appLE (ProjSpace.mvMapGraded R A n)
      (ProjSpace.irrelevant_le_map_mvMapGraded R A n) (ProjSpace.X_mem_one R n i)
  exact key (MvPolynomial.X i) (ProjSpace.mvMapGraded_X R A n i) h

/-- The chart inclusion through the inverse of the chart sections isomorphism. -/
private theorem specMap_inv_fromSpec (A : Type) [CommRing A] (n : ℕ) (i : Fin (n + 1))
    (hDA : IsAffineOpen (ProjSpace.standardOpen A n i)) :
    Spec.map (Proj.basicOpenIsoAway (homogeneousSubmodule (Fin (n + 1)) A)
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) (ProjSpace.X_mem_one A n i)
        Nat.one_pos).inv ≫ hDA.fromSpec =
      Proj.awayι (homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)
        (ProjSpace.X_mem_one A n i) Nat.one_pos := by
  let tA := Proj.basicOpenIsoAway (homogeneousSubmodule (Fin (n + 1)) A)
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) (ProjSpace.X_mem_one A n i) Nat.one_pos
  let B := Proj.basicOpenIsoSpec (homogeneousSubmodule (Fin (n + 1)) A)
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) (ProjSpace.X_mem_one A n i) Nat.one_pos
  have h1 : B.hom = hDA.isoSpec.hom ≫ Spec.map tA.hom := rfl
  have h2 : B.inv = Spec.map tA.inv ≫ hDA.isoSpec.inv := by
    rw [← cancel_epi B.hom, Iso.hom_inv_id, h1, Category.assoc, ← Spec.map_comp_assoc,
      tA.inv_hom_id, Spec.map_id, Category.id_comp, Iso.hom_inv_id]
  change Spec.map tA.inv ≫ hDA.isoSpec.inv ≫ (ProjSpace.standardOpen A n i).ι =
    B.inv ≫ (ProjSpace.standardOpen A n i).ι
  rw [h2, Category.assoc]

/-- Coefficient extension of an ideal sheaf presented on the standard chart.
Source: Stacks Project (2026), Tag 01M3, Lemma 27.8.1 and §27.8 (checked against source). -/
theorem chartIdeal_comap_map (n : ℕ) (i : Fin (n + 1)) (R A : Type) [CommRing R]
    [CommRing A] [Algebra R A] (I : Ideal (MvPolynomial (Fin (n + 1)) R))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) R))
    (J' : (Proj (homogeneousSubmodule (Fin (n + 1)) R)).IdealSheafData)
    (hmem : ∀ (d : ℕ) (f : homogeneousSubmodule (Fin (n + 1)) R d),
        ProjSpace.homogeneousRatioSection R n d f i ∈ J'.ideal ⟨ProjSpace.standardOpen R n i,
          Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R n i) Nat.one_pos⟩ ↔
        ∃ k : ℕ, MvPolynomial.X i ^ k * f.val ∈ I) :
    ((J'.comap (ProjSpace.map R A n)).ideal ⟨ProjSpace.standardOpen A n i,
        Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one A n i) Nat.one_pos⟩).map
      (Proj.basicOpenIsoAway (homogeneousSubmodule (Fin (n + 1)) A)
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) (ProjSpace.X_mem_one A n i)
        Nat.one_pos).inv.hom =
    chartIdeal n i (I.map (MvPolynomial.map (algebraMap R A))) := by
  let tA := Proj.basicOpenIsoAway (homogeneousSubmodule (Fin (n + 1)) A)
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) (ProjSpace.X_mem_one A n i) Nat.one_pos
  let tR := Proj.basicOpenIsoAway (homogeneousSubmodule (Fin (n + 1)) R)
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) (ProjSpace.X_mem_one R n i) Nat.one_pos
  let DA : (Proj (homogeneousSubmodule (Fin (n + 1)) A)).affineOpens :=
    ⟨ProjSpace.standardOpen A n i,
      Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one A n i) Nat.one_pos⟩
  let DR : (Proj (homogeneousSubmodule (Fin (n + 1)) R)).affineOpens :=
    ⟨ProjSpace.standardOpen R n i,
      Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R n i) Nat.one_pos⟩
  have hle : ProjSpace.standardOpen A n i ≤
      ProjSpace.map R A n ⁻¹ᵁ ProjSpace.standardOpen R n i :=
    (ProjSpace.map_preimage_coordinate R A n i).ge
  have hnat : tR.hom ≫ (ProjSpace.map R A n).appLE (ProjSpace.standardOpen R n i)
      (ProjSpace.standardOpen A n i) hle = CommRingCat.ofHom (chartCoeff n i R A) ≫ tA.hom :=
    awayToSection_comp_appLE_of_eq n i R A hle
  have hsec : ∀ (d : ℕ) (g' : MvPolynomial (Fin (n + 1)) R) (hg),
      tR.hom.hom (Away.mk (homogeneousSubmodule (Fin (n + 1)) R) (ProjSpace.X_mem_one R n i)
          d g' hg) ∈ J'.ideal DR ↔
        Away.mk (homogeneousSubmodule (Fin (n + 1)) R) (ProjSpace.X_mem_one R n i) d g' hg ∈
          chartIdeal n i I := by
    intro d g' hg
    have hg' : g' ∈ homogeneousSubmodule (Fin (n + 1)) R d := by
      simpa only [smul_eq_mul, mul_one] using hg
    have hval : tR.hom.hom (Away.mk (homogeneousSubmodule (Fin (n + 1)) R)
        (ProjSpace.X_mem_one R n i) d g' hg) =
          ProjSpace.homogeneousRatioSection R n d ⟨g', hg'⟩ i := rfl
    rw [hval, awayMk_mem_chartIdeal_iff]
    exact hmem d ⟨g', hg'⟩
  have hJR : (chartIdeal n i I).map tR.hom.hom = J'.ideal DR := by
    apply le_antisymm
    · apply Ideal.map_le_iff_le_comap.mpr
      intro z hz
      obtain ⟨d, g', hg, rfl⟩ :=
        Away.mk_surjective (homogeneousSubmodule (Fin (n + 1)) R) (ProjSpace.X_mem_one R n i) z
      exact (hsec d g' hg).mpr hz
    · intro y hy
      obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso tR.hom).2 y
      obtain ⟨d, g', hg, rfl⟩ :=
        Away.mk_surjective (homogeneousSubmodule (Fin (n + 1)) R) (ProjSpace.X_mem_one R n i) z
      exact Ideal.mem_map_of_mem _ ((hsec d g' hg).mp hy)
  have h2 : (J'.comap (ProjSpace.map R A n)).ideal DA =
      (J'.ideal DR).map ((ProjSpace.map R A n).appLE _ _ hle).hom :=
    HodgeLean.Foundations.Program.s2v_l1b_comap_ideal_affine_charts _ _ DR DA hle
  change ((J'.comap (ProjSpace.map R A n)).ideal DA).map tA.inv.hom = _
  rw [h2, ← hJR, Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
    ← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    CommRingCat.hom_ofHom, chartIdeal_map n i R A I hI]

/-- The chart of a closed subscheme of a scheme identified with projective space. -/
private theorem chart_of_iso (n : ℕ) (i : Fin (n + 1)) (A : Type) [CommRing A] {Y : Scheme.{0}}
    (Φ : Proj (homogeneousSubmodule (Fin (n + 1)) A) ≅ Y) (s : Y ⟶ Spec (CommRingCat.of A))
    (hs : Φ.hom ≫ s = ProjSpace.π A n) (K : Y.IdealSheafData) (W : Y.Opens)
    (hW : Φ.hom ⁻¹ᵁ W = ProjSpace.standardOpen A n i)
    (IA : Ideal (MvPolynomial (Fin (n + 1)) A))
    (hK : ((K.comap Φ.hom).ideal ⟨ProjSpace.standardOpen A n i,
        Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one A n i) Nat.one_pos⟩).map
      (Proj.basicOpenIsoAway (homogeneousSubmodule (Fin (n + 1)) A)
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) (ProjSpace.X_mem_one A n i)
        Nat.one_pos).inv.hom = chartIdeal n i IA) :
    ∃ e : (K.subschemeι ⁻¹ᵁ W).toScheme ≅ Spec (CommRingCat.of
        (ProjectiveFlatteningGradedSteps.gradedChartQuotient n IA i)),
      e.hom ≫ Spec.map (CommRingCat.ofHom
          (ProjectiveFlatteningGradedSteps.gradedChartMap n IA i)) =
        (K.subschemeι ⁻¹ᵁ W).ι ≫ K.subschemeι ≫ s := by
  have hDA : IsAffineOpen (ProjSpace.standardOpen A n i) :=
    Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one A n i) Nat.one_pos
  have hWaff : IsAffineOpen W := by
    have h1 : Φ.inv ⁻¹ᵁ (Φ.hom ⁻¹ᵁ W) = W := by
      rw [← Scheme.Hom.comp_preimage, Iso.inv_hom_id, Scheme.Hom.id_preimage]
    rw [← h1, hW]
    exact hDA.preimage_of_isIso Φ.inv
  let WA : Y.affineOpens := ⟨W, hWaff⟩
  let DA : (Proj (homogeneousSubmodule (Fin (n + 1)) A)).affineOpens :=
    ⟨ProjSpace.standardOpen A n i, hDA⟩
  haveI : IsOpenImmersion (K.subschemeCover.f WA) := K.subschemeCover.map_prop WA
  have hrange : Set.range (K.subschemeCover.f WA) = Set.range (K.subschemeι ⁻¹ᵁ W).ι := by
    rw [Scheme.Opens.range_ι]
    exact congrArg (fun V : K.subscheme.Opens => (V : Set K.subscheme))
      (K.opensRange_subschemeCover_map WA)
  let iso1 := IsOpenImmersion.isoOfRangeEq (K.subschemeCover.f WA) (K.subschemeι ⁻¹ᵁ W).ι hrange
  have hiso1 : iso1.hom ≫ (K.subschemeι ⁻¹ᵁ W).ι ≫ K.subschemeι ≫ s =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (K.ideal WA))) ≫ hWaff.fromSpec ≫ s := by
    have hfac : iso1.hom ≫ (K.subschemeι ⁻¹ᵁ W).ι = K.subschemeCover.f WA :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    rw [← Category.assoc, hfac, ← Category.assoc,
      Scheme.IdealSheafData.subschemeCover_map_subschemeι,
      Scheme.IdealSheafData.glueDataObjι_ι]
    exact Category.assoc _ _ _
  let θ1 := Φ.hom.appLE W (ProjSpace.standardOpen A n i) hW.ge
  haveI : IsIso θ1 := appLE_isIso_of_eq Φ.hom W _ hW.symm
  let tA := Proj.basicOpenIsoAway (homogeneousSubmodule (Fin (n + 1)) A)
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) (ProjSpace.X_mem_one A n i) Nat.one_pos
  let θ : Γ(Y, W) ≅ CommRingCat.of (Away (homogeneousSubmodule (Fin (n + 1)) A)
      (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A)) :=
    asIso θ1 ≪≫ tA.symm
  have hθ : θ.hom = θ1 ≫ tA.inv := rfl
  have hideal : (K.ideal WA).map θ.hom.hom = chartIdeal n i IA := by
    have h1 : (K.ideal WA).map θ1.hom = (K.comap Φ.hom).ideal DA :=
      (HodgeLean.Foundations.Program.s2v_l1b_comap_ideal_affine_charts Φ.hom K WA DA hW.ge).symm
    rw [hθ, CommRingCat.hom_comp, ← Ideal.map_map, h1]
    exact hK
  let ψ : (Γ(Y, W) ⧸ K.ideal WA) ≃+*
      ProjectiveFlatteningGradedSteps.gradedChartQuotient n IA i :=
    Ideal.quotientEquiv (K.ideal WA) (chartIdeal n i IA) θ.commRingCatIsoToRingEquiv hideal.symm
  let ψI := ψ.toCommRingCatIso
  let eS : Spec (CommRingCat.of (Γ(Y, W) ⧸ K.ideal WA)) ≅
      Spec (CommRingCat.of (ProjectiveFlatteningGradedSteps.gradedChartQuotient n IA i)) :=
    { hom := Spec.map ψI.inv
      inv := Spec.map ψI.hom
      hom_inv_id := by rw [← Spec.map_comp, ψI.hom_inv_id, Spec.map_id]
      inv_hom_id := by rw [← Spec.map_comp, ψI.inv_hom_id, Spec.map_id] }
  refine ⟨iso1.symm ≪≫ eS, ?_⟩
  have hstruct : Spec.map θ.hom ≫ hWaff.fromSpec ≫ s =
      Spec.map (CommRingCat.ofHom (algebraMap A (Away (homogeneousSubmodule (Fin (n + 1)) A)
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A)))) := by
    rw [hθ, Spec.map_comp, Category.assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec_assoc Φ.hom hWaff hDA hW.ge, hs, ← Category.assoc,
      specMap_inv_fromSpec A n i hDA, ProjSpace.awayι_comp_π]
  have hring : CommRingCat.ofHom (ProjectiveFlatteningGradedSteps.gradedChartMap n IA i) ≫
      ψI.inv = CommRingCat.ofHom (algebraMap A (Away (homogeneousSubmodule (Fin (n + 1)) A)
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A))) ≫ θ.inv ≫
          CommRingCat.ofHom (Ideal.Quotient.mk (K.ideal WA)) := by
    ext a
    rfl
  have hcancel : Spec.map θ.inv ≫ Spec.map θ.hom = 𝟙 _ := by
    rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
  have heS : (iso1.symm ≪≫ eS).hom = iso1.inv ≫ Spec.map ψI.inv := rfl
  rw [heS, Category.assoc, Iso.inv_comp_eq, hiso1]
  have e1 : Spec.map ψI.inv ≫ Spec.map (CommRingCat.ofHom
        (ProjectiveFlatteningGradedSteps.gradedChartMap n IA i)) =
      Spec.map (CommRingCat.ofHom (ProjectiveFlatteningGradedSteps.gradedChartMap n IA i) ≫
        ψI.inv) := (Spec.map_comp _ _).symm
  have e2 : Spec.map (CommRingCat.ofHom (algebraMap A (Away (homogeneousSubmodule (Fin (n + 1)) A)
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A))) ≫ θ.inv ≫
          CommRingCat.ofHom (Ideal.Quotient.mk (K.ideal WA))) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (K.ideal WA))) ≫ Spec.map θ.inv ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (Away (homogeneousSubmodule (Fin (n + 1)) A)
          (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A)))) := by
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap A (Away
          (homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A)))
          ≫ θ.inv ≫ CommRingCat.ofHom (Ideal.Quotient.mk (K.ideal WA))) =
        Spec.map (θ.inv ≫ CommRingCat.ofHom (Ideal.Quotient.mk (K.ideal WA))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap A (Away (homogeneousSubmodule (Fin (n + 1)) A)
            (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A)))) := Spec.map_comp _ _
    have h2 : Spec.map (θ.inv ≫ CommRingCat.ofHom (Ideal.Quotient.mk (K.ideal WA))) =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (K.ideal WA))) ≫ Spec.map θ.inv :=
      Spec.map_comp _ _
    rw [h1, h2, Category.assoc]
  have e3 : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (K.ideal WA))) ≫ Spec.map θ.inv ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (Away (homogeneousSubmodule (Fin (n + 1)) A)
          (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A)))) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (K.ideal WA))) ≫ hWaff.fromSpec ≫ s := by
    rw [← hstruct, ← Category.assoc (Spec.map θ.inv), hcancel, Category.id_comp]
  exact e1.trans ((congrArg Spec.map hring).trans (e2.trans e3))

/-- Coefficient extension of the presented projective space is the product over the test base.
Source: Stacks Project (2026), Tag 01M3, Lemma 27.8.1 and §27.8 (checked against source). -/
theorem exists_coefficient_iso (n : ℕ) {S : Over (Spec ↧ℂ)} [IsAffine S.left]
    (A : Type) [CommRing A] [Algebra Γ(S.left, ⊤) A]
    (e : Proj (homogeneousSubmodule (Fin (n + 1)) Γ(S.left, ⊤)) ≅
      Product (degreeProjectiveSpace n) S)
    (hsnd : e.hom ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom =
      ProjSpace.π Γ(S.left, ⊤) n ≫ S.left.isoSpec.inv) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap Γ(S.left, ⊤) A)) ≫ S.left.isoSpec.inv
    let T := Over.mk (f ≫ S.hom)
    let g : T ⟶ S := Over.homMk f rfl
    ∃ Φ : Proj (homogeneousSubmodule (Fin (n + 1)) A) ≅ Product (degreeProjectiveSpace n) T,
      Φ.hom ≫ pullback.fst (degreeProjectiveSpace n).hom T.hom =
          ProjSpace.map Γ(S.left, ⊤) A n ≫ e.hom ≫
            pullback.fst (degreeProjectiveSpace n).hom S.hom ∧
        Φ.hom ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom = ProjSpace.π A n ∧
        Φ.hom ≫ productMap (degreeProjectiveSpace n) g = ProjSpace.map Γ(S.left, ⊤) A n ≫ e.hom := by
  intro f T g
  let PX := degreeProjectiveSpace n
  let R := Γ(S.left, ⊤)
  have sq1 := ProjSpace.coefficientExtension_isPullback R A n
  have sq2 : IsPullback (e.hom ≫ pullback.fst PX.hom S.hom) (ProjSpace.π R n) PX.hom
      (S.left.isoSpec.inv ≫ S.hom) := by
    refine (IsPullback.of_hasPullback PX.hom S.hom).of_iso e.symm (Iso.refl _) S.left.isoSpec
      (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Iso.inv_hom_id_assoc]
    · simp only [Iso.symm_hom]
      rw [Iso.eq_inv_comp, ← Category.assoc, hsnd, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    · simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
  have hT : T.hom = Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫
      S.left.isoSpec.inv ≫ S.hom := Category.assoc _ _ _
  have hpb : IsPullback (ProjSpace.map R A n ≫ e.hom ≫ pullback.fst PX.hom S.hom)
      (ProjSpace.π A n) PX.hom T.hom := by
    rw [hT]
    exact sq1.paste_horiz sq2
  refine ⟨hpb.isoPullback, hpb.isoPullback_hom_fst, hpb.isoPullback_hom_snd, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, show productMap PX g ≫ pullback.fst PX.hom S.hom =
        pullback.fst PX.hom T.hom by simp [productMap], hpb.isoPullback_hom_fst, Category.assoc]
  · rw [Category.assoc, show productMap PX g ≫ pullback.snd PX.hom S.hom =
        pullback.snd PX.hom T.hom ≫ g.left by simp [productMap],
      ← Category.assoc, hpb.isoPullback_hom_snd, Category.assoc, hsnd, ← Category.assoc, sq1.w,
      Category.assoc]
    rfl

/-- The standard charts of the coefficient-extended closed subscheme.
Source: Stacks Project (2026), Tag 01M3, Lemma 27.8.1 and §27.8, and Tag 01O3,
Lemma 27.16.10 (checked against source). -/
theorem gradedChartCover_of_presents (n : ℕ)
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
    TopologicalSpace.IsOpenCover U ∧ ∀ i,
      ∃ e : (U i).toScheme ≅ Spec (CommRingCat.of
          (ProjectiveFlatteningGradedSteps.gradedChartQuotient n IA i)),
        e.hom ≫ Spec.map (CommRingCat.ofHom
            (ProjectiveFlatteningGradedSteps.gradedChartMap n IA i)) =
          (U i).ι ≫ K.subschemeι ≫ pullback.snd X.hom T.hom := by
  intro PX f T g IA K U
  let R := Γ(S.left, ⊤)
  letI : Algebra ℂ R := (Spec.preimage (S.left.isoSpec.inv ≫ S.hom)).hom.toAlgebra
  obtain ⟨hhom, e, hfst, hsnd, hmem⟩ := hIJ
  refine ⟨TopologicalSpace.IsOpenCover.mk (top_unique fun x _ => ?_), fun i => ?_⟩
  · have h : (K.subschemeι ≫ pullback.fst PX.hom T.hom) x ∈
        ⨆ j, ProjSpace.twistingCover ℂ n j := by
      rw [ProjSpace.iSup_twistingCover]
      trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j.down, hj⟩
  obtain ⟨Φ, hΦfst, hΦsnd, hΦg⟩ : ∃ Φ : Proj (homogeneousSubmodule (Fin (n + 1)) A) ≅
      Product PX T, Φ.hom ≫ pullback.fst PX.hom T.hom =
          ProjSpace.map R A n ≫ e.hom ≫ pullback.fst PX.hom S.hom ∧
        Φ.hom ≫ pullback.snd PX.hom T.hom = ProjSpace.π A n ∧
        Φ.hom ≫ productMap PX g = ProjSpace.map R A n ≫ e.hom :=
    exists_coefficient_iso n A e hsnd
  have hW : Φ.hom ⁻¹ᵁ (pullback.fst PX.hom T.hom ⁻¹ᵁ ProjSpace.standardOpen ℂ n i) =
      ProjSpace.standardOpen A n i := by
    rw [← Scheme.Hom.comp_preimage, hΦfst, hfst, Scheme.Hom.comp_preimage,
      ProjSpace.map_preimage_coordinate, ProjSpace.map_preimage_coordinate]
  have hK : K.comap Φ.hom = (J.comap e.hom).comap (ProjSpace.map R A n) := by
    change (J.comap (productMap PX g)).comap Φ.hom = _
    rw [← Scheme.IdealSheafData.comap_comp, hΦg, Scheme.IdealSheafData.comap_comp]
  have hideal := chartIdeal_comap_map n i R A I hhom (J.comap e.hom) (hmem i)
  rw [← hK] at hideal
  exact chart_of_iso n i A Φ (pullback.snd PX.hom T.hom) hΦsnd K _ hW IA hideal

end Scheme

end ProjectiveFlatteningChartCover

end HodgeLean.Foundations.Library.Hilbert
