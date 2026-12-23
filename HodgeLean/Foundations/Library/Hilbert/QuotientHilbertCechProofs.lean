module

public import HodgeLean.Foundations.Library.Hilbert.ComplexProjPresentationDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ModulePresheafCechFiniteUnitClosedImmersionProj

import HodgeLean.Foundations.Library.Hilbert.CechExactSequence
import HodgeLean.Foundations.Library.Hilbert.CechVanishing
import HodgeLean.Foundations.Library.Hilbert.EulerPoint
import Mathlib.RingTheory.Localization.Ideal

/-! # Proofs for the eventual quotient comparison -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial ProjSpaceCech
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
  (Dι testAt mem_J_homogeneous J_xMul_stable mkQHom)

namespace HodgeLean.Foundations.Library.Hilbert.QuotientHilbertCechProofs

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "chartKernel" =>
  AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech.J

private theorem chartSpan_coordinatePower {n d : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (a : homogeneousSubmodule (Fin (n + 1)) ℂ d) (i : Fin (n + 1))
    (ha : ProjSpace.homogeneousRatioSection ℂ n d a i ∈
      Ideal.span {z | ∃ (e : ℕ) (b : homogeneousSubmodule (Fin (n + 1)) ℂ e),
        b.val ∈ I ∧ ProjSpace.homogeneousRatioSection ℂ n e b i = z}) :
    ∃ k : ℕ, X i ^ k * a.val ∈ I := by
  let G := homogeneousSubmodule (Fin (n + 1)) ℂ
  let M := Submonoid.powers (X i : MvPolynomial (Fin (n + 1)) ℂ)
  let e := Proj.basicOpenIsoAway G (X i) (ProjSpace.X_mem_one ℂ n i) Nat.one_pos
  let f := (algebraMap (HomogeneousLocalization G M) (Localization M)).comp e.inv.hom
  let L := I.map (algebraMap (MvPolynomial (Fin (n + 1)) ℂ) (Localization M))
  have fraction (k : ℕ) (b : G k) :
      f (ProjSpace.homogeneousRatioSection ℂ n k b i) =
        IsLocalization.mk' (Localization M) b.val (⟨X i ^ k, k, rfl⟩ : M) := by
    change (e.inv (e.hom (Away.mk G (ProjSpace.X_mem_one ℂ n i) k b.val _))).val = _
    rw [Iso.hom_inv_id_apply, Away.val_mk, Localization.mk_eq_mk'_apply]
  have hle : Ideal.span {z | ∃ (k : ℕ) (b : G k),
      b.val ∈ I ∧ ProjSpace.homogeneousRatioSection ℂ n k b i = z} ≤ L.comap f := Ideal.span_le.mpr (by
    rintro z ⟨k, b, hb, rfl⟩
    change f (ProjSpace.homogeneousRatioSection ℂ n k b i) ∈ L
    rw [fraction]
    exact (IsLocalization.mk'_mem_map_algebraMap_iff M (Localization M) I _ _).mpr
      ⟨1, M.one_mem, by rw [one_mul]; exact hb⟩)
  have hmem : f (ProjSpace.homogeneousRatioSection ℂ n d a i) ∈ L := hle ha
  rw [fraction] at hmem
  obtain ⟨x, ⟨k, rfl⟩, hx⟩ :=
    (IsLocalization.mk'_mem_map_algebraMap_iff M (Localization M) I _ _).mp hmem
  exact ⟨k, hx⟩

theorem equationSpace_eq_closedImmersionKernel_aux
    {n : ℕ} {J : (degreeProjectiveSpace n).left.IdealSheafData}
    {I : SaturatedIdeal n} (hIJ : ComplexProjPresents I J) (d : ℕ) :
    equationSpace n I.ideal d =
      (chartKernel J.subschemeι).comap (homogeneousSubmodule (Fin (n + 1)) ℂ d).subtype := by
  ext a
  change a.val ∈ I.ideal ↔ a.val ∈ chartKernel J.subschemeι
  rw [mem_J_homogeneous J.subschemeι a.property]
  constructor
  · intro ha i
    let U : (degreeProjectiveSpace n).left.affineOpens :=
      ⟨ProjSpace.standardOpen ℂ n i,
        Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one ℂ n i) Nat.one_pos⟩
    change ProjSpace.homogeneousRatioSection ℂ n d a i ∈
      RingHom.ker (J.subschemeι.app U.val).hom
    rw [J.ker_subschemeι_app U, hIJ i]
    exact Ideal.subset_span ⟨d, a, ha, rfl⟩
  · intro ha
    apply saturated_mem_of_coordinate_powers n I.ideal I.saturated a.val
    intro i
    let U : (degreeProjectiveSpace n).left.affineOpens :=
      ⟨ProjSpace.standardOpen ℂ n i,
        Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one ℂ n i) Nat.one_pos⟩
    have hi : ProjSpace.homogeneousRatioSection ℂ n d a i ∈
        RingHom.ker (J.subschemeι.app U.val).hom := ha i
    rw [J.ker_subschemeι_app U, hIJ i] at hi
    exact chartSpan_coordinatePower I.ideal a i hi

private def kernelIdeal {n : ℕ} (J : (degreeProjectiveSpace n).left.IdealSheafData) :
    Ideal (MvPolynomial (Fin (n + 1)) ℂ) where
  carrier := {a | a ∈ chartKernel J.subschemeι}
  zero_mem' := (chartKernel J.subschemeι).zero_mem
  add_mem' := (chartKernel J.subschemeι).add_mem
  smul_mem' := by
    intro f a ha
    change f * a ∈ chartKernel J.subschemeι
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.smul_eq_C_mul]
      exact (chartKernel J.subschemeι).smul_mem c ha
    | add p q hp hq =>
      rw [add_mul]
      exact (chartKernel J.subschemeι).add_mem hp hq
    | mul_X p i hp =>
      rw [show (p * X i) * a = X i * (p * a) by ac_rfl]
      exact J_xMul_stable J.subschemeι i (p * a) hp

private theorem kernelIdeal_sec_exact {n : ℕ}
    (J : (degreeProjectiveSpace n).left.IdealSheafData) (t : ℤ)
    (S : Finset (Fin (n + 1))) :
    LinearMap.range (GradedModule.Hom.secMap ((idealCechInclusion n (kernelIdeal J)).shift t) S) =
      LinearMap.ker (GradedModule.Hom.secMap ((mkQHom J.subschemeι).shift t) S) := by
  let B := GradedModule.free ℂ n
  let g := mkQHom J.subschemeι
  ext z
  induction z using Quotient.inductionOn with
  | _ x =>
    constructor
    · rintro ⟨⟨y⟩, h⟩
      rw [← h, LinearMap.mem_ker]
      change GradedModule.sec.mk ((Dι J.subschemeι).shift t) S
        ⟨y.denExp, y.hden, g.toLinearMap y.num, (g.shift t).mem_grade _ _ y.hnum.1⟩ = 0
      have hz : g.toLinearMap y.num = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr y.hnum.2
      apply (GradedModule.sec_mk_eq _ S).mpr
      refine ⟨0, fun _ _ => rfl, ?_⟩
      change GradedModule.monMul (Dι J.subschemeι) (0 + 0) (g.toLinearMap y.num) =
        GradedModule.monMul (Dι J.subschemeι) (0 + y.denExp) 0
      rw [hz, map_zero, map_zero]
    · intro h
      have hzero := LinearMap.mem_ker.mp h
      change GradedModule.sec.mk ((Dι J.subschemeι).shift t) S
        ⟨x.denExp, x.hden, g.toLinearMap x.num, (g.shift t).mem_grade _ _ x.hnum⟩ = 0 at hzero
      obtain ⟨c, hc, heq⟩ := (GradedModule.sec_mk_eq _ S).mp hzero
      change GradedModule.monMul (Dι J.subschemeι) (c + 0) (g.toLinearMap x.num) =
        GradedModule.monMul (Dι J.subschemeι) (c + x.denExp) 0 at heq
      rw [add_zero, map_zero] at heq
      have hK : GradedModule.monMul B c x.num ∈ kernelIdeal J := by
        change GradedModule.monMul B c x.num ∈ chartKernel J.subschemeι
        exact (Submodule.Quotient.mk_eq_zero (chartKernel J.subschemeι)).mp
          ((GradedModule.Hom.map_monMul g c x.num).trans heq)
      have hm := GradedModule.monMul_mem_grade (B.shift t) c _ x.num x.hnum
      let y : GradedModule.Frac ((idealCechModule n (kernelIdeal J)).shift t) S :=
        ⟨x.denExp + c, GradedModule.Frac.supp_add S x.hden hc,
          GradedModule.monMul B c x.num, by
            refine ⟨?_, hK⟩
            change GradedModule.monMul B c x.num ∈ B.grade
              ((∑ j, (((x.denExp + c) j : ℕ) : ℤ)) + t)
            change GradedModule.monMul B c x.num ∈ B.grade
              (((∑ j, (x.denExp j : ℤ)) + ∑ j, (c j : ℤ)) + t) at hm
            simpa only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib] using hm⟩
      refine ⟨GradedModule.sec.mk _ S y, (GradedModule.sec_mk_eq _ S).mpr ?_⟩
      refine ⟨0, fun _ _ => rfl, ?_⟩
      change GradedModule.monMul B (0 + x.denExp) (GradedModule.monMul B c x.num) =
        GradedModule.monMul B (0 + (x.denExp + c)) x.num
      simpa only [zero_add] using (GradedModule.monMul_add_apply B x.denExp c x.num).symm

private theorem chartKernel_cancel_power {n d : ℕ}
    (J : (degreeProjectiveSpace n).left.IdealSheafData) (i : Fin (n + 1))
    (a : homogeneousSubmodule (Fin (n + 1)) ℂ d) (k : ℕ)
    (ha : X i ^ k * a.val ∈ chartKernel J.subschemeι) :
    testAt J.subschemeι d i a = 0 := by
  let G := homogeneousSubmodule (Fin (n + 1)) ℂ
  have hmem : X i ^ k * a.val ∈ G (k + d) :=
    SetLike.mul_mem_graded (isHomogeneous_X_pow i k) a.property
  have h := (mem_J_homogeneous J.subschemeι hmem).mp ha i
  change J.subschemeι.app _ (ProjSpace.homogeneousRatioSection ℂ n (k + d)
    ⟨X i ^ k * a.val, hmem⟩ i) = 0 at h
  change J.subschemeι.app _ (ProjSpace.homogeneousRatioSection ℂ n d a i) = 0
  rw [show ProjSpace.homogeneousRatioSection ℂ n (k + d) ⟨X i ^ k * a.val, hmem⟩ i =
      ProjSpace.homogeneousRatioSection ℂ n d a i by
    unfold ProjSpace.homogeneousRatioSection
    apply congrArg (Proj.awayToSection G (X i)).hom
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_mul, Submonoid.coe_one, SubmonoidClass.coe_pow,
      one_mul, mul_one, pow_add]
    ring] at h
  exact h

private theorem quotientGradeToGlobal_injective {n : ℕ}
    (J : (degreeProjectiveSpace n).left.IdealSheafData) (d : ℕ) :
    Function.Injective (gradeToGlobal (Dι J.subschemeι) (d : ℤ)) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro q hq
  obtain ⟨p, hp, hpq⟩ := q.property
  have hd : p ∈ homogeneousSubmodule (Fin (n + 1)) ℂ d := by
    change p ∈ GradedModule.freeGrade ℂ n (d : ℤ) at hp
    rwa [GradedModule.freeGrade_of_nonneg ℂ n (Int.natCast_nonneg d)] at hp
  have hK : p ∈ chartKernel J.subschemeι := by
    apply (mem_J_homogeneous J.subschemeι hd).mpr
    intro i
    have hi := congrFun (congrArg Subtype.val hq) (Twist.vtx i)
    change gradeToChart (Dι J.subschemeι) (d : ℤ) (Idx.img n (Twist.vtx i)) q = 0 at hi
    rw [Twist.img_vtx] at hi
    obtain ⟨c, hc, heq⟩ := (GradedModule.sec_mk_eq _ {i}).mp hi
    let g := mkQHom J.subschemeι
    change GradedModule.monMul (Dι J.subschemeι) (c + 0) q.val =
      GradedModule.monMul (Dι J.subschemeι) (c + 0) 0 at heq
    have hpq' : g.toLinearMap p = q.val := hpq
    rw [add_zero, map_zero, ← hpq', ← GradedModule.Hom.map_monMul g] at heq
    have hmem : GradedModule.monMul (GradedModule.free ℂ n) c p ∈ chartKernel J.subschemeι :=
      (Submodule.Quotient.mk_eq_zero _).mp heq
    have he := free_monMul_singleton n i c hc p
    exact chartKernel_cancel_power J i ⟨p, hd⟩ (c i) (he ▸ hmem)
  exact Subtype.ext (hpq.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr hK))

theorem closedImmersionGrade_eventually_eq_cechH0_finrank_aux
    {n : ℕ} (J : (degreeProjectiveSpace n).left.IdealSheafData) :
    ∃ b : ℕ, ∀ d ≥ b,
      Module.finrank ℂ ↥((Dι J.subschemeι).grade (d : ℤ)) =
        Module.finrank ℂ (ProjSpaceCech.GradedModule.H
          ((Dι J.subschemeι).shift (d : ℤ)) 0) := by
  classical
  obtain ⟨b, hb⟩ := ideal_cech_eventual_vanishing n (kernelIdeal J)
  refine ⟨b, fun d hd => ?_⟩
  let t : ℤ := d
  let f := (idealCechInclusion n (kernelIdeal J)).shift t
  let g := (mkQHom J.subschemeι).shift t
  have hf (i : ℕ) : Function.Injective (GradedModule.Hom.cochainMap f i) := by
    intro x y h
    funext s
    exact idealCechInclusion_sec_injective n (kernelIdeal J) t (Idx.img n s) (congrFun h s)
  have localSurj (S : Finset (Fin (n + 1))) :
      Function.Surjective (GradedModule.Hom.secMap g S) := by
    rintro ⟨x⟩
    obtain ⟨p, hp, hpx⟩ := x.hnum
    exact ⟨GradedModule.sec.mk _ S ⟨x.denExp, x.hden, p, hp⟩,
      (GradedModule.sec_mk_eq _ S).mpr ⟨0, fun _ _ => rfl, congrArg _ hpx⟩⟩
  have hg (i : ℕ) : Function.Surjective (GradedModule.Hom.cochainMap g i) := by
    intro z
    choose x hx using fun s => localSurj (Idx.img n s) (z s)
    exact ⟨x, funext hx⟩
  have hex (i : ℕ) : LinearMap.range (GradedModule.Hom.cochainMap f i) =
      LinearMap.ker (GradedModule.Hom.cochainMap g i) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      apply LinearMap.mem_ker.mpr
      funext s
      have hs := (kernelIdeal_sec_exact J t (Idx.img n s)).le ⟨w s, rfl⟩
      exact LinearMap.mem_ker.mp hs
    · intro h
      have hz (s : Idx n i) :
          z s ∈ LinearMap.range (GradedModule.Hom.secMap f (Idx.img n s)) :=
        (kernelIdeal_sec_exact J t (Idx.img n s)).ge
          (LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp h) s))
      choose w hw using hz
      exact ⟨w, funext hw⟩
  have hsurj : Function.Surjective (gradeToGlobal (Dι J.subschemeι) t) := by
    intro y
    haveI := hb t (Int.ofNat_le.mpr hd) 1 Nat.one_pos
    have hy : y ∈ LinearMap.range (GradedModule.Hom.HMap g 0) := by
      rw [cech_exact_connecting_right f g hf hg hex 0]
      exact LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
    obtain ⟨z, hz⟩ := hy
    have hfree : Function.Surjective (gradeToGlobal (GradedModule.free ℂ n) t) := by
      cases n with
      | zero => exact point_free_gradeToGlobal_surjective t (Int.natCast_nonneg d)
      | succ n => exact free_gradeToGlobal_surjective (n + 1) t (Nat.succ_pos n)
    obtain ⟨a, rfl⟩ := hfree z
    rw [gradeToGlobal_natural] at hz
    exact ⟨_, hz⟩
  exact (LinearEquiv.ofBijective _ ⟨quotientGradeToGlobal_injective J d, hsurj⟩).finrank_eq

theorem quotientHilbertFunction_eventually_eq_cechH0_finrank_aux
    {n : ℕ} {J : (degreeProjectiveSpace n).left.IdealSheafData}
    {I : SaturatedIdeal n} (hIJ : ComplexProjPresents I J) :
    ∃ b : ℕ, ∀ d ≥ b,
      quotientHilbertFunction n I.ideal d =
        Module.finrank ℂ (ProjSpaceCech.GradedModule.H
          ((Dι J.subschemeι).shift (d : ℤ)) 0) := by
  obtain ⟨b, hb⟩ := closedImmersionGrade_eventually_eq_cechH0_finrank_aux J
  refine ⟨b, fun d hd => ?_⟩
  let K := chartKernel J.subschemeι
  let G := homogeneousSubmodule (Fin (n + 1)) ℂ d
  let f := K.mkQ.comp G.subtype
  have hker : LinearMap.ker f = equationSpace n I.ideal d := by
    rw [equationSpace_eq_closedImmersionKernel_aux hIJ d]
    ext a
    change K.mkQ a.val = 0 ↔ a.val ∈ K
    exact Submodule.Quotient.mk_eq_zero K
  have hgrade : f.range = (Dι J.subschemeι).grade (d : ℤ) := by
    change f.range = (ProjSpaceCech.GradedModule.freeGrade ℂ n (d : ℤ)).map K.mkQ
    rw [ProjSpaceCech.GradedModule.freeGrade_of_nonneg ℂ n (Int.natCast_nonneg d)]
    ext q
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a.val, a.property, ha⟩
    · rintro ⟨a, ha, hq⟩
      exact ⟨⟨a, ha⟩, hq⟩
  have hfin := f.quotKerEquivRange.finrank_eq
  rw [hker, hgrade] at hfin
  exact hfin.trans (hb d hd)

#print axioms equationSpace_eq_closedImmersionKernel_aux
#print axioms closedImmersionGrade_eventually_eq_cechH0_finrank_aux
#print axioms quotientHilbertFunction_eventually_eq_cechH0_finrank_aux

end HodgeLean.Foundations.Library.Hilbert.QuotientHilbertCechProofs
