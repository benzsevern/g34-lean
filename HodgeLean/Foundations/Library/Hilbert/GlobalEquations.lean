module

public import HodgeLean.Foundations.Library.Hilbert.LocalEquations

@[expose] public section

/-! # Homogeneous equations as native global sections -/

noncomputable section
open MvPolynomial ProjSpaceCech
attribute [local instance] MvPolynomial.gradedAlgebra

open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_nonempty_HEquiv_FD.ProjSpaceCech

namespace HodgeLean.Foundations.Library.Hilbert

/-- A homogeneous element gives a section on every coordinate intersection.
Source: Hartshorne, Algebraic Geometry, II.5, homogeneous localization. -/
def gradeToChart {n : ℕ} (D : GradedModule ℂ n) (t : ℤ)
    (S : Finset (Fin (n + 1))) : D.grade t →ₗ[ℂ] GradedModule.sec (D.shift t) S :=
  (GradedModule.secMkAt (D.shift t) S 0 (fun _ _ => rfl)).comp (show D.grade t →ₗ[ℂ]
      (D.shift t).grade (∑ _ : Fin (n + 1), (0 : ℤ)) from {
    toFun := fun a => ⟨a.1, by
      change a.1 ∈ D.grade ((∑ _ : Fin (n + 1), (0 : ℤ)) + t)
      simpa only [Finset.sum_const_zero, zero_add] using a.2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => Subtype.ext rfl })

/-- Checked: homogeneous-element sections commute with chart restriction.
Source: Hartshorne II.5, the sheaf associated to a graded module. -/
theorem gradeToChart_incl {n : ℕ} (D : GradedModule ℂ n) (t : ℤ)
    {S T : Finset (Fin (n + 1))} (hST : S ⊆ T) (a : D.grade t) :
    GradedModule.secIncl (D.shift t) hST (gradeToChart D t S a) = gradeToChart D t T a := by
  rfl

/-- The degree-zero native Čech cochain of a homogeneous element.
Source: Hartshorne II.5, homogeneous equations as global sections. -/
def gradeToCochain {n : ℕ} (D : GradedModule ℂ n) (t : ℤ) :
    D.grade t →ₗ[ℂ] GradedModule.cochain (D.shift t) 0 :=
  LinearMap.pi fun s => gradeToChart D t (Idx.img n s)

/-- Checked: the localizations of one homogeneous element form a Čech cocycle.
Source: Hartshorne II.5, the sheaf associated to a graded module. -/
theorem gradeToCochain_closed {n : ℕ} (D : GradedModule ℂ n) (t : ℤ) (a : D.grade t) :
    gradeToCochain D t a ∈ LinearMap.ker (GradedModule.d (D.shift t) 0) := by
  rw [LinearMap.mem_ker]
  ext s
  rw [GradedModule.d_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  change (1 : ℂ) • GradedModule.secIncl _ _ (gradeToChart D t _ a) +
    (-1 : ℂ) • GradedModule.secIncl _ _ (gradeToChart D t _ a) = 0
  rw [gradeToChart_incl, gradeToChart_incl, one_smul, neg_one_smul, add_neg_cancel]

/-- The canonical map from homogeneous elements to native global sections.
Source: Hartshorne II.5, the graded-module/global-section comparison map. -/
def gradeToGlobal {n : ℕ} (D : GradedModule ℂ n) (t : ℤ) :
    D.grade t →ₗ[ℂ] GradedModule.H (D.shift t) 0 :=
  (gradeToCochain D t).codRestrict _ (gradeToCochain_closed D t)

/-- Checked: the homogeneous-element/global-section map is natural in graded maps.
Source: Hartshorne II.5, functoriality of the associated sheaf. -/
theorem gradeToGlobal_natural {n : ℕ} {D E : GradedModule ℂ n}
    (f : GradedModule.Hom D E) (t : ℤ) (a : D.grade t) :
    GradedModule.Hom.HMap (f.shift t) 0 (gradeToGlobal D t a) =
      gradeToGlobal E t ⟨f.toLinearMap a.1, f.mem_grade t a.1 a.2⟩ := by
  apply Subtype.ext
  funext s
  rfl

/-- Checked: the native ideal inclusion is injective on global sections.
Source: Hartshorne II.5, the ideal-sheaf inclusion on global sections. -/
theorem idealCechInclusion_global_injective (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (t : ℤ) :
    Function.Injective (GradedModule.Hom.HMap ((idealCechInclusion n I).shift t) 0) := by
  intro x y hxy
  apply Subtype.ext
  funext s
  apply idealCechInclusion_sec_injective n I t (Idx.img n s)
  exact congrFun (congrArg Subtype.val hxy) s

/-- Checked: with no inverted coordinates, native fractions are exactly the
original homogeneous elements.
Source: Hartshorne II.5, homogeneous localization at the empty product. -/
theorem gradeToChart_empty_bijective {n : ℕ} (D : GradedModule ℂ n) (t : ℤ) :
    Function.Bijective (gradeToChart D t ∅) := by
  constructor
  · intro a b hab
    obtain ⟨c, hc, heq⟩ := (GradedModule.sec_mk_eq _ ∅).mp hab
    have hc0 : c = 0 := funext fun j => hc j (Finset.notMem_empty j)
    subst c
    change GradedModule.monMul (D.shift t) (0 + 0) a.1 =
      GradedModule.monMul (D.shift t) (0 + 0) b.1 at heq
    rw [add_zero, GradedModule.monMul_zero] at heq
    exact Subtype.ext heq
  · intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      have hx0 : x.denExp = 0 := funext fun j => x.hden j (Finset.notMem_empty j)
      have hnum : x.num ∈ D.grade t := by
        have h := x.hnum
        change x.num ∈ D.grade ((∑ j, (x.denExp j : ℤ)) + t) at h
        simpa only [hx0, Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, zero_add] using h
      refine ⟨⟨x.num, hnum⟩, ?_⟩
      apply (GradedModule.sec_mk_eq _ ∅).mpr
      refine ⟨0, fun _ _ => rfl, ?_⟩
      change GradedModule.monMul (D.shift t) (0 + x.denExp) x.num =
        GradedModule.monMul (D.shift t) (0 + 0) x.num
      rw [hx0]

/-- Checked: the polynomial chart map is injective on every chart, since a product
of homogeneous coordinates is a non-zero-divisor in the polynomial ring.
Source: Hartshorne II.5, the coordinate localizations of a polynomial ring. -/
theorem free_gradeToChart_injective (n : ℕ) (t : ℤ) (S : Finset (Fin (n + 1))) :
    Function.Injective (gradeToChart (GradedModule.free ℂ n) t S) := by
  intro a b hab
  obtain ⟨c, _, heq⟩ := (GradedModule.sec_mk_eq _ S).mp hab
  change GradedModule.monMul (GradedModule.free ℂ n) (c + 0) a.1 =
    GradedModule.monMul (GradedModule.free ℂ n) (c + 0) b.1 at heq
  exact Subtype.ext (GradedModule.free_monMul_injective _ heq)

/-- Checked: homogeneous polynomials inject into native global sections.
Source: Hartshorne II.5, global sections of projective twisting sheaves. -/
theorem free_gradeToGlobal_injective (n : ℕ) (t : ℤ) :
    Function.Injective (gradeToGlobal (GradedModule.free ℂ n) t) := by
  intro a b hab
  apply free_gradeToChart_injective n t (Idx.img n (Twist.vtx 0))
  exact congrFun (congrArg Subtype.val hab) (Twist.vtx 0)

open scoped _root_.ProjSpaceCech.Twist in
/-- Checked: every Laurent-monomial Čech zero cocycle on positive-dimensional
projective space comes from monomials with empty negative support.
Source: Hartshorne II.5; the native Twist.ker_edge coefficient calculation. -/
theorem twist_global_from_empty (n : ℕ) (t : ℤ) (hn : 1 ≤ n)
    (f : Twist.cochain ℂ n t 0) (hf : f ∈ LinearMap.ker (Twist.d ℂ n t 0)) :
    ∃ g : Twist.Mon n t ∅ →₀ ℂ, Twist.constSec ℂ t g = f := by
  classical
  refine ⟨Finsupp.comapDomain (Twist.Mon.incl n t (Finset.empty_subset _))
    (f (Twist.vtx 0))
    (Set.injOn_of_injective (Twist.Mon.incl_injective n t _)),
    Twist.ext_coeff ℂ t fun s a => ?_⟩
  rw [Twist.coeff_constSec]
  split_ifs with hok
  · erw [Finsupp.comapDomain_apply,
      show Twist.Mon.incl n t (Finset.empty_subset _) ⟨a, hok.1, hok.2.le⟩
        = (⟨a, hok.1, hok.2.le.trans (Finset.empty_subset _)⟩ :
          Twist.Mon n t (Idx.img n (Twist.vtx 0))) from rfl,
      ← Twist.coeff_eq ℂ t f (Twist.vtx 0),
      Twist.eq_vtx s, Twist.ker_edge ℂ t hf]
  · by_cases hoks : ∑ j, a j = t ∧ Twist.negSupp n a ⊆ Idx.img n s
    · have hns : Twist.negSupp n a ⊆ {s.1 0} := by
        rw [← Twist.img_vtx (s.1 0), ← Twist.eq_vtx s]
        exact hoks.2
      have hne : Twist.negSupp n a ≠ ∅ := fun h => hok ⟨hoks.1, h⟩
      obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), k ≠ s.1 0 :=
        Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) (s.1 0)
      rw [Twist.eq_vtx s, Twist.ker_edge ℂ t hf (s.1 0) k, Twist.coeff_of_not]
      rw [Twist.img_vtx]
      exact fun h => hk ((Finset.mem_singleton.mp
        (h (Finset.nonempty_iff_ne_empty.mpr hne).choose_spec)).symm.trans
        (Finset.mem_singleton.mp (hns (Finset.nonempty_iff_ne_empty.mpr hne).choose_spec)))
    · rw [Twist.coeff, dite_eq_right hoks]

/-- Checked: every native global section of the free polynomial module is a
homogeneous polynomial, in positive ambient projective dimension, in every twist.
Source: Hartshorne II.5, computation of global sections of O(t). -/
theorem free_gradeToGlobal_surjective (n : ℕ) (t : ℤ) (hn : 1 ≤ n) :
    Function.Surjective (gradeToGlobal (GradedModule.free ℂ n) t) := by
  intro f
  let E := GradedModule.cochainTwistEquiv (R := ℂ) (n := n) t
  let g := (E 0).symm f.1
  have hg : g ∈ LinearMap.ker (Twist.d ℂ n t 0) := by
    apply LinearMap.mem_ker.mpr
    apply (E 1).injective
    rw [map_zero]
    have hc := LinearMap.congr_fun (GradedModule.cochainTwistEquiv_comm (R := ℂ) (n := n) t 0) g
    change GradedModule.d (GradedModule.FD ℂ n t) 0 ((E 0) g) =
      (E 1) (Twist.d ℂ n t 0 g) at hc
    rw [show (E 0) g = f.1 from (E 0).apply_symm_apply f.1] at hc
    exact hc.symm.trans f.2
  obtain ⟨b, hb⟩ := twist_global_from_empty n t hn g hg
  obtain ⟨a, ha⟩ := (gradeToChart_empty_bijective (GradedModule.free ℂ n) t).2
    (GradedModule.twistToGradSec (R := ℂ) (n := n) t ∅ b)
  refine ⟨a, Subtype.ext (funext fun s => ?_)⟩
  change gradeToChart (GradedModule.free ℂ n) t (Idx.img n s) a = f.1 s
  rw [← gradeToChart_incl _ _ (Finset.empty_subset _) a, ha]
  have hi := LinearMap.congr_fun
    (GradedModule.twistToGradSec_incl (R := ℂ) (n := n) t
      (Finset.empty_subset (Idx.img n s))) b
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hi
  rw [hi]
  have hs := congrFun (congrArg (E 0) hb) s
  change GradedModule.twistToGradSec t (Idx.img n s)
    (Twist.constSec ℂ t b s) = ((E 0) g) s at hs
  rw [show (E 0) g = f.1 from (E 0).apply_symm_apply f.1] at hs
  exact hs

/-- Checked: for a saturated ideal, every native global ideal section is an
actual homogeneous equation. The proof passes through the free global section
comparison and then uses the saturated coordinate-chart membership criterion.
Source: Hartshorne II.5, saturated homogeneous ideals and associated ideal sheaves. -/
theorem saturated_gradeToGlobal_surjective (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hsat : ∀ a, (∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d,
      b.1 * a ∈ I) → a ∈ I) (t : ℤ) (hn : 1 ≤ n) :
    Function.Surjective (gradeToGlobal (idealCechModule n I) t) := by
  intro f
  let ι := GradedModule.Hom.HMap ((idealCechInclusion n I).shift t) 0
  obtain ⟨a, ha⟩ := free_gradeToGlobal_surjective n t hn (ι f)
  have haI : a.1 ∈ I := by
    apply (saturated_mem_iff_chart_image n I hsat t a).mpr
    have hlocal : ∀ s : Idx n 0, polynomialChartSection n t (Idx.img n s) a ∈
        LinearMap.range (GradedModule.Hom.secMap ((idealCechInclusion n I).shift t) (Idx.img n s)) := by
      intro s
      refine ⟨f.1 s, ?_⟩
      exact (congrFun (congrArg Subtype.val ha) s).symm
    intro j
    exact Eq.mp (congrArg (fun S : Finset (Fin (n + 1)) =>
      polynomialChartSection n t S a ∈ LinearMap.range
        (GradedModule.Hom.secMap ((idealCechInclusion n I).shift t) S))
          (Twist.img_vtx j)) (hlocal (Twist.vtx j))
  let b : (idealCechModule n I).grade t := ⟨a.1, a.2, haI⟩
  refine ⟨b, idealCechInclusion_global_injective n I t ?_⟩
  rw [gradeToGlobal_natural]
  exact ha

/-- Checked: saturation identifies homogeneous equations with native global
ideal sections in positive ambient dimension, without assuming regularity.
Source: Hartshorne II.5; Nitsure §2, ideal-sheaf global sections. -/
theorem saturated_gradeToGlobal_bijective (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hsat : ∀ a, (∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d,
      b.1 * a ∈ I) → a ∈ I) (t : ℤ) (hn : 1 ≤ n) :
    Function.Bijective (gradeToGlobal (idealCechModule n I) t) := by
  refine ⟨?_, saturated_gradeToGlobal_surjective n I hsat t hn⟩
  intro a b hab
  have h := congrArg (GradedModule.Hom.HMap ((idealCechInclusion n I).shift t) 0) hab
  rw [gradeToGlobal_natural, gradeToGlobal_natural] at h
  have heq := free_gradeToGlobal_injective n t h
  exact Subtype.ext (congrArg (fun z : GradedModule.freeGrade ℂ n t => z.1) heq)

/-- The canonical linear equivalence between native ideal grades and global
sections, for a saturated ideal in positive ambient projective dimension.
Source: Hartshorne II.5, the saturated ideal/global-section correspondence. -/
def saturated_gradeGlobalEquiv (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hsat : ∀ a, (∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d,
      b.1 * a ∈ I) → a ∈ I) (t : ℤ) (hn : 1 ≤ n) :
    (idealCechModule n I).grade t ≃ₗ[ℂ] GradedModule.H ((idealCechModule n I).shift t) 0 :=
  LinearEquiv.ofBijective _ (saturated_gradeToGlobal_bijective n I hsat t hn)

#print axioms saturated_gradeToGlobal_surjective
#print axioms saturated_gradeToGlobal_bijective
#print axioms saturated_gradeGlobalEquiv

#print axioms twist_global_from_empty
#print axioms free_gradeToGlobal_surjective

#print axioms gradeToChart_empty_bijective
#print axioms free_gradeToChart_injective
#print axioms free_gradeToGlobal_injective

#print axioms gradeToChart
#print axioms gradeToChart_incl
#print axioms gradeToCochain
#print axioms gradeToCochain_closed
#print axioms gradeToGlobal
#print axioms gradeToGlobal_natural
#print axioms idealCechInclusion_global_injective

end HodgeLean.Foundations.Library.Hilbert
