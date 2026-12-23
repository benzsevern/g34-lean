module

public import HodgeLean.Foundations.Library.Hilbert.EulerEquations
public import HodgeLean.Foundations.Library.Hilbert.HyperplaneQuotientChecks

@[expose] public section

/-! # Native Euler characteristics on the projective point -/
noncomputable section
open MvPolynomial ProjSpaceCech
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_nonempty_HEquiv_FD.ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

open scoped _root_.ProjSpaceCech.Twist in
/-- Every Laurent monomial on the projective point has nonnegative exponent
in a nonnegative twist, so its global cochain comes from an ordinary form. -/
theorem twist_global_from_empty_point (t : ℤ) (ht : 0 ≤ t)
    (f : Twist.cochain ℂ 0 t 0) :
    ∃ g : Twist.Mon 0 t ∅ →₀ ℂ, Twist.constSec ℂ t g = f := by
  classical
  refine ⟨Finsupp.comapDomain (Twist.Mon.incl 0 t (Finset.empty_subset _))
    (f (Twist.vtx 0))
    (Set.injOn_of_injective (Twist.Mon.incl_injective 0 t _)),
    Twist.ext_coeff ℂ t fun s a => ?_⟩
  have hs : s = Twist.vtx 0 := by
    rw [Twist.eq_vtx s]
    congr 1
    apply Fin.ext
    omega
  subst s
  rw [Twist.coeff_constSec]
  split_ifs with hok
  · erw [Finsupp.comapDomain_apply,
      show Twist.Mon.incl 0 t (Finset.empty_subset _) ⟨a, hok.1, hok.2.le⟩
        = (⟨a, hok.1, hok.2.le.trans (Finset.empty_subset _)⟩ :
          Twist.Mon 0 t (Idx.img 0 (Twist.vtx 0))) from rfl]
    have hh : ∑ j, a j = t ∧ Twist.negSupp 0 a ⊆ Idx.img 0 (Twist.vtx 0) :=
      ⟨hok.1, hok.2.le.trans (Finset.empty_subset _)⟩
    rw [Twist.coeff, dif_pos hh]
  · rw [Twist.coeff, dite_eq_right (show ¬ (∑ j, a j = t ∧
        Twist.negSupp 0 a ⊆ Idx.img 0 (Twist.vtx 0)) from ?_)]
    rintro ⟨ha, _⟩
    apply hok
    refine ⟨ha, Finset.eq_empty_iff_forall_notMem.mpr fun j hj => ?_⟩
    have hj0 : j = 0 := Fin.ext (by omega)
    subst j
    have ha0 : a 0 = t := by
      change ∑ j : Fin 1, a j = t at ha
      simpa only [Fin.sum_univ_one] using ha
    have hneg := (Twist.mem_negSupp 0).mp hj
    omega

theorem point_free_gradeToGlobal_surjective (t : ℤ) (ht : 0 ≤ t) :
    Function.Surjective (gradeToGlobal (GradedModule.free ℂ 0) t) := by
  intro f
  let E := GradedModule.cochainTwistEquiv (R := ℂ) (n := 0) t
  let g := (E 0).symm f.1
  have hg : g ∈ LinearMap.ker (Twist.d ℂ 0 t 0) := by
    apply LinearMap.mem_ker.mpr
    apply (E 1).injective
    rw [map_zero]
    have hc := LinearMap.congr_fun (GradedModule.cochainTwistEquiv_comm (R := ℂ) (n := 0) t 0) g
    change GradedModule.d (GradedModule.FD ℂ 0 t) 0 ((E 0) g) =
      (E 1) (Twist.d ℂ 0 t 0 g) at hc
    rw [show (E 0) g = f.1 from (E 0).apply_symm_apply f.1] at hc
    exact hc.symm.trans f.2
  obtain ⟨b, hb⟩ := twist_global_from_empty_point t ht g
  obtain ⟨a, ha⟩ := (gradeToChart_empty_bijective (GradedModule.free ℂ 0) t).2
    (GradedModule.twistToGradSec (R := ℂ) (n := 0) t ∅ b)
  refine ⟨a, Subtype.ext (funext fun s => ?_)⟩
  change gradeToChart (GradedModule.free ℂ 0) t (Idx.img 0 s) a = f.1 s
  rw [← gradeToChart_incl _ _ (Finset.empty_subset _) a, ha]
  have hi := LinearMap.congr_fun
    (GradedModule.twistToGradSec_incl (R := ℂ) (n := 0) t
      (Finset.empty_subset (Idx.img 0 s))) b
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hi
  rw [hi]
  have hs := congrFun (congrArg (E 0) hb) s
  change GradedModule.twistToGradSec t (Idx.img 0 s)
    (Twist.constSec ℂ t b s) = ((E 0) g) s at hs
  rw [show (E 0) g = f.1 from (E 0).apply_symm_apply f.1] at hs
  exact hs

/-- Checked: the free native Euler characteristic is the rank of ordinary
homogeneous forms in every nonnegative twist, including ambient dimension zero.
Source: Hartshorne III.5, cohomology of projective twisting sheaves. -/
theorem free_nativeEuler_eq_forms (n d : ℕ) :
    nativeCechEuler ((GradedModule.free ℂ n).shift (d : ℤ)) =
      (Module.finrank ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ d) : ℚ) := by
  have hsurj : Function.Surjective
      (gradeToGlobal (GradedModule.free ℂ n) (d : ℤ)) := by
    cases n with
    | zero => exact point_free_gradeToGlobal_surjective (d : ℤ) (by omega)
    | succ n => exact free_gradeToGlobal_surjective (n + 1) (d : ℤ) (by omega)
  have e := LinearEquiv.ofBijective _ ⟨free_gradeToGlobal_injective n (d : ℤ), hsurj⟩
  have hr := e.finrank_eq
  have hg : (GradedModule.free ℂ n).grade (d : ℤ) =
      homogeneousSubmodule (Fin (n + 1)) ℂ d := by
    exact GradedModule.freeGrade_of_nonneg ℂ n (Int.natCast_nonneg d)
  rw [hg] at hr
  rw [nativeCechEuler_expand]
  have hz : (∑ j ∈ Finset.range n, (-1 : ℚ) ^ j *
      (Module.finrank ℂ (GradedModule.H
        ((GradedModule.free ℂ n).shift (d : ℤ)) (j + 1)) : ℚ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    haveI := free_cech_subsingleton_of_nonneg n (d : ℤ) (by omega) j
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  rw [hz, sub_zero, ← hr]
  rfl

/-- Checked: on the projective point, the Euler defect of a saturated ideal
is its coordinate Hilbert function in every natural degree.
Source: Nitsure §2, projective-point base case. -/
theorem point_nativeEuler_defect (I : SaturatedIdeal 0) (d : ℕ) :
    nativeCechEuler ((GradedModule.free ℂ 0).shift (d : ℤ)) -
        nativeCechEuler ((idealCechModule 0 I.ideal).shift (d : ℤ)) =
      (quotientHilbertFunction 0 I.ideal d : ℚ) := by
  rcases saturatedIdeal_zero_dim I with hbot | htop
  · rw [hbot, zero_dim_hilbertFunction_bot, free_nativeEuler_eq_forms]
    have hz : nativeCechEuler ((idealCechModule 0 ⊥).shift (d : ℤ)) = 0 := by
      rw [nativeCechEuler_expand, Finset.sum_range_zero, sub_zero]
      haveI : Subsingleton (GradedModule.H ((idealCechModule 0 ⊥).shift (d : ℤ)) 0) := by
        apply native_H_subsingleton_of_grades_zero
        intro t a ha
        exact ha.2
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
    rw [hz, sub_zero, one_variable_degree_span,
      finrank_span_singleton (pow_ne_zero d (X_ne_zero (0 : Fin 1)))]
  · rw [htop, idealCechModule_top, sub_self, quotientHilbertFunction_top, Nat.cast_zero]

#print axioms twist_global_from_empty_point
#print axioms point_free_gradeToGlobal_surjective
#print axioms free_nativeEuler_eq_forms
#print axioms point_nativeEuler_defect
end HodgeLean.Foundations.Library.Hilbert
