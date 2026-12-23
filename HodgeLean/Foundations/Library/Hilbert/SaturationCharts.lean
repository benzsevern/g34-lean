module

public import HodgeLean.Foundations.Library.Hilbert.CechTransport
public import HodgeLean.Foundations.Library.Hilbert.EquationGeneration
public import HodgeLean.Foundations.Library.Hilbert.CoordinateLocalization

@[expose] public section

/-! # Saturating equations before hyperplane induction

The saturation is an actual polynomial ideal. Its homogeneous fractions agree
with those of the original ideal on every nonempty coordinate intersection.
-/

noncomputable section
open MvPolynomial ProjSpaceCech
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- The saturation of a polynomial ideal by the irrelevant ideal, realized by
coordinate-power membership on every standard chart.
Source: Hartshorne II.5, homogeneous ideal saturation; Nitsure §2. -/
def irrelevantSaturation (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    Ideal (MvPolynomial (Fin (n + 1)) ℂ) where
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

/-- Checked: an ideal embeds in its irrelevant saturation.
Source: Hartshorne II.5, homogeneous saturation. -/
theorem le_irrelevantSaturation (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    I ≤ irrelevantSaturation n I := by
  intro a ha j
  exact ⟨0, by simpa only [pow_zero, one_mul] using ha⟩

/-- Checked: the coordinate-power saturation satisfies the original all-forms
saturation condition, including ideals that are not yet homogeneous.
Source: Hartshorne II.5, saturation by the irrelevant ideal. -/
theorem irrelevantSaturation_saturated (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (a : MvPolynomial (Fin (n + 1)) ℂ)
    (ha : ∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d,
      b.1 * a ∈ irrelevantSaturation n I) : a ∈ irrelevantSaturation n I := by
  obtain ⟨d, hd⟩ := ha
  intro j
  have hpow : (X j ^ d : MvPolynomial (Fin (n + 1)) ℂ).IsHomogeneous d := by
    simpa only [Nat.one_mul] using (isHomogeneous_X ℂ j).pow d
  obtain ⟨k, hk⟩ := hd ⟨X j ^ d, hpow⟩ j
  exact ⟨k + d, by simpa only [pow_add, mul_assoc] using hk⟩

/-- Checked: a saturated ideal is fixed by the actual saturation operation.
Source: Hartshorne II.5, saturation of homogeneous ideals. -/
theorem irrelevantSaturation_eq_of_saturated (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hsat : ∀ a, (∃ d : ℕ, ∀ b : homogeneousSubmodule (Fin (n + 1)) ℂ d,
      b.1 * a ∈ I) → a ∈ I) : irrelevantSaturation n I = I := by
  apply le_antisymm ?_ (le_irrelevantSaturation n I)
  intro a ha
  exact saturated_mem_of_coordinate_powers n I hsat a ha

/-- Checked: saturation preserves homogeneity, by taking the homogeneous component
of a coordinate-power multiple in the original homogeneous ideal.
Source: Hartshorne II.5, saturated homogeneous ideals. -/
theorem irrelevantSaturation_homogeneous (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ)) :
    (irrelevantSaturation n I).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ) := by
  intro d a ha j
  obtain ⟨k, hk⟩ := ha j
  refine ⟨k, ?_⟩
  have hpow : (X j ^ k : MvPolynomial (Fin (n + 1)) ℂ).IsHomogeneous k := by
    simpa only [Nat.one_mul] using (isHomogeneous_X ℂ j).pow k
  have hc := hhom (k + d) hk
  rw [DirectSum.coe_decompose_mul_of_left_mem_of_le
    (homogeneousSubmodule (Fin (n + 1)) ℂ) hpow (Nat.le_add_right k d),
    Nat.add_sub_cancel_left] at hc
  exact hc

/-- Inclusion between the native graded modules of two actual ideals.
Source: Hartshorne II.5, inclusions of associated ideal sheaves. -/
def idealCechMap {n : ℕ} {I J : Ideal (MvPolynomial (Fin (n + 1)) ℂ)} (hIJ : I ≤ J) :
    GradedModule.Hom (idealCechModule n I) (idealCechModule n J) where
  toLinearMap := LinearMap.id
  mem_grade _ _ ha := ⟨ha.1, hIJ ha.2⟩
  xMul_comm _ := rfl

/-- Checked: inclusion between native ideal sections is injective on every
coordinate intersection, without assuming saturation or homogeneity.
Source: Hartshorne II.5, exactness of localization. -/
theorem idealCechMap_sec_injective {n : ℕ} {I J : Ideal (MvPolynomial (Fin (n + 1)) ℂ)}
    (hIJ : I ≤ J) (t : ℤ) (S : Finset (Fin (n + 1))) :
    Function.Injective (GradedModule.Hom.secMap ((idealCechMap hIJ).shift t) S) := by
  rintro ⟨x⟩ ⟨y⟩ hxy
  obtain ⟨c, hc, heq⟩ := (GradedModule.sec_mk_eq _ S).mp hxy
  exact (GradedModule.sec_mk_eq _ S).mpr ⟨c, hc, heq⟩

/-- Checked: multiplying a chart numerator by a coordinate power in the smaller
ideal gives a genuine lift of the fraction after adding that coordinate power to
its denominator. This criterion is independent of a choice of ideal saturation.
Source: Hartshorne II.5, associated sheaves and homogeneous localization. -/
theorem idealCechMap_sec_surjective_of_coordinate_power {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin (n + 1)) ℂ)} (hIJ : I ≤ J) (t : ℤ)
    (S : Finset (Fin (n + 1))) (j : Fin (n + 1)) (hj : j ∈ S)
    (hloc : ∀ a ∈ J, ∃ k : ℕ, X j ^ k * a ∈ I) :
    Function.Surjective (GradedModule.Hom.secMap ((idealCechMap hIJ).shift t) S) := by
  rintro ⟨x⟩
  obtain ⟨k, hk⟩ := hloc x.num x.hnum.2
  let e : Fin (n + 1) → ℕ := Pi.single j k
  have he : ∀ l ∉ S, e l = 0 := by
    intro l hl
    exact Pi.single_eq_of_ne (M := fun _ : Fin (n + 1) => ℕ)
      (show l ≠ j from fun h => hl (h.symm ▸ hj)) k
  have hnumI : ((GradedModule.free ℂ n).xMul j ^ k) x.num ∈ I := by
    rw [← GradedModule.monMul_single]
    erw [free_monMul_singleton n j e (fun l hl =>
      Pi.single_eq_of_ne (M := fun _ : Fin (n + 1) => ℕ)
        (show l ≠ j from fun h => hl (h ▸ Finset.mem_singleton_self j)) k)]
    rw [show e j = k from Pi.single_eq_same (M := fun _ : Fin (n + 1) => ℕ) j k]
    exact hk
  have hs : (∑ l, (((x.denExp + e) l : ℕ) : ℤ)) =
      (∑ l, (x.denExp l : ℤ)) + k := by
    have hsingle : (∑ l : Fin (n + 1), (e l : ℤ)) = (k : ℤ) := by
      exact_mod_cast Fintype.sum_pi_single' j k
    simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, hsingle]
  let y : GradedModule.Frac ((idealCechModule n I).shift t) S := {
    denExp := x.denExp + e
    hden := GradedModule.Frac.supp_add S x.hden he
    num := ((GradedModule.free ℂ n).xMul j ^ k) x.num
    hnum := by
      refine ⟨?_, hnumI⟩
      change ((GradedModule.free ℂ n).xMul j ^ k) x.num ∈
        GradedModule.freeGrade ℂ n ((∑ l, (((x.denExp + e) l : ℕ) : ℤ)) + t)
      rw [hs]
      have h := (GradedModule.free ℂ n).xMul_pow_mem_grade j k
        ((∑ l, (x.denExp l : ℤ)) + t) x.num x.hnum.1
      rw [show (∑ l, (x.denExp l : ℤ)) + (k : ℤ) + t =
        ((∑ l, (x.denExp l : ℤ)) + t) + k by omega]
      exact h }
  refine ⟨GradedModule.sec.mk _ S y, ?_⟩
  apply (GradedModule.sec_mk_eq _ S).mpr
  refine ⟨0, fun _ _ => rfl, ?_⟩
  change GradedModule.monMul (GradedModule.free ℂ n) (0 + x.denExp)
      (((GradedModule.free ℂ n).xMul j ^ k) x.num) =
    GradedModule.monMul (GradedModule.free ℂ n) (0 + (x.denExp + e)) x.num
  rw [zero_add, zero_add, ← GradedModule.monMul_single]
  exact (GradedModule.monMul_add_apply (GradedModule.free ℂ n) x.denExp e x.num).symm

/-- Checked: irrelevant saturation does not change any native ideal section
on a nonempty coordinate intersection, in any integer twist.
Source: Hartshorne II.5, associated ideal sheaves of an ideal and its saturation;
Nitsure §2, saturation of the hyperplane quotient before induction. -/
theorem saturation_section_bijective (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (t : ℤ)
    (S : Finset (Fin (n + 1))) (hS : S.Nonempty) :
    Function.Bijective (GradedModule.Hom.secMap
      ((idealCechMap (le_irrelevantSaturation n I)).shift t) S) := by
  refine ⟨idealCechMap_sec_injective _ t S, ?_⟩
  obtain ⟨j, hj⟩ := hS
  apply idealCechMap_sec_surjective_of_coordinate_power _ t S j hj
  intro a ha
  exact ha j

/-- Checked: irrelevant saturation gives an isomorphism on every native Čech
cochain space; every indexing intersection is nonempty.
Source: Hartshorne II.5 and III.4, associated ideal sheaves and their Čech complexes. -/
theorem saturation_cochain_bijective (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (t : ℤ) (i : ℕ) :
    Function.Bijective (GradedModule.Hom.cochainMap
      ((idealCechMap (le_irrelevantSaturation n I)).shift t) i) := by
  have hlocal : ∀ s : Idx n i, Function.Bijective (GradedModule.Hom.secMap
      ((idealCechMap (le_irrelevantSaturation n I)).shift t) (Idx.img n s)) := by
    intro s
    apply saturation_section_bijective
    exact ⟨s.1 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  constructor
  · intro f g hfg
    funext s
    apply (hlocal s).1
    exact congrFun hfg s
  · intro f
    choose g hg using fun s => (hlocal s).2 (f s)
    exact ⟨g, funext hg⟩

/-- Checked: saturating an ideal preserves its actual native Čech cohomology
in every integer twist and every cohomological degree.
Source: Hartshorne II.5 and III.4; Nitsure §2, saturation in hyperplane induction. -/
theorem saturation_cohomology_bijective (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (t : ℤ) (i : ℕ) :
    Function.Bijective (GradedModule.Hom.HMap
      ((idealCechMap (le_irrelevantSaturation n I)).shift t) i) :=
  gradedCech_HMap_bijective _ (saturation_cochain_bijective n I t) i

/-- The canonical native cohomology equivalence from an ideal to its saturation.
Source: Hartshorne II.5 and III.4, invariance under saturation. -/
def saturation_cohomology_equiv (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (t : ℤ) (i : ℕ) :
    GradedModule.H ((idealCechModule n I).shift t) i ≃ₗ[ℂ]
      GradedModule.H ((idealCechModule n (irrelevantSaturation n I)).shift t) i :=
  LinearEquiv.ofBijective _ (saturation_cohomology_bijective n I t i)

/-- Checked: native vanishing before and after saturation are equivalent. This
licenses saturation in a cohomological argument, but asserts no uniform bound.
Source: Hartshorne II.5 and III.4; Nitsure §2, saturation in hyperplane induction. -/
theorem saturation_vanishing_iff (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (t : ℤ) (i : ℕ) :
    Subsingleton (GradedModule.H ((idealCechModule n I).shift t) i) ↔
      Subsingleton (GradedModule.H ((idealCechModule n (irrelevantSaturation n I)).shift t) i) := by
  constructor
  · intro h
    haveI := h
    exact (saturation_cohomology_bijective n I t i).2.subsingleton
  · intro h
    haveI := h
    exact (saturation_cohomology_bijective n I t i).1.subsingleton

#print axioms saturation_cochain_bijective
#print axioms saturation_cohomology_bijective
#print axioms saturation_cohomology_equiv
#print axioms saturation_vanishing_iff

#print axioms idealCechMap_sec_surjective_of_coordinate_power
#print axioms saturation_section_bijective

#print axioms irrelevantSaturation
#print axioms le_irrelevantSaturation
#print axioms irrelevantSaturation_saturated
#print axioms irrelevantSaturation_eq_of_saturated
#print axioms irrelevantSaturation_homogeneous
#print axioms idealCechMap
#print axioms idealCechMap_sec_injective

end HodgeLean.Foundations.Library.Hilbert
