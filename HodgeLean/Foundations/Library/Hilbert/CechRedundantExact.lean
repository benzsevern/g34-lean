module

public import HodgeLean.Foundations.Library.Hilbert.CechNumeratorArrays
public import HodgeLean.Foundations.Library.Hilbert.CechNativeKoszul
public import HodgeLean.Foundations.Library.Hilbert.CechKernelCoordinateShift

@[expose] public section

/-! # Positive-degree exactness for deletion of a redundant coordinate -/
noncomputable section
open ProjSpaceCech MvPolynomial
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- An exact numerator cocycle equation remains closed after extension to
finite coordinate sets and passage to the polynomial-module Koszul complex. -/
theorem nativeNumeratorArray_koszul_closed {n i : ℕ} (D : GradedModule ℂ n) (N : ℕ)
    (m : Idx n i → D.M)
    (hm : ∀ s : Idx n (i + 1), ∑ j : Fin (i + 2), (-1 : ℂ) ^ (j : ℕ) •
      (D.xMul (s.1 j) ^ N) (m (Idx.face n s j)) = 0)
    (S : Finset (Fin (n + 1))) :
    letI := nativePolynomialModule D
    finiteCechKoszulD (fun j => (X j : MvPolynomial (Fin (n + 1)) ℂ) ^ N)
      (nativeNumeratorArray m) S = 0 := by
  classical
  letI := nativePolynomialModule D
  rw [finiteCechKoszulD_native]
  by_cases hS : S.card = i + 2
  · let s : Idx n (i + 1) := Twist.altOfFinset S hS
    have hs : Idx.img n s = S := Twist.img_altOfFinset _ _
    rw [← hs, nativeNumeratorArray_differential]
    exact hm s
  · apply Finset.sum_eq_zero
    intro j hj
    have he : (S.erase j).card ≠ i + 1 := by
      rw [Finset.card_erase_of_mem hj]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨j, hj⟩
      omega
    rw [nativeNumeratorArray_off_card _ _ he, map_zero, smul_zero]

/-- Checked: every positive-degree cocycle in the deletion kernel is a
boundary in that kernel when the first coordinate is a linear combination
of the remaining coordinates. The proof clears the finite fraction equations,
uses a homogeneous Koszul power partition, and divides by the inverted first
coordinate within the relative complex.
Source: Hartshorne II.2, Proposition 2.2, II.5 and III.4, affine Čech acyclicity
for a finite distinguished-open cover of the deleted chart. -/
theorem redundantCoordinate_kernel_exact {n : ℕ} (D : GradedModule ℂ (n + 1))
    (w : Fin (n + 1) → ℂ) (hrel : D.xMul 0 = ∑ j, w j • D.xMul j.succ)
    (i : ℕ) (z : GradedModule.cochain D (i + 1))
    (hz : dropFirstCoordinateCochain D (i + 1) z = 0)
    (hclosed : GradedModule.d D (i + 1) z = 0) :
    ∃ u, dropFirstCoordinateCochain D i u = 0 ∧ GradedModule.d D i u = z := by
  classical
  letI := nativePolynomialModule D
  obtain ⟨N, m, hm, hmzero, hmc⟩ := nativeCocycle_uniform_numerators D z hclosed
  let f : Finset (Fin (n + 1 + 1)) → D.M := nativeNumeratorArray (fun s => (m s).1)
  have hfgrade : ∀ S, f S ∈ D.grade ((S.card : ℤ) * N) :=
    nativeNumeratorArray_grade D N m
  have hfsupport : ∀ S, 0 ∉ S → f S = 0 := by
    intro S hS
    by_cases hc : S.card = i + 2
    · change nativeNumeratorArray (fun s => (m s).1) S = 0
      rw [nativeNumeratorArray, dif_pos hc]
      apply hmzero
      apply dropFirstCoordinate_kernel_supported D z hz
      simpa only [Twist.img_altOfFinset] using hS
    · exact nativeNumeratorArray_off_card _ _ hc
  let a : Fin (n + 1 + 1) → MvPolynomial (Fin (n + 1 + 1)) ℂ := fun j => X j ^ N
  have hfclosed : ∀ S, finiteCechKoszulD a f S = 0 :=
    nativeNumeratorArray_koszul_closed D N (fun s => (m s).1) hmc
  obtain ⟨K, hNK, b, hbzero, hbgrade, hb⟩ := nativeRedundantCoordinate_partition D w hrel N
  let H : Finset (Fin (n + 1 + 1)) → D.M := finiteCechKoszulH b f
  have hcontract : ∀ S, finiteCechKoszulD a H S = (D.xMul 0 ^ K) (f S) := by
    intro S
    have hc := finiteCechKoszul_contract a b f S
    have hh : finiteCechKoszulH b (finiteCechKoszulD a f) S = 0 := by
      unfold finiteCechKoszulH
      apply Finset.sum_eq_zero
      intro j _
      rw [hfclosed, smul_zero]
    rw [hh, add_zero] at hc
    calc
      _ = (∑ j, a j * b j) • f S := hc
      _ = _ := by
        change nativePolynomialOperator D (∑ j, X j ^ N * b j) (f S) = _
        rw [hb]
  have hHgrade : ∀ S, H S ∈ D.grade ((S.card : ℤ) * N + K) := by
    intro S
    have h := finiteCechKoszulH_native_grade D N (K - N) b hbgrade f hfgrade S
    have he : ((S.card : ℤ) + 1) * N + ((K - N : ℕ) : ℤ) = (S.card : ℤ) * N + K := by
      rw [Nat.cast_sub hNK]
      ring
    rwa [he] at h
  let vnum : ∀ s : Idx (n + 1) i,
      (D.shift K).grade (∑ k, (nativeUniformExponent (Idx.img (n + 1) s) N k : ℤ)) :=
    fun s => ⟨H (Idx.img (n + 1) s), by
      change _ ∈ D.grade ((∑ k, (nativeUniformExponent (Idx.img (n + 1) s) N k : ℤ)) + K)
      rw [nativeUniformExponent_sum]
      exact hHgrade _⟩
  let v : GradedModule.cochain (D.shift K) i := fun s => GradedModule.sec.mk _ _
    ⟨nativeUniformExponent (Idx.img (n + 1) s) N, nativeUniformExponent_supported _ _,
      (vnum s).1, (vnum s).2⟩
  have hv : dropFirstCoordinateCochain (D.shift K) i v = 0 := by
    apply (dropFirstCoordinate_eq_zero_iff _ _).mpr
    intro s hs
    apply (nativeFraction_zero_iff (D.shift K) _ _).mpr
    refine ⟨0, fun _ _ => rfl, ?_⟩
    change GradedModule.monMul D 0 (H (Idx.img (n + 1) s)) = 0
    have hh : H (Idx.img (n + 1) s) = 0 :=
      finiteCechKoszulH_native_supported D b hbzero f hfsupport _ hs
    rw [hh, map_zero]
  have hdv : GradedModule.d (D.shift K) i v =
      (GradedModule.coordinateRaiseHom D K 0).cochainMap (i + 1) z := by
    funext s
    have he := nativeUniform_differential (D.shift K) N vnum s
    change GradedModule.d (D.shift K) i v s = _ at he
    rw [he]
    change _ = (GradedModule.coordinateRaiseHom D K 0).secMap _ (z s)
    rw [← hm s]
    apply (GradedModule.sec_mk_eq _ _).mpr
    refine ⟨0, fun _ _ => rfl, ?_⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    change GradedModule.monMul D (0 + nativeUniformExponent (Idx.img (n + 1) s) N)
        (∑ j : Fin (i + 2), (-1 : ℂ) ^ (j : ℕ) •
          (D.xMul (s.1 j) ^ N) (H (Idx.img (n + 1) (Idx.face (n + 1) s j)))) =
      GradedModule.monMul D (0 + nativeUniformExponent (Idx.img (n + 1) s) N)
        ((D.xMul 0 ^ K) (m s).1)
    apply congrArg
    have h := hcontract (Idx.img (n + 1) s)
    rw [finiteCechKoszulD_native, nativeSetArray_differential] at h
    simpa only [f, nativeNumeratorArray_img] using h
  exact kernel_firstCoordinate_reflects_boundary D K z hz v hv hdv

/-- Checked: deletion of a linearly redundant first coordinate induces the
actual native Čech cohomology equivalence in every degree and every twist.
Source: Hartshorne III.4, comparison of finite affine Čech covers. -/
def redundantCoordinateCoverCohomologyEquiv {n : ℕ} (D : GradedModule ℂ (n + 1))
    (w : Fin (n + 1) → ℂ) (hrel : D.xMul 0 = ∑ j, w j • D.xMul j.succ) (i : ℕ) :
    GradedModule.H D i ≃ₗ[ℂ] GradedModule.H (dropFirstCoordinate D) i :=
  (dropFirstCoordinateCoverMap D).cohomologyEquiv
    (dropFirstCoordinateCochain_surjective D)
    (redundantCoordinate_kernel_zero D w hrel)
    (redundantCoordinate_kernel_exact D w hrel) i

#print axioms nativeNumeratorArray_koszul_closed
#print axioms redundantCoordinate_kernel_exact
#print axioms redundantCoordinateCoverCohomologyEquiv
end HodgeLean.Foundations.Library.Hilbert
