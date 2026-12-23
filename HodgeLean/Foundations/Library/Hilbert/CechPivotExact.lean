module

public import HodgeLean.Foundations.Library.Hilbert.CechPivotContraction
public import HodgeLean.Foundations.Library.Hilbert.CechPivotShift

@[expose] public section

/-! # Exactness for deletion of a redundant pivot -/
noncomputable section
open ProjSpaceCech MvPolynomial
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert.PivotDeletion
variable {n : ℕ} (k : Fin (n + 1 + 1))

/-- Checked: every positive-degree cocycle in the deletion kernel is a
boundary in that kernel when the pivot coordinate is a linear combination
of the other coordinates. The proof clears the finite fraction equations,
uses a homogeneous Koszul power partition, and divides by the inverted first
coordinate within the relative complex.
Source: Hartshorne II.2, Proposition 2.2, II.5 and III.4, affine Čech acyclicity
for a finite distinguished-open cover of the deleted chart. -/
theorem kernel_exact (D : GradedModule ℂ (n + 1))
    (w : Fin (n + 1) → ℂ) (hrel : D.xMul k = ∑ j, w j • D.xMul (k.succAbove j))
    (i : ℕ) (z : GradedModule.cochain D (i + 1))
    (hz : cochain k D (i + 1) z = 0)
    (hclosed : GradedModule.d D (i + 1) z = 0) :
    ∃ u, cochain k D i u = 0 ∧ GradedModule.d D i u = z := by
  classical
  letI := nativePolynomialModule D
  obtain ⟨N, m, hm, hmzero, hmc⟩ := nativeCocycle_uniform_numerators D z hclosed
  let f : Finset (Fin (n + 1 + 1)) → D.M := nativeNumeratorArray (fun s => (m s).1)
  have hfgrade : ∀ S, f S ∈ D.grade ((S.card : ℤ) * N) :=
    nativeNumeratorArray_grade D N m
  have hfsupport : ∀ S, k ∉ S → f S = 0 := by
    intro S hS
    by_cases hc : S.card = i + 2
    · change nativeNumeratorArray (fun s => (m s).1) S = 0
      rw [nativeNumeratorArray, dif_pos hc]
      apply hmzero
      apply (cochain_zero_iff k D z).mp hz
      simpa only [Twist.img_altOfFinset] using hS
    · exact nativeNumeratorArray_off_card _ _ hc
  let a : Fin (n + 1 + 1) → MvPolynomial (Fin (n + 1 + 1)) ℂ := fun j => X j ^ N
  have hfclosed : ∀ S, finiteCechKoszulD a f S = 0 :=
    nativeNumeratorArray_koszul_closed D N (fun s => (m s).1) hmc
  obtain ⟨K, hNK, b, hbzero, hbgrade, hb⟩ := partition k D w hrel N
  let H : Finset (Fin (n + 1 + 1)) → D.M := finiteCechKoszulH b f
  have hcontract : ∀ S, finiteCechKoszulD a H S = (D.xMul k ^ K) (f S) := by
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
  have hv : cochain k (D.shift K) i v = 0 := by
    apply (cochain_zero_iff k _ _).mpr
    intro s hs
    apply (nativeFraction_zero_iff (D.shift K) _ _).mpr
    refine ⟨0, fun _ _ => rfl, ?_⟩
    change GradedModule.monMul D 0 (H (Idx.img (n + 1) s)) = 0
    have hh : H (Idx.img (n + 1) s) = 0 :=
      contraction_supported k D b hbzero f hfsupport _ hs
    rw [hh, map_zero]
  have hdv : GradedModule.d (D.shift K) i v =
      (GradedModule.coordinateRaiseHom D K k).cochainMap (i + 1) z := by
    funext s
    have he := nativeUniform_differential (D.shift K) N vnum s
    change GradedModule.d (D.shift K) i v s = _ at he
    rw [he]
    change _ = (GradedModule.coordinateRaiseHom D K k).secMap _ (z s)
    rw [← hm s]
    apply (GradedModule.sec_mk_eq _ _).mpr
    refine ⟨0, fun _ _ => rfl, ?_⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    change GradedModule.monMul D (0 + nativeUniformExponent (Idx.img (n + 1) s) N)
        (∑ j : Fin (i + 2), (-1 : ℂ) ^ (j : ℕ) •
          (D.xMul (s.1 j) ^ N) (H (Idx.img (n + 1) (Idx.face (n + 1) s j)))) =
      GradedModule.monMul D (0 + nativeUniformExponent (Idx.img (n + 1) s) N)
        ((D.xMul k ^ K) (m s).1)
    apply congrArg
    have h := hcontract (Idx.img (n + 1) s)
    rw [finiteCechKoszulD_native, nativeSetArray_differential] at h
    simpa only [f, nativeNumeratorArray_img] using h
  exact reflects_boundary k D K z hz v hv hdv

/-- Checked: a redundant pivot has no nonzero degree-zero kernel cocycle.
Source: Hartshorne III.4, the augmented relative Čech contraction. -/
theorem kernel_zero (D : GradedModule ℂ (n + 1))
    (w : Fin (n + 1) → ℂ) (hrel : D.xMul k = ∑ j, w j • D.xMul (k.succAbove j))
    (z : GradedModule.cochain D 0) (hz : cochain k D 0 z = 0)
    (hclosed : GradedModule.d D 0 z = 0) : z = 0 := by
  classical
  letI := nativePolynomialModule D
  obtain ⟨N, m, hm, hmzero, hmc⟩ := nativeCocycle_uniform_numerators D z hclosed
  let f : Finset (Fin (n + 1 + 1)) → D.M := nativeNumeratorArray (fun s => (m s).1)
  have hfgrade : ∀ S, f S ∈ D.grade ((S.card : ℤ) * N) :=
    nativeNumeratorArray_grade D N m
  have hfsupport : ∀ S, k ∉ S → f S = 0 := by
    intro S hS
    by_cases hc : S.card = 1
    · change nativeNumeratorArray (fun s => (m s).1) S = 0
      rw [nativeNumeratorArray, dif_pos hc]
      apply hmzero
      apply (cochain_zero_iff k D z).mp hz
      simpa only [Twist.img_altOfFinset] using hS
    · exact nativeNumeratorArray_off_card _ _ hc
  let a : Fin (n + 1 + 1) → MvPolynomial (Fin (n + 1 + 1)) ℂ := fun j => X j ^ N
  have hfclosed : ∀ S, finiteCechKoszulD a f S = 0 :=
    nativeNumeratorArray_koszul_closed D N (fun s => (m s).1) hmc
  obtain ⟨K, hNK, b, hbzero, hbgrade, hb⟩ := partition k D w hrel N
  let H : Finset (Fin (n + 1 + 1)) → D.M := finiteCechKoszulH b f
  have hcontract : ∀ S, finiteCechKoszulD a H S = (D.xMul k ^ K) (f S) := by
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
  have hnum : ∀ s : Idx (n + 1) 0, (D.xMul k ^ K) (m s).1 = 0 := by
    intro s
    have he : finiteCechKoszulD a H (Idx.img (n + 1) s) = 0 := by
      unfold finiteCechKoszulD
      apply Finset.sum_eq_zero
      intro j hj
      have hempty : (Idx.img (n + 1) s).erase j = ∅ := by
        apply Finset.card_eq_zero.mp
        rw [Finset.card_erase_of_mem hj, Idx.card_img]
      have hH : H ((Idx.img (n + 1) s).erase j) = 0 := by
        apply contraction_supported k D b hbzero f hfsupport
        rw [hempty]
        exact Finset.notMem_empty _
      rw [hH, smul_zero]
    have hc := hcontract (Idx.img (n + 1) s)
    rw [he] at hc
    simpa only [f, nativeNumeratorArray_img] using hc.symm
  apply raise_injective k D K z 0 hz (map_zero _)
  rw [map_zero]
  funext s
  change (GradedModule.coordinateRaiseHom D K k).secMap _ (z s) = 0
  rw [← hm s]
  apply (nativeFraction_zero_iff _ _ _).mpr
  refine ⟨0, fun _ _ => rfl, ?_⟩
  change GradedModule.monMul D 0 ((D.xMul k ^ K) (m s).1) = 0
  rw [hnum s, map_zero]

/-- Checked: deletion of any linearly redundant pivot preserves the native
cohomology in every degree, with the actual ordered restriction as forward map.
Source: Hartshorne III.4, comparison by a surjection with acyclic kernel. -/
def cohomologyEquiv (D : GradedModule ℂ (n + 1))
    (w : Fin (n + 1) → ℂ) (hrel : D.xMul k = ∑ j, w j • D.xMul (k.succAbove j)) (i : ℕ) :
    GradedModule.H D i ≃ₗ[ℂ] GradedModule.H (dropCoordinate k D) i :=
  (coverMap k D).cohomologyEquiv (cochain_surjective k D)
    (kernel_zero k D w hrel) (kernel_exact k D w hrel) i

#print axioms kernel_exact
#print axioms kernel_zero
#print axioms cohomologyEquiv
end HodgeLean.Foundations.Library.Hilbert.PivotDeletion
