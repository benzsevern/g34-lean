module

public import HodgeLean.Foundations.Library.Hilbert.CechUniformDenominators
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwistFiniteCohomology

@[expose] public section

/-! # The native differential at uniform homogeneous denominators -/
noncomputable section
open ProjSpaceCech
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- Restoring an erased coordinate restores its uniform denominator. -/
theorem nativeUniformExponent_erase_add {n : ℕ} (S : Finset (Fin (n + 1)))
    (j : Fin (n + 1)) (hj : j ∈ S) (N : ℕ) :
    nativeUniformExponent (S.erase j) N + Pi.single j N = nativeUniformExponent S N := by
  classical
  funext k
  by_cases hkj : k = j
  · subst k
    simp only [Pi.add_apply, nativeUniformExponent, Finset.notMem_erase,
      ite_false, Pi.single_eq_same, hj, ite_true, zero_add]
  · simp only [Pi.add_apply, nativeUniformExponent, Finset.mem_erase, ne_eq, hkj, not_false_eq_true,
      true_and, Pi.single_eq_of_ne hkj, add_zero]

/-- Restricting a uniform fraction across a single face multiplies its
numerator by the missing coordinate power. -/
theorem nativeUniformSection_restrict {n : ℕ} (D : GradedModule ℂ n)
    (S : Finset (Fin (n + 1))) (j : Fin (n + 1)) (hj : j ∈ S) (N : ℕ)
    (m : D.M) (hm : m ∈ D.grade (∑ k, (nativeUniformExponent (S.erase j) N k : ℤ)))
    (hm' : (D.xMul j ^ N) m ∈ D.grade (∑ k, (nativeUniformExponent S N k : ℤ))) :
    GradedModule.secIncl D (Finset.erase_subset j S)
      (GradedModule.sec.mk D (S.erase j)
        ⟨nativeUniformExponent (S.erase j) N, nativeUniformExponent_supported _ _, m, hm⟩) =
      GradedModule.sec.mk D S
        ⟨nativeUniformExponent S N, nativeUniformExponent_supported _ _, (D.xMul j ^ N) m, hm'⟩ := by
  apply (GradedModule.sec_mk_eq _ _).mpr
  refine ⟨0, fun _ _ => rfl, ?_⟩
  change GradedModule.monMul D (0 + nativeUniformExponent S N) m =
    GradedModule.monMul D (0 + nativeUniformExponent (S.erase j) N) ((D.xMul j ^ N) m)
  rw [zero_add, zero_add, ← GradedModule.monMul_single, ← GradedModule.monMul_add_apply,
    nativeUniformExponent_erase_add S j hj]

/-- The uniform denominator on a face has one fewer copy of the exponent. -/
theorem nativeUniform_face_grade {n i : ℕ} (D : GradedModule ℂ n) (N : ℕ)
    (m : ∀ s : Idx n i, D.grade (∑ k, (nativeUniformExponent (Idx.img n s) N k : ℤ)))
    (s : Idx n (i + 1)) (j : Fin (i + 2)) :
    (D.xMul (s.1 j) ^ N) (m (Idx.face n s j)).1 ∈
      D.grade (∑ k, (nativeUniformExponent (Idx.img n s) N k : ℤ)) := by
  have h := GradedModule.xMul_pow_mem_grade D (s.1 j) N _ _ (m (Idx.face n s j)).2
  convert h using 1
  rw [nativeUniformExponent_sum, nativeUniformExponent_sum, Idx.card_img, Idx.card_img]
  push_cast
  ring

/-- Checked: the native differential of uniform fractions is the numerator
Koszul sum, with one power of the omitted coordinate on each face.
Source: Hartshorne III.4, the alternating Čech differential after common denominators. -/
theorem nativeUniform_differential {n i : ℕ} (D : GradedModule ℂ n) (N : ℕ)
    (m : ∀ s : Idx n i, D.grade (∑ k, (nativeUniformExponent (Idx.img n s) N k : ℤ)))
    (s : Idx n (i + 1)) :
    GradedModule.d D i (fun t => GradedModule.sec.mk D (Idx.img n t)
      ⟨nativeUniformExponent (Idx.img n t) N, nativeUniformExponent_supported _ _, (m t).1, (m t).2⟩) s =
      GradedModule.secMkAt D (Idx.img n s) (nativeUniformExponent (Idx.img n s) N)
        (nativeUniformExponent_supported _ _) (∑ j : Fin (i + 2), (-1 : ℂ) ^ (j : ℕ) •
          ⟨(D.xMul (s.1 j) ^ N) (m (Idx.face n s j)).1, nativeUniform_face_grade D N m s j⟩) := by
  rw [GradedModule.d_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  congr 1
  have hj : s.1 j ∈ Idx.img n s := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hface := Twist.img_face s j
  have htransport : ∀ (T : Finset (Fin (n + 1))) (he : T = (Idx.img n s).erase (s.1 j))
      (a : D.grade (∑ k, (nativeUniformExponent T N k : ℤ)))
      (ha : (D.xMul (s.1 j) ^ N) a.1 ∈ D.grade (∑ k, (nativeUniformExponent (Idx.img n s) N k : ℤ))),
      GradedModule.secIncl D (show T ⊆ Idx.img n s from he ▸ Finset.erase_subset _ _)
        (GradedModule.sec.mk D T ⟨nativeUniformExponent T N, nativeUniformExponent_supported _ _, a.1, a.2⟩) =
      GradedModule.sec.mk D (Idx.img n s)
        ⟨nativeUniformExponent (Idx.img n s) N, nativeUniformExponent_supported _ _,
          (D.xMul (s.1 j) ^ N) a.1, ha⟩ := by
    intro T he a ha
    subst T
    exact nativeUniformSection_restrict D _ _ hj N a.1 a.2 ha
  exact htransport _ hface (m (Idx.face n s j)) (nativeUniform_face_grade D N m s j)

#print axioms nativeUniformExponent_erase_add
#print axioms nativeUniformSection_restrict
#print axioms nativeUniform_face_grade
#print axioms nativeUniform_differential
end HodgeLean.Foundations.Library.Hilbert
