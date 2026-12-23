module

public import HodgeLean.Foundations.Library.Hilbert.CechExactSequence
public import HodgeLean.Foundations.Library.Hilbert.CechCoordinateCohomology

@[expose] public section

/-! # Maps between native Čech complexes with different cover lengths -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- A linear map on each cochain space that preserves the native differential. -/
structure NativeCechMap {n m : ℕ} (D : GradedModule ℂ n) (E : GradedModule ℂ m) where
  cochain : ∀ i, GradedModule.cochain D i →ₗ[ℂ] GradedModule.cochain E i
  comm : ∀ i, (cochain (i + 1)).comp (GradedModule.d D i) =
    (GradedModule.d E i).comp (cochain i)

namespace NativeCechMap
variable {n m : ℕ} {D : GradedModule ℂ n} {E : GradedModule ℂ m}

/-- Restrict a cover map to cocycles. -/
def cycles (f : NativeCechMap D E) (i : ℕ) :
    LinearMap.ker (GradedModule.d D i) →ₗ[ℂ] LinearMap.ker (GradedModule.d E i) :=
  ((f.cochain i).comp (LinearMap.ker (GradedModule.d D i)).subtype).codRestrict _ (by
    intro z
    have h := LinearMap.congr_fun (f.comm i) z.1
    change f.cochain (i + 1) (GradedModule.d D i z.1) =
      GradedModule.d E i (f.cochain i z.1) at h
    rw [z.2, map_zero] at h
    exact h.symm)

/-- The induced map on the actual native cohomology quotients. -/
def cohomology (f : NativeCechMap D E) : ∀ i, GradedModule.H D i →ₗ[ℂ] GradedModule.H E i
  | 0 => f.cycles 0
  | i + 1 => Submodule.liftQ _ ((cechClass E (i + 1)).comp (f.cycles (i + 1))) (by
      rintro z ⟨w, hw⟩
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨f.cochain i w, ?_⟩
      have h := LinearMap.congr_fun (f.comm i) w
      change f.cochain (i + 1) (GradedModule.d D i w) =
        GradedModule.d E i (f.cochain i w) at h
      change GradedModule.d E i (f.cochain i w) = f.cochain (i + 1) z.1
      rw [← h, hw]
      rfl)

theorem cohomology_class (f : NativeCechMap D E) (i : ℕ)
    (z : LinearMap.ker (GradedModule.d D i)) :
    f.cohomology i (cechClass D i z) = cechClass E i (f.cycles i z) := by
  cases i <;> rfl

/-- Checked: a surjective cover map lifts cocycles when its kernel complex is
exact in positive degrees. The correction remains in the kernel of the map.
Source: Hartshorne III.4, the cochain proof of the comparison theorem. -/
theorem cycles_surjective (f : NativeCechMap D E)
    (hsurj : ∀ i, Function.Surjective (f.cochain i))
    (hex : ∀ i (z : GradedModule.cochain D (i + 1)),
      f.cochain (i + 1) z = 0 → GradedModule.d D (i + 1) z = 0 →
      ∃ w, f.cochain i w = 0 ∧ GradedModule.d D i w = z)
    (i : ℕ) : Function.Surjective (f.cycles i) := by
  intro z
  obtain ⟨x, hx⟩ := hsurj i z.1
  have hdx : f.cochain (i + 1) (GradedModule.d D i x) = 0 := by
    have h := LinearMap.congr_fun (f.comm i) x
    change f.cochain (i + 1) (GradedModule.d D i x) =
      GradedModule.d E i (f.cochain i x) at h
    rw [h, hx]
    exact z.2
  obtain ⟨w, hw, hdw⟩ := hex i _ hdx (LinearMap.congr_fun (GradedModule.d_sq D i) x)
  refine ⟨⟨x - w, ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, hdw, sub_self]
  · apply Subtype.ext
    change f.cochain i (x - w) = z.1
    rw [map_sub, hx, hw, sub_zero]

/-- Checked: exactness of the kernel in positive degrees makes a degreewise
surjective native cover map surjective on every cohomology group.
Source: Hartshorne III.4, comparison of Čech covers. -/
theorem cohomology_surjective (f : NativeCechMap D E)
    (hsurj : ∀ i, Function.Surjective (f.cochain i))
    (hex : ∀ i (z : GradedModule.cochain D (i + 1)),
      f.cochain (i + 1) z = 0 → GradedModule.d D (i + 1) z = 0 →
      ∃ w, f.cochain i w = 0 ∧ GradedModule.d D i w = z)
    (i : ℕ) : Function.Surjective (f.cohomology i) := by
  intro x
  obtain ⟨z, rfl⟩ := cechClass_surjective E i x
  obtain ⟨y, hy⟩ := f.cycles_surjective hsurj hex i z
  exact ⟨cechClass D i y, by rw [cohomology_class, hy]⟩

/-- Checked: an acyclic kernel makes a degreewise surjective cover map
injective on cohomology. Degree zero requires that no nonzero kernel cocycle
exists; in higher degrees a lifted boundary is corrected inside the kernel.
Source: Hartshorne III.4, comparison of Čech covers. -/
theorem cohomology_injective (f : NativeCechMap D E)
    (hsurj : ∀ i, Function.Surjective (f.cochain i))
    (hzero : ∀ z : GradedModule.cochain D 0,
      f.cochain 0 z = 0 → GradedModule.d D 0 z = 0 → z = 0)
    (hex : ∀ i (z : GradedModule.cochain D (i + 1)),
      f.cochain (i + 1) z = 0 → GradedModule.d D (i + 1) z = 0 →
      ∃ w, f.cochain i w = 0 ∧ GradedModule.d D i w = z) :
    ∀ i, Function.Injective (f.cohomology i)
  | 0 => by
      apply (injective_iff_map_eq_zero _).mpr
      intro z hz
      apply Subtype.ext
      exact hzero z.1 (congrArg Subtype.val hz) z.2
  | i + 1 => by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨z, rfl⟩ := cechClass_surjective D (i + 1) x
      rw [cohomology_class] at hx
      obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
      obtain ⟨a, ha⟩ := hsurj i b
      have hk : f.cochain (i + 1) (z.1 - GradedModule.d D i a) = 0 := by
        rw [map_sub]
        have h := LinearMap.congr_fun (f.comm i) a
        change f.cochain (i + 1) (GradedModule.d D i a) =
          GradedModule.d E i (f.cochain i a) at h
        rw [h, ha]
        change f.cochain (i + 1) z.1 - GradedModule.d E i b = 0
        exact sub_eq_zero.mpr hb.symm
      have hc : GradedModule.d D (i + 1) (z.1 - GradedModule.d D i a) = 0 := by
        have hsq : GradedModule.d D (i + 1) (GradedModule.d D i a) = 0 :=
          LinearMap.congr_fun (GradedModule.d_sq D i) a
        rw [map_sub, z.2, hsq, sub_self]
      obtain ⟨w, _, hw⟩ := hex i _ hk hc
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨w + a, ?_⟩
      change GradedModule.d D i (w + a) = z.1
      rw [map_add, hw, sub_add_cancel]

/-- Checked: comparison by a degreewise surjection with acyclic kernel,
including H⁰ and covers of different lengths.
Source: Hartshorne III.4, cohomology of a short exact sequence of complexes. -/
def cohomologyEquiv (f : NativeCechMap D E)
    (hsurj : ∀ i, Function.Surjective (f.cochain i))
    (hzero : ∀ z : GradedModule.cochain D 0,
      f.cochain 0 z = 0 → GradedModule.d D 0 z = 0 → z = 0)
    (hex : ∀ i (z : GradedModule.cochain D (i + 1)),
      f.cochain (i + 1) z = 0 → GradedModule.d D (i + 1) z = 0 →
      ∃ w, f.cochain i w = 0 ∧ GradedModule.d D i w = z)
    (i : ℕ) : GradedModule.H D i ≃ₗ[ℂ] GradedModule.H E i :=
  LinearEquiv.ofBijective (f.cohomology i)
    ⟨f.cohomology_injective hsurj hzero hex i, f.cohomology_surjective hsurj hex i⟩
end NativeCechMap

/-- The existing coordinate deletion, viewed as a cover map. -/
def dropFirstCoordinateCoverMap {n : ℕ} (D : GradedModule ℂ (n + 1)) :
    NativeCechMap D (dropFirstCoordinate D) where
  cochain := dropFirstCoordinateCochain D
  comm := dropFirstCoordinateCochain_comm D

/-- Checked: the zero-coordinate special case follows from the general
acyclic-kernel comparison. Here the deletion kernel vanishes degreewise.
Source: Hartshorne III.4, comparison with the coordinate hyperplane cover. -/
def zeroCoordinateCoverCohomologyEquiv {n : ℕ} (D : GradedModule ℂ (n + 1))
    (hzero : D.xMul 0 = 0) (i : ℕ) :
    GradedModule.H D i ≃ₗ[ℂ] GradedModule.H (dropFirstCoordinate D) i :=
  (dropFirstCoordinateCoverMap D).cohomologyEquiv
    (dropFirstCoordinateCochain_surjective D)
    (fun z hz _ => dropFirstCoordinateCochain_injective D hzero 0
      (hz.trans (map_zero _).symm))
    (fun j z hz _ => ⟨0, map_zero _, by
      rw [map_zero]
      exact (dropFirstCoordinateCochain_injective D hzero (j + 1)
        (hz.trans (map_zero _).symm)).symm⟩) i

/-- Checked: the new general comparison induces the same forward map as the
existing coordinate-hyperplane comparison on every cohomology class.
Source: Hartshorne III.4, the restriction map on Čech cohomology. -/
theorem zeroCoordinateCoverCohomologyEquiv_apply {n : ℕ}
    (D : GradedModule ℂ (n + 1)) (hzero : D.xMul 0 = 0)
    (i : ℕ) (x : GradedModule.H D i) :
    zeroCoordinateCoverCohomologyEquiv D hzero i x =
      dropFirstCoordinateCohomologyEquiv D hzero i x := by
  cases i with
  | zero => rfl
  | succ i =>
    induction x using Submodule.Quotient.induction_on with
    | _ z => rfl

#print axioms zeroCoordinateCoverCohomologyEquiv
#print axioms zeroCoordinateCoverCohomologyEquiv_apply
#print axioms NativeCechMap.cycles
#print axioms NativeCechMap.cohomology
#print axioms NativeCechMap.cohomology_class
#print axioms NativeCechMap.cycles_surjective
#print axioms NativeCechMap.cohomology_surjective
#print axioms NativeCechMap.cohomology_injective
#print axioms NativeCechMap.cohomologyEquiv
#print axioms dropFirstCoordinateCoverMap
end HodgeLean.Foundations.Library.Hilbert
