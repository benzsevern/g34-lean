module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- Repeatedly lifting the leading filtration component of a cocycle gives
an actual boundary when the filtration terminates. The correction is a
finite sum; no completeness or infinite convergence assumption is used.
Source: Weibel, An Introduction to Homological Algebra, §5.2, finite filtration argument. -/
theorem finite_filtration_cycle_is_boundary
    {R U V W : Type u} [CommRing R]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module R U] [Module R V] [Module R W]
    (e : U →ₗ[R] V) (d : V →ₗ[R] W) (hsq : d.comp e = 0)
    (F : ℕ → Submodule R V) (N : ℕ) (hstart : F 0 = ⊤) (hend : F N = ⊥)
    (hstep : ∀ p, p < N → ∀ z ∈ F p, d z = 0 →
      ∃ y : U, z - e y ∈ F (p + 1))
    (z : V) (hz : d z = 0) : ∃ y : U, e y = z := by
  have lift : ∀ p, p ≤ N → ∃ y : U, z - e y ∈ F p := by
    intro p
    induction p with
    | zero =>
      intro _
      refine ⟨0, ?_⟩
      rw [hstart]
      exact Submodule.mem_top
    | succ p ih =>
      intro hp
      obtain ⟨y, hy⟩ := ih (by omega)
      have hcycle : d (z - e y) = 0 := by
        rw [map_sub, hz]
        have h := LinearMap.congr_fun hsq y
        change d (e y) = 0 at h
        rw [h, sub_self]
      obtain ⟨y', hy'⟩ := hstep p (by omega) (z - e y) hy hcycle
      refine ⟨y + y', ?_⟩
      have heq : z - e (y + y') = (z - e y) - e y' := by
        rw [map_add]
        abel
      rw [heq]
      exact hy'
  obtain ⟨y, hy⟩ := lift N le_rfl
  rw [hend, Submodule.mem_bot] at hy
  exact ⟨y, (sub_eq_zero.mp hy).symm⟩

/-- Apply finite filtration lifting to a short complex of modules.
Source: Weibel, An Introduction to Homological Algebra, §5.2, finite filtration argument. -/
theorem shortComplex_exact_of_finite_filtration
    {R : Type u} [CommRing R] (S : ShortComplex (ModuleCat.{u} R))
    (F : ℕ → Submodule R S.X₂) (N : ℕ) (hstart : F 0 = ⊤) (hend : F N = ⊥)
    (hstep : ∀ p, p < N → ∀ z ∈ F p, S.g z = 0 →
      ∃ y : S.X₁, z - S.f y ∈ F (p + 1)) :
    S.Exact := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact congrArg (fun f : S.X₁ ⟶ S.X₃ => f y) S.zero
  · intro z hz
    exact finite_filtration_cycle_is_boundary S.f.hom S.g.hom
      (ModuleCat.hom_ext_iff.mp S.zero) F N hstart hend hstep z hz

#print axioms finite_filtration_cycle_is_boundary
#print axioms shortComplex_exact_of_finite_filtration
end HodgeLean.Foundations.Library.BaseChange
