module

public import HodgeLean.Foundations.Program.G34Native.GaloisCurveCover

@[expose] public section

/-! # Retaining B4's covers as geometric cover records -/
noncomputable section
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- Riemann existence with retained branch values and based positive generators.
Source: Forster, Lectures on Riemann Surfaces, Theorem 8.4;
Völklein, Groups as Galois Groups, Theorem 2.13; `b4_riemannExistence`. -/
theorem GaloisCurveCover.exists_of_nielsen {G : Type} [Group G] [Finite G]
    {r : ℕ} (hr : 2 ≤ r) (g : Fin r → G) (hg : b4_Nielsen g)
    (hne : ∀ j, g j ≠ 1) (b : Fin r → OnePoint ℂ) (hb : Function.Injective b) :
    ∃ D : GaloisCurveCover G r, D.root = g ∧ D.branch = b := by
  have hY : Module.finrank ℂ (b3_HolForm ℂ (OnePoint ℂ)) = 0 := by
    have hz : b3_HolForm ℂ (OnePoint ℂ) = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun θ hθ ↦ b4cov_sphere_form_eq_zero θ hθ
    rw [hz, finrank_bot]
  obtain ⟨C, t, c, m, h, k, conn, ne, act, faith, f, hact, hf, hgal, hunram, hrot⟩ :=
    b4_riemannExistence (E := ℂ) (Module.finrank_self ℂ)
      (Module.finrank_self ℂ) hY g hg b hb
  letI := t
  letI := c
  letI := m
  letI := h
  letI := k
  letI := conn
  letI := ne
  letI := act
  letI := faith
  have hnc : ∃ x y, f x ≠ f y := by
    obtain ⟨x, hx, _⟩ := hrot ⟨0, by omega⟩
    obtain ⟨y, hy, _⟩ := hrot ⟨1, by omega⟩
    refine ⟨x, y, ?_⟩
    rw [hx, hy]
    exact fun he ↦ (by simpa using congrArg Fin.val (hb he) : False)
  exact ⟨{
    C := C
    map := f
    holomorphic_map := hf
    holomorphic_action := hact
    galois := hgal
    surjective := b4_surjective (Module.finrank_self ℂ) (Module.finrank_self ℂ) f hf hnc
    branch := b
    branch_injective := hb
    root := g
    root_nontrivial := hne
    rotation := hrot
    unramified_elsewhere := hunram }, rfl, rfl⟩

#print axioms GaloisCurveCover.exists_of_nielsen
end HodgeLean.Foundations.Program.G34Native
