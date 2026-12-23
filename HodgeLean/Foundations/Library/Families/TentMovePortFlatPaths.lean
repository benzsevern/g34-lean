module

public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cFlatPaths
public import HodgeLean.Foundations.Library.Families.TentMovePortSphere

@[expose] public section

/-! # Tent moves: port of `HurwitzFamilyMarkedB62cFlatPaths.lean` to general tent data

Each declaration restates the B6 declaration of the same suffix (`b6m_` replaced by `tm_`) over
`tentPlane b t r` with `tentAdmissible b r` in place of `b6t_plane b t` with `b ∈ b6_chart`; the
proofs are the B6 proofs with the radius and disjointness read from `tentAdmissible`.
-/

noncomputable section

namespace HodgeLean.Foundations.Library.Families.TentMovePort

open HodgeLean.Foundations.Program

open Filter Asymptotics
open scoped Topology NNReal

/-- Port of `b6m_plane_contDiff_comp_flat`
to general tent data `tentAdmissible b r`, same proof.
Source: `b6m_plane_contDiff_comp_flat` (`HurwitzFamilyMarkedB62cFlatPaths.lean:93`);
Guillemin–Pollack, *Differential Topology*, Ch. 1-3. -/
theorem tm_plane_contDiff_comp_flat {n : ℕ} (b t : Fin n → ℂ) {r : ℝ} (hb : tentAdmissible b r)
    {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hflat : ∀ s i, γ s = b i ∨ dist (γ s) (b i) = r → deriv γ s = 0) :
    ContDiff ℝ 1 (tentPlane b t r ∘ γ) := by
  have hr := hb.1
  have hρ (i : Fin n) :
      ContDiff ℝ 1 (fun s ↦ max 0 (1 - dist (γ s) (b i) / r)) := by
    apply b6m_contDiff_lipschitz_comp_flat (b6m_radial_tent_lipschitz (b i) _ hr) hγ
    intro s hs
    apply b6m_radial_tent_contDiffAt (b i) (γ s) _ hr
    · exact fun h ↦ hs (hflat s i (Or.inl h))
    · exact fun h ↦ hs (hflat s i (Or.inr h))
  exact hγ.add (ContDiff.sum fun i _ ↦ (hρ i).smul contDiff_const)

open Manifold
open scoped Manifold ContDiff
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- Port of `b6m_filled_path_contMDiff_flat`
to general tent data `tentAdmissible b r`, same proof.
Source: `b6m_filled_path_contMDiff_flat` (`HurwitzFamilyMarkedB62cFlatPaths.lean:159`);
Guillemin–Pollack, *Differential Topology*, Ch. 1-3. -/
theorem tm_filled_path_contMDiff_flat {C D : Type}
    [TopologicalSpace C] [TopologicalSpace D] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ, ℂ) ω D]
    {n : ℕ} (b t : Fin n → ℂ) {r : ℝ} (hb : tentAdmissible b r)
    (f : C → OnePoint ℂ) (k : D → OnePoint ℂ)
    (hk : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω k)
    (e : C ≃ₜ D) (he : ∀ x, k (e x) = tentSphere b t r (f x))
    (γ : ℝ → C) (hγ : Continuous γ) (p : ℝ → ℂ) (hp : ContDiff ℝ 1 p)
    (hproj : ∀ s, f (γ s) = (p s : OnePoint ℂ))
    (hflat : ∀ s i, p s = b i ∨ dist (p s) (b i) = r → deriv p s = 0)
    (hkd : ∀ s, mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) k (e (γ s)) ≠ 0) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (e ∘ γ) := by
  have H := b3A_contMDiff_comp_real (fun z : ℂ ↦ (z : OnePoint ℂ))
    b4cov_coe_contMDiff (tentPlane b t r ∘ p)
    (tm_plane_contDiff_comp_flat b t hb hp hflat).contMDiff
  have hcomp : k ∘ (e ∘ γ) = (fun z : ℂ ↦ (z : OnePoint ℂ)) ∘ (tentPlane b t r ∘ p) := by
    funext s
    change k (e (γ s)) = (tentPlane b t r (p s) : OnePoint ℂ)
    rw [he, hproj]
    rfl
  intro s
  apply b6m_contMDiffAt_path_of_unramified_comp (e ∘ γ) k s
    (e.continuous.comp hγ).continuousAt hk (hkd s)
  rw [hcomp]
  exact H s


end HodgeLean.Foundations.Library.Families.TentMovePort
