module

public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cReparam
public import HodgeLean.Foundations.Library.Families.TentMovePortFlatPaths

@[expose] public section

/-! # Tent moves: port of `HurwitzFamilyMarkedB62cReparam.lean` to general tent data

Each declaration restates the B6 declaration of the same suffix (`b6m_` replaced by `tm_`) over
`tentPlane b t r` with `tentAdmissible b r` in place of `b6t_plane b t` with `b ∈ b6_chart`; the
proofs are the B6 proofs with the radius and disjointness read from `tentAdmissible`.
-/

noncomputable section

namespace HodgeLean.Foundations.Library.Families.TentMovePort

open HodgeLean.Foundations.Program

open Filter
open scoped Topology

/-- Port of `b6m_plane_finite_reparam`
to general tent data `tentAdmissible b r`, same proof.
Source: `b6m_plane_finite_reparam` (`HurwitzFamilyMarkedB62cReparam.lean:163`);
Guillemin–Pollack, *Differential Topology*, Ch. 1-3. -/
theorem tm_plane_finite_reparam {n : ℕ} (b t : Fin n → ℂ) {r : ℝ} (hb : tentAdmissible b r)
    (p : ℝ → ℂ) (hp : ContDiff ℝ 1 p)
    (hbad : {s : ℝ | s ∈ Set.Icc 0 1 ∧
      ∃ i, p s = b i ∨ dist (p s) (b i) = r}.Finite) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ 1 σ ∧ (∀ x, σ x ∈ Set.Icc 0 1) ∧
      (∀ᶠ x in 𝓝 0, σ x = 0) ∧ (∀ᶠ x in 𝓝 1, σ x = 1) ∧
      ContDiff ℝ 1 (tentPlane b t r ∘ (p ∘ σ)) ∧
      (∀ s, σ s ∈ Set.Ioo 0 1 →
        (∀ i, p (σ s) ≠ b i ∧ dist (p (σ s)) (b i) ≠ r) →
        0 < deriv σ s) := by
  obtain ⟨σ, hd, hr, h0, h1, hflat, hpos⟩ := b6m_path_finite_flat_reparam p hp _ hbad
  refine ⟨σ, hd, hr, h0, h1, tm_plane_contDiff_comp_flat b t hb (hp.comp hd) ?_, ?_⟩
  · intro s i hi
    exact hflat s ⟨hr s, i, hi⟩
  · intro s hs hreg
    apply hpos s hs
    rintro ⟨_, i, hi | hi⟩
    · exact (hreg i).1 hi
    · exact (hreg i).2 hi


end HodgeLean.Foundations.Library.Families.TentMovePort
