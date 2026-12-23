module

public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cSphere
public import HodgeLean.Foundations.Library.Families.TentMovePortRadial

@[expose] public section

/-! # Tent moves: port of `HurwitzFamilyMarkedB62cSphere.lean` to general tent data

Each declaration restates the B6 declaration of the same suffix (`b6m_` replaced by `tm_`) over
`tentPlane b t r` with `tentAdmissible b r` in place of `b6t_plane b t` with `b ∈ b6_chart`; the
proofs are the B6 proofs with the radius and disjointness read from `tentAdmissible`.
-/

noncomputable section

namespace HodgeLean.Foundations.Library.Families.TentMovePort

open HodgeLean.Foundations.Program

open Manifold
open scoped Manifold ContDiff
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- Port of `b6m_sphere_mfderiv_plane`
to general tent data `tentAdmissible b r`, same proof.
Source: `b6m_sphere_mfderiv_plane` (`HurwitzFamilyMarkedB62cSphere.lean:33`);
Guillemin–Pollack, *Differential Topology*, Ch. 1-3. -/
theorem tm_sphere_mfderiv_plane {n : ℕ} (b t : Fin n → ℂ) {r : ℝ} (hb : tentAdmissible b r)
    (ht : t ∈ tentPolydisc b r) (z : ℂ) (hd : DifferentiableAt ℝ (tentPlane b t r) z) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (tentSphere b t r) (z : OnePoint ℂ) ∧
      ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (tentSphere b t r) (z : OnePoint ℂ) v =
        fderiv ℝ (tentPlane b t r) z v := by
  have hc : Continuous (tentSphere b t r) := tm_sphere_continuous b t hb
  have hw : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (z : OnePoint ℂ)
      (tentSphere b t r) = tentPlane b t r := by
    funext w
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_coe,
      extChartAt_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      tentSphere, OnePoint.map_some, b4cov_chartAt_coe, b4cov_chart0_symm,
      b4cov_chart0_coe, id_eq]
  have hD : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (tentSphere b t r) (z : OnePoint ℂ) := by
    rw [mdifferentiableAt_iff]
    refine ⟨hc.continuousAt, ?_⟩
    rw [hw]
    simpa only [extChartAt_coe, modelWithCornersSelf_coe, Set.range_id,
      differentiableWithinAt_univ, Function.comp_apply, b4cov_chartAt_coe,
      b4cov_chart0_coe, id_eq] using hd
  refine ⟨hD, fun v ↦ ?_⟩
  rw [hD.mfderiv, hw]
  simp only [extChartAt_coe, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ,
    Function.comp_apply, b4cov_chartAt_coe, b4cov_chart0_coe, id_eq]
  rfl

/-- Port of `b6m_sphere_regular_orientation`
to general tent data `tentAdmissible b r`, same proof.
Source: `b6m_sphere_regular_orientation` (`HurwitzFamilyMarkedB62cSphere.lean:60`);
Guillemin–Pollack, *Differential Topology*, Ch. 1-3. -/
theorem tm_sphere_regular_orientation {n : ℕ} (b t : Fin n → ℂ) {r : ℝ} (hb : tentAdmissible b r)
    (ht : t ∈ tentPolydisc b r) (z : ℂ)
    (hz : ∀ i, z ≠ b i ∧ dist z (b i) ≠ r) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (tentSphere b t r) (z : OnePoint ℂ) ∧
      ∀ v w : ℂ, SignType.sign (b3_orient ℂ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (tentSphere b t r) (z : OnePoint ℂ) v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (tentSphere b t r) (z : OnePoint ℂ) w)) =
        SignType.sign (b3_orient ℂ v w) := by
  obtain ⟨hd, ho⟩ := tm_plane_regular_orientation b t hb ht z hz
  obtain ⟨hs, hder⟩ := tm_sphere_mfderiv_plane b t hb ht z hd
  refine ⟨hs, fun v w ↦ ?_⟩
  rw [hder v, hder w]
  exact ho v w

/-- Port of `b6m_filling_comparison_regular`
to general tent data `tentAdmissible b r`, same proof.
Source: `b6m_filling_comparison_regular` (`HurwitzFamilyMarkedB62cSphere.lean:75`);
Guillemin–Pollack, *Differential Topology*, Ch. 1-3. -/
theorem tm_filling_comparison_regular {C D : Type}
    [TopologicalSpace C] [TopologicalSpace D] [ChartedSpace ℂ C] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℂ, ℂ) ω C] [IsManifold 𝓘(ℂ, ℂ) ω D]
    {n : ℕ} (b t : Fin n → ℂ) {r : ℝ} (hb : tentAdmissible b r) (ht : t ∈ tentPolydisc b r)
    (f : C → OnePoint ℂ) (k : D → OnePoint ℂ)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f)
    (hk : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω k)
    (e : C ≃ₜ D) (he : ∀ y, k (e y) = tentSphere b t r (f y))
    (x : C) (z : ℂ) (hx : f x = (z : OnePoint ℂ))
    (hz : ∀ i, z ≠ b i ∧ dist z (b i) ≠ r)
    (hfd : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x ≠ 0)
    (hkd : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) k (e x) ≠ 0) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x ∧ ∀ v w : ℂ,
      SignType.sign (b3_orient ℂ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x w)) = SignType.sign (b3_orient ℂ v w) := by
  obtain ⟨hd, ho⟩ := tm_sphere_regular_orientation b t hb ht z hz
  apply b6m_surface_comparison_orientation e e.continuous f k (tentSphere b t r)
    hf hk he x hfd hkd
  · simpa only [hx] using hd
  · exact hx.symm ▸ ho


end HodgeLean.Foundations.Library.Families.TentMovePort
