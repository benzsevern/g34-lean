module

public import HodgeLean.Foundations.Program.G34Native.PeripheralTranslationSphereGerm

@[expose] public section

/-! # Matching finite sphere configurations through one common affine chart -/
set_option maxHeartbeats 400000
noncomputable section
open Filter Topology
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- Match all labels of two finite sphere configurations and retain inverse holomorphic
coordinate germs at their images. A common omitted point supplies the affine chart.
Source: `RiemannRochTop_move_puncture_biholomorphic`; finite plane shear construction. -/
theorem peripheral_finite_sphere_configuration {ι : Type} [Fintype ι]
    (a b : ι → OnePoint ℂ) (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ e : OnePoint ℂ ≃ₜ OnePoint ℂ, (∀ i, e (a i) = b i) ∧
      ∀ i, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm (b i) := by
  classical
  obtain ⟨p, hp⟩ := ((Set.finite_range a).union (Set.finite_range b)).exists_notMem
  obtain ⟨M, hM, hMh, hMi⟩ := RiemannRochTop_move_puncture_biholomorphic p
  have hA (i : ι) : M (a i) ≠ OnePoint.infty := by
    intro h
    have hi : a i = p := M.injective (h.trans hM.symm)
    exact hp (Or.inl ⟨i, hi⟩)
  have hB (i : ι) : M (b i) ≠ OnePoint.infty := by
    intro h
    have hi : b i = p := M.injective (h.trans hM.symm)
    exact hp (Or.inr ⟨i, hi⟩)
  choose α hα using fun i => OnePoint.ne_infty_iff_exists.mp (hA i)
  choose β hβ using fun i => OnePoint.ne_infty_iff_exists.mp (hB i)
  have hαinj : Function.Injective α := by
    intro i j hij
    apply ha
    apply M.injective
    rw [← hα i, ← hα j, hij]
  have hβinj : Function.Injective β := by
    intro i j hij
    apply hb
    apply M.injective
    rw [← hβ i, ← hβ j, hij]
  obtain ⟨P, hP⟩ := peripheral_plane_configuration α β hαinj hβinj
  let E := P.onePointCongr
  let e := (M.trans E).trans M.symm
  refine ⟨e, ?_, ?_⟩
  · intro i
    change M.symm (E (M (a i))) = b i
    apply M.injective
    rw [M.apply_symm_apply, ← hα i]
    change ((P (α i) : ℂ) : OnePoint ℂ) = M (b i)
    rw [(hP i).1, hβ i]
  · intro i
    have hE : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω E.symm (M (b i)) := by
      rw [← hβ i]
      exact peripheral_onePoint_inverse_holomorphic P (α i) (β i) (hP i).1 (hP i).2
    change ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun z => M.symm (E.symm (M z))) (b i)
    exact hMi.contMDiffAt.comp (b i) (hE.comp (b i) hMh.contMDiffAt)

#print axioms peripheral_finite_sphere_configuration
end HodgeLean.Foundations.Program.G34Native
