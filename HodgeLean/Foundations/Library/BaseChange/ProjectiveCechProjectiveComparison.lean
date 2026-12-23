module

public import HodgeLean.Foundations.Library.BaseChange.BoundedProjectiveComparison
public import HodgeLean.Foundations.Library.BaseChange.BoundedFlatCech
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.ModulePresheafDCompD

@[expose] public section

noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.Modules

/-- The original projective coherent section complex has a bounded finite
projective comparison, with literal cochain maps and unique initial lifts.
Source: Hartshorne, Algebraic Geometry, III.12.1, affine-cover finite replacement. -/
theorem projective_cech_finite_projective_comparison
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U →
      Module.Flat R (sectionModuleOverBase f M U)) :
    ∃ K : X.OrderedAffineCover,
      let F := toOModulePresheaf f M
      let C : ℕ → ModuleCat.{u} R := fun i => ModuleCat.of R (F.cochain K i)
      let δ := F.d K
      ∃ (P : ℕ → ModuleCat.{u} R)
      (e : ∀ i, P i →ₗ[R] P (i + 1)) (v : ∀ i, P i →ₗ[R] C i),
      (∀ i, (e (i + 1)).comp (e i) = 0) ∧
      (∀ i, (δ i).comp (v i) = (v (i + 1)).comp (e i)) ∧
      (∀ i, Module.Finite R (P i) ∧ Module.Projective R (P i)) ∧
      (∃ N, ∀ i, N ≤ i → Subsingleton (P i)) ∧
      (∀ (q : ℕ) (u : C (q + 1)) (p : P (q + 2)),
        δ (q + 1) u = v (q + 2) p → e (q + 2) p = 0 →
        ∃ (x : P (q + 1)) (t : C q),
          u = v (q + 1) x + δ q t ∧ p = e (q + 1) x) ∧
      ∀ (u : C 0) (p : P 1), δ 0 u = v 1 p → e 1 p = 0 →
        ∃! x : P 0, v 0 x = u ∧ e 0 x = p := by
  obtain ⟨K, hfl, hbd, h0, hpos⟩ := projective_exists_bounded_flat_cech f M hflat
  refine ⟨K, ?_⟩
  let F := toOModulePresheaf f M
  let C : ℕ → ModuleCat.{u} R := fun i => ModuleCat.of R (F.cochain K i)
  letI := h0
  exact HodgeLean.Foundations.Library.BaseChange.bounded_finite_projective_comparison
    C (F.d K) (F.d_comp_d K) hfl ⟨Fintype.card K.ι, hbd⟩ hpos

#print axioms projective_cech_finite_projective_comparison
end AlgebraicGeometry.Scheme.Modules
