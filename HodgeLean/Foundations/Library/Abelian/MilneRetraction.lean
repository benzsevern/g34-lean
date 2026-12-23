module

public import HodgeLean.Foundations.Program.MilneIntegration
public import HodgeLean.Foundations.Program.PrymContractionScalarInterfaces
public import HodgeLean.Foundations.Program.PrymContractionCycleSpanInterfaces
public import HodgeLean.Foundations.Program.CycleFoundationsPullback
public import HodgeLean.Foundations.AbelianQuotient.Defs

@[expose] public section

/-! # Milne invariants on actual geometric product retracts -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct CategoryTheory.MonObj
namespace HodgeLean.Foundations.Program

theorem g32c_baseChange_retract_span {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) (g : W →ₗ[ℚ] V) (P : Submodule ℚ V) (Q : Submodule ℚ W)
    (a : ℚ) (ha : a ≠ 0) (hgf : g ∘ₗ f = a • LinearMap.id)
    (hg : ∀ w ∈ Q, g w ∈ P) (x : ℂ ⊗[ℚ] V)
    (hx : f.baseChange ℂ x ∈ Q.baseChange ℂ) : x ∈ P.baseChange ℂ := by
  have hb := g32c_baseChange_map_mem g Q P hg _ hx
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hgf, LinearMap.baseChange_smul,
    LinearMap.baseChange_id, LinearMap.smul_apply, LinearMap.id_apply] at hb
  rw [← algebraMap_smul ℂ a] at hb
  exact (Submodule.smul_mem_iff (p := P.baseChange ℂ) (Rat.cast_ne_zero.mpr ha)).mp hb

end HodgeLean.Foundations.Program

namespace HodgeLean.Foundations
open Program Symplectic

/-- A class on an actual abelian retract is algebraic when its pullback is the cup image
of a Milne fixed vector on the same ambient power. The geometric retraction is retained.
Source: Milne (1999), Theorem 3.2 and Lemma 3.1; Fulton, §§8.1, 19.1;
`m3_milne_invariance`, `g32c_baseChange_retract_span`. -/
theorem milne_algebraic_on_retract (J Y : AbelianQuotient.Variety)
    (pol : HQ J.X 2)
    (hη : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf J.X) pol))
    (hpos : PolarizationPositive (finiteBetti_abelian J.X) (spec_bettiDeRhamIso_abelian J.X)
      (hodgeDecomposition_of_abelian J.X) (torusCohomology_cupProductOf J.X) hη)
    (r p : ℕ) (i : Y.X ⟶ g3_power J.X r) (q : g3_power J.X r ⟶ Y.X)
    [IsMonHom i] (N : ℕ) (hN : 0 < N) (hret : i ≫ q = 𝟙 Y.X ^ N)
    (x : ℂ ⊗[ℚ] HQ Y.X (2 * p))
    (v : ⋀[ℂ]^(2 * p) (Fin r → ℂ ⊗[ℚ] HQ J.X 1))
    (hv : ∀ u ∈ g32p_lefschetz J.X pol,
      exteriorPower.map (2 * p) (g32p_diag J.X u r) v = v)
    (hx : (homPullback q (2 * p)).baseChange ℂ x = g32p_powerClass J.X r (2 * p) v) :
    x ∈ (algebraicCycleClassSpan Y.X p).baseChange ℂ := by
  have hinv : g32p_powerClass J.X r (2 * p) v ∈ g32p_invariants J.X pol r (2 * p) := by
    refine Submodule.mem_map.mpr ⟨v, ?_, rfl⟩
    simp only [Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_apply]
    exact hv
  have halg := (m3_milne_invariance J.X pol hη hpos).invariant r p hinv
  rw [← hx] at halg
  have hcomp : homPullback i (2 * p) ∘ₗ homPullback q (2 * p) =
      ((N : ℚ) ^ (2 * p)) • LinearMap.id := by
    rw [← spec_homPullback_comp, hret, ← zpow_natCast, spec_homPullback_zpow_degree,
      spec_homPullback_id, Int.cast_natCast]
  refine g32c_baseChange_retract_span (homPullback q (2 * p)) (homPullback i (2 * p))
    (algebraicCycleClassSpan Y.X p) (algebraicCycleClassSpan (g3_power J.X r) p)
    ((N : ℚ) ^ (2 * p)) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')) hcomp ?_ x halg
  intro z hz
  have hz' : z ∈ cfd_cycleSpan (g3_power J.X r) p := by rwa [g32c_cycleSpan_eq]
  have hh := cfd_hom_pullback_span (g3_power J.X r) Y.X i p z hz'
  rwa [g32c_cycleSpan_eq] at hh

end HodgeLean.Foundations
