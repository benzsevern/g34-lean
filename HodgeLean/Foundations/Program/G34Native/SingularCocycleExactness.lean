module

public import HodgeLean.Foundations.Program.G34Native.SingularDualCohomology
public import HodgeLean.Foundations.Program.G34Native.SingularChainExt

@[expose] public section

/-! # Detecting exact integral one-cochains by cycle evaluation -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.G34Native

/-- A one-cochain vanishing on every one-cycle is a coboundary on a
path-connected space. The primitive uses paths from one specified base point.
Source: Hatcher, Algebraic Topology, §3.1, degree-one cohomology and path integrals. -/
theorem singular_cochain_exact_of_cycle_eval_zero
    {T : Type} [TopologicalSpace T] [PathConnectedSpace T]
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : ∀ z : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom,
      φ z.1 = 0) :
    ∃ η : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 0,
      φ = Simplicial.coboundary ℤ 0 η := by
  classical
  let b : T := Classical.choice inferInstance
  let r (p : T) : C(unitInterval, T) := (PathConnectedSpace.somePath b p).toContinuousMap
  let η : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 0 :=
    singularChainLift 0 fun q ↦
      φ (Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (r (TopCat.toSSetObj₀Equiv q))))
  have hb (p : T) :
      Simplicial.boundary ℤ 0 (Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (r p))) =
        Simplicial.chainOfSimplex ℤ (hg5_pointSimplex p) -
          Simplicial.chainOfSimplex ℤ (hg5_pointSimplex b) := by
    simpa [r] using hga_path_boundary (r p)
  have hηpoint (p : T) : η (Simplicial.chainOfSimplex ℤ (hg5_pointSimplex p)) =
      φ (Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (r p))) := by
    simp only [η, singularChainLift_simplex, hg5_pointSimplex, Equiv.apply_symm_apply]
  refine ⟨η, ?_⟩
  apply b6m_chainMap_ext _ 1 ℤ
  intro σ
  have hσ : Simplicial.boundary ℤ 0 (Simplicial.chainOfSimplex ℤ σ) =
      Simplicial.chainOfSimplex ℤ (hg5_pointSimplex (simplexPath σ 1)) -
        Simplicial.chainOfSimplex ℤ (hg5_pointSimplex (simplexPath σ 0)) := by
    calc
      _ = Simplicial.boundary ℤ 0
          (Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (simplexPath σ))) := by
        rw [b3Rest2_pathSimplex_simplexPath]
      _ = _ := hga_path_boundary (simplexPath σ)
  let zc := Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (r (simplexPath σ 0))) +
    Simplicial.chainOfSimplex ℤ σ -
    Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (r (simplexPath σ 1)))
  have hz : Simplicial.boundary ℤ 0 zc = 0 := by
    dsimp only [zc]
    rw [map_sub, map_add, hb, hb, hσ]
    abel
  let z : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom :=
    ⟨zc, by
      change ((SingularChainComplex ℤ (TopCat.of T)).d 1
        ((ComplexShape.down ℕ).next 1)).hom _ = 0
      rw [ChainComplex.next_nat_succ 0]
      exact hz⟩
  have he := hφ z
  change φ zc = 0 at he
  dsimp only [zc] at he
  rw [map_sub, map_add] at he
  change φ (Simplicial.chainOfSimplex ℤ σ) =
    η (Simplicial.boundary ℤ 0 (Simplicial.chainOfSimplex ℤ σ))
  rw [hσ, map_sub, hηpoint, hηpoint]
  omega

end HodgeLean.Foundations.Program.G34Native
