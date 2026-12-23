module

public import HodgeLean.Foundations.Program.G34Native.SingularCocycleLocalization

@[expose] public section

/-! # Integral primitives on convex chart regions -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.G34Native

/-- Every integral one-cocycle has a primitive on a convex chart region.
The primitive is evaluated on the actual chart segments from the specified
centre, with no division of integral cochain coefficients.
Source: Hatcher, Algebraic Topology, §§2.1, 3.1, the cone homotopy. -/
theorem singular_cocycle_chart_primitive
    {T : Type} [TopologicalSpace T]
    (e : OpenPartialHomeomorph T ℂ) (U : Set ℂ)
    (hU : Convex ℝ U) (hUt : U ⊆ e.target) (u : ℂ) (hu : u ∈ U)
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0) :
    ∃ η : Simplicial.Cochain ℤ
        (TopCat.toSSet.obj (TopCat.of ↥(e.source ∩ e ⁻¹' U))) 0,
      φ.comp (hg8_chainMap ⟨Subtype.val, continuous_subtype_val⟩ 1) =
        Simplicial.coboundary ℤ 0 η := by
  let A := e.source ∩ e ⁻¹' U
  let ι : C(A, T) := ⟨Subtype.val, continuous_subtype_val⟩
  let η : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of A)) 0 :=
    singularChainLift 0 fun q ↦ b3Rest2_P φ
      (b3Rest2_seg e hU hUt hu ((TopCat.toSSetObj₀Equiv q).property.2))
  refine ⟨η, ?_⟩
  apply b6m_chainMap_ext _ 1 ℤ
  intro σ
  let g : C(unitInterval, T) := ι.comp (simplexPath σ)
  have hcone := b3Rest2_cone e hU hUt ⟨φ, hφ⟩ hu g
    (fun t ↦ (simplexPath σ t).property.1)
    (fun t ↦ (simplexPath σ t).property.2)
  have hm : hg8_chainMap ι 1 (Simplicial.chainOfSimplex ℤ σ) =
      Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex g) := by
    calc
      _ = hg8_chainMap ι 1
          (Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (simplexPath σ))) := by
        rw [b3Rest2_pathSimplex_simplexPath]
      _ = _ := hga_pathChain_map ι (simplexPath σ)
  change φ (hg8_chainMap ι 1 (Simplicial.chainOfSimplex ℤ σ)) =
    η (Simplicial.boundary ℤ 0 (Simplicial.chainOfSimplex ℤ σ))
  have hb : Simplicial.boundary ℤ 0 (Simplicial.chainOfSimplex ℤ σ) =
      Simplicial.chainOfSimplex ℤ (hg5_pointSimplex (simplexPath σ 1)) -
        Simplicial.chainOfSimplex ℤ (hg5_pointSimplex (simplexPath σ 0)) := by
    calc
      _ = Simplicial.boundary ℤ 0
          (Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (simplexPath σ))) := by
        rw [b3Rest2_pathSimplex_simplexPath]
      _ = _ := hga_path_boundary (simplexPath σ)
  have hηpoint (p : A) : η (Simplicial.chainOfSimplex ℤ (hg5_pointSimplex p)) =
      b3Rest2_P φ (b3Rest2_seg e hU hUt hu p.property.2) := by
    simp only [η, singularChainLift_simplex, hg5_pointSimplex, Equiv.apply_symm_apply]
  rw [hm, hb, map_sub, hηpoint, hηpoint]
  exact hcone

end HodgeLean.Foundations.Program.G34Native
