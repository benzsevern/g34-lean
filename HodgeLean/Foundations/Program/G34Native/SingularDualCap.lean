module

public import HodgeLean.Foundations.Program.G34Native.SingularDualChain
public import HodgeLean.Foundations.Program.G34Native.SingularDualLocalCorrection
public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cChains

@[expose] public section

/-! # Singular cap chains and their barycentric dual spokes -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular Convexity HodgeLean.Adapters
namespace HodgeLean.Foundations.Program.G34Native

variable {T : Type} [TopologicalSpace T]

/-- The barycentric spoke expression on every singular triangle, extended linearly.
Source: Hatcher, Algebraic Topology, §3.3, dual cells. -/
def singularDualChain
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1) :
    Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of T)) 2 →ₗ[ℤ]
      Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of T)) 1 :=
  singularChainLift 2 fun σ ↦
    hga_trianglePathChain
      (hga_dualSpoke ((TopCat.of T).toSSetObjEquiv _ σ))
      (fun k ↦ φ (Simplicial.chainOfSimplex ℤ
        ((TopCat.toSSet.obj (TopCat.of T)).δ k σ)))

/-- The midpoint-to-target correction, defined on all singular one-chains.
Source: Hatcher, Algebraic Topology, §§2.1, 3.3. -/
def singularEdgeTail
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1) :
    Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of T)) 1 →ₗ[ℤ]
      Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of T)) 1 :=
  singularChainLift 1 fun σ ↦ φ (Simplicial.chainOfSimplex ℤ σ) •
    Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (hga_edgeTail (simplexPath σ)))

/-- A cocycle's three values on any singular triangle satisfy the alternating
face relation. This fixes the middle-face sign in the dual-chain correction. -/
theorem singular_face_values_relation
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (σ : (TopCat.toSSet.obj (TopCat.of T)).obj
      (Opposite.op (SimplexCategory.mk 2))) :
    φ (Simplicial.chainOfSimplex ℤ ((TopCat.toSSet.obj (TopCat.of T)).δ 0 σ)) -
      φ (Simplicial.chainOfSimplex ℤ ((TopCat.toSSet.obj (TopCat.of T)).δ 1 σ)) +
      φ (Simplicial.chainOfSimplex ℤ ((TopCat.toSSet.obj (TopCat.of T)).δ 2 σ)) = 0 := by
  have h := LinearMap.congr_fun hφ (Simplicial.chainOfSimplex ℤ σ)
  change φ (Simplicial.boundary ℤ 1 (Simplicial.chainOfSimplex ℤ σ)) = 0 at h
  rw [Simplicial.boundary_chainOfSimplex] at h
  simpa [Fin.sum_univ_succ, sub_eq_add_neg, add_assoc] using h

/-- On a single singular triangle, cap minus dual spokes differs from a
boundary by the correction on its three boundary edges.
Source: Hatcher, Algebraic Topology, §3.3, cap and dual-cell comparison. -/
theorem singular_cap_dual_simplex
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (σ : (TopCat.toSSet.obj (TopCat.of T)).obj
      (Opposite.op (SimplexCategory.mk 2))) :
    ∃ v : Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of T)) 2,
      Simplicial.boundary ℤ 1 v =
        Simplicial.cap ℤ 1 1 φ (Simplicial.chainOfSimplex ℤ σ) -
          singularDualChain φ (Simplicial.chainOfSimplex ℤ σ) +
          singularEdgeTail φ (Simplicial.boundary ℤ 1 (Simplicial.chainOfSimplex ℤ σ)) := by
  let τ := (TopCat.of T).toSSetObjEquiv _ σ
  have hτ : b3Rest2_triSimplex τ = σ :=
    (TopCat.of T).toSSetObjEquiv _ |>.symm_apply_apply σ
  have hf (k : Fin 3) :
      b3Rest2_pathSimplex (hg5_face τ k) =
        (TopCat.toSSet.obj (TopCat.of T)).δ k σ := by
    rw [← hτ]
    exact (hg5_delta_face τ k).symm
  have hpath (k : Fin 3) :
      simplexPath ((TopCat.toSSet.obj (TopCat.of T)).δ k σ) = hg5_face τ k := by
    rw [← hf k, b3Rest2_simplexPath_pathSimplex]
  obtain ⟨u, hu⟩ := triangle_cap_correction_supported τ
    (fun k ↦ φ (Simplicial.chainOfSimplex ℤ
      ((TopCat.toSSet.obj (TopCat.of T)).δ k σ)))
    (singular_face_values_relation φ hφ σ)
  refine ⟨hg8_chainMap τ 2 u, ?_⟩
  rw [hu, Simplicial.cap_chainOfSimplex]
  have hfront : Simplicial.frontInclusion 1 1 = SimplexCategory.δ (2 : Fin 3) := by
    ext i
    fin_cases i <;> rfl
  have hback : Simplicial.backInclusion 1 1 = SimplexCategory.δ (0 : Fin 3) := by
    ext i
    fin_cases i <;> rfl
  simp only [singularDualChain, singularChainLift_simplex, Simplicial.frontFace,
    Simplicial.backFace, hfront, hback, hf]
  rw [Simplicial.boundary_chainOfSimplex]
  simp only [map_sum, map_smul, singularEdgeTail, singularChainLift_simplex]
  simp [Fin.sum_univ_succ, hga_trianglePathChain, hpath, sub_eq_add_neg, add_assoc]
  congr 1
  exact (int_smul_eq_zsmul (inferInstance : Module ℤ
    (Simplicial.ChainGroup ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)) _ _).symm

end HodgeLean.Foundations.Program.G34Native
