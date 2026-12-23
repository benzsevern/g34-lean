module

public import HodgeLean.Adapters.CupProductOf
public import HodgeLean.Adapters.TorusCohomology
public import HodgeLean.Blocks.Weil.RationalKernel
public import HodgeLean.Blocks.Weil.WeilClasses
public import HodgeLean.Foundations.Program.CycleFoundations
public import HodgeLean.Foundations.Program.CycleFoundationsFinite
public import HodgeLean.Foundations.Program.CyclotomicWeilDefs
public import HodgeLean.Foundations.Program.CyclotomicWeilLinear
public import HodgeLean.Foundations.Program.G32AssemblyInterfaces
public import HodgeLean.Foundations.Program.G32SupplierDefs
public import HodgeLean.Foundations.Program.PrymContractionDefsInterfaces
public import HodgeLean.Foundations.Program.PrymContractionTwoDefsInterfaces
public import HodgeLean.Foundations.Program.PrymRepTransportProofsInterfaces
public import HodgeLean.Foundations.Program.PrymWeilLineAssemblyProductProofInterfaces
public import HodgeLean.Papers.WeilIsogenyInterfaces
public import HodgeLean.RealDefs.Operations

@[expose] public section




noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000

open scoped TensorProduct CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Papers HodgeLean.Foundations
open HodgeLean.Foundations.Symplectic

namespace HodgeLean.Foundations.Program

theorem g32c_embedding_exists_aux (S : g32p_Supplier) (k : ℤˣ) :
    ∃ t : cyc_Field S.m →ₐ[ℚ] ℂ,
      t (g32p_zeta S) = g32p_root S.m ^ (k : ℤ) := by
  have hz : IsPrimitiveRoot (g32p_zeta S) S.m :=
    IsCyclotomicExtension.zeta_spec S.m ℚ (cyc_Field S.m)
  have hr : IsPrimitiveRoot (g32p_root S.m ^ (k : ℤ)) S.m := by
    have hr := Complex.isPrimitiveRoot_exp S.m (NeZero.ne S.m)
    change IsPrimitiveRoot (g32p_root S.m) S.m at hr
    rcases Int.isUnit_eq_one_or k.isUnit with hk | hk
    · simpa only [hk, zpow_one] using hr
    · simpa only [hk, zpow_neg_one] using hr.inv
  let E := hz.embeddingsEquivPrimitiveRoots ℂ (Polynomial.cyclotomic.irreducible_rat (NeZero.pos S.m))
  let z : primitiveRoots S.m ℂ := ⟨_, (mem_primitiveRoots (NeZero.pos S.m)).mpr hr⟩
  refine ⟨E.symm z, ?_⟩
  exact congrArg Subtype.val (E.apply_symm_apply z)

theorem g32c_coLine_ne_bot_aux {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] {m h : ℕ} [NeZero m]
    (e : V ≃ₗ[ℚ] (Fin h → cyc_Field m)) (t : cyc_Field m →ₐ[ℚ] ℂ) :
    g32c_coLine e t (h * (m.totient - 1)) ≠ ⊥ := by
  have hr := HodgeBlocks.finrank_range_exteriorPower_map_subtype_of_finrank
    ℂ (ℂ ⊗[ℚ] V) (⨆ (s) (_ : s ≠ t), cyc_eigenspace e s)
    (h * (m.totient - 1)) (g32rep_finrank_coSum e t)
  intro hz
  change Module.finrank ℂ ↥(g32c_coLine e t (h * (m.totient - 1))) = 1 at hr
  rw [hz, finrank_bot] at hr
  omega

theorem g32c_degree_count_aux (A : g32t_Sixfold) (X : g32p_Cover A) {r : ℕ}
    (S : Fin r → g32p_Supplier) (hS : ∀ j, g32p_Admissible X.aut (S j)) :
    TopologicalSpace.dim (g32c_B X S hS).left =
      (∑ j, (X.part (S j) (hS j)).k * (S j).m.totient : ℕ) := by
  letI := (torusCohomology_cupProductOf (g32c_B X S hS)).finite
  letI (j : Fin r) := (torusCohomology_cupProductOf (g32c_parts X S hS j)).finite
  obtain ⟨hπ⟩ := cfd_product_limit r (g32c_parts X S hS)
  have hb := cfd_kunneth_one r (g32c_parts X S hS) (g32c_B X S hS)
    (cfd_proj r (g32c_parts X S hS)) hπ
  have he := (LinearEquiv.ofBijective _ hb).finrank_eq
  rw [Module.finrank_pi_fintype,
    (torusCohomology_cupProductOf (g32c_B X S hS)).finrank_eq] at he
  have hf (j : Fin r) : Module.finrank ℚ (HQ (g32c_parts X S hS j) 1) =
      2 * ((X.part (S j) (hS j)).k * (S j).m.totient) := by
    rw [(X.part (S j) (hS j)).act.cyc_coordinates.finrank_eq,
      Module.finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      cyc_finrank_field]
    exact Nat.mul_assoc _ _ _
  simp_rw [hf] at he
  rw [← Finset.mul_sum] at he
  exact_mod_cast Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) he.symm


theorem g32c_schoen_product_span_aux (A : g32t_Sixfold) (X : g32p_Cover A) {r : ℕ}
    (S : Fin r → g32p_Supplier) (hS : ∀ j, g32p_Admissible X.aut (S j))
    (y : ∀ j, ⋀[ℚ]^(2 * (X.part (S j) (hS j)).k) (HQ (g32c_parts X S hS j) 1))
    (hy : ∀ j, (cupProductOf (g32c_parts X S hS j)).cupWedgeMap _ (y j) ∈
      algebraicCycleClassSpan (g32c_parts X S hS j) (X.part (S j) (hS j)).k)
    (p : ℕ) (hp : 2 * p = ∑ j, 2 * (X.part (S j) (hS j)).k) :
    g32c_classB X S hS (2 * p) (g32c_prodAbs fun j =>
      (HodgeBlocks.complexifyWedge _ (y j) :
        ExteriorAlgebra ℂ (ℂ ⊗[ℚ] HQ (g32c_parts X S hS j) 1))) ∈
      (algebraicCycleClassSpan (g32c_B X S hS) p).baseChange ℂ := by
  exact g32c_schoen_product_span_main A X S hS y hy p hp

end HodgeLean.Foundations.Program
