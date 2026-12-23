module

public import HodgeLean.Foundations.Program.G34Native.QuotientCurveGenus
public import HodgeLean.Papers.G34.MarkedSignedOccurrenceDegreesDefs
public import HodgeLean.Papers.G34.MarkedSupplierBranchEnumeration
public import HodgeLean.Papers.G34.MarkedLocalCount
public import HodgeLean.Papers.G34.PairedRamificationParity
public import HodgeLean.Papers.SkeletonG34FiniteDefs

@[expose] public section

/-! # Genus of `C/H'` at the marked supplier charts: proofs

Bodies of the statements in `MarkedSupplierQuotientGenus.lean`. -/

noncomputable section

open HodgeLean.Foundations HodgeLean.Foundations.Program HodgeLean.Papers
open scoped BigOperators Manifold ContDiff

namespace HodgeLean.Papers.G34
open HodgeLean.Foundations.Program.G34Native
open MarkedSupplierProjectors

theorem quotient_genus_eq_skelg34_genus_aux {G : Type} [Group G] [Finite G] {n : ℕ}
    (D : GaloisCurveCover G n) (hn : 2 ≤ n) (H : Subgroup G)
    [ChartedSpace ℂ (rsq_Quot H D.C)] [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot H D.C)]
    (hπ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_proj H D.C)) :
    Module.finrank ℂ (b3_HolForm ℂ (rsq_Quot H D.C)) = skelg34_genus H (List.ofFn D.root) := by
  have e := rsq_quotient_genus_eq D H hπ
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  unfold skelg34_genus
  simp only [List.length_ofFn, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Nat.cast_sum] at e
  have hk : k + 2 - 2 = k := by omega
  rw [hk]
  generalize (∑ j : Fin (k + 2), Nat.card (Quotient (MulAction.orbitRel
    (Subgroup.zpowers (D.root j)) (G ⧸ H)))) = S at e ⊢
  generalize Nat.card (G ⧸ H) = I at e ⊢
  generalize Module.finrank ℂ (b3_HolForm ℂ (rsq_Quot H D.C)) = q at e ⊢
  have e3 : (2 * q : ℤ) + S = 2 + ((k * I : ℕ) : ℤ) := by
    push_cast at e ⊢
    linear_combination e
  generalize k * I = P at e3 ⊢
  omega

theorem markedSupplier_quotient_genus_aux (s : PrintedCoverIndex) (b : support)
    [ChartedSpace ℂ (rsq_Quot (OrderedSupplierRank.chart b).H
      (markedPrintedGeometricPrymFamily.cover s).C)]
    [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot (OrderedSupplierRank.chart b).H
      (markedPrintedGeometricPrymFamily.cover s).C)]
    (hπ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (rsq_proj (OrderedSupplierRank.chart b).H (markedPrintedGeometricPrymFamily.cover s).C)) :
    Module.finrank ℂ (b3_HolForm ℂ (rsq_Quot (OrderedSupplierRank.chart b).H
      (markedPrintedGeometricPrymFamily.cover s).C)) = OrderedSupplierRank.genus s b := by
  exact quotient_genus_eq_skelg34_genus_aux (markedPrintedGeometricPrymFamily.cover s) (by norm_num)
    (OrderedSupplierRank.chart b).H hπ

theorem marked_coset_riemannHurwitz_aux (s : PrintedCoverIndex) (b : support) :
    OrderedSupplierRank.slots s b - OrderedSupplierRank.cosetOrbits s b =
      2 * OrderedSupplierRank.idx b + 2 * OrderedSupplierRank.genus s b - 2 := by
  obtain ⟨cs, hm, hπ⟩ := QuotientCurveGenusProofs.exists_quotient_structure
    (markedPrintedGeometricPrymFamily.cover s) (OrderedSupplierRank.chart b).H
  letI := cs
  have e := rsq_quotient_genus_eq (markedPrintedGeometricPrymFamily.cover s)
    (OrderedSupplierRank.chart b).H hπ
  rw [markedSupplier_quotient_genus_aux s b hπ] at e
  unfold OrderedSupplierRank.slots OrderedSupplierRank.cosetOrbits OrderedSupplierRank.idx
    OrderedSupplierRank.roots
  simp only [List.length_ofFn, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at e
  push_cast at e ⊢
  linear_combination -1 * e

theorem markedSupplierGenusCount_holds_aux (s : PrintedCoverIndex) (b : support) {h : ℕ}
    (R : SupplierCyclicChartTower (markedPrintedGeometricPrymFamily.cover s)
      (OrderedSupplierRank.chart b) h) :
    letI := R.chartZ
    letI := R.manifoldZ
    2 * (rank s b / 2) + 2 = 2 * Module.finrank ℂ (b3_HolForm ℂ
      (rsq_Quot (OrderedSupplierRank.chart b).H (markedPrintedGeometricPrymFamily.cover s).C)) +
      (supplier_chart_exponents (OrderedSupplierRank.chart b)).length := by
  letI := R.chartZ
  letI := R.manifoldZ
  have e := rsq_quotient_genus_eq (markedPrintedGeometricPrymFamily.cover s)
    (OrderedSupplierRank.chart b).H R.proj_holomorphic
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at e
  have hL : (rank s b : ℤ) + 2 * (Nat.card (PrintedReflectionGroup ⧸ (OrderedSupplierRank.chart b).H) : ℤ) =
      ((20 : ℕ) : ℤ) * (Nat.card (PrintedReflectionGroup ⧸ (OrderedSupplierRank.chart b).H) : ℤ) -
        ∑ j : Fin 20, (Nat.card (Quotient (MulAction.orbitRel
          (Subgroup.zpowers ((markedPrintedGeometricPrymFamily.cover s).root j))
          (PrintedReflectionGroup ⧸ (OrderedSupplierRank.chart b).H))) : ℤ) +
        (OrderedSupplierRank.exponents s b).length := by
    have h := marked_hLocal s b
    simp only [List.length_ofFn, List.map_ofFn, List.sum_ofFn, Function.comp_apply] at h
    exact h
  have hpar := marked_retained_rank_mod_two s b
  rw [← markedSupplier_exponents_eq_chart s b]
  push_cast at e hL
  omega

end HodgeLean.Papers.G34
