module

public import HodgeLean.Foundations.Program.G34Native.SupplierBranchEnumeration
public import HodgeLean.Papers.G34.MarkedSignedOccurrenceDegreesDefs

@[expose] public section

/-! # Branch enumeration of the marked supplier charts at every cover (Schoen adaptation G2)

Unit G2.
* `markedSupplier_exponents_eq_chart s b`: the exponent list of the chart `b` computed on `cover s`
  equals the chart's list, which is computed from the base cover's roots. Every root of every cover
  of a `GeometricPrymFamily` is conjugate to the base root `s₁`, so the two class lists agree entry
  by entry.
* `markedSupplierBranchEnumeration s b`: residual branch generators of `C/ker χ → C/H'` on
  `cover s`, enumerated by `supplier_chart_exponents (chart b)`, with every exponent `m/2`.
  These are the `y`, `rot`, `branch_injective`, `rotation`, `branch` data of
  `SupplierCyclicChartTower (cover s) (chart b) h` (consumer: unit G3).

G32 source: `s0_branch_enumeration` (g32-lean v1.0.1, snapshot 9963f3d,
`HodgeLean/Foundations/Program/SchoenSelectedGeometryBranchEnumeration.lean:19`), generalized in
`HodgeLean.Foundations.Program.G34Native.SupplierBranchEnumeration`.
-/

noncomputable section
set_option maxHeartbeats 400000
open Manifold HodgeLean.Papers HodgeLean.Foundations.Program
open scoped ContDiff

namespace HodgeLean.Papers.G34
open HodgeLean.Foundations.Program.G34Native
open MarkedSupplierProjectors

namespace MarkedSupplierBranchEnumeration

/-- The first base root `s₁` of a geometric Prym family is the printed reflection `s₁`.
Source: G34 v1.5, Section 9 and Appendix A (the tuple `𝐠 = (s₁, s₁, …, s₁₀, s₁₀)`);
`GeometricPrymFamily.base_tuple`. -/
theorem base_root_zero {G : Type} [Group G] [Fintype G]
    {matrix : G →* Matrix (Fin 6) (Fin 6) ℂ} (D : GeometricPrymFamily G matrix) :
    matrix ((D.cover D.base).root 0) = g34h_refl skelg34_omega 0 := by
  have h := congrFun D.base_tuple 0
  rw [h]
  rfl

/-- Every root of every cover of a geometric Prym family is conjugate to the first base root.
Source: G34 v1.5, Section 9 ("its reflections have order two and form one conjugacy class";
"the Nielsen class of twenty reflections"); `g34h_Nielsen`, `GeometricPrymFamily.nielsen`. -/
theorem root_isConj_base {G : Type} [Group G] [Fintype G]
    {matrix : G →* Matrix (Fin 6) (Fin 6) ℂ} (D : GeometricPrymFamily G matrix)
    (s : D.S) (i : Fin 20) :
    IsConj ((D.cover D.base).root 0) ((D.cover s).root i) := by
  obtain ⟨h, hh, h', hh', hmul, heq⟩ := (D.nielsen s).1 i
  have hr : h ∈ Set.range matrix := by rw [D.matrix_range]; exact hh
  have hr' : h' ∈ Set.range matrix := by rw [D.matrix_range]; exact hh'
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨a', rfl⟩ := hr'
  have ha : a * a' = 1 := D.matrix_injective (by rw [map_mul, map_one, hmul])
  have ha' : a' = a⁻¹ := eq_inv_of_mul_eq_one_right ha
  subst ha'
  have hc : g34h_classRep skelg34_omega i = matrix ((D.cover D.base).root 0) :=
    (base_root_zero D).symm
  rw [hc, ← map_mul, ← map_mul] at heq
  exact isConj_iff.mpr ⟨a, (D.matrix_injective heq).symm⟩

/-- Every root of every cover of a geometric Prym family is an involution.
Source: G34 v1.5, Section 9 ("its reflections have order two"); `g34h_refl_sq`. -/
theorem root_mul_self {G : Type} [Group G] [Fintype G]
    {matrix : G →* Matrix (Fin 6) (Fin 6) ℂ} (D : GeometricPrymFamily G matrix)
    (s : D.S) (i : Fin 20) :
    (D.cover s).root i * (D.cover s).root i = 1 := by
  have h0 : (D.cover D.base).root 0 * (D.cover D.base).root 0 = 1 := by
    apply D.matrix_injective
    rw [map_mul, base_root_zero, map_one, g34h_refl_sq _ g34h_omega_sq_add]
  obtain ⟨c, hc⟩ := isConj_iff.mp (root_isConj_base D s i)
  rw [← hc]
  calc c * (D.cover D.base).root 0 * c⁻¹ * (c * (D.cover D.base).root 0 * c⁻¹)
      = c * ((D.cover D.base).root 0 * (D.cover D.base).root 0) * c⁻¹ := by group
    _ = 1 := by rw [h0, mul_one, mul_inv_cancel]

/-- Entrywise related functions give `List.Forall₂`-related `List.ofFn` lists.
Source: Mathlib `List.ofFn_succ`, `List.Forall₂.cons`. -/
theorem forall₂_ofFn {α β : Type*} (R : α → β → Prop) :
    ∀ {n : ℕ} (f : Fin n → α) (g : Fin n → β), (∀ i, R (f i) (g i)) →
      List.Forall₂ R (List.ofFn f) (List.ofFn g)
  | 0, _, _, _ => by simp
  | n + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (forall₂_ofFn R _ _ fun i ↦ h i.succ)

end MarkedSupplierBranchEnumeration

/-- **Agreement of the exponent lists.** The exponent list of the marked chart `b`
computed on the roots of `cover s` equals the chart's list, which `OrderedSupplierRank.chart`
computes from the base cover's roots.
Source: G34 v1.5, Lemma 4.2 (`lem:classdatum`) and Section 9 (the twenty roots form one
conjugacy class of reflections); `HodgeLean.SupplierClassData.exponents_invariant`. -/
theorem markedSupplier_exponents_eq_chart (s : PrintedCoverIndex) (b : support) :
    OrderedSupplierRank.exponents s b =
      supplier_chart_exponents (OrderedSupplierRank.chart b) := by
  apply supplierChart_exponents_eq_of_isConj
  show List.Forall₂ IsConj (List.ofFn _) (List.ofFn _)
  apply MarkedSupplierBranchEnumeration.forall₂_ofFn
  intro i
  exact (MarkedSupplierBranchEnumeration.root_isConj_base markedPrintedGeometricPrymFamily
    s i).symm.trans (MarkedSupplierBranchEnumeration.root_isConj_base
      markedPrintedGeometricPrymFamily printedCoverBase i)

/-- Every exponent of every marked chart is `m/2`.
Source: G34 v1.5, §4.1, paragraph after the proof of Lemma 4.3 ("every local monodromy is an
involution, so every branch point of every supplier cover has exponent `m/2`"). -/
theorem markedSupplier_exponent_two_mul (b : support) :
    ∀ a ∈ supplier_chart_exponents (OrderedSupplierRank.chart b),
      2 * a = (OrderedSupplierRank.chart b).m := by
  apply papersExpsList_two_mul_of_sq
  intro g hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  exact MarkedSupplierBranchEnumeration.root_mul_self markedPrintedGeometricPrymFamily _ i

/-- **Schoen adaptation G2.** Residual branch generators of the marked chart `b` on `C/ker χ → C/H'`
for `C = cover s`, enumerated by the chart's exponent list, with every exponent `m/2`. These are the
branch fields of `SupplierCyclicChartTower (cover s) (chart b) h`. Source: G34 v1.5, §4.1 and Lemma
4.3 (Schoen's branch data of `C/ker χ → C/H'`, with exponents `m/2`); Schoen (1988), §1 (citation
not checked against the text); general form of G32's `s0_branch_enumeration` (g32-lean v1.0.1,
`SchoenSelectedGeometryBranchEnumeration.lean:19`). -/
theorem markedSupplierBranchEnumeration (s : PrintedCoverIndex) (b : support)
    [ChartedSpace ℂ (rsq_Quot (OrderedSupplierRank.chart b).χ.ker
      (markedPrintedGeometricPrymFamily.cover s).C)]
    [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot (OrderedSupplierRank.chart b).χ.ker
      (markedPrintedGeometricPrymFamily.cover s).C)]
    (hq : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_proj (OrderedSupplierRank.chart b).χ.ker
      (markedPrintedGeometricPrymFamily.cover s).C))
    (hA : ∀ a : (OrderedSupplierRank.chart b).H ⧸ (OrderedSupplierRank.chart b).χ.ker,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : rsq_Quot (OrderedSupplierRank.chart b).χ.ker
        (markedPrintedGeometricPrymFamily.cover s).C ↦ a • z)) :
    ∃ (y : Fin (supplier_chart_exponents (OrderedSupplierRank.chart b)).length →
        rsq_Quot (OrderedSupplierRank.chart b).χ.ker (markedPrintedGeometricPrymFamily.cover s).C)
      (rot : Fin (supplier_chart_exponents (OrderedSupplierRank.chart b)).length →
        (OrderedSupplierRank.chart b).H ⧸ (OrderedSupplierRank.chart b).χ.ker),
      Function.Injective (fun i ↦ rsq_coarsen (OrderedSupplierRank.chart b).χ.ker (y i)) ∧
      (∀ i, b4_IsRotGen ℂ (y i) (rot i) ∧
        QuotientGroup.quotientKerEquivOfSurjective (OrderedSupplierRank.chart b).χ
            (OrderedSupplierRank.chart b).surjective (rot i) =
          Multiplicative.ofAdd ((supplier_chart_exponents (OrderedSupplierRank.chart b))[i] :
            ZMod (OrderedSupplierRank.chart b).m)) ∧
      (∀ z, MulAction.stabilizer
          ((OrderedSupplierRank.chart b).H ⧸ (OrderedSupplierRank.chart b).χ.ker) z ≠ ⊥ ↔
        ∃ i, rsq_coarsen (OrderedSupplierRank.chart b).χ.ker z =
          rsq_coarsen (OrderedSupplierRank.chart b).χ.ker (y i)) ∧
      (∀ i : Fin (supplier_chart_exponents (OrderedSupplierRank.chart b)).length,
        2 * (supplier_chart_exponents (OrderedSupplierRank.chart b))[i] =
          (OrderedSupplierRank.chart b).m) := by
  obtain ⟨y, rot, hinj, hrot, hbranch⟩ :=
    supplierChart_branch_enumeration_of_eq (markedPrintedGeometricPrymFamily.cover s)
      (OrderedSupplierRank.chart b) hq hA _ (markedSupplier_exponents_eq_chart s b)
  exact ⟨y, rot, hinj, hrot, hbranch, fun i ↦
    markedSupplier_exponent_two_mul b _
    ((supplier_chart_exponents (OrderedSupplierRank.chart b)).getElem_mem i.isLt)⟩

end HodgeLean.Papers.G34
