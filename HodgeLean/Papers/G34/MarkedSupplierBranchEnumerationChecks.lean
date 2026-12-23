module

public import HodgeLean.Papers.G34.MarkedSupplierBranchEnumeration
public import HodgeLean.Papers.PapersSupplyExponentTop

@[expose] public section

/-! # Checks for the Schoen adaptation unit G2

* `markedSupplierBranch_tower_fields`: contract check. It applies
  `markedSupplierBranchEnumeration` where unit G3 will: given the curve-model data `eY`, `eZ`,
  `p₀` and the square `p_square` of `SupplierCyclicChartTower (cover s) (chart b) h`, it produces
  the tower's `branch_injective`, `rotation` and `branch` fields;
  `markedSupplier_pair_sum` gives its `pair_sum` field for every pairing `σ`.
* `cyclic_top_exponents`: concrete evaluation of the exponent list of a cyclic supplier.
* `involution_exponent_four`: concrete instance. The order-two element of `ℤ/4` has exponent
  list `[2]`, and `2 * 2 = 4`.
* `order_three_exponent_falsifier`: falsifier. For an element of order three in `ℤ/3` the
  exponent list is `[1]`, so `2 * a = m` fails; the involution hypothesis of
  `papersExpsList_two_mul_of_sq` cannot be dropped.
-/

noncomputable section
set_option maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint HodgeLean.Adapters
open Manifold HodgeLean.Papers HodgeLean.Foundations.Program
open scoped ContDiff

namespace HodgeLean.Papers.G34
open HodgeLean.Foundations.Program.G34Native
open MarkedSupplierProjectors

namespace MarkedSupplierBranchEnumerationChecks

/-- First index `2i` of the `i`-th pair in `Fin (2r)`, as in the field `pair_sum` of
`SupplierCyclicChartTower`.
Source: `SupplierCyclicChartTower.pair_sum`. -/
def pairFst {r : ℕ} (i : Fin r) : Fin (2 * r) := ⟨2 * i.val, by omega⟩

/-- Second index `2i + 1` of the `i`-th pair in `Fin (2r)`, as in the field `pair_sum` of
`SupplierCyclicChartTower`.
Source: `SupplierCyclicChartTower.pair_sum`. -/
def pairSnd {r : ℕ} (i : Fin r) : Fin (2 * r) := ⟨2 * i.val + 1, by omega⟩

example : (pairFst (1 : Fin 2)).val = 2 := rfl

example : (pairSnd (1 : Fin 2)).val = 3 := rfl

/-- Contract check for unit G3: the branch fields of
`SupplierCyclicChartTower (cover s) (chart b) h` from `markedSupplierBranchEnumeration` and the
tower's curve-model square `p_square`.
Source: G34 v1.5, §4.1 and Lemma 4.3; fields `branch_injective`, `rotation`, `branch`,
`pair_sum` of `SupplierCyclicChartTower`. -/
theorem markedSupplierBranch_tower_fields (s : PrintedCoverIndex) (b : support)
    [ChartedSpace ℂ (rsq_Quot (OrderedSupplierRank.chart b).χ.ker
      (markedPrintedGeometricPrymFamily.cover s).C)]
    [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot (OrderedSupplierRank.chart b).χ.ker
      (markedPrintedGeometricPrymFamily.cover s).C)]
    (hq : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_proj (OrderedSupplierRank.chart b).χ.ker
      (markedPrintedGeometricPrymFamily.cover s).C))
    (hA : ∀ a : (OrderedSupplierRank.chart b).H ⧸ (OrderedSupplierRank.chart b).χ.ker,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : rsq_Quot (OrderedSupplierRank.chart b).χ.ker
        (markedPrintedGeometricPrymFamily.cover s).C ↦ a • z))
    (Y Z : Over (Spec ↧ℂ))
    (eY : rsq_Quot (OrderedSupplierRank.chart b).χ.ker
      (markedPrintedGeometricPrymFamily.cover s).C ≃ₜ ComplexPoint Y)
    (eZ : rsq_Quot (OrderedSupplierRank.chart b).H
      (markedPrintedGeometricPrymFamily.cover s).C ≃ₜ ComplexPoint Z)
    (p₀ : Y ⟶ Z)
    (p_square : ∀ y, Point.map p₀ (eY y) =
      eZ (rsq_coarsen (OrderedSupplierRank.chart b).χ.ker y)) :
    ∃ (y : Fin (supplier_chart_exponents (OrderedSupplierRank.chart b)).length →
        rsq_Quot (OrderedSupplierRank.chart b).χ.ker (markedPrintedGeometricPrymFamily.cover s).C)
      (rot : Fin (supplier_chart_exponents (OrderedSupplierRank.chart b)).length →
        (OrderedSupplierRank.chart b).H ⧸ (OrderedSupplierRank.chart b).χ.ker),
      Function.Injective (fun i ↦ Point.map p₀ (eY (y i))) ∧
      (∀ i, b4_IsRotGen ℂ (y i) (rot i) ∧
        QuotientGroup.quotientKerEquivOfSurjective (OrderedSupplierRank.chart b).χ
            (OrderedSupplierRank.chart b).surjective (rot i) =
          Multiplicative.ofAdd ((supplier_chart_exponents (OrderedSupplierRank.chart b))[i] :
            ZMod (OrderedSupplierRank.chart b).m)) ∧
      (∀ z, MulAction.stabilizer
          ((OrderedSupplierRank.chart b).H ⧸ (OrderedSupplierRank.chart b).χ.ker) z ≠ ⊥ ↔
        ∃ i, Point.map p₀ (eY z) = Point.map p₀ (eY (y i))) := by
  obtain ⟨y, rot, hinj, hrot, hbr, -⟩ := markedSupplierBranchEnumeration s b hq hA
  refine ⟨y, rot, ?_, hrot, ?_⟩
  · intro i j hij
    have hij' : Point.map p₀ (eY (y i)) = Point.map p₀ (eY (y j)) := hij
    exact hinj (eZ.injective ((p_square (y i)).symm.trans (hij'.trans (p_square (y j)))))
  · intro z
    refine (hbr z).trans ⟨fun ⟨i, h⟩ ↦ ⟨i, ?_⟩, fun ⟨i, h⟩ ↦ ⟨i, ?_⟩⟩
    · exact (p_square z).trans ((congrArg eZ h).trans (p_square (y i)).symm)
    · exact eZ.injective ((p_square z).symm.trans (h.trans (p_square (y i))))

/-- Any pairing of a list whose entries are all `m/2` has pair sums `m`.
Source: G34 v1.5, Lemma 4.3 (pairing `α_{2i} = -α_{2i-1}`); field `pair_sum` of
`SupplierCyclicChartTower`. -/
theorem pair_sum_of_two_mul {m : ℕ} (L : List ℕ) (hL : ∀ a ∈ L, 2 * a = m) (r : ℕ)
    (σ : Fin (2 * r) ≃ Fin L.length) (i : Fin r) :
    L[σ (pairFst i)] + L[σ (pairSnd i)] = m := by
  have h1 := hL _ (L.getElem_mem (σ (pairFst i)).isLt)
  have h3 := hL _ (L.getElem_mem (σ (pairSnd i)).isLt)
  simp only [Fin.getElem_fin] at h1 h3 ⊢
  omega

/-- Contract check for unit G3: the field `pair_sum` of
`SupplierCyclicChartTower (cover s) (chart b) h` holds for every pairing `σ`.
Source: G34 v1.5, §4.1 and Lemma 4.3 (every exponent `m/2`, so `m/2 + m/2 = m`). -/
theorem markedSupplier_pair_sum (b : support) (r : ℕ)
    (σ : Fin (2 * r) ≃ Fin (supplier_chart_exponents (OrderedSupplierRank.chart b)).length)
    (i : Fin r) :
    (supplier_chart_exponents (OrderedSupplierRank.chart b))[σ (pairFst i)] +
      (supplier_chart_exponents (OrderedSupplierRank.chart b))[σ (pairSnd i)] =
        (OrderedSupplierRank.chart b).m :=
  pair_sum_of_two_mul _ (markedSupplier_exponent_two_mul b) r σ i

/-- Exponent list of a cyclic supplier `H = ⊤`, `χ` the identity, at one nonzero element.
Source: definitions `papersExpsList`, `papersExpsTuple`; `papersExps_top`. -/
theorem cyclic_top_exponents (n : ℕ) [NeZero n] (g : Multiplicative (ZMod n))
    (hg : Multiplicative.toAdd g ≠ 0) :
    papersExpsList (⊤ : Subgroup (Multiplicative (ZMod n)))
        (Subgroup.topEquiv : (⊤ : Subgroup (Multiplicative (ZMod n))) ≃* _).toMonoidHom [g] =
      [(Multiplicative.toAdd g).val] := by
  simp only [papersExpsList, papersExpsTuple, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, papersExps_top]
  have hg' : Multiplicative.toAdd
      ((Subgroup.topEquiv : (⊤ : Subgroup (Multiplicative (ZMod n))) ≃* _).toMonoidHom
        ⟨g, Subgroup.mem_top g⟩) ≠ 0 := hg
  rw [Multiset.filter_singleton, ite_eq_left hg', Multiset.map_singleton]
  exact Multiset.toList_singleton _

/-- Concrete instance: the order-two element of `ℤ/4` has exponent list `[2]`, which is `m/2`.
Source: G34 v1.5, §4.1, paragraph after the proof of Lemma 4.3 (exponent `m/2` for an
involution). -/
theorem involution_exponent_four :
    papersExpsList (⊤ : Subgroup (Multiplicative (ZMod 4)))
        (Subgroup.topEquiv : (⊤ : Subgroup (Multiplicative (ZMod 4))) ≃* _).toMonoidHom
        [Multiplicative.ofAdd (2 : ZMod 4)] = [2] ∧ 2 * 2 = 4 := by
  refine ⟨?_, rfl⟩
  rw [cyclic_top_exponents 4 _ (by decide)]
  rfl

/-- Falsifier: an element of order three has exponent `1` in `ℤ/3`, and `2 * 1 ≠ 3`, so the
`m/2` conclusion fails without the involution hypothesis.
Source: definitions `papersExpsList`, `papersExps`; `papersExps_top`. -/
theorem order_three_exponent_falsifier :
    ¬ ∀ a ∈ papersExpsList (⊤ : Subgroup (Multiplicative (ZMod 3)))
        (Subgroup.topEquiv : (⊤ : Subgroup (Multiplicative (ZMod 3))) ≃* _).toMonoidHom
        [Multiplicative.ofAdd (1 : ZMod 3)], 2 * a = 3 := by
  rw [cyclic_top_exponents 3 _ (by decide)]
  intro h
  have h1 := h _ List.mem_cons_self
  revert h1
  decide

/-- Joint satisfiability of the analytic binders of `markedSupplierBranchEnumeration`: the quotient
`C/ker χ` of `cover s` carries a charted complex manifold structure for which the projection `hq`
and the residual action `hA` are holomorphic. Source: `supplierChart_branch_binders_exist`
(`rsq_exists_manifold`, `rsq_contMDiff_of_comp`; Miranda, *Algebraic Curves and Riemann Surfaces*,
Ch. III, Theorem 3.4, citation not checked against the text). -/
theorem markedSupplierBranch_binders_satisfiable (s : PrintedCoverIndex) (b : support) :
    ∃ cs : ChartedSpace ℂ (rsq_Quot (OrderedSupplierRank.chart b).χ.ker
        (markedPrintedGeometricPrymFamily.cover s).C), letI := cs
      IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot (OrderedSupplierRank.chart b).χ.ker
        (markedPrintedGeometricPrymFamily.cover s).C) ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_proj (OrderedSupplierRank.chart b).χ.ker
        (markedPrintedGeometricPrymFamily.cover s).C) ∧
      ∀ a : (OrderedSupplierRank.chart b).H ⧸ (OrderedSupplierRank.chart b).χ.ker,
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : rsq_Quot (OrderedSupplierRank.chart b).χ.ker
          (markedPrintedGeometricPrymFamily.cover s).C ↦ a • z) :=
  supplierChart_branch_binders_exist _ _

/-- `markedSupplierBranchEnumeration` with its analytic binders instantiated, on every cover for
every marked chart. Only the branch points `y` and their injectivity after `rsq_coarsen` are
exported here; the `rotation` and `branch` conjuncts of `markedSupplierBranchEnumeration` hold at
the same chart but are not restated.
Source: `markedSupplierBranchEnumeration`, `markedSupplierBranch_binders_satisfiable`. -/
theorem markedSupplierBranch_exists (s : PrintedCoverIndex) (b : support) :
    ∃ cs : ChartedSpace ℂ (rsq_Quot (OrderedSupplierRank.chart b).χ.ker
        (markedPrintedGeometricPrymFamily.cover s).C), letI := cs
      ∃ (y : Fin (supplier_chart_exponents (OrderedSupplierRank.chart b)).length →
          rsq_Quot (OrderedSupplierRank.chart b).χ.ker
            (markedPrintedGeometricPrymFamily.cover s).C),
        Function.Injective (fun i ↦ rsq_coarsen (OrderedSupplierRank.chart b).χ.ker (y i)) := by
  obtain ⟨cs, hman, hq, hA⟩ := markedSupplierBranch_binders_satisfiable s b
  letI := cs
  have := hman
  obtain ⟨y, -, hinj, -⟩ := markedSupplierBranchEnumeration s b hq hA
  exact ⟨cs, y, hinj⟩

end MarkedSupplierBranchEnumerationChecks

#print axioms HodgeLean.Foundations.Program.supplierChart_branch_enumeration_of_eq
#print axioms HodgeLean.Foundations.Program.papersExpsList_two_mul_of_sq
#print axioms HodgeLean.Papers.G34.markedSupplier_exponents_eq_chart
#print axioms HodgeLean.Papers.G34.markedSupplierBranchEnumeration
#print axioms HodgeLean.Papers.G34.MarkedSupplierBranchEnumerationChecks.markedSupplierBranch_tower_fields
#print axioms HodgeLean.Papers.G34.MarkedSupplierBranchEnumerationChecks.markedSupplier_pair_sum
#print axioms HodgeLean.Papers.G34.MarkedSupplierBranchEnumerationChecks.order_three_exponent_falsifier
#print axioms HodgeLean.Papers.G34.MarkedSupplierBranchEnumerationChecks.markedSupplierBranch_binders_satisfiable
#print axioms HodgeLean.Papers.G34.MarkedSupplierBranchEnumerationChecks.markedSupplierBranch_exists
#print axioms HodgeLean.Foundations.Program.supplierChart_branch_binders_exist

end HodgeLean.Papers.G34
