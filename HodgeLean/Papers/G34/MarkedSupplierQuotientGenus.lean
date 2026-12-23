module

public import HodgeLean.Papers.G34.MarkedSupplierQuotientGenusProofs

@[expose] public section

/-! # Genus of `C/H'` at the marked supplier charts

Unit GG (b), (c).

**Claimed.** Implication from the coset Riemann–Hurwitz formula `rsq_quotient_genus_eq` (unit GG
(a)) to:
1. for a Galois cover of the sphere with at least two branch values, the analytic genus of `C/H`
   (for any structure making `C → C/H` holomorphic) equals the combinatorial genus
   `skelg34_genus H (roots)`;
2. at the marked printed covers `cover s` and retained charts `chart b`, the analytic genus of
   `C/H'` equals `OrderedSupplierRank.genus s b`;
3. the coset count `hRH` of `marked_signed_occurrence_degrees`,
   unconditionally: a structure on `C/H'` exists by `rsq_exists_manifold`;
4. on every `SupplierCyclicChartTower` at `cover s` and `chart b`, of any height, the genus count
   `2·(rank/2) + 2 = 2 g(C/H') + #exponents` for the tower's own structure `chartZ`. Its equation is
   the text of `SupplierChartGenusCount R (rank s b / 2)`, so `MarkedSupplierGenusCount` follows by
   unfolding with `b := row(j)`. Inputs: `rsq_quotient_genus_eq` at the tower's structure,
   `marked_hLocal`, parity (`marked_retained_rank_mod_two`), risk RA
   (`markedSupplier_exponents_eq_chart`) and `SupplierCyclicChartTower.proj_holomorphic`.

**Not claimed.** No tower value at G34 (unit G3); no statement on `C/ker χ`.
-/

noncomputable section

open HodgeLean.Foundations HodgeLean.Foundations.Program HodgeLean.Papers
open scoped BigOperators Manifold ContDiff

namespace HodgeLean.Papers.G34
open HodgeLean.Foundations.Program.G34Native
open MarkedSupplierProjectors

/-- **Analytic and combinatorial genus of `C/H` agree.** For a Galois cover of the sphere with
`n ≥ 2` branch values and any structure on `C/H` making the quotient map holomorphic,
`dim Ω¹(C/H) = skelg34_genus H (roots)`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, line 234 and proof of Lemma 4.3
(`lem:classdatum`), line 241, checked against source; `skelg34_genus` (Lemma 4.2 and
Example 9.3 there). -/
theorem quotient_genus_eq_skelg34_genus {G : Type} [Group G] [Finite G] {n : ℕ}
    (D : GaloisCurveCover G n) (hn : 2 ≤ n) (H : Subgroup G)
    [ChartedSpace ℂ (rsq_Quot H D.C)] [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot H D.C)]
    (hπ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_proj H D.C)) :
    Module.finrank ℂ (b3_HolForm ℂ (rsq_Quot H D.C)) = skelg34_genus H (List.ofFn D.root) :=
  quotient_genus_eq_skelg34_genus_aux D hn H hπ

/-- **GG (b).** At the marked printed cover `s` and the retained chart `b`, the analytic genus of
`C/H'` is `OrderedSupplierRank.genus s b`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, lines 228–234 and proof of Lemma 4.3
(`lem:classdatum`), line 241, checked against source. -/
theorem markedSupplier_quotient_genus (s : PrintedCoverIndex) (b : support)
    [ChartedSpace ℂ (rsq_Quot (OrderedSupplierRank.chart b).H
      (markedPrintedGeometricPrymFamily.cover s).C)]
    [IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot (OrderedSupplierRank.chart b).H
      (markedPrintedGeometricPrymFamily.cover s).C)]
    (hπ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (rsq_proj (OrderedSupplierRank.chart b).H (markedPrintedGeometricPrymFamily.cover s).C)) :
    Module.finrank ℂ (b3_HolForm ℂ (rsq_Quot (OrderedSupplierRank.chart b).H
      (markedPrintedGeometricPrymFamily.cover s).C)) = OrderedSupplierRank.genus s b :=
  markedSupplier_quotient_genus_aux s b hπ

/-- **The coset Riemann–Hurwitz count `hRH`** of `marked_signed_occurrence_degrees`:
`slots − cosetOrbits = 2·idx + 2·genus − 2` at every marked cover and retained chart.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), proof of Lemma 4.3 (`lem:classdatum`), line 241
("Riemann–Hurwitz for `C → C/H'` gives `q`"), checked against source; `rsq_exists_manifold`
(Miranda, Ch. III, Theorem 3.4). -/
theorem marked_coset_riemannHurwitz (s : PrintedCoverIndex) (b : support) :
    OrderedSupplierRank.slots s b - OrderedSupplierRank.cosetOrbits s b =
      2 * OrderedSupplierRank.idx b + 2 * OrderedSupplierRank.genus s b - 2 :=
  marked_coset_riemannHurwitz_aux s b

/-- **GG (c), the genus count on every tower.** On a `SupplierCyclicChartTower` at `cover s` and
`chart b` (any height), with the tower's structure on `C/H'`,
`2·(rank s b / 2) + 2 = 2 g(C/H') + #exponents`. This is the equation of
`SupplierChartGenusCount R (rank s b / 2)`; with `b := row(j)` and `h := markedTowerHeight s j` it
is `MarkedSupplierGenusCount` by unfolding. Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, lines
228–234 (`h = 2q − 2 + s`) and line 254, checked against source; Schoen, Compositio Math. 65 (1988),
Lemma 1.5, as cited at TeX line 234, citation not checked against the text. -/
theorem markedSupplierGenusCount_holds (s : PrintedCoverIndex) (b : support) {h : ℕ}
    (R : SupplierCyclicChartTower (markedPrintedGeometricPrymFamily.cover s)
      (OrderedSupplierRank.chart b) h) :
    letI := R.chartZ
    letI := R.manifoldZ
    2 * (rank s b / 2) + 2 = 2 * Module.finrank ℂ (b3_HolForm ℂ
      (rsq_Quot (OrderedSupplierRank.chart b).H (markedPrintedGeometricPrymFamily.cover s).C)) +
      (supplier_chart_exponents (OrderedSupplierRank.chart b)).length :=
  markedSupplierGenusCount_holds_aux s b R

/-- With statement 3, `marked_signed_occurrence_degrees` needs only `hcount` and `hLocal`. -/
example (s : PrintedCoverIndex) (b : support) :
    OrderedSupplierRank.slots s b - OrderedSupplierRank.cosetOrbits s b + 2 =
      2 * OrderedSupplierRank.idx b + 2 * OrderedSupplierRank.genus s b := by
  have := marked_coset_riemannHurwitz s b
  omega

end HodgeLean.Papers.G34
