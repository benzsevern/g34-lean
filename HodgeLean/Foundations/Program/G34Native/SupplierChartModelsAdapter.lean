module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartModelsAdapterProofs
public import HodgeLean.Foundations.Program.G34Native.SupplierCurveModels

@[expose] public section

/-! # Curve models and branch data in the form of the Schoen tower records

The generic part, over `{G} [Group G] [Finite G]`, a Galois curve cover `cover` and
`S : SupplierChartData G`.

Claimed:
* `SupplierChartCurveModels.proj_holomorphic`, `SupplierChartCurveModels.action_holomorphic`: on
  every curve-model record, the projection `C → C/ker χ` and the residual action of `H/ker χ` on
  `C/ker χ` are holomorphic for the record's own charts (they factor through the algebraic maps
  `qC` and `a u` and the record's holomorphic homeomorphisms).
* `SupplierCurveModels.proj_holomorphic`, `SupplierCurveModels.action_holomorphic`: the same two
  facts for G1's record `SupplierCurveModels`, through `SupplierCurveModels.toChartCurveModels`.
* `supplierChartCurveModels_nonempty`: the tower record of curve models exists on every cover.
* `supplierChartBranch_nonempty_of_eq`: every curve-model record has a branch enumeration once
  the exponent list of the cover's roots equals the chart's list.

Not claimed: any statement at G34 data (those are in `HodgeLean.Papers.G34.MarkedSupplierChartModels`),
the pairing (unit G4), the prefix and normalization tower (units U1, U2), the genus count (GG).
Implication from the existing G1 and G2 inputs `supplierCurveModels_nonempty` and
`supplierChart_branch_enumeration_of_eq`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Papers
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program

/-- On a curve-model record, the projection `C → C/ker χ` is holomorphic for the record's charts
on `C/ker χ`: it is `eY⁻¹ ∘ qC ∘ eC` on complex points.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, TeX line 228 (the quotient `C' = C/ker χ`;
checked against source); Miranda, Algebraic Curves and Riemann Surfaces (1995), Ch. III,
Theorem 3.4 (quotient maps are holomorphic) (citation not checked against the text). -/
theorem SupplierChartCurveModels.proj_holomorphic {G : Type} [Group G] [Finite G] {n : ℕ}
    {cover : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (M : SupplierChartCurveModels cover S) :
    letI := M.chartY
    letI := M.manifoldY
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_proj S.χ.ker cover.C) :=
  supplierChartCurveModels_proj_holomorphic_aux M

/-- On a curve-model record, every element of `H/ker χ` acts holomorphically on `C/ker χ` for the
record's charts: the action is `eY⁻¹ ∘ a u ∘ eY` on complex points. Source: G34 v1.5
(weil-qsqrt3-v1.5.tex), §4.1, TeX line 228 (the cyclic group `H'/ker χ` acting on `C'`; checked
against source); Miranda (1995), Ch. III, Theorem 3.4 (citation not checked against the text). -/
theorem SupplierChartCurveModels.action_holomorphic {G : Type} [Group G] [Finite G] {n : ℕ}
    {cover : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (M : SupplierChartCurveModels cover S) (u : S.H ⧸ S.χ.ker) :
    letI := M.chartY
    letI := M.manifoldY
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : rsq_Quot S.χ.ker cover.C ↦ u • y) :=
  supplierChartCurveModels_action_holomorphic_aux M u

/-- G1's record: the projection `C → C/ker χ` is holomorphic for the record's charts.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, TeX line 228 (checked against source);
`SupplierChartCurveModels.proj_holomorphic` at `SupplierCurveModels.toChartCurveModels`. -/
theorem SupplierCurveModels.proj_holomorphic {G : Type} [Group G] [Finite G] {n : ℕ}
    {cover : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (M : SupplierCurveModels cover S) :
    letI := M.chartY
    letI := M.manifoldY
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (rsq_proj S.χ.ker cover.C) :=
  supplierChartCurveModels_proj_holomorphic_aux M.toChartCurveModels

/-- G1's record: the residual action of `H/ker χ` on `C/ker χ` is holomorphic for the record's
charts.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, TeX line 228 (checked against source);
`SupplierChartCurveModels.action_holomorphic` at `SupplierCurveModels.toChartCurveModels`. -/
theorem SupplierCurveModels.action_holomorphic {G : Type} [Group G] [Finite G] {n : ℕ}
    {cover : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (M : SupplierCurveModels cover S) (u : S.H ⧸ S.χ.ker) :
    letI := M.chartY
    letI := M.manifoldY
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : rsq_Quot S.χ.ker cover.C ↦ u • y) :=
  supplierChartCurveModels_action_holomorphic_aux M.toChartCurveModels u

/-- The tower record of curve models exists on every Galois curve cover, for every chart.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, TeX lines 228 and 251 (checked against source);
`supplierCurveModels_nonempty` and `SupplierCurveModels.toChartCurveModels`. -/
theorem supplierChartCurveModels_nonempty {G : Type} [Group G] [Finite G] {n : ℕ}
    (cover : G34Native.GaloisCurveCover G n) (S : SupplierChartData G) :
    Nonempty (SupplierChartCurveModels cover S) :=
  ⟨(supplierCurveModels cover S).toChartCurveModels⟩

/-- Every curve-model record on a cover whose roots give the chart's exponent list has a branch
enumeration: ordered branch points of `C/ker χ → C/H` with rotations carrying the exponents.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, TeX line 234 (the branch data of `C' → C/H'` read
off the tuple; checked against source); `supplierChart_branch_enumeration_of_eq` (general form of
G32's `s0_branch_enumeration`). -/
theorem supplierChartBranch_nonempty_of_eq {G : Type} [Group G] [Finite G] {n : ℕ}
    {cover : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (M : SupplierChartCurveModels cover S)
    (hL : papersExpsList S.H S.χ (List.ofFn cover.root) = supplier_chart_exponents S) :
    Nonempty (SupplierChartBranchEnumeration M) :=
  supplierChartBranch_nonempty_of_eq_aux M hL

example {G : Type} [Group G] [Finite G] {n : ℕ}
    (cover : G34Native.GaloisCurveCover G n) (S : SupplierChartData G)
    (hL : papersExpsList S.H S.χ (List.ofFn cover.root) = supplier_chart_exponents S) :
    Nonempty (SupplierChartBranchEnumeration (supplierCurveModels cover S).toChartCurveModels) :=
  supplierChartBranch_nonempty_of_eq _ hL

end HodgeLean.Foundations.Program
