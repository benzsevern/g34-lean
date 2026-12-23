module

public import HodgeLean.Foundations.Program.G34Native.SupplierCurveModelsDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierSchoenRouteDefs

@[expose] public section

/-! # Curve models and branch data in the form of the Schoen tower records (definitions)

The generic part, over `{G} [Group G] [Finite G]`, a Galois curve cover `cover` and
`S : SupplierChartData G`.

* `SupplierCurveModels.toChartCurveModels`: the field projection from G1's record
  `SupplierCurveModels cover S` to the tower record `SupplierChartCurveModels cover S` (it forgets
  the two degree-one pullback fields).
* `SupplierChartBranchEnumeration.ofCoarsen`: a branch enumeration of a curve-model record from
  branch data stated through the analytic coarsening `C/ker χ → C/H` (the form in which
  `supplierChart_branch_enumeration_of_eq` produces it), moved to the algebraic side through the
  record's square `p_square`.

Definitions only.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program

/-- The curve-model fields of G1's record, as the tower record `SupplierChartCurveModels`. Every
field is copied; the pullback fields `q_pullback_injective` and `q_pullback_range` are dropped.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, TeX lines 228 and 251 (the curves
`C' = C/ker χ` and `C/H'`; checked against source). -/
def SupplierCurveModels.toChartCurveModels {G : Type} [Group G] [Finite G] {n : ℕ}
    {cover : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (M : SupplierCurveModels cover S) : SupplierChartCurveModels cover S where
  chartY := M.chartY
  manifoldY := M.manifoldY
  chartZ := M.chartZ
  manifoldZ := M.manifoldZ
  C₀ := M.C₀
  Y := M.Y
  Z := M.Z
  integralC := M.integralC
  smoothC := M.smoothC
  projectiveC := M.projectiveC
  integralY := M.integralY
  smoothY := M.smoothY
  projectiveY := M.projectiveY
  integralZ := M.integralZ
  smoothZ := M.smoothZ
  projectiveZ := M.projectiveZ
  dimC := M.dimC
  eC := M.eC
  dimY := M.dimY
  dimZ := M.dimZ
  eY := M.eY
  eZ := M.eZ
  eC_holomorphic := M.eC_holomorphic
  eC_inv_holomorphic := M.eC_inv_holomorphic
  eY_holomorphic := M.eY_holomorphic
  eY_inv_holomorphic := M.eY_inv_holomorphic
  eZ_holomorphic := M.eZ_holomorphic
  eZ_inv_holomorphic := M.eZ_inv_holomorphic
  qC := M.qC
  finiteCurveQuotient := M.finiteCurveQuotient
  q_square := M.q_square
  a := M.a
  a_one := M.a_one
  a_mul := M.a_mul
  a_injective := M.a_injective
  point_action := M.point_action
  p₀ := M.p₀
  finiteP := M.finiteP
  a_over := M.a_over
  p_square := M.p_square

example {G : Type} [Group G] [Finite G] {n : ℕ} {cover : G34Native.GaloisCurveCover G n}
    {S : SupplierChartData G} (M : SupplierCurveModels cover S) :
    M.toChartCurveModels.qC = M.qC := rfl

/-- A branch enumeration of the curve models `M` from branch points `y` and rotations `rot` whose
injectivity and branch-locus condition are stated through the analytic coarsening
`rsq_coarsen : C/ker χ → C/H`. The record's fields are stated through `Point.map M.p₀ ∘ M.eY`, which
is `M.eZ ∘ rsq_coarsen` by `M.p_square`, and `M.eZ` is injective. Source: G34 v1.5
(weil-qsqrt3-v1.5.tex), §4.1, the branch data of `C' → C/H'` (TeX 234; checked against source); same
conversion as `MarkedSupplierBranchEnumerationChecks.markedSupplierBranch_tower_fields`. -/
def SupplierChartBranchEnumeration.ofCoarsen {G : Type} [Group G] [Finite G] {n : ℕ}
    {cover : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (M : SupplierChartCurveModels cover S)
    (y : Fin (supplier_chart_exponents S).length → rsq_Quot S.χ.ker cover.C)
    (rot : Fin (supplier_chart_exponents S).length → S.H ⧸ S.χ.ker)
    (hinj : Function.Injective (fun i ↦ rsq_coarsen S.χ.ker (y i)))
    (hrot : ∀ i, (letI := M.chartY; letI := M.manifoldY; b4_IsRotGen ℂ (y i) (rot i)) ∧
      QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective (rot i) =
        Multiplicative.ofAdd ((supplier_chart_exponents S)[i] : ZMod S.m))
    (hbranch : ∀ z, MulAction.stabilizer (S.H ⧸ S.χ.ker) z ≠ ⊥ ↔
      ∃ i, rsq_coarsen S.χ.ker z = rsq_coarsen S.χ.ker (y i)) :
    SupplierChartBranchEnumeration M where
  y := y
  rot := rot
  branch_injective := by
    intro i j hij
    have hij' : Point.map M.p₀ (M.eY (y i)) = Point.map M.p₀ (M.eY (y j)) := hij
    exact hinj (M.eZ.injective ((M.p_square (y i)).symm.trans (hij'.trans (M.p_square (y j)))))
  rotation := hrot
  branch := by
    intro z
    refine (hbranch z).trans ⟨fun ⟨i, h⟩ ↦ ⟨i, ?_⟩, fun ⟨i, h⟩ ↦ ⟨i, ?_⟩⟩
    · exact (M.p_square z).trans ((congrArg M.eZ h).trans (M.p_square (y i)).symm)
    · exact M.eZ.injective ((M.p_square z).symm.trans (h.trans (M.p_square (y i))))

example {G : Type} [Group G] [Finite G] {n : ℕ} {cover : G34Native.GaloisCurveCover G n}
    {S : SupplierChartData G} (M : SupplierChartCurveModels cover S)
    (y : Fin (supplier_chart_exponents S).length → rsq_Quot S.χ.ker cover.C)
    (rot : Fin (supplier_chart_exponents S).length → S.H ⧸ S.χ.ker) hinj hrot hbranch :
    (SupplierChartBranchEnumeration.ofCoarsen M y rot hinj hrot hbranch).y = y := rfl

end HodgeLean.Foundations.Program
