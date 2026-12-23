module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartNormalizationOfPrefixProofs

/-!
# the paired normalization tower over every supplier chart

Statements of unit U2, over `{G} [Group G] [Finite G] (S : SupplierChartData G)`:

* `supplierChartNormalizationOfPrefix_holds : SupplierChartNormalizationOfPrefix`: over every
  prefix of curve models, with branch data and a pairing, Schoen's `r` paired blow-ups and their
  normalizations give a paired normalization tower (unit L3 of the Schoen adaptation route).

Scope: the statement is G32's `g32SchoenRoute_normalizationOfPrefix` with `S.toChart` replaced by
a chart over any finite group; G32's statement is its instance at `S.toChart`
(`supplierChartNormalizationOfPrefix_g32` in the Checks module). Nothing here constructs curve
models, branch data, a pairing or a prefix (units G3a, G4 and U1); the exponent bounds the body
needs are unit G4's input-free `supplierChartExponentBounds_holds`.
-/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations

namespace HodgeLean.Foundations.Program

open HodgeLean.Foundations.Program.SupplierSchoenRoute

/-- **U2 (L3, general).** Over every prefix of curve models of every supplier chart, with branch
data and a pairing, Schoen's `r` paired blow-ups and their normalizations give a paired
normalization tower.
Source: Schoen, Compositio Math. 65 (1988), Lemmas 2.4-2.5; G34 v1.5 (weil-qsqrt3-v1.5.tex),
Lemma 4.4 (lines 249-256); G32 v1.0.1 step 9 (`jointSelectedBase_exists`). -/
theorem supplierChartNormalizationOfPrefix_holds : SupplierChartNormalizationOfPrefix :=
  SupplierChartNormalizationOfPrefixProofs.supplierChartNormalizationOfPrefix_holds_aux

/-- U2 applied: a normalization tower over given models, branch data, pairing and prefix. -/
example {G : Type} [Group G] [Finite G] {n : ℕ} {cover : G34Native.GaloisCurveCover G n}
    {S : SupplierChartData G} {M : SupplierChartCurveModels cover S}
    (E : SupplierChartBranchEnumeration M) (P : SupplierChartPairing S) {h : ℕ}
    (Pre : SupplierChartPrefix M h) : Nonempty (SupplierChartNormalization E P Pre) :=
  supplierChartNormalizationOfPrefix_holds E P Pre

end HodgeLean.Foundations.Program
