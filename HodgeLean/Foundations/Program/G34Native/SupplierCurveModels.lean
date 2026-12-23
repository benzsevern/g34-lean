module

public import HodgeLean.Foundations.Program.G34Native.SupplierCurveModelsProofs

@[expose] public section

/-! # Algebraic curve models on a Galois cover (Schoen adaptation unit G1, generic form)

Claimed: for every Galois curve cover `cover` with a finite group `G` and every supplier chart
`S : SupplierChartData G`, the record `SupplierCurveModels cover S` is inhabited: smooth
projective algebraic curves `C₀, Y, Z` with complex points `C`, `C/ker χ`, `C/H`, the algebraic
quotient maps (finite), the residual faithful action of `H/ker χ` on `Y`, injectivity of
`H¹(Y) → H¹(C₀)` and its image as the `ker χ`-fixed part. `supplierCurveModels cover S` is one
chosen value.

Not claimed: the Jacobian map `C₀ → J` and the deck compatibility of G32's
`s0_supplier_model_maps` (these concern the factor and belong to unit G5), and any branch
enumeration (unit G2).
-/

noncomputable section
namespace HodgeLean.Foundations.Program

/-- Every supplier chart on a Galois curve cover has algebraic models of its quotient tower
`C → C/ker χ → C/H`. Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, the curve `C' = C/ker χ` over
`C/H'` before Lemma `lem:classdatum` and in the proof of Lemma `lem:schoen`, TeX lines 228 and 251
(checked against source); G32 v0.16, §4.1; Miranda, Algebraic Curves and Riemann Surfaces (1995),
Ch. III, Theorem 3.4 (quotients of Riemann surfaces by finite groups) (citation not checked against
the text). -/
theorem supplierCurveModels_nonempty {G : Type} [Group G] [Finite G] {n : ℕ}
    (cover : G34Native.GaloisCurveCover G n) (S : SupplierChartData G) :
    Nonempty (SupplierCurveModels cover S) :=
  supplierCurveModels_nonempty_aux cover S

/-- A chosen value of the curve-model record. A single `Classical.choice`, so consumers see
one opaque record rather than a chain of `.choose` terms.
Source: `supplierCurveModels_nonempty`. -/
def supplierCurveModels {G : Type} [Group G] [Finite G] {n : ℕ}
    (cover : G34Native.GaloisCurveCover G n) (S : SupplierChartData G) :
    SupplierCurveModels cover S :=
  Classical.choice (supplierCurveModels_nonempty cover S)

example {G : Type} [Group G] [Finite G] {n : ℕ}
    (cover : G34Native.GaloisCurveCover G n) (S : SupplierChartData G) :
    (supplierCurveModels cover S).C₀ ⟶ (supplierCurveModels cover S).Y :=
  (supplierCurveModels cover S).qC

#print axioms supplierCurveModels_nonempty
#print axioms supplierCurveModels

end HodgeLean.Foundations.Program
