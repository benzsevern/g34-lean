module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartPairingOfSimpleProofs

/-! # Pairing of a simple chart exponent list

Unit G4 (a), stated over `{G} [Group G] [Finite G] (S : SupplierChartData G)`.

**Claimed.**
1. Every chart exponent lies in `(0, m)` (`SupplierChartExponentBounds S` for every chart): the
   exponents are the residues `ZMod.val` of the nonzero values of `papersExps`.
2. Implication from Schoen simplicity of the exponent list (`IsSimpleExps`, pairs with sum
   `≡ 0 mod m`) and the bounds to a `SupplierChartPairing S`: residues `a, b ∈ (0, m)` with
   `m ∣ a + b` have `a + b = m`.
3. Implication from a product-one tuple of real elements (`w g w⁻¹ = g⁻¹`) to a
   `SupplierChartPairing S`, through 1, 2 and `papers_g34_exps_tuple_simple`.
4. Every `SupplierChartPairing S` has `2 r = #exponents`.

**Not claimed.** No statement on branch points, curve models or the tower (units G3a, G3);
no G34 data here (unit G4 (b) is `HodgeLean.Papers.G34.MarkedSupplierChartPairing`).
-/

@[expose] public section

noncomputable section

open HodgeLean.Papers
open scoped BigOperators

namespace HodgeLean.Foundations.Program

open HodgeLean.Foundations.Program.SupplierSchoenRoute

/-- **Chart exponents lie in `(0, m)`.** Every entry of `supplier_chart_exponents S` is the
residue `ZMod.val` of a nonzero element of `ZMod S.m`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, line 234 (exponents in `ℤ/m − {0}`), checked
against source; `papersExps`, `papersExpsList`. -/
theorem supplierChartExponentBounds_holds {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) : SupplierChartExponentBounds S :=
  supplierChartExponentBounds_holds_aux S

/-- **G4 (a).** A Schoen-simple chart exponent list with entries in `(0, m)` has a pairing into
`r` index pairs with sum `m`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, line 256 ("branch points are ordered so that
`α_{2i} = −α_{2i−1}`"), checked against source; Schoen, Compositio Math. 65 (1988), §1
(simplicity), citation not checked against the text. -/
theorem supplierChartPairing_of_simple {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (hs : IsSimpleExps S.m (supplier_chart_exponents S))
    (hexp : SupplierChartExponentBounds S) : Nonempty (SupplierChartPairing S) :=
  supplierChartPairing_of_simple_aux S hs hexp

/-- **Real product-one tuples give a pairing.** If every element of the chart tuple is conjugate
to its inverse and the tuple has product one, the chart has a `SupplierChartPairing`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), Theorem 5.1 (`thm:brauer`), proof, line 343 ("Hence
`α` is simple"), checked against source; `papers_g34_exps_tuple_simple`. -/
theorem supplierChartPairing_of_real {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) (hreal : ∀ g ∈ S.classList, ∃ w : G, w * g * w⁻¹ = g⁻¹)
    (hprod : S.classList.prod = 1) : Nonempty (SupplierChartPairing S) :=
  supplierChartPairing_of_real_aux S hreal hprod

/-- **A pairing halves the exponent count.** `σ : Fin (2 r) ≃ Fin #exponents` gives
`2 r = #exponents`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, lines 249 and 256 (`2r` branch points),
checked against source. -/
theorem SupplierChartPairing.two_mul_r {G : Type} [Group G] [Finite G]
    {S : SupplierChartData G} (P : SupplierChartPairing S) :
    2 * P.r = (supplier_chart_exponents S).length :=
  SupplierChartPairing.two_mul_r_aux P

/-- With 1, the bounds hypothesis of 2 is automatic. -/
example {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    (hs : IsSimpleExps S.m (supplier_chart_exponents S)) : Nonempty (SupplierChartPairing S) :=
  supplierChartPairing_of_simple S hs (supplierChartExponentBounds_holds S)

end HodgeLean.Foundations.Program
