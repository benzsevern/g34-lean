module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcChartAdapterProofs

/-! # Chart-input U6b over `ℂ` (W2 unit 4)

`weilModel_of_chartObjects`: let `M` be an ordinary theta-type fine model over `ℂ` at level `n ≥ 3`, and `XU U` a
theta-type object over each affine open `U` of `M` whose point is the inclusion of `U`. Then there is a Weil fine model
`K : WeilModel M` (finite forgetful arrow, its base equation and its affine point equation are fields of `WeilModel`)
such that over each `U` the preimage of `U` is a finite, finitely presented scheme representing Weil structures on
base changes of the same `XU U`.

The chart representers come from unit 3, C2a's `exists_finite_affine_weil_representer`, applied without further
hypotheses. The arithmetic U6b statement (`WeilModuli.weilPair_exists_isFineModuli_of_finiteType`) is unchanged: its
`hW2` ranges over finitely generated `ℤ`-algebras, while unit 3 works over finite-type `ℂ`-algebras.

Scope: implication from unit 3 (C2a, `exists_finite_affine_weil_representer`) to a `WeilModel M` with the stated chart
representers. Not claimed: the existence of `M` (FLT A1) or of the chart objects (they exist by `M.fine`, see the
Checks module), nor any statement over the arithmetic base.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

open G34PaperModuli G34PaperModuliA2W

local notation "O" => QuadraticAlgebra ℤ (-3) 0
local notation "Theta" => PolarisedAbelianScheme.ThetaTypeLocally g34Delta

/-- Unit 4: chart-input U6b over `ℂ`. Given chart objects on the affine opens of the ordinary model whose points are
the chart inclusions, unit 3's finite representers for those objects glue to a Weil fine model, finite over the
ordinary model, whose restriction over each chart is that chart's representer.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75,
Thm. `CerednikDrinfeld.QM.exists_represents_qmStructure_pairs_of_satisfying_isFineModuli_of_qmStructure_of_isUnit_two_of_finiteType`
(adapted to Weil pairs as in `WeilModuliU6bProofs`; checked against source); G34 v1.5, §2.1, `subsec:moduli`
(TeX line 150; checked against source). -/
theorem weilModel_of_chartObjects {n : ℕ} (hn : 3 ≤ n) (M : OrdinaryModel n)
    (XU : ∀ U : M.M.affineOpens, PolarisedAbelianScheme 8 (g34N + 1) n Γ(M.M, U))
    (hQU : ∀ U : M.M.affineOpens, Theta Γ(M.M, U) (XU U))
    (hXU : ∀ U : M.M.affineOpens,
      (M.pt Γ(M.M, U) (U.2.fromSpec ≫ M.πM) ⟨XU U, hQU U⟩).1 = U.2.fromSpec) :
    ∃ K : WeilModel M, ∀ U : M.M.affineOpens,
      ∃ (Z : Scheme.{0}) (ι : Z ⟶ K.K) (ζ : Z ⟶ Spec (CommRingCat.of Γ(M.M, U)))
        (ptZ : ∀ (T : Type) [CommRing T] (φ : Γ(M.M, U) →+* T)
          (X' : PolarisedAbelianScheme 8 (g34N + 1) n T),
          PolarisedAbelianScheme.IsPullback φ (XU U) X' → WeilStructure O star 4 X' →
            SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) ζ),
        IsOpenImmersion ι ∧ IsPullback ι ζ K.forget U.2.fromSpec ∧ IsFinite ζ ∧
          LocallyOfFinitePresentation ζ ∧ WeilStructure.Represents O star 4 (XU U) ζ ptZ :=
  G34PaperHmwcChartAdapterProofs.weilModel_of_chartObjects_aux hn M XU hQU hXU

#print axioms weilModel_of_chartObjects

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

end
