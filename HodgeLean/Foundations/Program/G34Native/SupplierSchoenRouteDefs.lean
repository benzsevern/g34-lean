module

public import HodgeLean.Foundations.Program.G34Native.SupplierCyclicChartTower
public import HodgeLean.Foundations.Program.G34Native.SupplierRetainedOrbitCycleComparison
public import HodgeLean.Foundations.Program.SchoenCyclePushDefs
public import HodgeLean.Foundations.Program.SchoenCycleStageDefs
public import HodgeLean.Foundations.Program.SchoenCycleClassDefs
public import HodgeLean.Foundations.Program.SchoenCycleIntersectionDefs
public import HodgeLean.Foundations.Program.SchoenTowerDefs
public import HodgeLean.Foundations.Program.SchoenTowerConormalDefs
public import HodgeLean.Foundations.Program.SchoenTowerGeometryDefs
public import HodgeLean.Foundations.Program.RiemannRochDefs
public import HodgeLean.Foundations.Program.CurveJacobianDefs
public import HodgeLean.Foundations.Program.CycleFoundationsDefs
public import HodgeLean.Foundations.Library.AlgebraicGeometry.ConormalCoreDefs
public import HodgeLean.Foundations.Library.Mathlib.CyclePushforwardCore
public import HodgeLean.Adapters.NormalConeB4Defs

/-!
# The Schoen adaptation route: generic unit statements (definitions)

Statements that are generic over `{G} [Group G] [Finite G] (S : SupplierChartData G)`, as named
propositions, and the parts of a `SupplierCyclicChartTower` they produce.

* Tower parts: `SupplierChartCurveModels` (curves `C₀, Y, Z` with the cyclic quotient maps; the
  output of G1), `SupplierChartBranchEnumeration` (ordered branch points and rotations; G2),
  `SupplierChartPairing` (the pairing of the exponent list; G4 pair indices), `SupplierChartPrefix`
  (power quotient `W₀`, symmetric power `B₀`, descent `β₀`, residual deck `d₀`; L2), and
  `SupplierCyclicChartTower.ofParts`, which assembles them with a paired normalization tower (L3).
* `supplierChart_invariantPrimitive`: the space `U` of Schoen §1 on `Y^{h+1}` (the chart form of
  `s4_invariantPrimitive`).
* `SupplierChartPositiveExports`, `SupplierChartZeroExports`: the outputs of the T14 (`r > 0`) and
  U17 (`r = 0`) telescopes on a tower, in the form G32's 6a and 6b consume them
  (`s4_selected_tower_curve_cycles`, `s4_chain_selected_zero_pair_supported_basis_aux`).
* `SupplierMarkedAbelSquare`, `SupplierMarkedPrimitiveRange`: the inputs of G5 (Abel square and
  primitive range) in the form `supplier_primitive_lift_on_tower` and
  `supplier_abel_pullback_of_primitive_lift` consume them.
* Unit propositions: `SupplierChartPrefixOfModels` (L2), `SupplierChartNormalizationOfPrefix` (L3),
  `SupplierChartPositiveExportsOfTower` (L4b, T14 application), `SupplierChartZeroExportsOfTower`
  (L5a–b, U17 application), `SupplierChartTowerCurveCycles` (L4c, generic 6a),
  `SupplierChartZeroCurveCycles` (L5c, generic 6b), `SupplierHTransferOfInvariantPrimitive` (L6),
  `CycAlgebraicTwistInvariant` (G7, Galois twist invariance).

Definitions only; every unit is a statement, not a theorem.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped BigOperators Manifold ContDiff TensorProduct CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- **G1 output.** Algebraic models `C₀, Y = C/ker χ, Z = C/H` of one retained cover and of its
cyclic quotients, with the quotient map, the residual deck action and the coarsening map. These are
the curve fields of `SupplierCyclicChartTower`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 and Lemma 4.4 (lines 223-252); Schoen, Compositio
Math. 65 (1988), §1; G32 v1.0.1 `s0_supplier_model_maps`. -/
structure SupplierChartCurveModels
    {G : Type} [Group G] [Finite G] {n : ℕ}
    (cover : G34Native.GaloisCurveCover G n) (S : SupplierChartData G) where
  [chartY : ChartedSpace ℂ (rsq_Quot S.χ.ker cover.C)]
  [manifoldY : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker cover.C)]
  [chartZ : ChartedSpace ℂ (rsq_Quot S.H cover.C)]
  [manifoldZ : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.H cover.C)]
  C₀ : Over (Spec ↧ℂ)
  Y : Over (Spec ↧ℂ)
  Z : Over (Spec ↧ℂ)
  [integralC : IsIntegral C₀.left]
  [smoothC : Smooth C₀.hom]
  [projectiveC : IsProjective C₀.hom]
  [integralY : IsIntegral Y.left]
  [smoothY : Smooth Y.hom]
  [projectiveY : IsProjective Y.hom]
  [integralZ : IsIntegral Z.left]
  [smoothZ : Smooth Z.hom]
  [projectiveZ : IsProjective Z.hom]
  dimC : TopologicalSpace.dim C₀.left = 1
  eC : cover.C ≃ₜ ComplexPoint C₀
  dimY : TopologicalSpace.dim Y.left = 1
  dimZ : TopologicalSpace.dim Z.left = 1
  eY : rsq_Quot S.χ.ker cover.C ≃ₜ ComplexPoint Y
  eZ : rsq_Quot S.H cover.C ≃ₜ ComplexPoint Z
  eC_holomorphic : ContMDiff 𝓘(ℂ, ℂ)
    𝓘(ℂ, Fin (TopologicalSpace.dim C₀.left) → ℂ) ω eC
  eC_inv_holomorphic : ContMDiff 𝓘(ℂ, Fin (TopologicalSpace.dim C₀.left) → ℂ)
    𝓘(ℂ, ℂ) ω eC.symm
  eY_holomorphic : ContMDiff 𝓘(ℂ, ℂ)
    𝓘(ℂ, Fin (TopologicalSpace.dim Y.left) → ℂ) ω eY
  eY_inv_holomorphic : ContMDiff 𝓘(ℂ, Fin (TopologicalSpace.dim Y.left) → ℂ)
    𝓘(ℂ, ℂ) ω eY.symm
  eZ_holomorphic : ContMDiff 𝓘(ℂ, ℂ)
    𝓘(ℂ, Fin (TopologicalSpace.dim Z.left) → ℂ) ω eZ
  eZ_inv_holomorphic : ContMDiff 𝓘(ℂ, Fin (TopologicalSpace.dim Z.left) → ℂ)
    𝓘(ℂ, ℂ) ω eZ.symm
  qC : C₀ ⟶ Y
  [finiteCurveQuotient : IsFinite qC.left]
  q_square : ∀ x, Point.map qC (eC x) = eY (rsq_proj S.χ.ker cover.C x)
  a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y)
  a_one : a 1 = 𝟙 Y
  a_mul : ∀ u v, a (u * v) = a v ≫ a u
  a_injective : Function.Injective a
  point_action : ∀ u y, Point.map (a u) (eY y) = eY (u • y)
  p₀ : Y ⟶ Z
  [finiteP : IsFinite p₀.left]
  a_over : ∀ u, a u ≫ p₀ = p₀
  p_square : ∀ y, Point.map p₀ (eY y) = eZ (rsq_coarsen S.χ.ker y)

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- **G2 output.** The ordered branch points of `Y → Z`, with rotation generators whose characters
are the chart's exponents. Since the exponent list is the chart's (`supplier_chart_exponents S`), a
value of this record at a retained cover also asserts that the branch data of the cover agrees with
the chart's exponent list. Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, the exponents preceding
Lemma 4.2 and Lemma 4.3 (`lem:classdatum`); G32 v1.0.1 `s0_branch_enumeration`. -/
structure SupplierChartBranchEnumeration
    {G : Type} [Group G] [Finite G] {n : ℕ}
    {cover : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (M : SupplierChartCurveModels cover S) where
  y : Fin (supplier_chart_exponents S).length → rsq_Quot S.χ.ker cover.C
  rot : Fin (supplier_chart_exponents S).length → S.H ⧸ S.χ.ker
  branch_injective : Function.Injective (fun i ↦ Point.map M.p₀ (M.eY (y i)))
  rotation : ∀ i, (letI := M.chartY; letI := M.manifoldY; b4_IsRotGen ℂ (y i) (rot i)) ∧
    QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective (rot i) =
      Multiplicative.ofAdd ((supplier_chart_exponents S)[i] : ZMod S.m)
  branch : ∀ z, MulAction.stabilizer (S.H ⧸ S.χ.ker) z ≠ ⊥ ↔
    ∃ i, Point.map M.p₀ (M.eY z) = Point.map M.p₀ (M.eY (y i))

/-- **G4 output (pair indices).** A pairing of the chart's exponent list into `r` pairs with sum
`m`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, line 254 (every exponent is `m/2`) and Lemma 4.4;
Schoen, Compositio Math. 65 (1988), §2; G32 v1.0.1 `selectedPairIndices`. -/
structure SupplierChartPairing {G : Type} [Group G] [Finite G] (S : SupplierChartData G) where
  r : ℕ
  σ : Fin (2 * r) ≃ Fin (supplier_chart_exponents S).length
  pair_sum : ∀ i : Fin r,
    (supplier_chart_exponents S)[σ ⟨2 * i.val, by omega⟩] +
      (supplier_chart_exponents S)[σ ⟨2 * i.val + 1, by omega⟩] = S.m

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- **L2 output.** The power quotient `W₀ = Y^{h+1}/G₀`, the symmetric power `B₀ = S^{h+1} Z`,
the descent `β₀` and the residual deck `d₀`, with their universal properties. These are the
prefix fields of `SupplierCyclicChartTower`.
Source: Schoen, Compositio Math. 65 (1988), §1 and Lemmas 2.4-2.5; G34 v1.5
(weil-qsqrt3-v1.5.tex), Lemma 4.4; G32 v1.0.1 `g32n_selected_power_quotients`,
`g32w_selectedCoverDescent`, `g32w_selectedResidualDeck`. -/
structure SupplierChartPrefix
    {G : Type} [Group G] [Finite G] {n : ℕ}
    {cover : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (M : SupplierChartCurveModels cover S) (h : ℕ) where
  W₀ : Over (Spec ↧ℂ)
  B₀ : Over (Spec ↧ℂ)
  [integralW : IsIntegral W₀.left]
  [projectiveW : IsProjective W₀.hom]
  [integralB : IsIntegral B₀.left]
  [smoothB : Smooth B₀.hom]
  [projectiveB : IsProjective B₀.hom]
  q₀ : g3_power M.Y (h + 1) ⟶ W₀
  «γ» : g3_power M.Z (h + 1) ⟶ B₀
  β₀ : W₀ ⟶ B₀
  d₀ : W₀ ≅ W₀
  [finiteQ : IsFinite q₀.left]
  [finiteGamma : IsFinite «γ».left]
  [finiteBeta : IsFinite β₀.left]
  q_surjective : Function.Surjective (Point.map q₀)
  gamma_surjective : Function.Surjective (Point.map «γ»)
  q_invariant : ∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
    ∑ t, v t = 0 → supplierChart_s2_action S M.Y M.a
      (QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective) (h + 1) v τ ≫ q₀ = q₀
  q_universal : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power M.Y (h + 1) ⟶ T),
    (∀ (v : Fin (h + 1) → ZMod S.m) (τ : Equiv.Perm (Fin (h + 1))),
      ∑ t, v t = 0 → supplierChart_s2_action S M.Y M.a
        (QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective) (h + 1) v τ ≫ f = f) →
    ∃! u : W₀ ⟶ T, q₀ ≫ u = f
  gamma_invariant : ∀ τ, s2_permute M.Z (h + 1) τ ≫ «γ» = «γ»
  gamma_universal : ∀ (T : Over (Spec ↧ℂ)) (f : g3_power M.Z (h + 1) ⟶ T),
    (∀ τ, s2_permute M.Z (h + 1) τ ≫ f = f) → ∃! u : B₀ ⟶ T, «γ» ≫ u = f
  beta_square : q₀ ≫ β₀ = s2_powerMap M.p₀ (h + 1) ≫ «γ»
  deck_over : d₀.hom ≫ β₀ = β₀
  generator : q₀ ≫ d₀.hom = supplierChart_s2_action S M.Y M.a
    (QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective) (h + 1)
    (supplierChart_s2_delta S (h + 1) (by omega) 1) 1 ≫ q₀

/-- The paired normalization tower over given curve models, branch data, pairing and prefix: the
type of the last field of `SupplierCyclicChartTower` (the output of L3).
Source: Schoen, Compositio Math. 65 (1988), Lemmas 2.4-2.5; G34 v1.5 (weil-qsqrt3-v1.5.tex),
Lemma 4.4 and `lem:schoenR` (line 258). -/
abbrev SupplierChartNormalization
    {G : Type} [Group G] [Finite G] {n : ℕ}
    {cover : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    {M : SupplierChartCurveModels cover S} (E : SupplierChartBranchEnumeration M)
    (P : SupplierChartPairing S) {h : ℕ} (Pre : SupplierChartPrefix M h) : Type 1 :=
  letI := Pre.integralW
  SupplierPairedNormalization S.m h P.r M.Z Pre.W₀ Pre.B₀ Pre.«γ»
    (fun t ↦ Point.map M.p₀ (M.eY (E.y (P.σ t)))) Pre.β₀ Pre.d₀.hom

/-- Assemble a `SupplierCyclicChartTower` from curve models, branch data, a pairing, a prefix and a
paired normalization tower (G3 = L2 + L3 at G1, G2, G4).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 and Lemma 4.4; G32 v1.0.1
`jointSelectedPrefix_exists` and `jointSelectedOrientedPositiveData`. -/
def SupplierCyclicChartTower.ofParts
    {G : Type} [Group G] [Finite G] {n : ℕ}
    {cover : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (M : SupplierChartCurveModels cover S) (E : SupplierChartBranchEnumeration M)
    (P : SupplierChartPairing S) {h : ℕ} (Pre : SupplierChartPrefix M h)
    (N : SupplierChartNormalization E P Pre) : SupplierCyclicChartTower cover S h :=
  letI := M.chartY
  letI := M.manifoldY
  letI := M.chartZ
  letI := M.manifoldZ
  letI := M.integralC
  letI := M.smoothC
  letI := M.projectiveC
  letI := M.integralY
  letI := M.smoothY
  letI := M.projectiveY
  letI := M.integralZ
  letI := M.smoothZ
  letI := M.projectiveZ
  letI := M.finiteCurveQuotient
  letI := M.finiteP
  letI := Pre.integralW
  letI := Pre.projectiveW
  letI := Pre.integralB
  letI := Pre.smoothB
  letI := Pre.projectiveB
  letI := Pre.finiteQ
  letI := Pre.finiteGamma
  letI := Pre.finiteBeta
  { C₀ := M.C₀, Y := M.Y, Z := M.Z, W₀ := Pre.W₀, B₀ := Pre.B₀
    dimC := M.dimC, eC := M.eC, dimY := M.dimY, dimZ := M.dimZ, eY := M.eY, eZ := M.eZ
    eC_holomorphic := M.eC_holomorphic, eC_inv_holomorphic := M.eC_inv_holomorphic
    eY_holomorphic := M.eY_holomorphic, eY_inv_holomorphic := M.eY_inv_holomorphic
    eZ_holomorphic := M.eZ_holomorphic, eZ_inv_holomorphic := M.eZ_inv_holomorphic
    qC := M.qC, q_square := M.q_square, a := M.a, a_one := M.a_one, a_mul := M.a_mul
    a_injective := M.a_injective, point_action := M.point_action, p₀ := M.p₀
    a_over := M.a_over, p_square := M.p_square
    r := P.r, σ := P.σ, y := E.y, rot := E.rot, branch_injective := E.branch_injective
    rotation := E.rotation, branch := E.branch, pair_sum := P.pair_sum
    q₀ := Pre.q₀, «γ» := Pre.«γ», β₀ := Pre.β₀, d₀ := Pre.d₀
    q_surjective := Pre.q_surjective, gamma_surjective := Pre.gamma_surjective
    q_invariant := Pre.q_invariant, q_universal := Pre.q_universal
    gamma_invariant := Pre.gamma_invariant, gamma_universal := Pre.gamma_universal
    beta_square := Pre.beta_square, deck_over := Pre.deck_over, generator := Pre.generator
    tower := N }

namespace SupplierSchoenRoute

attribute [local instance] SupplierCyclicChartTower.integralC SupplierCyclicChartTower.smoothC
  SupplierCyclicChartTower.projectiveC SupplierCyclicChartTower.integralY
  SupplierCyclicChartTower.smoothY SupplierCyclicChartTower.projectiveY
  SupplierCyclicChartTower.integralZ SupplierCyclicChartTower.smoothZ
  SupplierCyclicChartTower.projectiveZ SupplierCyclicChartTower.integralW
  SupplierCyclicChartTower.projectiveW SupplierCyclicChartTower.integralB
  SupplierCyclicChartTower.smoothB SupplierCyclicChartTower.projectiveB

/-- The space `U` of Schoen §1 on the tower's curve power: primitive classes of degree `2k` on
`Y^{h+1}` for the residual translation, fixed by permutations and sum-zero deck tuples. The chart
form of `s4_invariantPrimitive` (power `h + 1`, degree `2k`).
Source: Schoen, Compositio Math. 65 (1988), §1, Lemmas 1.1-1.2 (the space U);
`s4_invariantPrimitive`. -/
def supplierChart_invariantPrimitive
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) (k : ℕ)
    [IsIntegral (g3_power R.Y (h + 1)).left] [Smooth (g3_power R.Y (h + 1)).hom]
    [IsProjective (g3_power R.Y (h + 1)).hom] :
    Submodule ℚ (HQ (g3_power R.Y (h + 1)) (2 * k)) :=
  LinearMap.ker (Polynomial.aeval
    (homPullback (supplierChart_s2_action S R.Y R.a
      (QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective) (h + 1)
      (supplierChart_s2_delta S (h + 1) (Nat.succ_pos h) 1) 1) (2 * k))
    (Polynomial.cyclotomic S.m ℚ)) ⊓
  ⨅ v : {v : Fin (h + 1) → ZMod S.m // ∑ i, v i = 0},
    ⨅ σ : Equiv.Perm (Fin (h + 1)),
      LinearMap.ker (homPullback (supplierChart_s2_action S R.Y R.a
        (QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective) (h + 1) v.val σ) (2 * k) -
        LinearMap.id)

/-- The `htransfer` inclusion of `supplier_retained_primitive_algebraic_of_transfer`: the
`Φ_m`-kernel of the residual deck on the power quotient pulls back into the cycle span of the curve
power.
Source: Schoen, Compositio Math. 65 (1988), Theorem 2.0; G34 v1.5 (weil-qsqrt3-v1.5.tex),
Lemma 4.4 and `lem:schoenR` (lines 248-264). -/
def SupplierHTransfer
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) (k : ℕ)
    [IsIntegral (g3_power R.Y (h + 1)).left] [Smooth (g3_power R.Y (h + 1)).hom]
    [IsProjective (g3_power R.Y (h + 1)).hom] : Prop :=
  (LinearMap.ker
    (Polynomial.aeval (s4_singularPullback R.d₀.hom (2 * k))
      (Polynomial.cyclotomic S.m ℚ))).map
      (s4_quotientPullback R.q₀ (2 * k)) ≤
    cfd_cycleSpan (g3_power R.Y (h + 1)) k

/-- Every chart exponent lies strictly between `0` and `m` (hypothesis `hexp` of G32's 6a and 6b).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, the exponents preceding Lemma 4.2;
`s4_selected_tower_curve_cycles`. -/
def SupplierChartExponentBounds {G : Type} [Group G] [Finite G] (S : SupplierChartData G) :
    Prop :=
  ∀ t : Fin (supplier_chart_exponents S).length,
    0 < (supplier_chart_exponents S)[t] ∧ (supplier_chart_exponents S)[t] < S.m

/-- The genus count of the tower: `2k + 2 = 2 g(Z) + #branch points` (hypothesis `hgenus` of
G32's 6a and 6b, with `2 P.k = 2k`).
Source: Schoen, Compositio Math. 65 (1988), §1 (Riemann-Hurwitz for `Y → Z`); G34 v1.5
(weil-qsqrt3-v1.5.tex), §4.1, line 254; `s4_selected_tower_curve_cycles`. -/
def SupplierChartGenusCount
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) (k : ℕ) : Prop :=
  letI := R.chartZ
  letI := R.manifoldZ
  2 * k + 2 = 2 * Module.finrank ℂ (b3_HolForm ℂ (rsq_Quot S.H D.C)) +
    (supplier_chart_exponents S).length

/-- **T14 output (`r > 0`).** On the tower's blow-up stages: the vanishing of primitive deck
eigenvectors on the preimages of the exceptional loci (`hExceptionalPrimitive`), and on the final
blow-up `W` the transfer `G`, the `P^k` slice and the orbit-cycle classes whose images span the
`Φ_m`-kernel of `d₀^*` on `H^{2k}(W₀)` (`hS2`). Hypotheses `hExceptionalPrimitive`, `W`, `eWr`,
`hS2` of `s4_selected_tower_curve_cycles`, read on `R.tower` with `P.k := k`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), `lem:schoenR` (lines 256-264); Schoen, Compositio Math.
65 (1988), Lemmas 2.3-2.8; G32 v1.0.1 `jointSelectedBasis_exists`,
`jointPositivePairExports_of_data`, `jointSelectedP3aClasses`, `g32t14_positive_native`. -/
def SupplierChartPositiveExports
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) (k : ℕ) : Prop :=
  letI := R.tower.inst20
  letI := R.tower.inst21
  letI := R.tower.inst22
  letI := R.tower.inst23
  letI := R.tower.inst24
  (∀ i : Fin R.r,
    let I := R.tower.D i.castSucc ⟨2 * i.val, by omega⟩ ⊔
      R.tower.D i.castSucc ⟨2 * i.val + 1, by omega⟩
    let K := s2c_subscheme (R.tower.B i.castSucc) I
    let kι := s2c_subschemeι (R.tower.B i.castSucc) I
    let E := s2c_exceptional (R.tower.b i) I
    let j : E ⟶ R.tower.B i.succ := pullback.fst (R.tower.b i) kι
    let _p : E ⟶ K := pullback.snd (R.tower.b i) kι
    let β := s2b_normalizationMap (R.tower.B i.succ) (R.tower.η i.succ)
    ∀ (n : ℕ) (ζ : ℂ), IsPrimitiveRoot ζ S.m →
      ∀ v : AlgebraicTopology.Singular.Cohomology ℂ
        (TopCat.of (ComplexPoint (s2b_preimage β j))) n,
        s2b_preimageCohomologyDeck β j (R.tower.d i.succ) (R.tower.hd i.succ) n v = ζ • v →
          v = 0) ∧
  ∃ (W : Over (Spec ↧ℂ))
    (eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W),
    let Xr := TopCat.of (ComplexPoint W)
    let X₀ := TopCat.of (ComplexPoint R.W₀)
    let H₀ := AlgebraicTopology.Singular.Cohomology ℚ X₀ (2 * k)
    let Hr := AlgebraicTopology.Singular.Cohomology ℚ Xr (2 * k)
    let δ := eWr.inv ≫ R.tower.d (Fin.last R.r) ≫ eWr.hom
    ∃ f : ∀ i, s2b_normalizationOver (R.tower.B i) (R.tower.η i) ⟶ R.W₀,
      f 0 = R.tower.eW.hom ∧ (∀ i : Fin R.r, f i.succ = R.tower.w i ≫ f i.castSucc) ∧
    let φ := eWr.inv ≫ f (Fin.last R.r)
    ∃ (hft : LocallyOfFiniteType W.hom) (hqc : QuasiCompact W.hom)
      (hsep : IsSeparated W.hom) (hφ : QuasiCompact φ.left),
    letI := hft
    letI := hqc
    letI := hsep
    letI := hφ
    ∃ (trr : AlgebraicTopology.Singular.Cohomology ℚ Xr (2 * (2 * k)) →ₗ[ℚ] ℚ)
      (tr₀ : AlgebraicTopology.Singular.Cohomology ℚ X₀ (2 * (2 * k)) →ₗ[ℚ] ℚ),
      Function.Bijective (s2e_middlePairing Xr k trr) ∧
      Function.Bijective (s2e_middlePairing X₀ k tr₀) ∧
      (∃ (U : W.left.Opens) (x : ComplexPoint W),
        Point.underlying x ∈ U ∧ Smooth (U.ι ≫ W.hom) ∧
        ∃ c, a3b4_IsCycleClass W.hom (s2e_componentCycle x ℚ) (2 * k) c ∧
          trr (s2e_classToAbsolute W (s2e_componentCycle x ℚ) (2 * k) c) = 1) ∧
      (∃ (U : R.W₀.left.Opens) (x : ComplexPoint R.W₀),
        Point.underlying x ∈ U ∧ Smooth (U.ι ≫ R.W₀.hom) ∧
        ∃ c, a3b4_IsCycleClass R.W₀.hom (s2e_componentCycle x ℚ) (2 * k) c ∧
          tr₀ (s2e_classToAbsolute R.W₀ (s2e_componentCycle x ℚ) (2 * k) c) = 1) ∧
    ∃ G : Hr →ₗ[ℚ] H₀,
      (∀ u v, s2e_middlePairing X₀ k tr₀ (G u) v =
        s2e_middlePairing Xr k trr u (s2e_pullback ℚ φ (2 * k) v)) ∧
      (∀ v, G (s2e_pullback ℚ φ (2 * k) v) = v) ∧
      (∀ v, G (s2e_pullback ℚ δ (2 * k) v) = s2e_pullback ℚ R.d₀.hom (2 * k) (G v)) ∧
    ∃ (Q : Over (Spec ↧ℂ)) (hQ : IsIntegral Q.left),
    letI := hQ
    ∃ (eQ : Q ≅ Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ)))
      (ℓ : Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ)) ⟶ R.tower.B (Fin.last R.r))
      (incl : Q ⟶ W),
      IsClosedImmersion ℓ.left ∧ IsClosedImmersion incl.left ∧
      incl ≫ eWr.inv ≫ s2b_normalizationMap (R.tower.B (Fin.last R.r))
        (R.tower.η (Fin.last R.r)) = eQ.hom ≫ ℓ ∧
      (∀ t, Disjoint (Set.range ℓ.left) (R.tower.D (Fin.last R.r) t).support) ∧
    ∃ (a : Fin (Nat.totient S.m) → Fin S.m → ℚ)
      (v : Fin (Nat.totient S.m) → H₀),
      LinearIndependent ℚ v ∧
      Submodule.span ℚ (Set.range v) = LinearMap.ker
        (Polynomial.aeval (s2e_pullback ℚ R.d₀.hom (2 * k)) (Polynomial.cyclotomic S.m ℚ)) ∧
      (∀ j,
        let oc := s2e_rationalOrbitCycle incl δ S.m (a j)
        (∀ x ∈ oc.support, Order.coheight x = k) ∧
        (∀ x ∈ (a1p_pushforward φ.left oc).support, Order.coheight x = k) ∧
        ∃ cr, a3b4_IsCycleClass W.hom oc k cr ∧
        ∃ c₀, a3b4_IsCycleClass R.W₀.hom (a1p_pushforward φ.left oc) k c₀ ∧
          G (s2e_classToAbsolute W oc k cr) = v j ∧
          s2e_classToAbsolute R.W₀ (a1p_pushforward φ.left oc) k c₀ = v j) ∧
      ∀ ζ : ℂ, IsPrimitiveRoot ζ S.m →
        (∃ u : ℂ ⊗[ℚ] H₀, u ≠ 0 ∧
          (s2e_pullback ℚ R.d₀.hom (2 * k)).baseChange ℂ u = ζ • u) ∧
        (∀ u : ℂ ⊗[ℚ] H₀,
          (s2e_pullback ℚ R.d₀.hom (2 * k)).baseChange ℂ u = ζ • u →
          ∃ b : Fin (Nat.totient S.m) → ℂ,
            u = ∑ j, b j • TensorProduct.tmul ℚ (1 : ℂ) (v j))

/-- **U17 output (`r = 0`).** For the unramified alternative: `β₀` étale, the canonical-divisor
slice `P^k ⊂ B₀` with its orbit preimages in `W₀`, the normal Euler class, and the orbit-cycle
classes spanning the `Φ_m`-kernel of `d₀^*` on `H^{2k}(W₀)`. Hypothesis `hS2` of
`s4_chain_selected_zero_pair_supported_basis_aux`, read on the tower with `P.k := k`.
Source: Schoen, Compositio Math. 65 (1988), §2 (the case without blow-ups); G34 v1.5
(weil-qsqrt3-v1.5.tex), Lemma 4.4; G32 v1.0.1 `jointSelectedZeroGeometry_exists`,
`jointSelectedZeroClass_exists`, `jointSelectedZeroSigned_projective`,
`jointZeroPairNative_of_signed`. -/
def SupplierChartZeroExports
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) (k : ℕ) : Prop :=
  Etale R.β₀.left ∧
  ∃ hZ : SmoothOfRelativeDimension 1 R.Z.hom,
  letI := hZ
  let PP : Over (Spec ↧ℂ) := Over.mk
    (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))
  let X₀ := TopCat.of (ComplexPoint R.W₀)
  let H₀ := AlgebraicTopology.Singular.Cohomology ℚ X₀ (2 * k)
  ∃ (ℓ : PP ⟶ R.B₀), IsClosedImmersion ℓ.left ∧
    (∀ b : ComplexPoint R.B₀, b ∈ Set.range (Point.map ℓ) ↔
      ∃ z : Fin (h + 1) → ComplexPoint R.Z,
        Point.map R.«γ» (s2_lift (h + 1) z) = b ∧
        ∃ θ : b3_HolForm (Fin 1 → ℂ) (ComplexPoint R.Z), θ ≠ 0 ∧
          b4c_divForm (E := Fin 1 → ℂ) (C := ComplexPoint R.Z)
            (hE := Module.finrank_fin_fun (n := 1) ℂ) θ = ∑ t, Finsupp.single (z t) (1 : ℤ)) ∧
  ∃ (Q : Over (Spec ↧ℂ)) (hQ : IsIntegral Q.left)
    (hQs : Smooth Q.hom) (hQp : IsProjective Q.hom),
  letI := hQ
  letI := hQs
  letI := hQp
  ∃ (eQ : Q ≅ PP) (incl : Q ⟶ R.W₀),
    IsClosedImmersion incl.left ∧ incl ≫ R.β₀ = eQ.hom ≫ ℓ ∧
    (∀ s t : Fin S.m, s ≠ t → Disjoint
      (Set.range (incl ≫ (End.of R.d₀.hom ^ s.val).asHom).left)
      (Set.range (incl ≫ (End.of R.d₀.hom ^ t.val).asHom).left)) ∧
    (R.β₀.left ⁻¹' Set.range ℓ.left =
      ⋃ t : Fin S.m, Set.range (incl ≫ (End.of R.d₀.hom ^ t.val).asHom).left) ∧
    (∀ x : Q.left, ∃ U : Q.left.Opens, x ∈ U ∧
      Nonempty (Scheme.Modules.restrict (s2c_conormal incl.left) U.ι ≅
        (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin k) : U.toScheme.Modules))) ∧
    ∃ c, a3b4_IsCycleClass R.W₀.hom (s2e_componentCycle incl ℚ) k c ∧
    let cl := AlgebraicTopology.Singular.relativeCohomologyToAbsolute ℚ _ (2 * k) c
    let HI := (s2e_hyperplaneIdeal k).comap eQ.hom.left
    let QH := s2c_subscheme Q HI
    let jH := s2c_subschemeι Q HI
    ∃ (hH : IsIntegral QH.left),
    letI := hH
    ∃ cH, a3b4_IsCycleClass Q.hom (s2e_componentCycle jH ℚ) 1 cH ∧
    let H := AlgebraicTopology.Singular.relativeCohomologyToAbsolute ℚ _ 2 cH
    s2e_normalEuler incl k c = (-1 : ℚ) ^ k •
      s2e_hyperplanePower (TopCat.of (ComplexPoint Q)) H k ∧
    s2e_hyperplanePower (TopCat.of (ComplexPoint Q)) H k ≠ 0 ∧
    (∀ ζ : ℂ, IsPrimitiveRoot ζ S.m →
      s2e_weightedSum S.m (fun t : ZMod S.m => ζ ^ t.val)
        (fun t : Fin S.m => TensorProduct.tmul ℚ (1 : ℂ)
          (s2e_pullback ℚ ((End.of R.d₀.hom ^ (S.m - t.val)).asHom) (2 * k) cl)) ≠ 0) ∧
  ∃ (a : Fin (Nat.totient S.m) → Fin S.m → ℚ)
    (v : Fin (Nat.totient S.m) → H₀),
    LinearIndependent ℚ v ∧
    Submodule.span ℚ (Set.range v) = LinearMap.ker
      (Polynomial.aeval (s2e_pullback ℚ R.d₀.hom (2 * k)) (Polynomial.cyclotomic S.m ℚ)) ∧
    (∀ j,
      let oc := s2e_rationalOrbitCycle incl R.d₀.hom S.m (a j)
      (∀ x ∈ oc.support, Order.coheight x = k) ∧
      ∃ cj, a3b4_IsCycleClass R.W₀.hom oc k cj ∧
        AlgebraicTopology.Singular.relativeCohomologyToAbsolute ℚ _ _ cj = v j) ∧
    ∀ ζ : ℂ, IsPrimitiveRoot ζ S.m →
      (∃ u : ℂ ⊗[ℚ] H₀, u ≠ 0 ∧
        (s2e_pullback ℚ R.d₀.hom (2 * k)).baseChange ℂ u = ζ • u) ∧
      (∀ u : ℂ ⊗[ℚ] H₀,
        (s2e_pullback ℚ R.d₀.hom (2 * k)).baseChange ℂ u = ζ • u →
        ∃ b : Fin (Nat.totient S.m) → ℂ,
          u = ∑ j, b j • TensorProduct.tmul ℚ (1 : ℂ) (v j))

/-- The Abel-map hypotheses (`f`, `hf`, `himage`, `hscalar`) of
`supplier_retained_primitive_algebraic_of_transfer` for a curve map `f : Y → A` and coordinates.
Source: Schoen, Compositio Math. 65 (1988), Remark 1.4 and Corollary 3.1; G34 v1.5
(weil-qsqrt3-v1.5.tex), Lemma 4.3. -/
def SupplierAbelMapSpec
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) {k : ℕ} (A : Over (Spec ↧ℂ))
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m)) (f : R.Y ⟶ A) : Prop :=
  Function.Injective (homPullback f 1) ∧
  LinearMap.range (homPullback f 1) = LinearMap.ker
    (Polynomial.aeval (homPullback (R.a
      ((QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective).symm
        (Multiplicative.ofAdd 1))) 1) (Polynomial.cyclotomic S.m ℚ)) ∧
  ∀ (u : S.H) v,
    homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 (homPullback f 1 v) =
      homPullback f 1 (cyc_scalar coords (SupplierDeterminant.supplier_fieldValue S u) v)

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- **G5 input (Abel map).** Jacobians `JC` of `C₀` and `JY` of `Y` with Abel maps
`jC`, `jY` inducing isomorphisms on `H¹`, the norm map `qJ : JC → JY` and the Abel square
`jC ≫ qJ = qC ≫ jY`; the inputs of `supplier_abel_pullback_of_primitive_lift` and the injectivity
of `qC^*` used by `supplier_primitive_lift_on_tower`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), Lemma 4.3; Schoen, Compositio Math. 65 (1988),
Remark 1.4; G32 v1.0.1 `s0_supplier_primitive_comparison`. -/
structure SupplierMarkedAbelSquare
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h)
    (JC : Over (Spec ↧ℂ)) [GrpObj JC] [IsIntegral JC.left] [Smooth JC.hom]
    [IsProjective JC.hom] where
  jC : R.C₀ ⟶ JC
  JY : Over (Spec ↧ℂ)
  [grpY : GrpObj JY]
  [integralJY : IsIntegral JY.left]
  [smoothJY : Smooth JY.hom]
  [projectiveJY : IsProjective JY.hom]
  jY : R.Y ⟶ JY
  qJ : JC ⟶ JY
  [monHom : IsMonHom qJ]
  square : jC ≫ qJ = R.qC ≫ jY
  bijective_jC : Function.Bijective (homPullback jC 1)
  bijective_jY : Function.Bijective (homPullback jY 1)
  injective_qC : Function.Injective (homPullback R.qC 1)

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- **G5 input (primitive range).** A deck action on `H¹(JC)` compatible with the tower's residual
deck through the Abel square (`hInvariant`, `hDeck`), for which the range of `π^*` is the
`ker χ`-invariant part of the `Φ_m`-kernel (`hPrimitive`) and on which the deck acts by the
cyclotomic scalars of the coordinates (`hScalar`); the remaining inputs of
`supplier_primitive_lift_on_tower`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1 (`P_χ` and `F_χ`, line 228) and Lemma 4.3; G32
v1.0.1 `s0_supplier_primitive_comparison` and `s0_part_invariant_rank`. -/
structure SupplierMarkedPrimitiveRange
    {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) {k : ℕ} (A : Over (Spec ↧ℂ))
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m))
    (JC : Over (Spec ↧ℂ)) [IsIntegral JC.left] [Smooth JC.hom] [IsProjective JC.hom]
    (jC : R.C₀ ⟶ JC) (π : JC ⟶ A) where
  deck : S.H → Module.End ℚ (HQ JC 1)
  hInvariant : ∀ x : HQ JC 1,
    homPullback jC 1 x ∈ LinearMap.range (homPullback R.qC 1) ↔
      ∀ u, S.χ u = 1 → deck u x = x
  hDeck : ∀ (u : S.H) y (x : HQ JC 1),
    homPullback R.qC 1 y = homPullback jC 1 x →
    homPullback R.qC 1 (homPullback (R.a ((QuotientGroup.mk u)⁻¹)) 1 y) =
      homPullback jC 1 (deck u x)
  hPrimitive : LinearMap.range (homPullback π 1) =
    (⨅ u, ⨅ (_ : S.χ u = 1), LinearMap.eqLocus (deck u) LinearMap.id) ⊓
      ⨅ u, ⨅ (_ : S.χ u = Multiplicative.ofAdd 1),
        LinearMap.ker (Polynomial.aeval (deck u) (Polynomial.cyclotomic S.m ℚ))
  hScalar : ∀ (u : S.H) v, deck u (homPullback π 1 v) =
    homPullback π 1 (cyc_scalar coords (SupplierDeterminant.supplier_fieldValue S u) v)

/-- **L2.** Every system of curve models has a tower prefix of every height: power quotient,
symmetric power, descent and residual deck.
Source: Schoen, Compositio Math. 65 (1988), §1 and Lemmas 2.4-2.5; G32 v1.0.1
`jointSelectedPrefix_exists` minus the native models (`selectedCurveQuotientRows`,
`g32n_selected_power_quotients`, `g32w_selectedCoverDescent`, `g32w_selectedResidualDeck`). -/
def SupplierChartPrefixOfModels : Prop :=
  ∀ {G : Type} [Group G] [Finite G] {n : ℕ}
    {cover : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (M : SupplierChartCurveModels cover S) (h : ℕ), Nonempty (SupplierChartPrefix M h)

/-- **L3.** Schoen's `r` paired blow-ups along the branch loci give a paired normalization tower
over every prefix.
Source: Schoen, Compositio Math. 65 (1988), Lemmas 2.4-2.5; G34 v1.5 (weil-qsqrt3-v1.5.tex),
Lemma 4.4; G32 v1.0.1 `jointSelectedOrientedPositiveData`, `g32l4_paired_blowup_regularity_aux`. -/
def SupplierChartNormalizationOfPrefix : Prop :=
  ∀ {G : Type} [Group G] [Finite G] {n : ℕ}
    {cover : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    {M : SupplierChartCurveModels cover S} (E : SupplierChartBranchEnumeration M)
    (P : SupplierChartPairing S) {h : ℕ} (Pre : SupplierChartPrefix M h),
    Nonempty (SupplierChartNormalization E P Pre)

/-- **L4b (T14 application).** Every tower with `r > 0` blow-ups, exponents in `(0, m)` and the
genus count `2k + 2 = 2 g(Z) + #branch` carries the T14 exports in Schoen degree `2k = h + 1`.
The genus count is needed: on a tower of the wrong height (`h + 1 = 2k'` with `k' ≠ k`, for
example the L2/L3 tower at height `rank + 1`) the `Φ_m`-part of `H^{2k'}(W₀)` vanishes
(Chevalley-Weil: each eigenspace `V_a` of `H¹(Y)` has dimension `2k < 2k'`), so the exports fail;
`markedSchoenBridge_ofParts_wrong_height` shows the hypothesis excludes that tower.
Like L4c it takes the Abel-map frame `(A, coords, f, hf : SupplierAbelMapSpec R A coords f)`,
which the bridge holds from G5 (`supplier_abelMapSpec_of_marked`); route analysis decision (ii).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), `lem:schoenR` (lines 256-264); G32 v1.0.1 steps 14-17
(`jointSelectedBasis_exists`, `jointPositivePairExports_of_data`, `jointSelectedP3aClasses`,
`g32t14_positive_native`). -/
def SupplierChartPositiveExportsOfTower : Prop :=
  ∀ {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) (k : ℕ), 0 < k → h + 1 = 2 * k →
    ∀ (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m)) (f : R.Y ⟶ A),
    SupplierChartExponentBounds S → SupplierChartGenusCount R k →
    SupplierAbelMapSpec R A coords f → 0 < R.r → SupplierChartPositiveExports R k

/-- **L5a-b (U17 application).** Every tower with no blow-ups, exponents in `(0, m)` and the genus
count carries the U17 exports in Schoen degree `2k = h + 1`. The genus count is needed: when
`h + 1 ≠ 2 g(Z) - 2` the canonical-divisor slice is empty and the exports fail. Like L5c it takes the
Abel-map frame `(A, coords, f, hf : SupplierAbelMapSpec R A coords f)` supplied by G5; route analysis
decision (ii). Source: Schoen, Compositio Math. 65 (1988), §2; G32 v1.0.1 steps 10-13
(`jointSelectedZeroGeometry_exists`, `jointSelectedZeroClass_exists`,
`jointSelectedZeroSigned_projective`, `jointZeroPairNative_of_signed`). -/
def SupplierChartZeroExportsOfTower : Prop :=
  ∀ {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) (k : ℕ), 0 < k → h + 1 = 2 * k →
    ∀ (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m)) (f : R.Y ⟶ A),
    SupplierChartExponentBounds S → SupplierChartGenusCount R k →
    SupplierAbelMapSpec R A coords f → R.r = 0 → SupplierChartZeroExports R k

/-- **L4c (generic 6a, Theorem 2.0 on `Y^{2k}`).** On a tower with `r > 0`, the exponent bounds,
the genus count, an Abel map to a `2k`-dimensional cyclotomic factor and the T14 exports give
`U ⊆` cycle span. The chart form of `s4_selected_tower_curve_cycles`.
Source: Schoen, Compositio Math. 65 (1988), Theorem 2.0; G34 v1.5 (weil-qsqrt3-v1.5.tex),
Lemma 4.4 and `lem:schoenR`; `s4_selected_tower_curve_cycles`,
`s4_chain_selected_supported_basis_aux`. -/
def SupplierChartTowerCurveCycles : Prop :=
  ∀ {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) (k : ℕ) (_hk : 0 < k) (_hdegree : h + 1 = 2 * k)
    [IsIntegral (g3_power R.Y (h + 1)).left] [Smooth (g3_power R.Y (h + 1)).hom]
    [IsProjective (g3_power R.Y (h + 1)).hom]
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m)) (f : R.Y ⟶ A),
    SupplierChartExponentBounds S → SupplierChartGenusCount R k →
    SupplierAbelMapSpec R A coords f → 0 < R.r → SupplierChartPositiveExports R k →
    supplierChart_invariantPrimitive R k ≤ cfd_cycleSpan (g3_power R.Y (h + 1)) k

/-- **L5c (generic 6b).** The same conclusion when `r = 0`, from the U17 exports.
Source: Schoen, Compositio Math. 65 (1988), Theorem 2.0 (case without blow-ups); G34 v1.5
(weil-qsqrt3-v1.5.tex), Lemma 4.4; `s4_chain_selected_zero_pair_supported_basis_aux`,
`s4_selected_quotient_basis_cycles`. -/
def SupplierChartZeroCurveCycles : Prop :=
  ∀ {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) (k : ℕ) (_hk : 0 < k) (_hdegree : h + 1 = 2 * k)
    [IsIntegral (g3_power R.Y (h + 1)).left] [Smooth (g3_power R.Y (h + 1)).hom]
    [IsProjective (g3_power R.Y (h + 1)).hom]
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m)) (f : R.Y ⟶ A),
    SupplierChartExponentBounds S → SupplierChartGenusCount R k →
    SupplierAbelMapSpec R A coords f → R.r = 0 → SupplierChartZeroExports R k →
    supplierChart_invariantPrimitive R k ≤ cfd_cycleSpan (g3_power R.Y (h + 1)) k

/-- **L6 (form bridge).** G32's conclusion form (`U ⊆` cycle span on `Y^{h+1}`) gives the
`htransfer` inclusion of `supplier_retained_primitive_algebraic_of_transfer` (both are the
`Φ_m`-kernel of the residual generator, before and after `q₀^*`).
Source: Schoen, Compositio Math. 65 (1988), §1, Lemmas 1.1-1.2; `s4_invariantPrimitive`
(`SchoenTransferDefs.lean`) and `supplier_retained_primitive_algebraic_of_transfer`. -/
def SupplierHTransferOfInvariantPrimitive : Prop :=
  ∀ {G : Type} [Group G] [Finite G] {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} {S : SupplierChartData G}
    (R : SupplierCyclicChartTower D S h) (k : ℕ) (_hk : 0 < k) (_hdegree : h + 1 = 2 * k)
    [IsIntegral (g3_power R.Y (h + 1)).left] [Smooth (g3_power R.Y (h + 1)).hom]
    [IsProjective (g3_power R.Y (h + 1)).hom],
    supplierChart_invariantPrimitive R k ≤ cfd_cycleSpan (g3_power R.Y (h + 1)) k →
      SupplierHTransfer R k

/-- **G7 (Galois twist invariance).** `cyc_Algebraic` does not change when cyclotomic coordinates
are twisted by a field automorphism `σ` of `ℚ(ζ_m)` in every coordinate. The twisted coordinates
`e.trans (piCongrRight σ)` are the body of `cyc_twist σ e` (`CyclotomicCoordinates.lean`), so this
statement is an instance of its `cyc_Algebraic_twist_iff`. Source: Schoen, Compositio Math. 65
(1988), §1 and Corollary 3.1 (the determinant classes of all embeddings together); G34 v1.5
(weil-qsqrt3-v1.5.tex), §4.1, line 230 (`W_F(P) ⊗ ℂ = ⊕_t det V_t`). -/
def CycAlgebraicTwistInvariant : Prop :=
  ∀ {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (cup : CupProduct X) {m k : ℕ} (σ : cyc_Field m ≃ₐ[ℚ] cyc_Field m)
    (e : HQ X 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field m)),
    cyc_Algebraic cup (e.trans (LinearEquiv.piCongrRight fun _ => σ.toLinearEquiv)) ↔
      cyc_Algebraic cup e

#print axioms SupplierCyclicChartTower.ofParts
#print axioms supplierChart_invariantPrimitive
#print axioms SupplierChartPositiveExports
#print axioms SupplierChartZeroExports
#print axioms SupplierChartTowerCurveCycles
#print axioms SupplierHTransferOfInvariantPrimitive

end SupplierSchoenRoute

end HodgeLean.Foundations.Program
