module

public import HodgeLean.Foundations.Program.G34Native.SupplierSchoenRouteDefs
public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SupplierTower.SelectedCurveQuotientRows
public import HodgeLean.Foundations.Program.SupplierTower.ZeroPairPowerEtale
public import HodgeLean.Foundations.Program.SupplierTower.ZeroPairComponent
public import HodgeLean.Foundations.Program.SupplierTower.PrimitiveNonzeroGenerator
public import HodgeLean.Foundations.Program.SupplierTower.CanonicalWholeKernelBasis
public import HodgeLean.Foundations.Library.JointSelected.JointSelectedSymmetricQuotient
public import HodgeLean.Foundations.Program.G32Native.CanonicalConormalFrames
public import HodgeLean.Foundations.Program.G32Native.CanonicalComponentClass
public import HodgeLean.Foundations.Program.G32Native.CanonicalPrimitiveNonzero
public import HodgeLean.Foundations.Program.G32Native.SelectedCanonicalOrbitClasses
public import HodgeLean.Foundations.Program.SchoenCycleU1
public import HodgeLean.Foundations.Program.SchoenCycleCanonicalGraphAlgebraic
public import HodgeLean.Foundations.Program.SchoenCycleC2PowerDimensionHelpers
public import HodgeLean.Foundations.Program.SchoenCycleC2ProjectiveCoheightHelpers

/-!
# Zero-pair exports at a supplier-chart tower

Group-generic copy, over `S : SupplierChartData G`, of the zero-section exports at a G32
tower, stated there over `S : g32p_Supplier`. The proofs are the originals
with the supplier retyped (`S.toChart ↦ S`, `g32p_exponents S ↦ supplier_chart_exponents S`) and the G32-typed
suppliers replaced by their `SupplierTower` copies (`selectedCurveQuotientRows`, `g32w09_power_etale`,
`g32n_zeroPairComponent`, `generator_period`, `pf_canonical_whole_kernel_basis`). The original is unchanged and not
imported. The signed normal Euler row `SupplierTowerZeroSigned` stays a hypothesis of
`supplierTower_zeroExports_of_signed`; its supplier is unit U-L5a-b.2.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped BigOperators Manifold ContDiff TensorProduct

namespace HodgeLean.Foundations.Program.SupplierTower
open HodgeLean.Foundations.Library.JointSelected

open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.SupplierSchoenRoute

attribute [local instance] SupplierCyclicChartTower.integralY
  SupplierCyclicChartTower.smoothY SupplierCyclicChartTower.projectiveY
  SupplierCyclicChartTower.integralZ SupplierCyclicChartTower.smoothZ
  SupplierCyclicChartTower.projectiveZ SupplierCyclicChartTower.integralW
  SupplierCyclicChartTower.projectiveW SupplierCyclicChartTower.integralB
  SupplierCyclicChartTower.smoothB SupplierCyclicChartTower.projectiveB
  SupplierCyclicChartTower.integralC SupplierCyclicChartTower.smoothC
  SupplierCyclicChartTower.projectiveC
  SupplierCyclicChartTower.finiteQ SupplierCyclicChartTower.finiteGamma
  SupplierCyclicChartTower.finiteBeta SupplierCyclicChartTower.finiteP

/-- The tower's symmetric quotient `γ : Z^(h+1) → B₀`, indexed by `2k` along `hdegree`. The
Part-free form of `jointSelectedSymmetricQuotient`.
Source: G32 v1.0.1 step 10 (`jointSelectedSymmetricQuotient`). -/
def supplierTowerSymmetricQuotient {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k) :
    JointSelectedSymmetricQuotient R.Z R.B₀ (2 * k) :=
  hdegree ▸ ({
    «γ» := R.«γ»
    finiteγ := inferInstance
    surjectiveγ := R.gamma_surjective
    invariantγ := R.gamma_invariant
    quotientγ := R.gamma_universal } : JointSelectedSymmetricQuotient R.Z R.B₀ (h + 1))

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- **Canonical zero-pair geometry at a supplier-chart tower.** The étale descent `β₀`, the canonical slice
`ℓ : P^k → B₀` and its component `Q ≅ P^k` in `W₀` with disjoint deck orbits covering the
preimage. The supplier-chart form of G32's `G32JointZeroGeometry`.
Source: Schoen, Compositio Math. 65 (1988), §2 (the case without blow-ups). -/
structure SupplierTowerZeroGeometry {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k) where
  etale : Etale R.β₀.left
  [smoothZ : SmoothOfRelativeDimension 1 R.Z.hom]
  [smoothB : SmoothOfRelativeDimension (k + k) R.B₀.hom]
  [smoothW : SmoothOfRelativeDimension (k + k) R.W₀.hom]
  Q : Over (Spec ↧ℂ)
  [integralQ : IsIntegral Q.left]
  [projectiveQ : IsProjective Q.hom]
  [smoothQ : SmoothOfRelativeDimension k Q.hom]
  ℓ : Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ)) ⟶ R.B₀
  eQ : Q ≅ Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ))
  ι : Q ⟶ R.W₀
  immersionℓ : IsClosedImmersion ℓ.left
  immersion : IsClosedImmersion ι.left
  square : ι ≫ R.β₀ = eQ.hom ≫ ℓ
  disjoint : ∀ s t : Fin S.m, s ≠ t → Disjoint
    (Set.range (ι ≫ (End.of R.d₀.hom ^ s.val).asHom).left)
    (Set.range (ι ≫ (End.of R.d₀.hom ^ t.val).asHom).left)
  union : R.β₀.left ⁻¹' Set.range ℓ.left =
    ⋃ t : Fin S.m, Set.range (ι ≫ (End.of R.d₀.hom ^ t.val).asHom).left
  hd : Module.finrank ℂ (b3_HolForm (Fin 1 → ℂ) (ComplexPoint R.Z)) = k + 1
  hg : ((2 * k : ℕ) : ℤ) =
    2 * (Module.finrank ℂ (b3_HolForm (Fin 1 → ℂ) (ComplexPoint R.Z)) : ℤ) - 2
  canonical :
    letI : FiniteDimensional ℂ (b3_HolForm (Fin 1 → ℂ) (ComplexPoint R.Z)) :=
      Module.finite_of_finrank_pos (by rw [hd]; omega)
    Point.map ℓ = fun p => s2e_canonicalQuotientPoint R.Z R.B₀ (2 * k)
      (supplierTowerSymmetricQuotient S R k hdegree).γ hg
      ((s2e_finiteDimensionalProjectivePointEquiv k hd).symm p)

attribute [local instance] SupplierTowerZeroGeometry.integralQ
  SupplierTowerZeroGeometry.projectiveQ SupplierTowerZeroGeometry.smoothQ

/-- On a tower with `R.r = 0` the exponent list of `S` is empty (the branch enumeration `σ`
matches `2r` with its length).
Source: G32 v1.0.1 step 10 (`jointSelectedZeroGeometry_exists`, first lines). -/
theorem supplierTower_exponents_eq_nil {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (hr : R.r = 0) : supplier_chart_exponents S = [] := by
  have hlen := Fintype.card_congr R.σ
  simp only [Fintype.card_fin, hr, Nat.mul_zero] at hlen
  exact List.length_eq_zero_iff.mp hlen.symm

set_option maxHeartbeats 400000 in
/-- **The zero-pair geometry exists at a supplier-chart tower without blow-ups.** The supplier-chart form of the Part-free
G32's `jointSelectedZeroGeometry_exists`.
Source: Schoen, Compositio Math. 65 (1988), §2; G32 v1.0.1 steps 10-11
(`jointSelectedZeroGeometry_exists`). -/
theorem supplierTowerZeroGeometry_exists {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k) (hgenus : SupplierChartGenusCount R k)
    (hr : R.r = 0) : Nonempty (SupplierTowerZeroGeometry S R k hdegree) := by
  classical
  let : ChartedSpace ℂ (rsq_Quot S.χ.ker D.C) := R.chartY
  let : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.χ.ker D.C) := R.manifoldY
  let chartZ' : ChartedSpace ℂ (rsq_Quot S.H D.C) := R.chartZ
  let manifoldZ' : IsManifold 𝓘(ℂ, ℂ) ω (rsq_Quot S.H D.C) := R.manifoldZ
  have hEmpty := supplierTower_exponents_eq_nil S R hr
  have hgenus' : 2 * k + 2 =
      2 * Module.finrank ℂ (b3_HolForm ℂ (rsq_Quot S.H D.C)) + 2 * R.r := by
    have hlen := Fintype.card_congr R.σ
    simp only [Fintype.card_fin] at hlen
    unfold SupplierChartGenusCount at hgenus
    rw [hlen]
    exact hgenus
  obtain ⟨hZ, hd, hg⟩ := s2e_chain_unramified_native_genus
    R.Z R.dimZ R.eZ k R.r hr hgenus'
  let := hZ
  let e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m) :=
    QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
  obtain ⟨_, hpsurj, hporbit⟩ := SupplierTower.selectedCurveQuotientRows S R.Y R.Z D.C R.a R.p₀ R.a_over
    R.eY R.eZ R.p_square R.point_action
  let K := supplierTowerSymmetricQuotient S R k hdegree
  let := K.finiteγ
  obtain ⟨ell, hcanonical⟩ := s2e_canonicalProjective_algebraize
    R.Z R.B₀ (2 * k) k K.γ K.invariantγ hg hd
  have himm := s2e_chain_canonical_immersion R.Z R.B₀ k K.γ
    K.surjectiveγ K.invariantγ K.quotientγ hg hd ell hcanonical
  have het : Etale R.β₀.left :=
    SupplierTower.g32w09_power_etale S R.Y R.Z R.W₀ R.B₀ R.a e R.a_one R.a_mul R.a_injective
      R.p₀ R.a_over hpsurj hporbit D.C R.eY R.point_action R.y R.branch
      h (Nat.succ_pos h) R.q₀ R.q_surjective R.q_invariant R.q_universal R.«γ»
      R.gamma_surjective R.gamma_invariant R.gamma_universal R.β₀ R.beta_square
      R.d₀.hom R.deck_over R.generator hEmpty
  obtain ⟨Q, hQi, hQs, hQp, eQ, ι, hι, hsquare, hdis, hunion⟩ :=
    SupplierTower.g32n_zeroPairComponent S R.Y R.Z R.W₀ R.B₀ R.a e R.a_one R.a_mul
      R.p₀ R.a_over hpsurj hporbit D.C R.eY R.point_action R.r R.σ R.y R.branch hr
      h (Nat.succ_pos h) R.q₀ R.q_surjective R.q_invariant R.q_universal R.«γ»
      R.gamma_surjective R.gamma_invariant R.gamma_universal R.β₀ R.beta_square
      R.d₀.hom R.deck_over R.generator het k ell himm
  let := hQi
  let := hQs
  let := hQp
  let := het
  have hB : TopologicalSpace.dim R.B₀.left = k + k := by
    rw [s2e_finite_curve_power_target_dimension R.Z R.B₀ R.dimZ (h + 1)
      R.«γ» R.gamma_surjective, hdegree, two_mul]
  let : SmoothOfRelativeDimension (k + k) R.B₀.hom := by
    rw [← hB]
    infer_instance
  let : SmoothOfRelativeDimension (k + k) R.W₀.hom := by
    rw [← Over.w R.β₀]
    simpa only [Nat.zero_add] using
      smoothOfRelativeDimension_comp 0 (k + k) R.β₀.left R.B₀.hom
  let : SmoothOfRelativeDimension k Q.hom := by
    rw [← s2e_projective_model_dimension Q k eQ]
    infer_instance
  exact ⟨{
    etale := het, Q := Q, ℓ := ell, eQ := eQ, ι := ι
    immersionℓ := himm, immersion := hι, square := hsquare, disjoint := hdis, union := hunion
    hd := hd, hg := hg, canonical := hcanonical }⟩

/-- Transport of the canonical-divisor range row along an equality of power degrees.
Source: G32 v1.0.1 step 11 (`jointSymmetricQuotient_range_transport`). -/
theorem supplierTowerSymmetricQuotient_range_transport
    (Z B : Over (Spec ↧ℂ)) [IsIntegral Z.left] [Smooth Z.hom]
    [SmoothOfRelativeDimension 1 Z.hom] [IsProjective Z.hom]
    {n m : ℕ} (h : n = m) (K : JointSelectedSymmetricQuotient Z B n)
    (k : ℕ) (ℓ : Over.mk (ProjectiveSpace.toBase (Fin (k + 1)) (Spec ↧ℂ)) ⟶ B)
    (hrange : ∀ b : ComplexPoint B, b ∈ Set.range (Point.map ℓ) ↔
      ∃ z : Fin m → ComplexPoint Z,
        Point.map (h ▸ K : JointSelectedSymmetricQuotient Z B m).γ (s2_lift m z) = b ∧
        ∃ θ : b3_HolForm (Fin 1 → ℂ) (ComplexPoint Z), θ ≠ 0 ∧
          b4c_divForm (E := Fin 1 → ℂ) (C := ComplexPoint Z)
            (hE := Module.finrank_fin_fun (n := 1) ℂ) θ =
              ∑ t, Finsupp.single (z t) (1 : ℤ)) :
    ∀ b : ComplexPoint B, b ∈ Set.range (Point.map ℓ) ↔
      ∃ z : Fin n → ComplexPoint Z,
        Point.map K.γ (s2_lift n z) = b ∧
        ∃ θ : b3_HolForm (Fin 1 → ℂ) (ComplexPoint Z), θ ≠ 0 ∧
          b4c_divForm (E := Fin 1 → ℂ) (C := ComplexPoint Z)
            (hE := Module.finrank_fin_fun (n := 1) ℂ) θ =
              ∑ t, Finsupp.single (z t) (1 : ℤ) := by
  cases h
  exact hrange

set_option maxHeartbeats 400000 in
/-- **Canonical range row at a supplier-chart tower.** The slice `ℓ` meets exactly the images of the
canonical divisors. The supplier-chart form of the Part-free `jointSelectedZeroGeometry_range`.
Source: Schoen, Compositio Math. 65 (1988), §2; G32 v1.0.1 step 11
(`jointSelectedZeroGeometry_range`). -/
theorem supplierTowerZeroGeometry_range {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k) (U : SupplierTowerZeroGeometry S R k hdegree) :
    letI := U.smoothZ
    ∀ b : ComplexPoint R.B₀, b ∈ Set.range (Point.map U.ℓ) ↔
      ∃ z : Fin (h + 1) → ComplexPoint R.Z,
        Point.map R.«γ» (s2_lift (h + 1) z) = b ∧
        ∃ θ : b3_HolForm (Fin 1 → ℂ) (ComplexPoint R.Z), θ ≠ 0 ∧
          b4c_divForm (E := Fin 1 → ℂ) (C := ComplexPoint R.Z)
            (hE := Module.finrank_fin_fun (n := 1) ℂ) θ =
              ∑ t, Finsupp.single (z t) (1 : ℤ) := by
  let := U.smoothZ
  let K := supplierTowerSymmetricQuotient S R k hdegree
  let := K.finiteγ
  have hrange := s2e_chain_canonical_range_exact R.Z R.B₀ k K.γ
    K.surjectiveγ K.invariantγ K.quotientγ U.hg U.hd U.ℓ U.canonical
  exact supplierTowerSymmetricQuotient_range_transport R.Z R.B₀ hdegree
    ({ «γ» := R.«γ», finiteγ := inferInstance, surjectiveγ := R.gamma_surjective,
       invariantγ := R.gamma_invariant, quotientγ := R.gamma_universal } :
      JointSelectedSymmetricQuotient R.Z R.B₀ (h + 1)) k U.ℓ hrange

/-- **Normalized class of the zero-pair component at a supplier-chart tower.** The supplier-chart form of the Part-free
`jointSelectedZeroClass_exists`.
Source: Fulton, Intersection Theory, §19.1; G32 v1.0.1 step 12 (`jointSelectedZeroClass_exists`). -/
theorem supplierTowerZeroClass_exists {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k) (U : SupplierTowerZeroGeometry S R k hdegree) :
    ∃ c, a3b4_IsCycleClass R.W₀.hom (s2e_componentCycle U.ι ℚ) k c := by
  let : Smooth U.Q.hom := SmoothOfRelativeDimension.smooth k U.Q.hom
  let := U.immersion
  exact g32n_canonical_component_class R.Z R.B₀ R.W₀ U.Q R.dimZ h k
    hdegree R.«γ» R.gamma_surjective R.β₀ U.etale U.eQ U.ι

/-- **Conormal frames of the zero-pair component at a supplier-chart tower.** The supplier-chart form of the Part-free
`jointSelectedZeroFrames`.
Source: Hartshorne, Algebraic Geometry, II.8.17; G32 v1.0.1 step 12 (`jointSelectedZeroFrames`). -/
theorem supplierTowerZeroFrames {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k) (U : SupplierTowerZeroGeometry S R k hdegree) :
    ∀ x : U.Q.left, ∃ V : U.Q.left.Opens, x ∈ V ∧
      Nonempty (Scheme.Modules.restrict (s2c_conormal U.ι.left) V.ι ≅
        (SheafOfModules.free (R := V.toScheme.ringCatSheaf) (Fin k) : V.toScheme.Modules)) := by
  let : Smooth U.Q.hom := SmoothOfRelativeDimension.smooth k U.Q.hom
  let := U.immersion
  exact g32n_canonical_conormal_frames R.Z R.B₀ R.W₀ U.Q R.dimZ h k
    hdegree R.«γ» R.gamma_surjective R.β₀ U.etale U.eQ U.ι

/-- The signed normal Euler row on the zero-pair component: the hyperplane section of
`Q ≅ P^k` is integral with a cycle class `cH`, and the normal Euler class of `c` is
`(-1)^k h^k`. Hypothesis `hSigned` of G32's `jointZeroPairNative_of_signed`, read on the tower.
Source: Schoen, Compositio Math. 65 (1988), Lemma 2.6; G32 v1.0.1 step 13
(`jointSelectedZeroSigned_projective`). -/
def SupplierTowerZeroSigned {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k) (U : SupplierTowerZeroGeometry S R k hdegree)
    (c : s2e_supportedClass R.W₀ (s2e_componentCycle U.ι ℚ) k) : Prop :=
  ∃ hH : IsIntegral (s2c_subscheme U.Q ((s2e_hyperplaneIdeal k).comap U.eQ.hom.left)).left,
    letI := hH
    ∃ cH : s2e_supportedClass U.Q
      (s2e_componentCycle (s2c_subschemeι U.Q ((s2e_hyperplaneIdeal k).comap U.eQ.hom.left)) ℚ) 1,
      a3b4_IsCycleClass U.Q.hom
        (s2e_componentCycle (s2c_subschemeι U.Q ((s2e_hyperplaneIdeal k).comap U.eQ.hom.left)) ℚ)
        1 cH ∧
      s2e_normalEuler U.ι k c = (-1 : ℚ) ^ k •
        s2e_hyperplanePower (TopCat.of (ComplexPoint U.Q))
          (s2e_classToAbsolute U.Q (s2e_componentCycle (s2c_subschemeι U.Q
            ((s2e_hyperplaneIdeal k).comap U.eQ.hom.left)) ℚ) 1 cH) k

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
/-- **U17 exports at a supplier-chart tower from the signed Euler row.** Given the zero-pair geometry, the
component class and its signed normal Euler row, the tower satisfies `SupplierChartZeroExports`.
The supplier-chart form of G32's `jointZeroPairNative_of_signed` (with `selectedZeroPairNative`,
`g32w_canonical_primitive_nonzero` and `canonical_whole_kernel_basis` inlined; the last through
the frame `(A, coords, homPullback f 1, hf)`).
Source: Schoen, Compositio Math. 65 (1988), §2 and Lemma 2.6; Fulton, Intersection Theory, §19.1;
G32 v1.0.1 steps 12-13 (`jointZeroPairNative_of_signed`). -/
theorem supplierTower_zeroExports_of_signed {G : Type} [Group G] [Finite G] (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m)) (f : R.Y ⟶ A)
    (hf : SupplierAbelMapSpec R A coords f)
    (U : SupplierTowerZeroGeometry S R k hdegree)
    (c : s2e_supportedClass R.W₀ (s2e_componentCycle U.ι ℚ) k)
    (hc : a3b4_IsCycleClass R.W₀.hom (s2e_componentCycle U.ι ℚ) k c)
    (hSigned : SupplierTowerZeroSigned S R k hdegree U c) :
    SupplierChartZeroExports R k := by
  classical
  let := U.smoothZ
  let := U.smoothB
  let := U.smoothW
  let : Smooth U.Q.hom := SmoothOfRelativeDimension.smooth k U.Q.hom
  let := U.immersion
  let := U.immersionℓ
  let := U.etale
  let e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m) :=
    QuotientGroup.quotientKerEquivOfSurjective S.χ S.surjective
  obtain ⟨_, hpsurj, hporbit⟩ := SupplierTower.selectedCurveQuotientRows S R.Y R.Z D.C R.a R.p₀ R.a_over
    R.eY R.eZ R.p_square R.point_action
  have hRange := supplierTowerZeroGeometry_range S R k hdegree U
  have hFrames := supplierTowerZeroFrames S R k hdegree U
  obtain ⟨hH, cH, hcH, hEuler⟩ := hSigned
  let := hH
  have htop := G32Native.PrimitiveNonzero.normalized_hyperplane_top_ne_zero U.Q k hk U.eQ
    hH cH hcH
  have hperiod := SupplierTower.generator_period S R.Y R.W₀ R.a e R.a_one R.a_mul
    (h + 1) (Nat.succ_pos h) R.q₀ R.q_surjective R.d₀.hom R.generator
  have hnormal_ne : s2e_normalEuler U.ι k c ≠ 0 := by
    rw [hEuler]
    exact smul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1 : ℚ) ≠ 0))) htop
  have hWeighted : ∀ ζ : ℂ, IsPrimitiveRoot ζ S.m →
      s2e_weightedSum S.m (fun t : ZMod S.m => ζ ^ t.val)
        (fun t : Fin S.m => TensorProduct.tmul ℚ (1 : ℂ)
          (s2e_pullback ℚ ((End.of R.d₀.hom ^ (S.m - t.val)).asHom) (2 * k)
            (s2e_classToAbsolute R.W₀ (s2e_componentCycle U.ι ℚ) k c))) ≠ 0 := by
    intro ζ hζ
    exact G32Native.PrimitiveNonzero.complex_inverse_orbit_ne_zero U.ι R.d₀.hom S.m
      (NeZero.pos S.m) hperiod U.disjoint
      (fun t : ZMod S.m => ζ ^ t.val) (by simp only [ZMod.val_zero, pow_zero]) k c hnormal_ne
  obtain ⟨aa, v, hindep, hspan, hv, heigen⟩ :=
    SupplierTower.pf_canonical_whole_kernel_basis S R.Y R.Z R.W₀ R.B₀ R.dimY R.dimZ R.a e
      R.a_one R.a_mul R.a_injective R.p₀ R.a_over hpsurj hporbit h (Nat.succ_pos h) R.q₀
      R.q_surjective R.q_invariant R.q_universal R.d₀.hom R.generator R.C₀ k hk R.qC
      (fun _ => rfl) coords (homPullback f 1) hf.1 hf.2.1 hf.2.2 hdegree
      (s2e_classToAbsolute R.W₀ (s2e_componentCycle U.ι ℚ) k c) hWeighted
  have hm : 0 < S.m := NeZero.pos S.m
  have hB : TopologicalSpace.dim R.B₀.left = 2 * k := by
    simpa only [two_mul] using
      (SmoothOfRelativeDimension.dim_eq R.B₀.hom (k + k))
  have hclasses := G32Native.selected_canonical_orbit_classes U.ι R.d₀.hom S.m k hm hperiod
    U.disjoint U.eQ U.ℓ R.β₀ R.deck_over U.square hB c hc aa v (fun j => (hv j).symm)
  refine ⟨U.etale, U.smoothZ, U.ℓ, U.immersionℓ, hRange, U.Q, inferInstance, inferInstance,
    inferInstance, U.eQ, U.ι, U.immersion, U.square, U.disjoint, U.union, hFrames, c, hc,
    hH, cH, hcH, hEuler, htop, hWeighted, aa, v, hindep, hspan, hclasses, heigen⟩

#print axioms supplierTowerZeroGeometry_exists
#print axioms supplierTowerZeroGeometry_range
#print axioms supplierTowerZeroClass_exists
#print axioms supplierTowerZeroFrames
#print axioms supplierTower_zeroExports_of_signed
#print axioms SupplierTower.supplierTowerSymmetricQuotient
#print axioms SupplierTower.SupplierTowerZeroGeometry
#print axioms SupplierTower.supplierTower_exponents_eq_nil
#print axioms SupplierTower.supplierTowerSymmetricQuotient_range_transport
#print axioms SupplierTower.SupplierTowerZeroSigned

end HodgeLean.Foundations.Program.SupplierTower
