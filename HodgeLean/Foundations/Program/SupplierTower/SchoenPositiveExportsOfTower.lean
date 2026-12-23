module

public import HodgeLean.Foundations.Program.SupplierTower.SchoenPositiveExportsOfTowerProofs
public import HodgeLean.Foundations.Program.G34Native.SupplierTowerSlicedComponent
public import HodgeLean.Foundations.Program.SchoenC3.Tower.SupplierC3Tower

/-!
# The generic L4b holder (T14 application at every supplier tower)

`supplierChartPositiveExportsOfTower_holds : SupplierChartPositiveExportsOfTower`, for every finite
group, chart and tower: on a tower with `0 < R.r` paired blow-ups, `0 < k`, `h + 1 = 2k`, the
exponent bounds, the genus count and an Abel-map frame `(A, coords, f, hf)`, the tower carries the
T14 exports `SupplierChartPositiveExports R k`. The premise `0 < R.r` is the statement's own
(the route never uses the case `r = 0`); no final takes `hr`.

Claimed (implication from the four steps below, the C3 numerical step and U3 (b)):
* `supplierTower_finalW_integral`, `supplierTower_finalW_projective`,
  `supplierTowerTotalMap_spec`: the final stage and the total map (bodies here, from the tower's
  own fields);
* `supplierTower_positiveFinalExports`: the second conjunct of the exports, from the oriented
  traces, U3 (b) `supplierTowerSlicedComponent_exists` (GS's generic body), the component class,
  the C3 numerical step `SchoenC3Tower.supplier_c3_numerical_of_c3` and the orbit basis;
* `supplierChartPositiveExportsOfTower_holds`: the holder.

The steps:
1. `supplierTower_exceptionalPrimitive` (`G32SchoenRouteInstanceOpenProofs.lean:107`);
2. `supplierTowerOrientedTrace_exists` (`G32SchoenRouteFinalTraces.lean:197`);
3. `supplierTowerComponentClass_exists` (`G32SchoenRouteOrbitBasis.lean:74`);
4. `supplierTower_positiveBasis_of_degree` (`G32SchoenRouteOrbitBasis.lean:321`).

No special case for the G32 chart. The contract check against `Prop46.markedSchoenInput_of_route`
is in `HodgeLean.Papers.G34.Assembly.Prop46SchoenPositiveExportsChecks`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped BigOperators Manifold ContDiff TensorProduct

namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.SupplierSchoenRoute

attribute [local instance] SupplierCyclicChartTower.integralW SupplierCyclicChartTower.projectiveW
attribute [local instance] SupplierPairedNormalization.inst20
  SupplierPairedNormalization.inst21 SupplierPairedNormalization.inst22
  SupplierPairedNormalization.inst23 SupplierPairedNormalization.inst24
attribute [local instance] SupplierTowerSlicedComponent.hQ

/-- **Step 1: exceptional primitive vanishing** (the first conjunct of the T14 exports,
`hExceptionalPrimitive`). On every paired blow-up stage of a supplier tower, a primitive deck
eigenvector on the preimage of the exceptional locus vanishes. Generic retype of
`g32SchoenRoute_exceptionalPrimitive`.
Source: G32 v0.16, Lemma 4.3 (`s2cv3_exceptional_primitive_aux`); Schoen, Compositio Math. 65
(1988), Lemma 2.6 (citation not checked against the text). -/
theorem supplierTower_exceptionalPrimitive {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    (hexp : SupplierChartExponentBounds S) (hgenus : SupplierChartGenusCount R k) :
    letI := R.tower.inst20
    letI := R.tower.inst21
    letI := R.tower.inst22
    letI := R.tower.inst23
    letI := R.tower.inst24
    ∀ i : Fin R.r,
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
            v = 0 :=
  SchoenPositiveExportsOfTowerProofs.supplierTower_exceptionalPrimitive_aux S R k hk hdegree hexp
    hgenus

/-- **Step 2: oriented traces exist at every supplier tower.** Generic retype of
`g32TowerOrientedTrace_exists` (G32's `jointSelectedOrientedTrace_exists` with `P.k` replaced by
`k` and `hselected` by `hdegree`).
Source: G32 v1.0.1 step 15 (`g32n_selected_joint_traces`, `g32n_projective_middle_perfect`,
`selectedTower_native_point_classes`); Schoen, Compositio Math. 65 (1988), pp. 15-18
(citation not checked against the text). -/
theorem supplierTowerOrientedTrace_exists {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    (hexp : SupplierChartExponentBounds S)
    (W : Over (Spec ↧ℂ)) [IsIntegral W.left] [IsProjective W.hom]
    (eFinal : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W)
    (f : ∀ i, s2b_normalizationOver (R.tower.B i) (R.tower.η i) ⟶ R.W₀)
    (hf : f 0 = R.tower.eW.hom ∧ ∀ i : Fin R.r, f i.succ = R.tower.w i ≫ f i.castSucc) :
    Nonempty (SupplierTowerOrientedTrace S R k W eFinal f) :=
  SchoenPositiveExportsOfTowerProofs.supplierTowerOrientedTrace_exists_aux S R k hk hdegree hexp
    W eFinal f hf

/-- **Step 3: normalized class of the final component.** The component cycle of a sliced final
component has a unique normalized cycle class of codimension `k`. Generic retype of
`g32TowerComponentClass_exists` (G32's `jointSelectedComponentClass_exists`). Source: G32 v1.0.1
step 16; Schoen, Compositio Math. 65 (1988), Lemma 2.6 (citation not checked against the text);
Fulton, Intersection Theory, second edition (1998), §19.1-19.2. -/
theorem supplierTowerComponentClass_exists {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hdegree : h + 1 = 2 * k)
    (hexp : SupplierChartExponentBounds S)
    (W : Over (Spec ↧ℂ)) [IsIntegral W.left] [IsProjective W.hom]
    (eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W)
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr) :
    ∃! c : s2e_supportedClass W (s2e_componentCycle C.ι ℚ) k,
      a3b4_IsCycleClass W.hom (s2e_componentCycle C.ι ℚ) k c :=
  SchoenPositiveExportsOfTowerProofs.supplierTowerComponentClass_exists_aux S R k hdegree hexp
    W eWr C

/-- **Step 4: orbit-cycle basis from the normal Euler degree.** Once the final stage, the oriented
traces `T` and the sliced final component `C` are fixed, a normalized class `c` of the component and
a degree functional nonzero on its normal Euler class give the orbit-cycle basis of the `Φ_m`-kernel
of `d₀^*` with its classes on `W` and `W₀`. Generic retype of
`g32SchoenRoute_positiveBasis_of_degree` (G32's `jointSelectedBasis_exists` with
`ResidueSelected.jointSelectedP3aClasses`, G32's primitive part replaced by the Abel-map frame).
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), `lem:schoenR` (lines 256-264); Schoen, Compositio Math. 65
(1988), Lemmas 2.6-2.8 and Sublemma 2.7 (citation not checked against the text); G32 v1.0.1 steps
16-17. -/
theorem supplierTower_positiveBasis_of_degree {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m)) (f : R.Y ⟶ A)
    (hexp : SupplierChartExponentBounds S) (hgenus : SupplierChartGenusCount R k)
    (hf : SupplierAbelMapSpec R A coords f)
    (W : Over (Spec ↧ℂ)) [IsIntegral W.left] [IsProjective W.hom]
    (eWr : s2b_normalizationOver (R.tower.B (Fin.last R.r)) (R.tower.η (Fin.last R.r)) ≅ W)
    (tf : ∀ i, s2b_normalizationOver (R.tower.B i) (R.tower.η i) ⟶ R.W₀)
    (htf : tf 0 = R.tower.eW.hom ∧ ∀ i : Fin R.r, tf i.succ = R.tower.w i ≫ tf i.castSucc)
    (T : SupplierTowerOrientedTrace S R k W eWr tf)
    (C : SupplierTowerSlicedComponent S R k hdegree W eWr)
    (c : s2e_supportedClass W (s2e_componentCycle C.ι ℚ) k)
    (hc : a3b4_IsCycleClass W.hom (s2e_componentCycle C.ι ℚ) k c)
    (degree : Cohomology ℚ (TopCat.of (ComplexPoint C.Q)) (2 * k) →ₗ[ℚ] ℚ)
    (hEuler : degree (s2e_normalEuler C.ι k c) ≠ 0) :
    let H₀ := Cohomology ℚ (TopCat.of (ComplexPoint R.W₀)) (2 * k)
    let δ := eWr.inv ≫ R.tower.d (Fin.last R.r) ≫ eWr.hom
    let φ := eWr.inv ≫ tf (Fin.last R.r)
    ∃ (a : Fin (Nat.totient S.m) → Fin S.m → ℚ)
      (v : Fin (Nat.totient S.m) → H₀),
      LinearIndependent ℚ v ∧
      Submodule.span ℚ (Set.range v) = LinearMap.ker
        (Polynomial.aeval (s2e_pullback ℚ R.d₀.hom (2 * k)) (Polynomial.cyclotomic S.m ℚ)) ∧
      (∀ j,
        let oc := s2e_rationalOrbitCycle C.ι δ S.m (a j)
        (∀ x ∈ oc.support, Order.coheight x = k) ∧
        (∀ x ∈ (a1p_pushforward φ.left oc).support, Order.coheight x = k) ∧
        ∃ cr, a3b4_IsCycleClass W.hom oc k cr ∧
        ∃ c₀, a3b4_IsCycleClass R.W₀.hom (a1p_pushforward φ.left oc) k c₀ ∧
          T.G (s2e_classToAbsolute W oc k cr) = v j ∧
          s2e_classToAbsolute R.W₀ (a1p_pushforward φ.left oc) k c₀ = v j) ∧
      ∀ ζ : ℂ, IsPrimitiveRoot ζ S.m →
        (∃ u : ℂ ⊗[ℚ] H₀, u ≠ 0 ∧
          (s2e_pullback ℚ R.d₀.hom (2 * k)).baseChange ℂ u = ζ • u) ∧
        (∀ u : ℂ ⊗[ℚ] H₀,
          (s2e_pullback ℚ R.d₀.hom (2 * k)).baseChange ℂ u = ζ • u →
          ∃ b : Fin (Nat.totient S.m) → ℂ,
            u = ∑ j, b j • TensorProduct.tmul ℚ (1 : ℂ) (v j)) :=
  SchoenPositiveExportsOfTowerProofs.supplierTower_positiveBasis_of_degree_aux S R k hk hdegree
    A coords f hexp hgenus hf W eWr tf htf T C c hc degree hEuler

/-- The total map of a supplier tower starts at `eW` and composes along the stage maps `w i`.
Source: `s2e_towerTotalMap_zero`, `s2e_towerTotalMap_succ`; G32 v1.0.1 step 14. -/
theorem supplierTowerTotalMap_spec {G : Type} [Group G] [Finite G] {S : SupplierChartData G}
    {n h : ℕ} {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h) :
    supplierTowerTotalMap R 0 = R.tower.eW.hom ∧
      ∀ i : Fin R.r, supplierTowerTotalMap R i.succ =
        R.tower.w i ≫ supplierTowerTotalMap R i.castSucc :=
  ⟨s2e_towerTotalMap_zero (fun i => s2b_normalizationOver (R.tower.B i) (R.tower.η i))
      R.tower.eW.hom R.tower.w,
    fun i => s2e_towerTotalMap_succ (fun i => s2b_normalizationOver (R.tower.B i) (R.tower.η i))
      R.tower.eW.hom R.tower.w i⟩

/-- The final normalization of a supplier tower is integral: the normalization of the integral
scheme `B_r` in the dominant generic point `η_r` (the tower's field `genericDominant`).
Source: Stacks Project, Tag 035E (normalization of an integral scheme); G32 v1.0.1 step 14. -/
theorem supplierTower_finalW_integral {G : Type} [Group G] [Finite G] {S : SupplierChartData G}
    {n h : ℕ} {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h) :
    IsIntegral (supplierTowerFinalW R).left := by
  haveI : ∀ i, IsDominant (R.tower.η i) := R.tower.genericDominant
  change IsIntegral (R.tower.η (Fin.last R.r)).normalization
  infer_instance

/-- The final normalization of a supplier tower is projective (the tower's field
`normalizationProjective` at the last stage).
Source: G32 v1.0.1 step 14 (`G32Native.selectedTower_projective`); Hartshorne, Algebraic Geometry
(1977), II.5.16 (citation not checked against the text). -/
theorem supplierTower_finalW_projective {G : Type} [Group G] [Finite G] {S : SupplierChartData G}
    {n h : ℕ} {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h) :
    IsProjective (supplierTowerFinalW R).hom :=
  R.tower.normalizationProjective (Fin.last R.r)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
/-- **T14 final-stage exports at a supplier tower** (the second conjunct of
`SupplierChartPositiveExports`): the final blow-up `W`, the transfer `G`, the `P^k` slice and the
orbit-cycle basis of the `Φ_m`-kernel of `d₀^*`. From the oriented traces (step 2), U3 (b)
`supplierTowerSlicedComponent_exists`, the component class (step 3), the C3 numerical step
`SchoenC3Tower.supplier_c3_numerical_of_c3` and the orbit basis (step 4). Source: G34 v1.5
(weil-qsqrt3-v1.5.tex), `lem:schoenR` (lines 256-264); Schoen, Compositio Math. 65 (1988), Lemmas
2.3-2.8 and Sublemma 2.7 (citation not checked against the text); G32 v1.0.1 steps 14-17. -/
theorem supplierTower_positiveFinalExports {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) {n h : ℕ}
    {D : G34Native.GaloisCurveCover G n} (R : SupplierCyclicChartTower D S h)
    (k : ℕ) (hk : 0 < k) (hdegree : h + 1 = 2 * k)
    (A : Over (Spec ↧ℂ)) [GrpObj A] [IsCommMonObj A]
    [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]
    (coords : HQ A 1 ≃ₗ[ℚ] (Fin (2 * k) → cyc_Field S.m)) (f : R.Y ⟶ A)
    (hexp : SupplierChartExponentBounds S) (hgenus : SupplierChartGenusCount R k)
    (hf : SupplierAbelMapSpec R A coords f) (hr : 0 < R.r) :
    letI := R.tower.inst20
    letI := R.tower.inst21
    letI := R.tower.inst22
    letI := R.tower.inst23
    letI := R.tower.inst24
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
            u = ∑ j, b j • TensorProduct.tmul ℚ (1 : ℂ) (v j)) := by
  classical
  letI := supplierTower_finalW_integral R
  letI := supplierTower_finalW_projective R
  have hspec := supplierTowerTotalMap_spec R
  obtain ⟨T⟩ := supplierTowerOrientedTrace_exists S R k hk hdegree hexp (supplierTowerFinalW R)
    (Iso.refl _) (supplierTowerTotalMap R) hspec
  obtain ⟨C⟩ := supplierTowerSlicedComponent_exists S R k hdegree hexp hgenus hr
    (supplierTowerFinalW R) (Iso.refl _)
  have hclass := supplierTowerComponentClass_exists S R k hdegree hexp (supplierTowerFinalW R)
    (Iso.refl _) C
  obtain ⟨c, hc, -⟩ := hclass
  have hdeg := SchoenC3Tower.supplier_c3_numerical_of_c3 R C c hc hr
  obtain ⟨degree, hEuler⟩ := hdeg
  refine ⟨supplierTowerFinalW R, Iso.refl _, supplierTowerTotalMap R, hspec.1, hspec.2,
    inferInstance, inferInstance, inferInstance, inferInstance,
    T.trr, T.tr₀, T.h_T15_final, T.h_T15_initial, T.h_T16_final_point, T.h_T16_initial_point,
    T.G, T.h_T18_adjoint, T.h_T18_retraction, T.h_T18_deck,
    C.Q, C.hQ, C.eQ, C.ℓ, C.ι, C.slice_immersion, C.component_immersion, C.square,
    C.avoidance, ?_⟩
  exact supplierTower_positiveBasis_of_degree S R k hk hdegree A coords f hexp hgenus hf
    (supplierTowerFinalW R) (Iso.refl _) (supplierTowerTotalMap R) hspec T C c hc degree hEuler

/-- **L4b (T14 application), the holder.** On every tower over every chart of every finite group,
with `0 < R.r`, `0 < k`, `h + 1 = 2k`, the exponent bounds, the genus count and an Abel-map frame
`(A, coords, f, hf)`, the tower carries the T14 exports `SupplierChartPositiveExports R k`: the
exceptional primitive vanishing (step 1) and the final-stage exports
`supplierTower_positiveFinalExports`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), `lem:schoenR` (lines 256-264); Schoen, Compositio
Math. 65 (1988), Lemmas 2.3-2.8 (citation not checked against the text); G32 v1.0.1 steps 14-17
(`g32SchoenRoute_positiveExportsOfTower_aux`, template). -/
theorem supplierChartPositiveExportsOfTower_holds : SupplierChartPositiveExportsOfTower := by
  intro G _ _ n h D S R k hk hdegree A _ _ _ _ _ coords f hexp hgenus hf hr
  exact And.intro (supplierTower_exceptionalPrimitive S R k hk hdegree hexp hgenus)
    (supplierTower_positiveFinalExports S R k hk hdegree A coords f hexp hgenus hf hr)

#print axioms supplierChartPositiveExportsOfTower_holds

end HodgeLean.Foundations.Program.SupplierTower
