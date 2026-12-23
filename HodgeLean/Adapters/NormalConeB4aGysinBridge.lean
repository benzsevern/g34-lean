module

public import HodgeLean.Adapters.NormalConeB4aGysinBridgeProofs
public import HodgeLean.Adapters.NormalConeB4aGysinBaseChangeChart
public import HodgeLean.Adapters.NormalConeB4aGysinEvaluationLocal

@[expose] public section

/-! # Bridge stage of A3-B4a: from conserved length to the normal evaluation

Statements for the bridge between the algebraic conservation of length, which the checked helpers already supply, and
the evaluation of the restricted fundamental class that `a3b4a_gysin_normal_evaluation`
(`NormalConeB4aGysinIntersection.lean`) asks for. The statements of that helper and of `a3b4a_hypersurfaceGysin_aux` are
unchanged.

What is claimed, as statements whose bodies are checked here and the statement
`a3b4a_gysin_exists_baseChange_chart_homeomorph` (step 1, `NormalConeB4aGysinBaseChangeChart.lean`):
* step 4: implication from a regular sequence with finite-length quotient, the exact lengths of
  nearby slice fibres of `K` near the point sum to the special length;
* step 5: those nearby slice fibre points are exactly the chart intersections with the support of
  `[K]` in a fixed normal ball, which meets the support of the special slice only at its centre;
* step 6: implication from codimension at least `c`, normal disks of a holomorphic chart have
  transverse intersections with the support of `[K]` for parameters of arbitrarily small norm;
* step 8: implication from the outputs of steps 3–7 at a point, the normal evaluation at that point
  is the fibre multiplicity.

The bridge `NormalConeB4aGysinBridge2.lean` uses steps 4, 5 and 6, and derives the statement of
`a3b4a_gysin_normal_evaluation`. Step 1 enters through the proof of step 4.

What is not claimed: none of these statements takes a degree–length equality as a premise, and
none asserts flatness of an arbitrary transversal slice (step 4 asks for a regular sequence).
Residue fields of the complex points used here are `ℂ`; over a non-algebraically-closed residue
field total degree would be a sum of local lengths weighted by residue degrees, which is not
stated. No supported cycle-class or trace formalism for finite maps is introduced.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular ComplexAlgHom
open scoped TensorProduct

/-! ## Step 1: the étale chart identification -/

example
    {n : ℕ} (T S : Type) [CommRing T] [CommRing S] [Algebra ℂ T] [Algebra ℂ S]
    [Algebra (complexPolynomialRing n) T] [Algebra (complexPolynomialRing n) S]
    [IsScalarTower ℂ (complexPolynomialRing n) T] [IsScalarTower ℂ (complexPolynomialRing n) S]
    [Algebra.Etale (complexPolynomialRing n) T] (u : T →ₐ[ℂ] ℂ) :
    let L := (Algebra.TensorProduct.includeLeft :
      T →ₐ[complexPolynomialRing n] TensorProduct (complexPolynomialRing n) T S).restrictScalars ℂ
    let E := etaleAlgHomProjectionChart (n := n) T u
    ∃ e : {g : TensorProduct (complexPolynomialRing n) T S →ₐ[ℂ] ℂ // g.comp L ∈ E.source} ≃ₜ
      {w : S →ₐ[ℂ] ℂ // mvPolynomialAlgHomHomeomorph n (etaleBaseAlgHom S w) ∈ E.target},
      ∀ g, ∀ s : S, (e g).val s = g.val (1 ⊗ₜ[complexPolynomialRing n] s) :=
  a3b4a_gysin_exists_baseChange_chart_homeomorph T S u

/-! ## Steps 4, 5, 6 and 8 -/

/-- Step 4 of the bridge: the exact finite model of the actual
slice. Let `g₀, …, g_{n−1}` be sections on an affine open `U` of `Z` vanishing at a complex point
`wC` of the closed subscheme `K`, whose germs form a regular sequence on `𝒪_{K,wC}` with quotient
of finite length `m`. Then there is an analytic neighbourhood `N₀` of `wC` over `U` such that for
every smaller open neighbourhood `N` and all sufficiently small `a ∈ ℂⁿ`, the complex points of `N`
on the slice `g = a` form a finite set, and the exact lengths of the local rings
`𝒪_{K,w}/(g − a)` over that set sum to `m`. Nilpotents are retained on both sides. The map
`(g) : K → 𝔸ⁿ` is flat and quasi-finite at `wC` (local flatness criterion), so the checked
`a3b4a_gysin_exists_exact_analytic_model`, transported
to the slice through the checked `a3b4a_gysin_etale_model_stalk_length` and
`a3b4a_gysin_exists_baseChange_chart_homeomorph`, give this conservation of length.
Source: Matsumura, *Commutative Ring Theory*, Theorem 22.5 and Corollary to Theorem 22.6 (local
flatness criterion), Theorem 23.1; Stacks Project, Tag 02K9 (finite locally free morphisms have
locally constant degree) and Tag 04HJ (étale localization of quasi-finite morphisms). -/
theorem a3b4a_gysin_slice_exact_model
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (i : K ⟶ Z) (hi : IsClosedImmersion i) {n : ℕ}
    (U : Z.Opens) (hU : IsAffineOpen U) (g : Fin n → Γ(Z, U))
    (wC : ComplexPoint (Over.mk (i ≫ q))) (hw : i.base wC.underlying ∈ U)
    (hg0 : ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫ q) (q' := q) i rfl
        wC) = 0)
    (hreg : RingTheory.Sequence.IsRegular (K.presheaf.stalk wC.underlying)
      (a3b4a_gysin_sliceSequence q i U g 0 wC.underlying hw))
    (m : ℕ) (hm : a3b4a_gysin_sliceLength q i U g 0 wC = m) :
    ∃ N₀ : Set (ComplexPoint (Over.mk (i ≫ q))), IsOpen N₀ ∧ wC ∈ N₀ ∧
      N₀ ⊆ {w | a3b4_anMap (q := i ≫ q) (q' := q) i rfl w ∈ Point.overOpen (X := Over.mk q) U} ∧
      ∀ N : Set (ComplexPoint (Over.mk (i ≫ q))), IsOpen N → wC ∈ N → N ⊆ N₀ →
        ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin n → ℂ, ‖a‖ < δ →
          ∃ T : Finset (ComplexPoint (Over.mk (i ≫ q))),
            (∀ w, w ∈ T ↔ w ∈ N ∧ ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i
                ≫ q) (q' := q) i rfl w) = a j) ∧
            ∑ w ∈ T, a3b4a_gysin_sliceLength q i U g a w = m :=
  a3b4a_gysin_slice_exact_model_aux i hi U hU g wC hw hg0 hreg m hm

example
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (i : K ⟶ Z) (hi : IsClosedImmersion i) {n : ℕ}
    (U : Z.Opens) (hU : IsAffineOpen U) (g : Fin n → Γ(Z, U))
    (wC : ComplexPoint (Over.mk (i ≫ q))) (hw : i.base wC.underlying ∈ U)
    (hg0 : ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫ q) (q' := q) i rfl
        wC) = 0)
    (hreg : RingTheory.Sequence.IsRegular (K.presheaf.stalk wC.underlying)
      (a3b4a_gysin_sliceSequence q i U g 0 wC.underlying hw))
    (m : ℕ) (hm : a3b4a_gysin_sliceLength q i U g 0 wC = m) :
    ∃ N₀ : Set (ComplexPoint (Over.mk (i ≫ q))), IsOpen N₀ ∧ wC ∈ N₀ ∧
      N₀ ⊆ {w | a3b4_anMap (q := i ≫ q) (q' := q) i rfl w ∈ Point.overOpen (X := Over.mk q) U} ∧
      ∀ N : Set (ComplexPoint (Over.mk (i ≫ q))), IsOpen N → wC ∈ N → N ⊆ N₀ →
        ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin n → ℂ, ‖a‖ < δ →
          ∃ T : Finset (ComplexPoint (Over.mk (i ≫ q))),
            (∀ w, w ∈ T ↔ w ∈ N ∧ ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i
                ≫ q) (q' := q) i rfl w) = a j) ∧
            ∑ w ∈ T, a3b4a_gysin_sliceLength q i U g a w = m :=
  a3b4a_gysin_slice_exact_model i hi U hU g wC hw hg0 hreg m hm

/-- Step 5 of the bridge: identification of the slice
fibres with the chart intersections. For a chart `Φ` over `U` whose first coordinates are the
slice parameters, centred at `wC`, there is a radius `ρ` such that the closed normal ball of the
special slice lies in the chart and meets the support of `[K]` only at its centre, and an analytic
neighbourhood `N₁` of `wC` such that, for every smaller open neighbourhood `N` and all
sufficiently small `a`, the complex points of `K` in `N` on the slice `g = a` correspond
bijectively, through the inclusion of `K`, to the points `v` of the open normal ball with
`Φ⁻¹(a, v)` in the support. The support of `[K]` is the image of `K`; finite length of the
special slice isolates `wC` in it, and compactness of the closed ball traps nearby intersections.
Source: Fulton, *Intersection Theory*, second edition, §1.5 (support of the cycle of a scheme);
Grauert–Remmert, *Coherent Analytic Sheaves*, §3.1 (finite maps and isolated points of fibres). -/
theorem a3b4a_gysin_model_intersections_equiv
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (c : ℕ) {n : ℕ}
    (U : Z.Opens) (hU : IsAffineOpen U) (g : Fin n → Γ(Z, U))
    (wC : ComplexPoint (Over.mk (i ≫ q))) (hw : i.base wC.underlying ∈ U)
    (m : ℕ) (hm : a3b4a_gysin_sliceLength q i U g 0 wC = m)
    (Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin n → ℂ) × (Fin c → ℂ)))
    (hΦU : Φ.source ⊆ Point.overOpen (X := Over.mk q) U)
    (hΦg : ∀ z ∈ Φ.source, ∀ j, (Φ z).1 j = Point.evaluate (X := Over.mk q) U (g j) (z))
    (hΦw : a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC ∈ Φ.source) (hΦ0 : Φ (a3b4_anMap (q := i ≫ q)
        (q' := q) i rfl wC) = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ, ((0 : Fin n → ℂ), v) ∈ Φ.target) ∧
      (∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ, Φ.symm (0, v) ∈ a3b4_cycleSupport q
          (a3b3_imageCycle i inferInstance) → v = 0) ∧
      ∃ N₁ : Set (ComplexPoint (Over.mk (i ≫ q))), IsOpen N₁ ∧ wC ∈ N₁ ∧
        ∀ N : Set (ComplexPoint (Over.mk (i ≫ q))), IsOpen N → wC ∈ N → N ⊆ N₁ →
          ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin n → ℂ, ‖a‖ < δ →
            ∃ E : {w : ComplexPoint (Over.mk (i ≫ q)) //
                w ∈ N ∧ ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫ q) (q'
                    := q) i rfl w) = a j} ≃
              {v : Fin c → ℂ // v ∈ Metric.ball 0 ρ ∧ (a, v) ∈ Φ.target ∧
                Φ.symm (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i inferInstance)},
              ∀ w, Φ.symm (a, (E w).1) = a3b4_anMap (q := i ≫ q) (q' := q) i rfl w.1 :=
  a3b4a_gysin_model_intersections_equiv_aux i hi c U hU g wC hw m hm Φ hΦU hΦg hΦw hΦ0

example
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (c : ℕ) {n : ℕ}
    (U : Z.Opens) (hU : IsAffineOpen U) (g : Fin n → Γ(Z, U))
    (wC : ComplexPoint (Over.mk (i ≫ q))) (hw : i.base wC.underlying ∈ U)
    (m : ℕ) (hm : a3b4a_gysin_sliceLength q i U g 0 wC = m)
    (Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin n → ℂ) × (Fin c → ℂ)))
    (hΦU : Φ.source ⊆ Point.overOpen (X := Over.mk q) U)
    (hΦg : ∀ z ∈ Φ.source, ∀ j, (Φ z).1 j = Point.evaluate (X := Over.mk q) U (g j) (z))
    (hΦw : a3b4_anMap (q := i ≫ q) (q' := q) i rfl wC ∈ Φ.source) (hΦ0 : Φ (a3b4_anMap (q := i ≫ q)
        (q' := q) i rfl wC) = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ, ((0 : Fin n → ℂ), v) ∈ Φ.target) ∧
      (∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ, Φ.symm (0, v) ∈ a3b4_cycleSupport q
          (a3b3_imageCycle i inferInstance) → v = 0) ∧
      ∃ N₁ : Set (ComplexPoint (Over.mk (i ≫ q))), IsOpen N₁ ∧ wC ∈ N₁ ∧
        ∀ N : Set (ComplexPoint (Over.mk (i ≫ q))), IsOpen N → wC ∈ N → N ⊆ N₁ →
          ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin n → ℂ, ‖a‖ < δ →
            ∃ E : {w : ComplexPoint (Over.mk (i ≫ q)) //
                w ∈ N ∧ ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫ q) (q'
                    := q) i rfl w) = a j} ≃
              {v : Fin c → ℂ // v ∈ Metric.ball 0 ρ ∧ (a, v) ∈ Φ.target ∧
                Φ.symm (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i inferInstance)},
              ∀ w, Φ.symm (a, (E w).1) = a3b4_anMap (q := i ≫ q) (q' := q) i rfl w.1 :=
  a3b4a_gysin_model_intersections_equiv i hi c U hU g wC hw m hm Φ hΦU hΦg hΦw hΦ0

/-- Step 6 of the bridge: a transverse endpoint. Let `Φ` be
a holomorphic chart of `Z(ℂ)` into `ℂⁿ × ℂ^c` whose special slice contains a closed normal ball of
radius `ρ`, and let `[K]` have codimension at least `c`. Then there is a continuous family `F` of
normal disks agreeing with `Φ⁻¹` for small parameters on that ball, and parameters `a` of
arbitrarily small norm for which every intersection of the disk `F(a, ·)` with the support of
`[K]` inside the open ball is transverse: it is the marked point of a holomorphic normal chart of
the support, and the normal coordinate along the disk has invertible derivative. The trapped
homotopy from the special disk to this endpoint is supplied by the checked
`a3b4a_gysin_small_transverse_deformation_evaluation`. The support has dimension at most `n` in the
chart, its singular locus and its components of smaller dimension project to null sets of
parameters, and Sard's theorem removes the critical values.
Source: Grauert–Remmert, *Coherent Analytic Sheaves*, §5.4 and §9.3 (dimension of analytic sets
and their singular loci); Sard, *The measure of the critical values of differentiable maps*, Bull.
AMS 48 (1942). -/
theorem a3b4a_gysin_slice_regular_endpoint
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    {n : ℕ} (Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin n → ℂ) × (Fin c → ℂ))) (hΦ
        : a3b4_IsHolChart q Φ)
    (ρ : ℝ) (hρ : ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ, ((0 : Fin n → ℂ), v) ∈ Φ.target) :
    ∃ (F : C((Fin n → ℂ) × (Fin c → ℂ), ComplexPoint (Over.mk q))) (δ : ℝ), 0 < δ ∧
      (∀ a : Fin n → ℂ, ‖a‖ < δ → ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ,
        (a, v) ∈ Φ.target ∧ F (a, v) = Φ.symm (a, v)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ a : Fin n → ℂ, ‖a‖ < ε ∧
        ∀ v ∈ Metric.ball (0 : Fin c → ℂ) ρ, F (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i
            inferInstance) →
          ∃ C : A3b4aGysinNormalChart q (a3b3_imageCycle i inferInstance) c, F (a, v) = C.point ∧
          ∃ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 ∧
            HasFDerivAt (fun v' => (C.chart (F (a, v' + v))).2)
              (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) 0 :=
  a3b4a_gysin_slice_regular_endpoint_aux i hi c hc Φ hΦ ρ hρ

example
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    {n : ℕ} (Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin n → ℂ) × (Fin c → ℂ))) (hΦ
        : a3b4_IsHolChart q Φ)
    (ρ : ℝ) (hρ : ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ, ((0 : Fin n → ℂ), v) ∈ Φ.target) :
    ∃ (F : C((Fin n → ℂ) × (Fin c → ℂ), ComplexPoint (Over.mk q))) (δ : ℝ), 0 < δ ∧
      (∀ a : Fin n → ℂ, ‖a‖ < δ → ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ,
        (a, v) ∈ Φ.target ∧ F (a, v) = Φ.symm (a, v)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ a : Fin n → ℂ, ‖a‖ < ε ∧
        ∀ v ∈ Metric.ball (0 : Fin c → ℂ) ρ, F (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i
            inferInstance) →
          ∃ C : A3b4aGysinNormalChart q (a3b3_imageCycle i inferInstance) c, F (a, v) = C.point ∧
          ∃ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 ∧
            HasFDerivAt (fun v' => (C.chart (F (a, v' + v))).2)
              (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) 0 :=
  a3b4a_gysin_slice_regular_endpoint i hi c hc Φ hΦ ρ hρ

/-- Step 8 of the bridge: the evaluation at a good
point. Given the outputs of steps 3–7 at a point `y` of the fibre support (the slice disk `g₀` and
chart `Φ`, the conserved slice length `m`, the identification with chart intersections, the
continuous family `F` with transverse endpoints, and the endpoint weights), the restriction of
the selected fundamental class of `[K]` to the fibre, evaluated on the fibre normal generator at
`y`, is the multiplicity of the fibre cycle at `y`. The checked
`a3b4a_gysin_small_transverse_deformation_evaluation` computes the special disk as the sum of the
ambient multiplicities at the transverse endpoint intersections; steps 5 and 7 turn that sum into
the conserved sum of slice lengths, which is `m`; and the checked
`a3b4a_gysin_transverse_disk_normalClass` identifies the special disk with the fibre normal
generator.
Source: Fulton, *Intersection Theory*, second edition, §19.2 and Example 19.2.1; Borel–Haefliger,
*La classe d'homologie fondamentale d'un espace analytique*, Bull. Soc. Math. France 89 (1961). -/
theorem a3b4a_gysin_normal_evaluation_good_locus
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (s : ℂ) (r : ℕ)
    (e : OpenPartialHomeomorph
      (ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
      ((Fin r → ℂ) × (Fin c → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ↔
        (e y).2 = 0)
    (he : a3b4_IsHolChart (pullback.fst h (a3b2_point ℂ s) ≫ q) e)
    (y : ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q))) (hy : y ∈ e.source)
    (hyS : y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)))
    (m : ℕ) (hmult : a3b4_multiplicity (pullback.fst h (a3b2_point ℂ s) ≫ q) (a3b3_imageCycle
        (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) y = m)
    (U : Z.Opens) (g : Fin (r + 1) → Γ(Z, U)) (wC : ComplexPoint (Over.mk (i ≫ q)))
    (Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin (r + 1) → ℂ) × (Fin c → ℂ)))
    (g₀ : (Fin c → ℂ) → ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
    (V : Set (Fin c → ℂ)) (hV : IsOpen V) (h0V : 0 ∈ V) (hg₀ : ContinuousOn g₀ V)
    (hg₀0 : g₀ 0 = y)
    (hΦV : ∀ v ∈ V, ((0 : Fin (r + 1) → ℂ), v) ∈ Φ.target ∧ Φ.symm (0, v) = a3b4_anMap (q' := q)
        (pullback.fst h (a3b2_point ℂ s)) rfl (g₀ v))
    (A : Matrix (Fin c) (Fin c) ℂ) (hA : A.det ≠ 0)
    (hderiv : HasFDerivAt (fun v => (e (g₀ v)).2) (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ)
        →L[ℂ] (Fin c → ℂ)) 0)
    (N₀ : Set (ComplexPoint (Over.mk (i ≫ q)))) (hN₀ : IsOpen N₀) (hwN₀ : wC ∈ N₀)
    (hcons : ∀ N : Set (ComplexPoint (Over.mk (i ≫ q))), IsOpen N → wC ∈ N → N ⊆ N₀ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin (r + 1) → ℂ, ‖a‖ < δ →
        ∃ T : Finset (ComplexPoint (Over.mk (i ≫ q))),
          (∀ w, w ∈ T ↔ w ∈ N ∧ ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫
              q) (q' := q) i rfl w) = a j) ∧
          ∑ w ∈ T, a3b4a_gysin_sliceLength q i U g a w = m)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hiso : ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ, Φ.symm (0, v) ∈ a3b4_cycleSupport q
        (a3b3_imageCycle i inferInstance) → v = 0)
    (N₁ : Set (ComplexPoint (Over.mk (i ≫ q)))) (hN₁ : IsOpen N₁) (hwN₁ : wC ∈ N₁)
    (hident : ∀ N : Set (ComplexPoint (Over.mk (i ≫ q))), IsOpen N → wC ∈ N → N ⊆ N₁ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin (r + 1) → ℂ, ‖a‖ < δ →
        ∃ E : {w : ComplexPoint (Over.mk (i ≫ q)) //
            w ∈ N ∧ ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫ q) (q' := q)
                i rfl w) = a j} ≃
          {v : Fin c → ℂ // v ∈ Metric.ball 0 ρ ∧ (a, v) ∈ Φ.target ∧
            Φ.symm (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i inferInstance)},
          ∀ w, Φ.symm (a, (E w).1) = a3b4_anMap (q := i ≫ q) (q' := q) i rfl w.1)
    (F : C((Fin (r + 1) → ℂ) × (Fin c → ℂ), ComplexPoint (Over.mk q))) (δ : ℝ) (hδ : 0 < δ)
    (hF : ∀ a : Fin (r + 1) → ℂ, ‖a‖ < δ → ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ,
      (a, v) ∈ Φ.target ∧ F (a, v) = Φ.symm (a, v))
    (htrans : ∀ ε : ℝ, 0 < ε → ∃ a : Fin (r + 1) → ℂ, ‖a‖ < ε ∧
      ∀ v ∈ Metric.ball (0 : Fin c → ℂ) ρ, F (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i
          inferInstance) →
        ∃ C : A3b4aGysinNormalChart q (a3b3_imageCycle i inferInstance) c, F (a, v) = C.point ∧
        ∃ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 ∧
          HasFDerivAt (fun v' => (C.chart (F (a, v' + v))).2)
            (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) 0)
    (N₂ : Set (ComplexPoint (Over.mk (i ≫ q)))) (hN₂ : IsOpen N₂) (hwN₂ : wC ∈ N₂)
    (hweight : ∀ w ∈ N₂, ∀ (a : Fin (r + 1) → ℂ) (v : Fin c → ℂ), (a, v) ∈ Φ.target →
      a3b4_anMap (q := i ≫ q) (q' := q) i rfl w = Φ.symm (a, v) →
      ∀ C : A3b4aGysinNormalChart q (a3b3_imageCycle i inferInstance) c, a3b4_anMap (q := i ≫ q)
          (q' := q) i rfl w = C.point →
      ∀ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 →
        HasFDerivAt (fun v' => (C.chart (Φ.symm (a, v' + v))).2) (A.mulVecLin.toContinuousLinearMap
            : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) 0 →
        ∃ k : ℕ, a3b4a_gysin_sliceLength q i U g a w = k ∧
          a3b4_multiplicity q (a3b3_imageCycle i inferInstance) (a3b4_anMap (q := i ≫ q) (q' := q)
              i rfl w) = k) :
    letI := a3b4a_gysin_ambient_smooth h hq
    let γs := a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)
    let qs := pullback.fst h (a3b2_point ℂ s) ≫ q
    let S := a3b4_cycleSupport qs γs
    relativeCohomologyEquivDualHomology ℚ _ (2 * c)
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_neighborhoodPairMap (flattenedSupportNeighborhood (Fin r → ℂ) c e y hy) S)
        (relativeCohomologyMap ℚ (2 * c)
          (a3b4_supportPairMap
            (a3b4_anMap (q' := q) (pullback.fst h (a3b2_point ℂ s)) rfl)
            S (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))
            (fun y hy => (a3b4a_gysin_fibre_support q i h hK hiK s y).mp hy))
          (a3b4a_gysin_fundamentalClass q i c hc)))
      (flattenedSupportNormalClass (Fin r → ℂ) c e y hy S hS ((hS y hy).mp hyS)) =
        a3b4_multiplicity qs γs y :=
  a3b4a_gysin_normal_evaluation_good_locus_aux h hq i hi hK hiK hflat c hc s r e hS he y hy hyS m
      hmult U g wC Φ g₀ V hV h0V hg₀ hg₀0 hΦV A hA hderiv N₀ hN₀ hwN₀ hcons ρ hρ hiso N₁ hN₁ hwN₁
      hident F δ hδ hF htrans N₂ hN₂ hwN₂ hweight

example
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (s : ℂ) (r : ℕ)
    (e : OpenPartialHomeomorph
      (ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
      ((Fin r → ℂ) × (Fin c → ℂ)))
    (hS : ∀ y ∈ e.source, y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) ↔
        (e y).2 = 0)
    (he : a3b4_IsHolChart (pullback.fst h (a3b2_point ℂ s) ≫ q) e)
    (y : ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q))) (hy : y ∈ e.source)
    (hyS : y ∈ a3b4_cycleSupport (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)))
    (m : ℕ) (hmult : a3b4_multiplicity (pullback.fst h (a3b2_point ℂ s) ≫ q) (a3b3_imageCycle
        (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) y = m)
    (U : Z.Opens) (g : Fin (r + 1) → Γ(Z, U)) (wC : ComplexPoint (Over.mk (i ≫ q)))
    (Φ : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin (r + 1) → ℂ) × (Fin c → ℂ)))
    (g₀ : (Fin c → ℂ) → ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
    (V : Set (Fin c → ℂ)) (hV : IsOpen V) (h0V : 0 ∈ V) (hg₀ : ContinuousOn g₀ V)
    (hg₀0 : g₀ 0 = y)
    (hΦV : ∀ v ∈ V, ((0 : Fin (r + 1) → ℂ), v) ∈ Φ.target ∧ Φ.symm (0, v) = a3b4_anMap (q' := q)
        (pullback.fst h (a3b2_point ℂ s)) rfl (g₀ v))
    (A : Matrix (Fin c) (Fin c) ℂ) (hA : A.det ≠ 0)
    (hderiv : HasFDerivAt (fun v => (e (g₀ v)).2) (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ)
        →L[ℂ] (Fin c → ℂ)) 0)
    (N₀ : Set (ComplexPoint (Over.mk (i ≫ q)))) (hN₀ : IsOpen N₀) (hwN₀ : wC ∈ N₀)
    (hcons : ∀ N : Set (ComplexPoint (Over.mk (i ≫ q))), IsOpen N → wC ∈ N → N ⊆ N₀ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin (r + 1) → ℂ, ‖a‖ < δ →
        ∃ T : Finset (ComplexPoint (Over.mk (i ≫ q))),
          (∀ w, w ∈ T ↔ w ∈ N ∧ ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫
              q) (q' := q) i rfl w) = a j) ∧
          ∑ w ∈ T, a3b4a_gysin_sliceLength q i U g a w = m)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hiso : ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ, Φ.symm (0, v) ∈ a3b4_cycleSupport q
        (a3b3_imageCycle i inferInstance) → v = 0)
    (N₁ : Set (ComplexPoint (Over.mk (i ≫ q)))) (hN₁ : IsOpen N₁) (hwN₁ : wC ∈ N₁)
    (hident : ∀ N : Set (ComplexPoint (Over.mk (i ≫ q))), IsOpen N → wC ∈ N → N ⊆ N₁ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ a : Fin (r + 1) → ℂ, ‖a‖ < δ →
        ∃ E : {w : ComplexPoint (Over.mk (i ≫ q)) //
            w ∈ N ∧ ∀ j, Point.evaluate (X := Over.mk q) U (g j) (a3b4_anMap (q := i ≫ q) (q' := q)
                i rfl w) = a j} ≃
          {v : Fin c → ℂ // v ∈ Metric.ball 0 ρ ∧ (a, v) ∈ Φ.target ∧
            Φ.symm (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i inferInstance)},
          ∀ w, Φ.symm (a, (E w).1) = a3b4_anMap (q := i ≫ q) (q' := q) i rfl w.1)
    (F : C((Fin (r + 1) → ℂ) × (Fin c → ℂ), ComplexPoint (Over.mk q))) (δ : ℝ) (hδ : 0 < δ)
    (hF : ∀ a : Fin (r + 1) → ℂ, ‖a‖ < δ → ∀ v ∈ Metric.closedBall (0 : Fin c → ℂ) ρ,
      (a, v) ∈ Φ.target ∧ F (a, v) = Φ.symm (a, v))
    (htrans : ∀ ε : ℝ, 0 < ε → ∃ a : Fin (r + 1) → ℂ, ‖a‖ < ε ∧
      ∀ v ∈ Metric.ball (0 : Fin c → ℂ) ρ, F (a, v) ∈ a3b4_cycleSupport q (a3b3_imageCycle i
          inferInstance) →
        ∃ C : A3b4aGysinNormalChart q (a3b3_imageCycle i inferInstance) c, F (a, v) = C.point ∧
        ∃ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 ∧
          HasFDerivAt (fun v' => (C.chart (F (a, v' + v))).2)
            (A.mulVecLin.toContinuousLinearMap : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) 0)
    (N₂ : Set (ComplexPoint (Over.mk (i ≫ q)))) (hN₂ : IsOpen N₂) (hwN₂ : wC ∈ N₂)
    (hweight : ∀ w ∈ N₂, ∀ (a : Fin (r + 1) → ℂ) (v : Fin c → ℂ), (a, v) ∈ Φ.target →
      a3b4_anMap (q := i ≫ q) (q' := q) i rfl w = Φ.symm (a, v) →
      ∀ C : A3b4aGysinNormalChart q (a3b3_imageCycle i inferInstance) c, a3b4_anMap (q := i ≫ q)
          (q' := q) i rfl w = C.point →
      ∀ A : Matrix (Fin c) (Fin c) ℂ, A.det ≠ 0 →
        HasFDerivAt (fun v' => (C.chart (Φ.symm (a, v' + v))).2) (A.mulVecLin.toContinuousLinearMap
            : (Fin c → ℂ) →L[ℂ] (Fin c → ℂ)) 0 →
        ∃ k : ℕ, a3b4a_gysin_sliceLength q i U g a w = k ∧
          a3b4_multiplicity q (a3b3_imageCycle i inferInstance) (a3b4_anMap (q := i ≫ q) (q' := q)
              i rfl w) = k) :
    letI := a3b4a_gysin_ambient_smooth h hq
    let γs := a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)
    let qs := pullback.fst h (a3b2_point ℂ s) ≫ q
    let S := a3b4_cycleSupport qs γs
    relativeCohomologyEquivDualHomology ℚ _ (2 * c)
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_neighborhoodPairMap (flattenedSupportNeighborhood (Fin r → ℂ) c e y hy) S)
        (relativeCohomologyMap ℚ (2 * c)
          (a3b4_supportPairMap
            (a3b4_anMap (q' := q) (pullback.fst h (a3b2_point ℂ s)) rfl)
            S (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))
            (fun y hy => (a3b4a_gysin_fibre_support q i h hK hiK s y).mp hy))
          (a3b4a_gysin_fundamentalClass q i c hc)))
      (flattenedSupportNormalClass (Fin r → ℂ) c e y hy S hS ((hS y hy).mp hyS)) =
        a3b4_multiplicity qs γs y :=
  a3b4a_gysin_normal_evaluation_good_locus h hq i hi hK hiK hflat c hc s r e hS he y hy hyS m hmult
      U g wC Φ g₀ V hV h0V hg₀ hg₀0 hΦV A hA hderiv N₀ hN₀ hwN₀ hcons ρ hρ hiso N₁ hN₁ hwN₁ hident
      F δ hδ hF htrans N₂ hN₂ hwN₂ hweight

end HodgeLean.Adapters
