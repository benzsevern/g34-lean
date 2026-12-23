module
-- shake: keep-all

public import HodgeLean.Adapters.ExpHolomorphic
public import HodgeLean.Foundations.Library.Families.PointDerivationLift
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # H-mod U1 (S_ℂ.d) from chart derivatives of point derivations

Step (S_ℂ.d) `complexPoint_mfderiv_surjective` of the H-mod U1 split says that for a smooth morphism
`f : X ⟶ Y` of complex schemes smooth of relative dimensions `m` and `n`, the differential
`mfderiv (Point.map f) x` on the upstream charts is surjective at every complex point `x`.
`complexPoint_mfderiv_surjective_of_chartDerivative` derives it from:
- (d1), taken as a hypothesis: every point derivation at `x` on the sections over an affine open
  `W ∋ x` (`PointDerivationLift`) is the derivative of the sections, read in the upstream chart at
  `x`, in some direction `v : Fin m → ℂ` (algebraic tangent vectors are chart tangent vectors);
- (d2) `PointDerivationLift.exists_lift_of_smooth` (finished): point derivations lift along smooth
  morphisms;
- the chart derivative at `f x` in a direction `w` is a point derivation on the sections over the
  coordinate open of `f x` (`chartDerivative_pointDerivation`), whose value on the `j`-th coordinate
  section is `w j` (`fderiv_coordinate`);
- the `j`-th component of the chart representative of `Point.map f` is, near `x`, the pullback of
  the `j`-th coordinate section (`chartRep_component_eventuallyEq`), and `mfderiv (Point.map f) x`
  is the derivative of the chart representative (`mfderiv_pointMap_eq`).
Then `w = mfderiv (Point.map f) x v` for the `v` that (d1) gives for the lift of the chart
derivative at `f x` in direction `w`. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Library.Families.ComplexPointTangent

/-- **Near the chart value of `z`, the inverse chart stays in an open containing `z`.**
Source: HodgeConjecture `ComplexPoint.localChart`, `Point.isOpen_overOpen` (at `2ead713`). -/
theorem eventually_symm_mem {Z : Over (Spec (CommRingCat.of ℂ))} (d : ℕ)
    [SmoothOfRelativeDimension d Z.hom] (z : ComplexPoint Z) {V : Z.left.Opens}
    (hz : z ∈ Point.overOpen V) :
    ∀ᶠ u in 𝓝 (ComplexPoint.localChart Z d z z),
      (ComplexPoint.localChart Z d z).symm u ∈ Point.overOpen V := by
  have hs := ComplexPoint.mem_localChart_source Z d z
  have hc : ContinuousAt (ComplexPoint.localChart Z d z).symm (ComplexPoint.localChart Z d z z) :=
    (ComplexPoint.localChart Z d z).continuousAt_symm
      ((ComplexPoint.localChart Z d z).map_source hs)
  have hmem : (ComplexPoint.localChart Z d z).symm (ComplexPoint.localChart Z d z z) ∈
      Point.overOpen V := by
    rw [(ComplexPoint.localChart Z d z).left_inv hs]
    exact hz
  exact hc ((Point.isOpen_overOpen V).mem_nhds hmem)

/-- **A regular function read in the chart at `z` is differentiable at the chart value of `z`.**
Source: HodgeConjecture `ComplexPoint.analyticAt_localChart_symm_evaluate` (at `2ead713`). -/
theorem differentiableAt_evaluate {Z : Over (Spec (CommRingCat.of ℂ))} (d : ℕ)
    [SmoothOfRelativeDimension d Z.hom] (z : ComplexPoint Z) {V : Z.left.Opens}
    (hz : z ∈ Point.overOpen V) (b : Γ(Z.left, V)) :
    DifferentiableAt ℂ (fun u ↦ Point.evaluate V b ((ComplexPoint.localChart Z d z).symm u))
      (ComplexPoint.localChart Z d z z) := by
  have hs := ComplexPoint.mem_localChart_source Z d z
  refine (ComplexPoint.analyticAt_localChart_symm_evaluate Z d z
    ((ComplexPoint.localChart Z d z).map_source hs) V b ?_).differentiableAt
  rw [(ComplexPoint.localChart Z d z).left_inv hs]
  exact hz

/-- **Chart derivatives are point derivations.** For a complex scheme `Z` smooth of relative
dimension `d`, a complex point `z` of an open `V` and a direction `w`, the derivative at `z` in
direction `w` of the sections over `V`, read in the chart at `z`, is additive, zero on the constants
and satisfies the Leibniz rule at `z`.
Source: Mathlib `fderiv_add`, `fderiv_fun_mul`, `fderiv_const_apply`; HodgeConjecture
`ComplexPoint.analyticAt_localChart_symm_evaluate` (at `2ead713`). -/
theorem chartDerivative_pointDerivation {Z : Over (Spec (CommRingCat.of ℂ))} (d : ℕ)
    [SmoothOfRelativeDimension d Z.hom] (z : ComplexPoint Z) {V : Z.left.Opens}
    (hz : z ∈ Point.overOpen V) (w : Fin d → ℂ) :
    ∃ δ : Γ(Z.left, V) →+ ℂ,
      (∀ b, δ b = fderiv ℂ (fun u ↦ Point.evaluate V b ((ComplexPoint.localChart Z d z).symm u))
        (ComplexPoint.localChart Z d z z) w) ∧
      (∀ c : ℂ,
        δ (Z.hom.appLE ⊤ V (by simp) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) = 0) ∧
      (∀ a b, δ (a * b) = Point.evaluate V a z * δ b + Point.evaluate V b z * δ a) := by
  have hev := eventually_symm_mem d z hz
  have hG := fun b ↦ differentiableAt_evaluate d z hz b
  have hval : ∀ b : Γ(Z.left, V), Point.evaluate V b
      ((ComplexPoint.localChart Z d z).symm (ComplexPoint.localChart Z d z z)) =
        Point.evaluate V b z := fun b ↦ by
    rw [(ComplexPoint.localChart Z d z).left_inv (ComplexPoint.mem_localChart_source Z d z)]
  set φ := ComplexPoint.localChart Z d z with hφ
  have hzero : fderiv ℂ (fun u ↦ Point.evaluate V (0 : Γ(Z.left, V)) (φ.symm u)) (φ z) = 0 := by
    have heq : (fun u ↦ Point.evaluate V (0 : Γ(Z.left, V)) (φ.symm u)) =ᶠ[𝓝 (φ z)]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [hev] with u hu
      exact PointDerivationLift.evaluate_zero hu
    rw [heq.fderiv_eq, fderiv_const_apply]
  have hadd : ∀ a b : Γ(Z.left, V),
      fderiv ℂ (fun u ↦ Point.evaluate V (a + b) (φ.symm u)) (φ z) =
        fderiv ℂ (fun u ↦ Point.evaluate V a (φ.symm u)) (φ z) +
          fderiv ℂ (fun u ↦ Point.evaluate V b (φ.symm u)) (φ z) := by
    intro a b
    have heq : (fun u ↦ Point.evaluate V (a + b) (φ.symm u)) =ᶠ[𝓝 (φ z)]
        fun u ↦ Point.evaluate V a (φ.symm u) + Point.evaluate V b (φ.symm u) := by
      filter_upwards [hev] with u hu
      exact PointDerivationLift.evaluate_add hu a b
    rw [heq.fderiv_eq]
    exact fderiv_add (hG a) (hG b)
  refine ⟨{ toFun := fun b ↦ fderiv ℂ (fun u ↦ Point.evaluate V b (φ.symm u)) (φ z) w
            map_zero' := by simp only [hzero, _root_.zero_apply]
            map_add' := fun a b ↦ by simp only [hadd, _root_.add_apply] },
    fun b ↦ rfl, fun c ↦ ?_, fun a b ↦ ?_⟩
  · have heq : (fun u ↦ Point.evaluate V
        (Z.hom.appLE ⊤ V (by simp) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) (φ.symm u))
          =ᶠ[𝓝 (φ z)] fun _ ↦ c := by
      filter_upwards [hev] with u hu
      exact PointDerivationLift.evaluate_const hu c
    have h0 := heq.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_const_apply] at h0
    show fderiv ℂ (fun u ↦ Point.evaluate V
        (Z.hom.appLE ⊤ V (by simp) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) (φ.symm u))
          (φ z) w = 0
    rw [h0, _root_.zero_apply]
  · show fderiv ℂ (fun u ↦ Point.evaluate V (a * b) (φ.symm u)) (φ z) w =
      Point.evaluate V a z * fderiv ℂ (fun u ↦ Point.evaluate V b (φ.symm u)) (φ z) w +
        Point.evaluate V b z * fderiv ℂ (fun u ↦ Point.evaluate V a (φ.symm u)) (φ z) w
    have heq : (fun u ↦ Point.evaluate V (a * b) (φ.symm u)) =ᶠ[𝓝 (φ z)]
        fun u ↦ Point.evaluate V a (φ.symm u) * Point.evaluate V b (φ.symm u) := by
      filter_upwards [hev] with u hu
      exact PointDerivationLift.evaluate_mul hu a b
    rw [heq.fderiv_eq, fderiv_fun_mul (hG a) (hG b)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hval]

/-- **The coordinate open of the upstream chart at `y` is affine and contains `y`.**
Source: HodgeConjecture `LocalEtaleCoordinates.isAffine`, `ComplexPoint.mem_localEtaleCoordinates`
(at `2ead713`); Mathlib `Scheme.Opens.ι_image_top`. -/
theorem coordinateOpen_isAffine_mem {Y : Over (Spec (CommRingCat.of ℂ))} (n : ℕ)
    [SmoothOfRelativeDimension n Y.hom] (y : ComplexPoint Y) :
    IsAffineOpen (ComplexPoint.localEtaleCoordinates Y n y).ambientCoordinateOpen ∧
      y ∈ Point.overOpen (ComplexPoint.localEtaleCoordinates Y n y).ambientCoordinateOpen := by
  constructor
  · simpa only [LocalEtaleCoordinates.ambientCoordinateOpen, Scheme.Opens.ι_image_top] using
      (ComplexPoint.localEtaleCoordinates Y n y).isAffine
  · simpa only [LocalEtaleCoordinates.ambientCoordinateOpen, Scheme.Opens.ι_image_top] using
      ComplexPoint.mem_localEtaleCoordinates Y n y

/-- **The `j`-th coordinate section read in the chart at `y` has derivative the `j`-th
coordinate.**
Source: HodgeConjecture `ComplexPoint.localChart_apply_component_eq_evaluate` (at `2ead713`);
Mathlib `hasFDerivAt_apply`. -/
theorem fderiv_coordinate {Y : Over (Spec (CommRingCat.of ℂ))} (n : ℕ)
    [SmoothOfRelativeDimension n Y.hom] (y : ComplexPoint Y) (j : Fin n) (w : Fin n → ℂ) :
    fderiv ℂ (fun u ↦ Point.evaluate (ComplexPoint.localEtaleCoordinates Y n y).ambientCoordinateOpen
        ((ComplexPoint.localEtaleCoordinates Y n y).ambientCoordinateSection j)
        ((ComplexPoint.localChart Y n y).symm u)) (ComplexPoint.localChart Y n y y) w = w j := by
  have hs := ComplexPoint.mem_localChart_source Y n y
  have ht := (ComplexPoint.localChart Y n y).map_source hs
  have heq : (fun u ↦ Point.evaluate
      (ComplexPoint.localEtaleCoordinates Y n y).ambientCoordinateOpen
        ((ComplexPoint.localEtaleCoordinates Y n y).ambientCoordinateSection j)
        ((ComplexPoint.localChart Y n y).symm u)) =ᶠ[𝓝 (ComplexPoint.localChart Y n y y)]
      fun u ↦ u j := by
    filter_upwards [(ComplexPoint.localChart Y n y).open_target.mem_nhds ht] with u hu
    rw [← ComplexPoint.localChart_apply_component_eq_evaluate Y n y
      ((ComplexPoint.localChart Y n y).symm u) ((ComplexPoint.localChart Y n y).map_target hu) j,
      (ComplexPoint.localChart Y n y).right_inv hu]
  rw [heq.fderiv_eq, (hasFDerivAt_apply (𝕜 := ℂ) j (ComplexPoint.localChart Y n y y)).fderiv]
  rfl

/-- **The differential of `Point.map f` is the derivative of its chart representative.**
Source: Mathlib `MDifferentiableAt.mfderiv_abuse`; `HodgeLean.Adapters.spec_contMDiff_pointMap`. -/
theorem mfderiv_pointMap_eq {X Y : Over (Spec (CommRingCat.of ℂ))} (m n : ℕ)
    [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension n Y.hom] (f : X ⟶ Y)
    (x : ComplexPoint X) :
    mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) (Point.map f) x =
      fderiv ℂ (fun u ↦ ComplexPoint.localChart Y n (Point.map f x)
        (Point.map f ((ComplexPoint.localChart X m x).symm u))) (ComplexPoint.localChart X m x x) := by
  rw [(((HodgeLean.Adapters.spec_contMDiff_pointMap X Y m n f) x).mdifferentiableAt
    (by simp)).mfderiv_abuse]
  simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

/-- **The chart representative of `Point.map f` is differentiable.**
Source: HodgeConjecture `ComplexPoint.analyticAt_localChart_symm_map` (at `2ead713`). -/
theorem differentiableAt_chartRep {X Y : Over (Spec (CommRingCat.of ℂ))} (m n : ℕ)
    [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension n Y.hom] (f : X ⟶ Y)
    (x : ComplexPoint X) :
    DifferentiableAt ℂ (fun u ↦ ComplexPoint.localChart Y n (Point.map f x)
      (Point.map f ((ComplexPoint.localChart X m x).symm u))) (ComplexPoint.localChart X m x x) := by
  have hs := ComplexPoint.mem_localChart_source X m x
  refine (ComplexPoint.analyticAt_localChart_symm_map X Y f m n x
    ((ComplexPoint.localChart X m x).map_source hs) ?_).differentiableAt
  rw [(ComplexPoint.localChart X m x).left_inv hs]
  exact ComplexPoint.mem_localChart_source Y n (Point.map f x)

/-- **Components of the chart representative are pulled-back coordinate sections.** Near the chart
value of `x`, the `j`-th component of the chart representative of `Point.map f` is the pullback
to an open `W ∋ x` inside `f⁻¹` of the coordinate open of `f x` of the `j`-th coordinate section.
Source: HodgeConjecture `ComplexPoint.localChart_apply_component_eq_evaluate`,
`ComplexPoint.analyticAt_localChart_symm_map_component` (at `2ead713`). -/
theorem chartRep_component_eventuallyEq {X Y : Over (Spec (CommRingCat.of ℂ))} (m n : ℕ)
    [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension n Y.hom] (f : X ⟶ Y)
    (x : ComplexPoint X) {W : X.left.Opens} (hxW : x ∈ Point.overOpen W)
    (hWV : W ≤ f.left ⁻¹ᵁ
      (ComplexPoint.localEtaleCoordinates Y n (Point.map f x)).ambientCoordinateOpen)
    (j : Fin n) :
    (fun u ↦ ComplexPoint.localChart Y n (Point.map f x)
        (Point.map f ((ComplexPoint.localChart X m x).symm u)) j)
      =ᶠ[𝓝 (ComplexPoint.localChart X m x x)]
    fun u ↦ Point.evaluate W (f.left.appLE _ W hWV
      ((ComplexPoint.localEtaleCoordinates Y n (Point.map f x)).ambientCoordinateSection j))
        ((ComplexPoint.localChart X m x).symm u) := by
  have hs := ComplexPoint.mem_localChart_source X m x
  have hcont : ContinuousAt (fun u ↦ Point.map f ((ComplexPoint.localChart X m x).symm u))
      (ComplexPoint.localChart X m x x) :=
    (Point.continuous_map f).continuousAt.comp
      ((ComplexPoint.localChart X m x).continuousAt_symm
        ((ComplexPoint.localChart X m x).map_source hs))
  have hmem : Point.map f ((ComplexPoint.localChart X m x).symm (ComplexPoint.localChart X m x x)) ∈
      (ComplexPoint.localChart Y n (Point.map f x)).source := by
    rw [(ComplexPoint.localChart X m x).left_inv hs]
    exact ComplexPoint.mem_localChart_source Y n (Point.map f x)
  have hsrc := hcont ((ComplexPoint.localChart Y n (Point.map f x)).open_source.mem_nhds hmem)
  filter_upwards [hsrc, eventually_symm_mem m x hxW] with u hu hu'
  rw [ComplexPoint.localChart_apply_component_eq_evaluate Y n (Point.map f x)
      (Point.map f ((ComplexPoint.localChart X m x).symm u)) hu j,
    PointDerivationLift.evaluate_appLE f hWV _ _ hu']

/-- **Every complex point has an affine open neighbourhood inside a given open.**
Source: Mathlib `Scheme.isBasis_affineOpens`. -/
theorem exists_affine_le (X : Over (Spec (CommRingCat.of ℂ))) (x : ComplexPoint X)
    {U : X.left.Opens} (hx : x ∈ Point.overOpen U) :
    ∃ W : X.left.Opens, IsAffineOpen W ∧ x ∈ Point.overOpen W ∧ W ≤ U := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
    X.left.isBasis_affineOpens.exists_subset_of_mem_open (show x.underlying ∈ (U : Set X.left)
      from hx) U.2
  exact ⟨W, hW, hxW, hWU⟩

/-- **(S_ℂ.d) from (d1).** For complex schemes `X`, `Y` smooth of relative dimensions `m` and `n`, a
smooth morphism `f : X ⟶ Y` and a complex point `x` of `X`, if every point derivation at `x` on the
sections over an affine open `W ∋ x` is a chart derivative at `x` (hypothesis `hd1`, the statement
`complexPoint_pointDerivation_eq_chartDerivative` at `x`), then `mfderiv (Point.map f) x` is
surjective.
Source: Hartshorne, Algebraic Geometry (1977), III, Proposition 10.4 (smooth morphisms and
differentials; citation not checked against the text); `PointDerivationLift.exists_lift_of_smooth`,
`chartDerivative_pointDerivation`, `fderiv_coordinate`, `chartRep_component_eventuallyEq`. -/
theorem complexPoint_mfderiv_surjective_of_chartDerivative {X Y : Over (Spec (CommRingCat.of ℂ))}
    (m n : ℕ) [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension n Y.hom]
    (f : X ⟶ Y) [Smooth f.left] (x : ComplexPoint X)
    (hd1 : ∀ (W : X.left.Opens), IsAffineOpen W → x ∈ Point.overOpen W →
      ∀ δ : Γ(X.left, W) →+ ℂ,
        (∀ c : ℂ,
          δ (X.hom.appLE ⊤ W (by simp) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) = 0) →
        (∀ a b, δ (a * b) = Point.evaluate W a x * δ b + Point.evaluate W b x * δ a) →
        ∃ v : Fin m → ℂ, ∀ g : Γ(X.left, W),
          fderiv ℂ (fun u ↦ Point.evaluate W g ((ComplexPoint.localChart X m x).symm u))
            (ComplexPoint.localChart X m x x) v = δ g) :
    Function.Surjective (mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) (Point.map f) x) := by
  intro w
  obtain ⟨hV, hyV⟩ := coordinateOpen_isAffine_mem n (Point.map f x)
  obtain ⟨W, hW, hxW, hWV⟩ :=
    exists_affine_le X x ((Point.mem_overOpen_map_iff f x _).mp hyV)
  obtain ⟨δ, hδ, hc, hm⟩ := chartDerivative_pointDerivation n (Point.map f x) hyV w
  obtain ⟨δ', hc', hm', hlift⟩ :=
    PointDerivationLift.exists_lift_of_smooth f x hV hW hWV hxW δ hc hm
  obtain ⟨v, hv⟩ := hd1 W hW hxW δ' hc' hm'
  refine ⟨v, ?_⟩
  rw [mfderiv_pointMap_eq m n f x]
  funext j
  have hj := (hasFDerivAt_pi'.mp (differentiableAt_chartRep m n f x).hasFDerivAt) j
  rw [← fderiv_coordinate n (Point.map f x) j w, ← hδ, ← hlift, ← hv,
    ← (chartRep_component_eventuallyEq m n f x hxW hWV j).fderiv_eq (𝕜 := ℂ), hj.fderiv]
  rfl

end HodgeLean.Foundations.Library.Families.ComplexPointTangent

#print axioms HodgeLean.Foundations.Library.Families.ComplexPointTangent.eventually_symm_mem
#print axioms HodgeLean.Foundations.Library.Families.ComplexPointTangent.differentiableAt_evaluate
#print axioms HodgeLean.Foundations.Library.Families.ComplexPointTangent.chartDerivative_pointDerivation
#print axioms HodgeLean.Foundations.Library.Families.ComplexPointTangent.coordinateOpen_isAffine_mem
#print axioms HodgeLean.Foundations.Library.Families.ComplexPointTangent.fderiv_coordinate
#print axioms HodgeLean.Foundations.Library.Families.ComplexPointTangent.mfderiv_pointMap_eq
#print axioms HodgeLean.Foundations.Library.Families.ComplexPointTangent.differentiableAt_chartRep
#print axioms HodgeLean.Foundations.Library.Families.ComplexPointTangent.chartRep_component_eventuallyEq
#print axioms HodgeLean.Foundations.Library.Families.ComplexPointTangent.exists_affine_le
#print axioms HodgeLean.Foundations.Library.Families.ComplexPointTangent.complexPoint_mfderiv_surjective_of_chartDerivative
