module

public import HodgeLean.Foundations.Library.Families.RelativeTorusExponentialDefs

/-! # Relative Lie coordinates on the actual pullback
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Manifold TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations.Program
open scoped ContDiff Topology CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativeTorusLieCharts

open RelativeTorusExponential
open RelativeDegreeOnePeriodCoordinates (fibreDimension)

/-- The part of the pullback over an open base, with its inherited topology.
Source: Conrad, *Abelian Varieties: Geometry, Parameter Spaces, and Arithmetic* (2005),
Remark 7.1.9 (checked against source). -/
abbrev OverOpen {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (U : Opens B) :=
  PullbackPoints M A (fun b : U ↦ q b)

/-- The additive homomorphism underlying the chosen exponential of an actual fibre.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1
(checked against source in the relative exponential specification). -/
def fibreExpHom {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) (hP : IsProjective (b1_complexFiber A σ).total.hom) :
    (Fin (fibreDimension A σ) → ℂ) →+ Additive (ComplexPoint (b1_complexFiber A σ).total) :=
  letI : IsProjective (b1_complexFiber A σ).total.hom := hP
  letI : IsIntegral (b1_complexFiber A σ).total.left := b1_baseChange_isIntegral_of_field A σ.left
  letI : IsCommMonObj (b1_complexFiber A σ).total := isCommMonObj_of_complexSelfProductIntegral _
    (complexSelfProductIntegral_of_isIntegral _)
  complexExponentialHom (b1_complexFiber A σ).total (fibreDimension A σ)

/-- An identity chart centred at the unit, its normalized fibrewise Lie frame, and the
analytic group operations used near the identity and to take fibrewise powers.
Source: Conrad, *Abelian Varieties: Geometry, Parameter Spaces, and Arithmetic* (2005),
§7.1, immediately before Example 7.1.2 (checked against source). -/
structure AnalyticLieCharts (E V : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {B T : Type} [TopologicalSpace B] [ChartedSpace E B] [TopologicalSpace T]
    {G : B → Type} [∀ b, AddGroup (G b)]
    (exp : ∀ b, V →+ G b) (incl : ∀ b, G b → T) (base : T → B) where
  charts : ChartedSpace (E × V) T
  manifold : letI := charts; IsManifold 𝓘(ℂ, E × V) ω T
  incl_injective : ∀ b, Function.Injective (incl b)
  incl_over : ∀ b x, base (incl b x) = b
  identityChart : OpenPartialHomeomorph (B × V) T
  zero_mem : ∀ b, (b, 0) ∈ identityChart.source
  chart_zero : ∀ b, identityChart (b, 0) = incl b 0
  chart_over : ∀ p ∈ identityChart.source, base (identityChart p) = p.1
  chart_analytic : letI := charts
    ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ, V)) 𝓘(ℂ, E × V) ω
      identityChart identityChart.source
  chart_symm_analytic : letI := charts
    ContMDiffOn 𝓘(ℂ, E × V) (𝓘(ℂ, E).prod 𝓘(ℂ, V)) ω
      identityChart.symm identityChart.target
  fibre_continuous : ∀ b, Continuous (fun v ↦ incl b (exp b v))
  vertical_normalization : ∀ b,
    HasFDerivAt (fun v ↦ (identityChart.symm (incl b (exp b v))).2)
      (ContinuousLinearMap.id ℂ V) 0
  localLaw : B × (V × V) → V
  localLaw_analytic : ∀ b,
    ContMDiffAt (𝓘(ℂ, E).prod (𝓘(ℂ, V).prod 𝓘(ℂ, V))) 𝓘(ℂ, V) ω localLaw (b, (0, 0))
  localLaw_eq : ∀ b, ∀ᶠ p in 𝓝 (b, ((0 : V), (0 : V))),
    (p.1, p.2.1) ∈ identityChart.source ∧ (p.1, p.2.2) ∈ identityChart.source ∧
    (p.1, localLaw p) ∈ identityChart.source ∧
    ∃ x y : G p.1,
      identityChart (p.1, p.2.1) = incl p.1 x ∧
      identityChart (p.1, p.2.2) = incl p.1 y ∧
      identityChart (p.1, localLaw p) = incl p.1 (x + y)
  powers : ℕ → T → T
  powers_eq : ∀ n b x, powers n (incl b x) = incl b (n • x)
  powers_analytic : letI := charts
    ∀ n, ContMDiff 𝓘(ℂ, E × V) 𝓘(ℂ, E × V) ω (powers n)

/-- In the retained frame, a chart along the zero section agrees with the actual fibre
exponential and is holomorphic in both directions.
Source: Corvaja–Noguchi–Zannier, *Analytic and rational sections of relative semi-abelian
varieties*, arXiv:2005.06349v1, §4.2, Eq. (4.6) (checked against source for a disc). -/
def HasExponentialChart {E V B T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace B] [ChartedSpace E B]
    [TopologicalSpace T] {G : B → Type} [∀ b, AddGroup (G b)]
    {exp : ∀ b, V →+ G b} {incl : ∀ b, G b → T} {base : T → B}
    (C : AnalyticLieCharts E V exp incl base) : Prop :=
  letI := C.charts
  ∃ e : OpenPartialHomeomorph (B × V) T,
    (∀ b, (b, 0) ∈ e.source) ∧
    (∀ p ∈ e.source, e p = incl p.1 (exp p.1 p.2)) ∧
    ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ, V)) 𝓘(ℂ, E × V) ω e e.source ∧
    ContMDiffOn 𝓘(ℂ, E × V) (𝓘(ℂ, E).prod 𝓘(ℂ, V)) ω e.symm e.target

example {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (U : Opens B) :
    Continuous (fun x : OverOpen A q U ↦ x.1.1) :=
  continuous_fst.comp continuous_subtype_val

example {E V B T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace B] [ChartedSpace E B]
    [TopologicalSpace T] {G : B → Type} [∀ b, AddGroup (G b)]
    {exp : ∀ b, V →+ G b} {incl : ∀ b, G b → T} {base : T → B}
    (C : AnalyticLieCharts E V exp incl base) (b : B) :
    C.identityChart (b, 0) = incl b 0 :=
  C.chart_zero b

#print axioms OverOpen
#print axioms fibreExpHom
#print axioms AnalyticLieCharts
#print axioms HasExponentialChart

end HodgeLean.Foundations.Library.Families.RelativeTorusLieCharts
