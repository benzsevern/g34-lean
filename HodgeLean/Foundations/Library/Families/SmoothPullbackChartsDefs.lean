module

public import HodgeLean.Foundations.Analytic.Analytification
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon

/-! # Relative analytic charts of a smooth complex scheme with a section

The pullback charts use the topology of the actual fibre product on complex points.
The chart at the section remembers the analytic structure of the scheme fibres and
the local operations induced by morphisms over the base.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.CartesianMonoidalCategory
open Filter Manifold TopologicalSpace
open scoped CategoryTheory.MonObj ContDiff MonoidalCategory Topology

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackCharts

/-- The structure map, regarded as a map of complex schemes.
Source: Stacks Project (2026), Lemma 29.37.21 (Tag 054L), the relative smooth chart. -/
abbrev projection (M : Over (Spec ↧ℂ)) (X : Over M.left) :
    Over.mk (X.hom ≫ M.hom) ⟶ Over.mk M.hom :=
  Over.homMk X.hom rfl

/-- The actual topological pullback of the complex points. Source: SGA 1 (1971), Exposé XII, §1
(citation not checked against the text); the subspace topology on the fibre product. -/
abbrev Pullback {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (X : Over M.left) (q : B → ComplexPoint M) :=
  {x : B × ComplexPoint (Over.mk (X.hom ≫ M.hom)) // Point.map (projection M X) x.2 = q x.1}

/-- Insert a section over the complex point of the algebraic base in the analytic pullback. Source: Hartshorne,
Algebraic Geometry (1977), II.3.3, the universal property of a fibre product (citation not checked against the
text). -/
def ofSection {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    {X : Over M.left} (q : B → ComplexPoint M) (b : B)
    (s : Over.mk (q b).left ⟶ X) : Pullback M X q :=
  ⟨(b, Over.homMk s.left ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun f ↦ f ≫ M.hom) (Over.w s)).trans (Over.w (q b))))),
    Over.OverMorphism.ext (Over.w s)⟩

/-- Regard a point of the analytic pullback as a section over the corresponding complex point. Source: Hartshorne,
Algebraic Geometry (1977), II.3.3, the universal property of a fibre product (citation not checked against the
text). -/
def toSection {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    {X : Over M.left} {q : B → ComplexPoint M}
    (x : Pullback M X q) : Over.mk (q x.1.1).left ⟶ X :=
  Over.homMk x.1.2.left (congrArg (fun z : ComplexPoint M ↦ z.left) x.2)

/-- The scheme-theoretic fibre over the specified complex point. Source: Hartshorne, Algebraic Geometry (1977),
II.3.3, the universal property of a fibre product (citation not checked against the text). -/
abbrev Fibre {M : Over (Spec ↧ℂ)} (X : Over M.left) (σ : ComplexPoint M) :=
  (Over.pullback σ.left).obj X

/-- The universal morphism from a fibre point to an algebraic section over its base point. Source: Hartshorne,
Algebraic Geometry (1977), II.3.3, the universal property of a fibre product (citation not checked against the
text). -/
def fibreSection {M : Over (Spec ↧ℂ)} (X : Over M.left) (σ : ComplexPoint M)
    (P : ComplexPoint (Fibre X σ)) : Over.mk σ.left ⟶ X :=
  let p : Spec ↧ℂ ⟶ pullback X.hom σ.left := P.left
  have hp : p ≫ pullback.snd X.hom σ.left = 𝟙 _ := Over.w P
  Over.homMk (p ≫ pullback.fst X.hom σ.left)
    ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ.left) hp).trans (Category.id_comp _)))))

/-- A local product chart along the pullback of an algebraic section. The vertical chart agrees with
the native manifold chart structure on the scheme fibre. An endomorphism over the base is
holomorphic on the full pullback. A relative binary morphism taking the two section values to the
section value is holomorphic in the local coordinates there. Source: SGA 1 (1971), Exposé XII,
Proposition 3.1 (citation not checked against the text); Serre, GAGA (1956), §2; Conrad, Abelian
Varieties: Geometry, Parameter Spaces, and Arithmetic (2005), Remark 7.1.9 (checked against source
in the relative exponential specification). -/
structure SectionCharts (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Type} [TopologicalSpace B] [ChartedSpace E B] {M : Over (Spec ↧ℂ)}
    (X : Over M.left) (q : B → ComplexPoint M)
    (s : (𝟙_ (Over M.left)) ⟶ X) (r : ℕ) where
  charts : ChartedSpace (E × (Fin r → ℂ)) (Pullback M X q)
  manifold : let _ := charts; IsManifold 𝓘(ℂ, E × (Fin r → ℂ)) ω (Pullback M X q)
  chart : OpenPartialHomeomorph (B × (Fin r → ℂ)) (Pullback M X q)
  zero_mem : ∀ b, (b, 0) ∈ chart.source
  chart_zero : ∀ b, chart (b, 0) = ofSection q b (toUnit (Over.mk (q b).left) ≫ s)
  chart_over : ∀ p ∈ chart.source, (chart p).1.1 = p.1
  chart_analytic : let _ := charts
    ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ, Fin r → ℂ)) 𝓘(ℂ, E × (Fin r → ℂ)) ω chart chart.source
  chart_symm_analytic : let _ := charts
    ContMDiffOn 𝓘(ℂ, E × (Fin r → ℂ)) (𝓘(ℂ, E).prod 𝓘(ℂ, Fin r → ℂ)) ω chart.symm chart.target
  fibre_chart : ∀ (b : B) (d : ℕ) [SmoothOfRelativeDimension d (Fibre X (q b)).hom],
    ∃ e : OpenPartialHomeomorph (ComplexPoint (Fibre X (q b))) (Fin r → ℂ),
      (∀ x, fibreSection X (q b) x = toUnit (Over.mk (q b).left) ≫ s → x ∈ e.source) ∧
      (∀ x ∈ e.source, (b, e x) ∈ chart.source ∧
        chart (b, e x) = ofSection q b (fibreSection X (q b) x)) ∧
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin r → ℂ) ω e e.source ∧
      ContMDiffOn 𝓘(ℂ, Fin r → ℂ) 𝓘(ℂ, Fin d → ℂ) ω e.symm e.target
  endomorphism_analytic : let _ := charts
    ∀ f : X ⟶ X, ContMDiff 𝓘(ℂ, E × (Fin r → ℂ)) 𝓘(ℂ, E × (Fin r → ℂ)) ω
      (fun x ↦ ofSection q x.1.1 (toSection x ≫ f))
  binary : (X ⊗ X ⟶ X) → B × ((Fin r → ℂ) × (Fin r → ℂ)) → (Fin r → ℂ)
  binary_analytic : ∀ (f : X ⊗ X ⟶ X) (_ : lift s s ≫ f = s) (b : B),
    ContMDiffAt (𝓘(ℂ, E).prod (𝓘(ℂ, Fin r → ℂ).prod 𝓘(ℂ, Fin r → ℂ)))
      𝓘(ℂ, Fin r → ℂ) ω (binary f) (b, (0, 0))
  binary_eq : ∀ (f : X ⊗ X ⟶ X) (_ : lift s s ≫ f = s) (b : B),
    ∀ᶠ p in 𝓝 (b, ((0 : Fin r → ℂ), (0 : Fin r → ℂ))),
      (p.1, p.2.1) ∈ chart.source ∧ (p.1, p.2.2) ∈ chart.source ∧
      (p.1, binary f p) ∈ chart.source ∧
      ∃ x y : Over.mk (q p.1).left ⟶ X,
        chart (p.1, p.2.1) = ofSection q p.1 x ∧
        chart (p.1, p.2.2) = ofSection q p.1 y ∧
        chart (p.1, binary f p) = ofSection q p.1 (lift x y ≫ f)

example (M : Over (Spec ↧ℂ)) (X : Over M.left) : (projection M X).left = X.hom := rfl

example {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    (X : Over M.left) (q : B → ComplexPoint M) (x : Pullback M X q) :
    Point.map (projection M X) x.1.2 = q x.1.1 := x.2

example {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    {X : Over M.left} (q : B → ComplexPoint M) (b : B)
    (s : Over.mk (q b).left ⟶ X) : (ofSection q b s).1.1 = b := rfl

example {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    {X : Over M.left} {q : B → ComplexPoint M} (x : Pullback M X q) :
    (toSection x).left = x.1.2.left := rfl

example {M : Over (Spec ↧ℂ)} (X : Over M.left) (σ : ComplexPoint M)
    (x : ComplexPoint (Fibre X σ)) :
    (fibreSection X σ x).left = x.left ≫ pullback.fst X.hom σ.left := rfl

example {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace B] [ChartedSpace E B] {M : Over (Spec ↧ℂ)}
    (X : Over M.left) (q : B → ComplexPoint M) (s : (𝟙_ (Over M.left)) ⟶ X)
    (r : ℕ) (D : SectionCharts E X q s r) (b : B) : (b, 0) ∈ D.chart.source :=
  D.zero_mem b

#print axioms Pullback
#print axioms ofSection
#print axioms toSection
#print axioms fibreSection
#print axioms SectionCharts

end HodgeLean.Foundations.Library.Families.SmoothPullbackCharts
