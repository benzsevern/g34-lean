module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.HolomorphicCurveFamilyDefs
public import HodgeLean.Foundations.Program.HurwitzPrymCovSphere

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily

namespace HodgeLean.Foundations.Program.HurwitzFamilyAtlas

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- **A Hurwitz family in fibred charts**. A holomorphic family atlas on a total space `X` over a
base with coordinate `β : B → E`, together with a sphere map `σ : X → ℙ¹` and branch positions
`p : E → Fin r → ℂ`, such that: `σ` is holomorphic in the charts of the atlas; `p` is analytic near
the base coordinates and `p (β b)` is injective in `j`; on every fibre `σ ∘ e b` is the given cover
map `f b`, which is locally injective off the branch values `p (β b) j`; and at every point over a
branch value `p (β (π y)) j` there is a chart of the atlas whose fibre coordinate `w` satisfies
`σ = p (β ·) j + w ^ n` with `0 < n` on its source (a moving power chart, `w ^ n = σ − p (β ·) j`).
Source: Fulton, *Hurwitz schemes and irreducibility of moduli of algebraic curves*, Ann. of Math. 90
(1969), 542–575 (Hurwitz families over the configuration space; citation not checked against the
text); Forster, *Lectures on Riemann Surfaces*, GTM 81 (1981), §2 Thm 2.1 (local form `z ↦ z ^ n` of
a holomorphic map), §4 (unbranched points are local homeomorphisms) and §8 (branched coverings of
the sphere); none of these citations checked against the text; weil-qsqrt3 v1.5, §3.1, TeX l. 165
(the Hurwitz space is finite étale over the configuration space; checked against source) and §8.1,
proof of Lemma `lem:gm`, TeX l. 472 (local form `z ↦ z ^ e` near a branch point; checked against
source). -/
structure HurwitzFamilyAtlas (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] (β : B → E) (π : X → B)
    (C : B → Type) [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    (e : ∀ b, C b ≃ₜ {x // π x = b}) (r : ℕ) (f : ∀ b, C b → OnePoint ℂ)
    (σ : X → OnePoint ℂ) (p : E → Fin r → ℂ)
    extends HolomorphicFamilyAtlas E β π C e where
  /-- The sphere map is holomorphic in the charts of the atlas. -/
  sphere_holomorphic : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ω σ
  /-- The branch positions are analytic near every base coordinate. -/
  branch_analytic : AnalyticOnNhd ℂ p (Set.range β)
  /-- The branch positions of every fibre are pairwise distinct. -/
  branch_injective : ∀ b, Function.Injective (p (β b))
  /-- On every fibre the sphere map is the given cover map. -/
  sphere_fibre : ∀ b (x : C b), σ (e b x).val = f b x
  /-- The cover map of every fibre is locally injective off the branch values. -/
  unramified : ∀ b (x : C b),
    f b x ∉ Set.range (fun j ↦ (p (β b) j : OnePoint ℂ)) → ∃ s ∈ 𝓝 x, Set.InjOn (f b) s
  /-- At every point over a branch value, a moving power chart of the atlas. -/
  power_chart : ∀ (y : X) (j : Fin r), σ y = (p (β (π y)) j : OnePoint ℂ) →
    ∃ φ ∈ atlas (E × ℂ) X, y ∈ φ.source ∧ ∃ n : ℕ, 0 < n ∧
      ∀ x ∈ φ.source, σ x = ((p (β (π x)) j + (φ x).2 ^ n : ℂ) : OnePoint ℂ)

example (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] (β : B → E) (π : X → B)
    (C : B → Type) [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    (e : ∀ b, C b ≃ₜ {x // π x = b}) (r : ℕ) (f : ∀ b, C b → OnePoint ℂ)
    (σ : X → OnePoint ℂ) (p : E → Fin r → ℂ) (A : HurwitzFamilyAtlas E β π C e r f σ p)
    (b : B) (x : C b) : σ (e b x).val = f b x :=
  A.sphere_fibre b x

/-- The outer region of a fibre: the points whose image under the cover map lies outside the closed
discs of radius `ρ` about the branch values (`∞` included). This is the region `O` of unit i.2.
Source: the region `O` of the plumbing datum `rf4_Plumbing` (`RelativeFrameOperatorDefs.lean`);
Forster, GTM 81, §4 (unbranched part of a covering; citation not checked against the text). -/
def outerRegion {B : Type} {C : B → Type} {r : ℕ} (f : ∀ b, C b → OnePoint ℂ)
    (q : B → Fin r → ℂ) (b : B) (ρ : ℝ) : Set (C b) :=
  {x | ∀ (j : Fin r) (z : ℂ), f b x = (z : OnePoint ℂ) → ρ < dist z (q b j)}

example {B : Type} {C : B → Type} (f : ∀ b, C b → OnePoint ℂ) (q : B → Fin 0 → ℂ) (b : B)
    (ρ : ℝ) (x : C b) : x ∈ outerRegion f q b ρ :=
  fun j ↦ j.elim0

end HodgeLean.Foundations.Program.HurwitzFamilyAtlas
