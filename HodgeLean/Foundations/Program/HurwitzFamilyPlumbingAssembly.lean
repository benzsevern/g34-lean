module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HurwitzFamilyPlumbingAssemblyDefs
import HodgeLean.Foundations.Program.HurwitzFamilyPlumbingAssemblyProofs

public section

noncomputable section

open scoped Manifold ContDiff Topology
open Set Manifold
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Program.HurwitzFamilyAtlas

namespace HodgeLean.Foundations.Program.HurwitzFamilyPlumbingAssembly

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}} {r : ℕ} {f : ∀ b, C b → OnePoint ℂ}
    {σ : X → OnePoint ℂ} {p : E → Fin r → ℂ}

/-- The outer fibre chart is holomorphic in the maximal atlas.
Source: Kodaira, *Complex Manifolds and Deformation of Complex Structures* (1986), §2.1
(adapted charts, citation not checked against the text). -/
theorem outer_stationary [TopologicalSpace B] (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ}
    (hρ : 0 < ρ) (D : rf4_OuterData (C c) (outerRegion f (fun b ↦ p (β b)) c ρ))
    (hsrc : ∀ i, (D.P.chart i).source ⊆ outerRegion f (fun b ↦ p (β b)) c (ρ / 2))
    {V : Set B} (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2)
    (Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V}) (hΦπ : ∀ q, π (Φ q).val = q.1.val)
    (hΦσ : ∀ q, q.2 ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) → σ (Φ q).val = f c q.2)
    (t : V) (i : Fin D.P.n) :
    (plumbingFibreMap (e := e) Φ hΦπ t).symm.toOpenPartialHomeomorph ≫ₕ D.P.chart i ∈
      IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (C t) :=
  HurwitzFamilyPlumbingAssemblyProofs.outer_stationary_aux A c hρ D hsrc hsmall Φ hΦπ hΦσ t i

/-- The transported outer coordinate is analytic on the total family.
Source: Kodaira, *Complex Manifolds and Deformation of Complex Structures* (1986), §2.1
(adapted charts, citation not checked against the text). -/
theorem outer_analytic [TopologicalSpace B] (A : HurwitzFamilyAtlas E β π C e r f σ p)
    (hβ : Topology.IsOpenEmbedding β) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (D : rf4_OuterData (C c) (outerRegion f (fun b ↦ p (β b)) c ρ))
    (hsrc : ∀ i, (D.P.chart i).source ⊆ outerRegion f (fun b ↦ p (β b)) c (ρ / 2))
    {V : Set B} (hV : IsOpen V) (hsmall : ∀ t ∈ V, ∀ j, ‖p (β t) j - p (β c) j‖ < ρ / 2)
    (Φ : ↥V × C c ≃ₜ {x : X // π x ∈ V}) (hΦπ : ∀ q, π (Φ q).val = q.1.val)
    (hΦσ : ∀ q, q.2 ∈ outerRegion f (fun b ↦ p (β b)) c (ρ / 2) → σ (Φ q).val = f c q.2)
    (i : Fin D.P.n) :
    ∀ φ ∈ A.chart.atlas, AnalyticOn ℂ
      (familyPlumbingOuterCoordinate Φ (D.P.chart i) ∘ φ.symm)
      (φ.target ∩ φ.symm ⁻¹' familyPlumbingOuterSource Φ (D.P.chart i)) :=
  HurwitzFamilyPlumbingAssemblyProofs.outer_analytic_aux A hβ c hρ D hsrc hV hsmall Φ hΦπ hΦσ i

/-- Distinct reference inner components are disjoint.
Source: Forster, *Lectures on Riemann Surfaces* (1981), §4
(local power charts, citation not checked against the text). -/
theorem inner_disjoint [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    (D : rf4_OuterData (C c) (outerRegion f (fun b ↦ p (β b)) c ρ))
    (ram : Fin D.m ≃ {x : C c // ∃ j, f c x = (p (β c) j : OnePoint ℂ)})
    (idx : Fin D.m → Fin r)
    (hram : ∀ k, f c (ram k).val = (p (β c) (idx k) : OnePoint ℂ) ∧ D.c k = p (β c) (idx k)) :
    Pairwise fun k k' : Fin D.m ↦ Disjoint
      (connectedComponentIn (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k) (2 * ρ)))
        (ram k).val)
      (connectedComponentIn (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k') (2 * ρ)))
        (ram k').val) :=
  HurwitzFamilyPlumbingAssemblyProofs.inner_disjoint_aux A c hρ hsep D ram idx hram

/-- The reference outer region and inner components cover the fibre.
Source: Forster, *Lectures on Riemann Surfaces* (1981), §4 and §8
(local power charts and covering continuation, citation not checked against the text). -/
theorem inner_cover [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    (D : rf4_OuterData (C c) (outerRegion f (fun b ↦ p (β b)) c ρ))
    (ram : Fin D.m ≃ {x : C c // ∃ j, f c x = (p (β c) j : OnePoint ℂ)})
    (idx : Fin D.m → Fin r)
    (hram : ∀ k, f c (ram k).val = (p (β c) (idx k) : OnePoint ℂ) ∧ D.c k = p (β c) (idx k))
    (y : C c) :
    y ∈ outerRegion f (fun b ↦ p (β b)) c ρ ∨ ∃ k, y ∈
      connectedComponentIn (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k) (2 * ρ)))
        (ram k).val :=
  HurwitzFamilyPlumbingAssemblyProofs.inner_cover_aux A c hρ hsep D ram idx hram y

/-- An inner component meets the outer region in the image of its reference annulus.
Source: Forster, *Lectures on Riemann Surfaces* (1981), §4
(local power charts, citation not checked against the text). -/
theorem inner_overlap [∀ b, T2Space (C b)] [∀ b, CompactSpace (C b)]
    (A : HurwitzFamilyAtlas E β π C e r f σ p) (c : B) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ j j', j ≠ j' → 6 * ρ < ‖p (β c) j - p (β c) j'‖)
    (D : rf4_OuterData (C c) (outerRegion f (fun b ↦ p (β b)) c ρ))
    (ram : Fin D.m ≃ {x : C c // ∃ j, f c x = (p (β c) j : OnePoint ℂ)})
    (idx : Fin D.m → Fin r) (hDr : D.r = ρ)
    (hram : ∀ k, f c (ram k).val = (p (β c) (idx k) : OnePoint ℂ) ∧ D.c k = p (β c) (idx k))
    (hann : ∀ k, (D.P.chart (D.ann k)).source ⊆ connectedComponentIn
        (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k) (3 * ρ))) (ram k).val ∧
      ∀ y ∈ (D.P.chart (D.ann k)).source,
        f c y = ((D.c k + D.P.chart (D.ann k) y ^ D.deg k : ℂ) : OnePoint ℂ))
    (k : Fin D.m) :
    outerRegion f (fun b ↦ p (β b)) c ρ ∩
        connectedComponentIn (f c ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball (D.c k) (2 * ρ)))
          (ram k).val =
      (D.P.chart (D.ann k)).symm '' b63r_annulus (D.deg k) D.r :=
  HurwitzFamilyPlumbingAssemblyProofs.inner_overlap_aux A c hρ hsep D ram idx hDr hram hann k

#print axioms outer_stationary
#print axioms outer_analytic
#print axioms inner_disjoint
#print axioms inner_cover
#print axioms inner_overlap

end HodgeLean.Foundations.Program.HurwitzFamilyPlumbingAssembly
