module

public import HodgeLean.Foundations.Program.G34Native.RiemannExistencePeripheralExport
public import HodgeLean.Foundations.Program.G34Native.BasedCoveringMapNaturality
public import HodgeLean.Foundations.Program.G34Native.ReversedBasedPresentation
import Mathlib.Tactic.Choose

@[expose] public section

/-! # Compact cover existence retaining geometric peripheral paths -/
set_option maxHeartbeats 400000
noncomputable section
open Topology
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- The actual based monodromy at the chosen point of a compact cover.
Source: `based_monodromy_naturality`. -/
def NielsenPeripheralCoverExport.Retains {G : Type} [Group G] [Finite G] {r : ℕ}
    (D : GaloisCurveCover G r)
    (P : ∀ (b : Fin r → OnePoint ℂ) (y : ↥(Set.range b)ᶜ),
      (Fin r → FundamentalGroup ↥(Set.range b)ᶜ y) → Prop) : Prop :=
  ∃ (y : D.puncturedBase) (x : D.puncturedMap ⁻¹' {y})
    (γ : Fin r → FundamentalGroup D.puncturedBase y),
    (List.ofFn γ).prod = 1 ∧
    (∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).prod = 1 →
      ∃! φ : FundamentalGroup D.puncturedBase y →* H, ∀ j, φ (γ j) = v j) ∧
    (∀ j, D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j) =
      MulOpposite.op (D.root j.rev)) ∧
    (∀ j, ∃ L : PeripheralLasso (Set.range D.branch) y (D.branch j.rev),
      FundamentalGroup.fromPath ⟦L.loop⟧ = γ j) ∧ P D.branch y γ

/-- Retain the supplied presentation through compactification.
Source: Forster, Lectures on Riemann Surfaces, Theorem 8.4; `based_monodromy_naturality`. -/
theorem NielsenPeripheralCoverExport.ofPresentation {G : Type} [Group G] [Finite G]
    {r : ℕ} (hr : 2 ≤ r) (g : Fin r → G) (hg : b4_Nielsen g)
    (hne : ∀ j, g j ≠ 1) (b : Fin r → OnePoint ℂ) (hb : Function.Injective b)
    (P : ∀ (b : Fin r → OnePoint ℂ) (y : ↥(Set.range b)ᶜ),
      (Fin r → FundamentalGroup ↥(Set.range b)ᶜ y) → Prop)
    (y : ↥(Set.range b)ᶜ) (γ : Fin r → FundamentalGroup ↥(Set.range b)ᶜ y)
    (hprod : (List.ofFn γ).prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).prod = 1 →
      ∃! φ : FundamentalGroup ↥(Set.range b)ᶜ y →* H, ∀ j, φ (γ j) = v j)
    (hper : ∀ j, ∃ L : PeripheralLasso (Set.range b) y (b j.rev),
      FundamentalGroup.fromPath ⟦L.loop⟧ = γ j)
    (hP : P b y γ) :
    ∃ D : GaloisCurveCover G r, D.root = g ∧ D.branch = b ∧ NielsenPeripheralCoverExport.Retains D P := by
  obtain ⟨C, _, _, _, _, _, _, _, _, hfaith, f, hG, hf, hgal, hfree, hrot,
    U, _, _, p, hp, e, ι, hm, hι, _, hιf, hιG⟩ :=
    RiemannExistencePeripheralExport.ofPresentation g hg b y γ hprod hu hper
  letI := hfaith
  have hnc : ∃ x y, f x ≠ f y := by
    obtain ⟨x, hx, _⟩ := hrot ⟨0, by omega⟩
    obtain ⟨z, hz, _⟩ := hrot ⟨1, by omega⟩
    refine ⟨x, z, ?_⟩
    rw [hx, hz]
    exact fun he ↦ (by simpa using congrArg Fin.val (hb he) : False)
  let D : GaloisCurveCover G r := {
    C := C
    map := f
    holomorphic_map := hf
    holomorphic_action := hG
    galois := hgal
    surjective := b4_surjective (Module.finrank_self ℂ) (Module.finrank_self ℂ) f hf hnc
    branch := b
    branch_injective := hb
    root := g
    root_nontrivial := hne
    rotation := hrot
    unramified_elsewhere := hfree }
  have hmem : ∀ u, ι u ∈ D.puncturedSurface := by
    intro u
    change f (ι u) ∉ Set.range b
    rw [hιf]
    exact (p u).2
  let F : C(U, D.puncturedSurface) :=
    ⟨fun u => ⟨ι u, hmem u⟩, hι.continuous.subtype_mk hmem⟩
  have hF : ∀ u, D.puncturedMap (F u) = p u := by
    intro u
    exact Subtype.ext (hιf u)
  have hFG : ∀ (h : G) (u : U), F (h • u) = h • F u := by
    intro h u
    exact Subtype.ext (hιG h u)
  have hnat := based_monodromy_naturality p D.puncturedMap hp
    D.puncturedMap_isQuotientCoveringMap F hF hFG y e
  refine ⟨D, rfl, rfl, y, ⟨F e, (hF e).trans e.2⟩, γ, hprod, hu, ?_, hper, hP⟩
  intro j
  exact (congrArg (fun φ => φ (γ j)) hnat).trans (hm j)

/-- Store the based presentation on the actual punctured cover in export order.
Source: `NielsenPeripheralCoverExport.Retains`. -/
structure NielsenPeripheralCoverExport.RetainsData {G : Type} [Group G] [Finite G] {r : ℕ}
    (D : GaloisCurveCover G r)
    (P : ∀ (b : Fin r → OnePoint ℂ) (y : ↥(Set.range b)ᶜ),
      (Fin r → FundamentalGroup ↥(Set.range b)ᶜ y) → Prop) where
  y : D.puncturedBase
  x : D.puncturedMap ⁻¹' {y}
  gamma : Fin r → FundamentalGroup D.puncturedBase y
  lassos : ∀ j : Fin r, PeripheralLasso (Set.range D.branch) y (D.branch j.rev)
  prod_eq : (List.ofFn gamma).prod = 1
  universal : ∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).prod = 1 →
    ∃! φ : FundamentalGroup D.puncturedBase y →* H, ∀ j, φ (gamma j) = v j
  monodromy : ∀ j, D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (gamma j) =
    MulOpposite.op (D.root j.rev)
  lasso_class : ∀ j, FundamentalGroup.fromPath ⟦(lassos j).loop⟧ = gamma j
  presentation : P D.branch y gamma

/-- Forget the stored witnesses.
Source: `NielsenPeripheralCoverExport.Retains`. -/
theorem NielsenPeripheralCoverExport.RetainsData.retains {G : Type} [Group G] [Finite G]
    {r : ℕ} {D : GaloisCurveCover G r}
    {P : ∀ (b : Fin r → OnePoint ℂ) (y : ↥(Set.range b)ᶜ),
      (Fin r → FundamentalGroup ↥(Set.range b)ᶜ y) → Prop} (d : RetainsData D P) :
    Retains D P :=
  ⟨d.y, d.x, d.gamma, d.prod_eq, d.universal, d.monodromy, fun j ↦ ⟨d.lassos j, d.lasso_class j⟩, d.presentation⟩

set_option maxHeartbeats 400000 in
/-- Compactify with the supplied basepoint, generators and lasso representatives as fields.
Source: Forster, Lectures on Riemann Surfaces, Theorem 8.4; `based_monodromy_naturality`. -/
def NielsenPeripheralCoverExport.ofPresentationData {G : Type} [Group G] [Finite G]
    {r : ℕ} (hr : 2 ≤ r) (g : Fin r → G) (hg : b4_Nielsen g)
    (hne : ∀ j, g j ≠ 1) (b : Fin r → OnePoint ℂ) (hb : Function.Injective b)
    (P : ∀ (b : Fin r → OnePoint ℂ) (y : ↥(Set.range b)ᶜ),
      (Fin r → FundamentalGroup ↥(Set.range b)ᶜ y) → Prop)
    (y : ↥(Set.range b)ᶜ) (γ : Fin r → FundamentalGroup ↥(Set.range b)ᶜ y)
    (hprod : (List.ofFn γ).prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).prod = 1 →
      ∃! φ : FundamentalGroup ↥(Set.range b)ᶜ y →* H, ∀ j, φ (γ j) = v j)
    (L : ∀ j : Fin r, PeripheralLasso (Set.range b) y (b j.rev))
    (hL : ∀ j, FundamentalGroup.fromPath ⟦(L j).loop⟧ = γ j)
    (hP : P b y γ) :
    Σ D : {D : GaloisCurveCover G r // D.root = g ∧ D.branch = b}, RetainsData D.val P := by
  choose C topology chart manifold hausdorff compact connected nonempty action hfaith f
    hG hf hgal hfree hrot U uTopology uAction p hp e ι hm hι _ hιf hιG using
    RiemannExistencePeripheralExport.ofPresentation g hg b y γ hprod hu (fun j ↦ ⟨L j, hL j⟩)
  letI := topology
  letI := chart
  letI := manifold
  letI := hausdorff
  letI := compact
  letI := connected
  letI := nonempty
  letI := action
  letI := uTopology
  letI := uAction
  letI := hfaith
  have hnc : ∃ x y, f x ≠ f y := by
    obtain ⟨x, hx, _⟩ := hrot ⟨0, by omega⟩
    obtain ⟨z, hz, _⟩ := hrot ⟨1, by omega⟩
    refine ⟨x, z, ?_⟩
    rw [hx, hz]
    exact fun he ↦ (by simpa using congrArg Fin.val (hb he) : False)
  let D : GaloisCurveCover G r := {
    C := C
    map := f
    holomorphic_map := hf
    holomorphic_action := hG
    galois := hgal
    surjective := b4_surjective (Module.finrank_self ℂ) (Module.finrank_self ℂ) f hf hnc
    branch := b
    branch_injective := hb
    root := g
    root_nontrivial := hne
    rotation := hrot
    unramified_elsewhere := hfree }
  have hmem : ∀ u, ι u ∈ D.puncturedSurface := by
    intro u
    change f (ι u) ∉ Set.range b
    rw [hιf]
    exact (p u).2
  let F : C(U, D.puncturedSurface) :=
    ⟨fun u => ⟨ι u, hmem u⟩, hι.continuous.subtype_mk hmem⟩
  have hF : ∀ u, D.puncturedMap (F u) = p u := by
    intro u
    exact Subtype.ext (hιf u)
  have hFG : ∀ (h : G) (u : U), F (h • u) = h • F u := by
    intro h u
    exact Subtype.ext (hιG h u)
  have hnat := based_monodromy_naturality p D.puncturedMap hp
    D.puncturedMap_isQuotientCoveringMap F hF hFG y e
  refine ⟨⟨D, rfl, rfl⟩, ⟨y, ⟨F e, (hF e).trans e.2⟩, γ, L, hprod, hu, ?_, hL, hP⟩⟩
  intro j
  exact (congrArg (fun φ => φ (γ j)) hnat).trans (hm j)

example {G : Type} [Group G] [Finite G]
    {r : ℕ} (hr : 2 ≤ r) (g : Fin r → G) (hg : b4_Nielsen g)
    (hne : ∀ j, g j ≠ 1) (b : Fin r → OnePoint ℂ) (hb : Function.Injective b)
    (P : ∀ (b : Fin r → OnePoint ℂ) (y : ↥(Set.range b)ᶜ),
      (Fin r → FundamentalGroup ↥(Set.range b)ᶜ y) → Prop)
    (y : ↥(Set.range b)ᶜ) (γ : Fin r → FundamentalGroup ↥(Set.range b)ᶜ y)
    (hprod : (List.ofFn γ).prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H), (List.ofFn v).prod = 1 →
      ∃! φ : FundamentalGroup ↥(Set.range b)ᶜ y →* H, ∀ j, φ (γ j) = v j)
    (L : ∀ j : Fin r, PeripheralLasso (Set.range b) y (b j.rev))
    (hL : ∀ j, FundamentalGroup.fromPath ⟦(L j).loop⟧ = γ j)
    (hP : P b y γ) :
    (NielsenPeripheralCoverExport.ofPresentationData hr g hg hne b hb P y γ hprod hu L hL hP).2.gamma = γ :=
  rfl

/-- The compact B4 cover retains actual geometric positive lassos on the same base,
fibre point and punctured map, with the exact stored monodromy tuple.
Source: Forster, Lectures on Riemann Surfaces, Theorem 8.4; Hatcher §1.3;
Fried, Israel J. Math. 179 (2010), §§1.1–1.2; `riemannExistence_peripheral`. -/
theorem GaloisCurveCover.exists_of_nielsen_peripheral {G : Type} [Group G] [Finite G]
    {r : ℕ} (hr : 2 ≤ r) (g : Fin r → G) (hg : b4_Nielsen g)
    (hne : ∀ j, g j ≠ 1) (b : Fin r → OnePoint ℂ) (hb : Function.Injective b) :
    ∃ D : GaloisCurveCover G r, D.root = g ∧ D.branch = b ∧
      ∃ (y : D.puncturedBase) (x : D.puncturedMap ⁻¹' {y})
        (γ : Fin r → FundamentalGroup D.puncturedBase y),
        (List.ofFn γ).reverse.prod = 1 ∧
        (∀ (H : Type) [Group H] (v : Fin r → H),
          (List.ofFn v).reverse.prod = 1 →
            ∃! φ : FundamentalGroup D.puncturedBase y →* H, ∀ j, φ (γ j) = v j) ∧
        (∀ j, D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j) =
          MulOpposite.op (D.root j)) ∧
        ∀ j, ∃ L : PeripheralLasso (Set.range D.branch) y (D.branch j),
          FundamentalGroup.fromPath ⟦L.loop⟧ = γ j := by
  obtain ⟨y, hy⟩ := HurwitzPrymRR_exists_not_mem
    (Module.finrank_self ℂ) (Set.finite_range b)
  obtain ⟨γ, hp, hu, hper⟩ := peripheral_presentation_on_set hr (b ∘ Fin.rev)
    (hb.comp Fin.rev_injective) (Set.range b) (Fin.rev_surjective.range_comp b).symm ⟨y, hy⟩
  obtain ⟨D, hroot, hbranch, y, x, γ, hprod, hu, hm, hper, _⟩ :=
    NielsenPeripheralCoverExport.ofPresentation hr g hg hne b hb (fun _ _ _ ↦ True)
      ⟨y, hy⟩ γ hp hu hper trivial
  obtain ⟨hrev, hurev⟩ := based_presentation_reverse γ hprod hu
  refine ⟨D, hroot, hbranch, y, x, (fun j => γ j.rev), hrev, hurev, ?_, ?_⟩
  · intro j
    simpa only [Fin.rev_rev] using hm j.rev
  · intro j
    have transport (k : Fin r) (hk : k = j)
        (h : ∃ L : PeripheralLasso (Set.range D.branch) y (D.branch k),
          FundamentalGroup.fromPath ⟦L.loop⟧ = γ j.rev) :
        ∃ L : PeripheralLasso (Set.range D.branch) y (D.branch j),
          FundamentalGroup.fromPath ⟦L.loop⟧ = γ j.rev := by
      cases hk
      exact h
    exact transport _ (Fin.rev_rev j) (hper j.rev)

#print axioms GaloisCurveCover.exists_of_nielsen_peripheral
end HodgeLean.Foundations.Program.G34Native
