module

public import HodgeLean.Foundations.Program.G34Native.RiemannExistenceMarkedExport
public import HodgeLean.Foundations.Program.G34Native.BasedCoveringMapNaturality
public import HodgeLean.Foundations.Program.G34Native.ReversedBasedPresentation

@[expose] public section

/-! # Compact cover existence with its full based presentation -/
set_option maxHeartbeats 400000
noncomputable section
open Topology
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- The B4 construction exports a compact cover and the based presentation of its actual
punctured map, including the reversed-product relation and exact monodromy values.
Source: Forster, Lectures on Riemann Surfaces, Theorem 8.4;
Hatcher, Algebraic Topology, §1.3; `riemannExistence_marked`. -/
theorem GaloisCurveCover.exists_of_nielsen_marked {G : Type} [Group G] [Finite G]
    {r : ℕ} (hr : 2 ≤ r) (g : Fin r → G) (hg : b4_Nielsen g)
    (hne : ∀ j, g j ≠ 1) (b : Fin r → OnePoint ℂ) (hb : Function.Injective b) :
    ∃ D : GaloisCurveCover G r, D.root = g ∧ D.branch = b ∧
      ∃ (y : D.puncturedBase) (x : D.puncturedMap ⁻¹' {y})
        (γ : Fin r → FundamentalGroup D.puncturedBase y),
        (List.ofFn γ).reverse.prod = 1 ∧
        (∀ (H : Type) [Group H] (v : Fin r → H),
          (List.ofFn v).reverse.prod = 1 →
            ∃! φ : FundamentalGroup D.puncturedBase y →* H, ∀ j, φ (γ j) = v j) ∧
        ∀ j, D.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite x (γ j) =
          MulOpposite.op (D.root j) := by
  obtain ⟨C, _, _, _, _, _, _, _, _, hfaith, f, hG, hf, hgal, hfree, hrot,
    y, γ, U, _, _, p, hp, e, ι, hprod, hu, hm, hι, hιr, hιf, hιG⟩ :=
      riemannExistence_marked g hg b hb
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
  obtain ⟨hrev, hurev⟩ := based_presentation_reverse γ hprod hu
  refine ⟨D, rfl, rfl, y, ⟨F e, (hF e).trans e.2⟩,
    (fun j => γ j.rev), hrev, hurev, ?_⟩
  intro j
  exact (congrArg (fun φ => φ (γ j.rev)) hnat).trans
    (by simpa only [Fin.rev_rev] using hm j.rev)

#print axioms GaloisCurveCover.exists_of_nielsen_marked
end HodgeLean.Foundations.Program.G34Native
