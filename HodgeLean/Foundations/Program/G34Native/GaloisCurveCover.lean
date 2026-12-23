module

public import HodgeLean.Foundations.Program.HurwitzPrym

@[expose] public section

/-! # Geometric covers with specified local monodromies

The surface, map, deck action and local rotation generators belong to the same cover.
-/

noncomputable section
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- A compact complex Galois cover of the sphere with ordered branch values and retained
positive local rotation generators. The target uses the B4 sphere structure.
Source: Forster, Lectures on Riemann Surfaces, §§5, 8; Frediani–Ghigi–Penegini,
Shimura varieties in the Torelli locus via Galois coverings, IMRN 2015, §2, Theorem 2.10. -/
structure GaloisCurveCover (G : Type) [Group G] (r : ℕ) where
  C : Type
  [topology : TopologicalSpace C]
  [chart : ChartedSpace ℂ C]
  [manifold : IsManifold 𝓘(ℂ, ℂ) ω C]
  [hausdorff : T2Space C]
  [compact : CompactSpace C]
  [connected : ConnectedSpace C]
  [action : MulAction G C]
  [faithful : FaithfulSMul G C]
  /-- The actual covering map. -/
  map : C → OnePoint ℂ
  holomorphic_map : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω map
  /-- The holomorphic deck action on this surface. -/
  holomorphic_action : ∀ g : G, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C ↦ g • x)
  /-- Its fibres are the deck orbits. -/
  galois : b4_IsGaloisCover G map
  surjective : Function.Surjective map
  branch : Fin r → OnePoint ℂ
  branch_injective : Function.Injective branch
  root : Fin r → G
  root_nontrivial : ∀ i, root i ≠ 1
  /-- The prescribed generator acts by the positive primitive root on the tangent line. -/
  rotation : ∀ i, ∃ x : C, map x = branch i ∧ b4_IsRotGen ℂ x (root i)
  /-- No other branch orbit is hidden in the record. -/
  unramified_elsewhere : ∀ x : C, map x ∉ Set.range branch →
    MulAction.stabilizer G x = ⊥

attribute [instance] GaloisCurveCover.topology GaloisCurveCover.chart GaloisCurveCover.manifold
  GaloisCurveCover.hausdorff GaloisCurveCover.compact GaloisCurveCover.connected
  GaloisCurveCover.action GaloisCurveCover.faithful

/-- A retained local generator fixes an actual point over its specified branch value.
Source: the rotation condition in `GaloisCurveCover`; Forster, §8. -/
theorem GaloisCurveCover.root_fixes {G : Type} [Group G] {r : ℕ}
    (D : GaloisCurveCover G r) (i : Fin r) :
    ∃ x : D.C, D.map x = D.branch i ∧ D.root i • x = x := by
  obtain ⟨x, hx, hrot⟩ := D.rotation i
  exact ⟨x, hx, hrot.1⟩

end HodgeLean.Foundations.Program.G34Native
