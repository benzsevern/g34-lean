module

public import HodgeLean.Foundations.Program.G34Native.PullbackGeometricCells
public import HodgeLean.Foundations.Program.G34Native.PuncturedGeometricCover

@[expose] public section

/-! # Deck translates of cells on an actual retained cover -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- Translate each chosen characteristic map by every deck transformation.
Source: Hatcher, Algebraic Topology, §1.3 (deck transformations of lifted cells). -/
def GaloisCurveCover.deckCells {G : Type} [Group G] {r : ℕ}
    (D : GaloisCurveCover G r) {K J : Type} [TopologicalSpace K]
    (L : J → C(K, D.C)) : J × G → C(K, D.C) :=
  fun j => (⟨fun x : D.C => j.2 • x,
    (D.holomorphic_action j.2).continuous⟩ : C(D.C, D.C)).comp (L j.1)

/-- One lift of each compact embedded base cell suffices: the Galois property exhausts
its fibres and the unramified action separates the interiors of its deck translates.
Branch values may lie anywhere in the base skeleton.
Source: Hatcher, Algebraic Topology, §§1.3, 2.2; `pullback_geometric_cells`. -/
theorem GaloisCurveCover.cells_of_base_lifts {G : Type} [Group G] {r : ℕ}
    (D : GaloisCurveCover G r) {K J : Type} [TopologicalSpace K] [CompactSpace K]
    {A : Set (OnePoint ℂ)} {B : Set K} {Φ : J → C(K, OnePoint ℂ)}
    (hc : hg8_Cells A B Φ) (hbranch : Set.range D.branch ⊆ A)
    (L : J → C(K, D.C)) (hL : ∀ j a, D.map (L j a) = Φ j a) :
    hg8_Cells (D.map ⁻¹' A) B (D.deckCells L) := by
  apply pullback_geometric_cells hc ⟨D.map, D.holomorphic_map.continuous⟩
    (D.deckCells L)
  · intro j h a
    exact (D.galois.1 h (L j a)).trans (hL j a)
  · intro j h a
    change h • L j a = h • (1 : G) • L j a
    rw [one_smul]
  · intro x hx h hh
    have hn : D.map x ∉ Set.range D.branch := fun hm => hx (hbranch hm)
    have hm : h ∈ MulAction.stabilizer G x := hh
    rw [D.unramified_elsewhere x hn] at hm
    exact Subgroup.mem_bot.mp hm
  · exact D.galois.2

#print axioms GaloisCurveCover.deckCells
#print axioms GaloisCurveCover.cells_of_base_lifts
end HodgeLean.Foundations.Program.G34Native
