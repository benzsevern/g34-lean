module

public import HodgeLean.Foundations.Program.CellularLoopPeriodsProofs

/-!
# Cellular cycles, loops and periods (unit 1 of the cellular-to-period link)

Two general statements, for any `Δ`-map `F : hg8_DeltaMap g T` (any group `G`, any number `r`
of labels, any space `T`) and, in the second, any compact connected Riemann surface `C`:

* `hg8_H1map_two_edge_loop`: if the cellular cycle `z` is `e₁ - e₂` for two edges with common
  ends, and `p` is the loop that runs along `e₁` on the first half of the circle and back along
  `e₂` on the second half, then the cellular class of `z` goes, under `hg8_H1map`, to the singular
  class of `p` (body from the chain-level loop identity
  `CellularLoopPeriodsProofs.two_path_loop_chain`);
* `hg8_period_two_edge_loop`: on a compact Riemann surface the chosen integral period comparison
  `(b6m_period_comparison C).choose` sends that cellular class to the period
  `b3_latticePeriod ℂ C γ` of every `C¹` loop `γ` with the same singular class as `p`
  (body from the first statement and the defining property of the comparison; a loop `γ`
  exists by `b6m_exists_integral_smoothLoop`, see the example after the statement).

Together with main's `attachedPeriodEquiv_apply` (the cellular period marking is
`(b6m_period_comparison D.C).choose ∘ hg8_H1map F`) and the bijectivity of `hg8_H1map`
(`hg8_H1map_bijective`, `attached_H1_comparison`: cellular `H₁` is singular `H₁`, Hatcher
Theorem 2.35), this reads the period of a cellular cycle as the period of an actual loop.
The application at the consumer `attachedPeriodEquiv_apply`
(`G34Native/AttachedPeriodComparison.lean:26`), the nonzero integral circle class and the
swapped-edge falsification are compiled in `CellularLoopPeriodsChecks`.

Scope: closed edge paths of two edges only (the shape of a lasso `arc t ⬝ (arc t')⁻¹` of
`PeripheralBaseCells`); periods are those of holomorphic `1`-forms (`b3_HolForm`), the only
period map. Nothing about G34 data is used.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program

/-- A closed edge path of two edges of a `Δ`-map: the cellular class of `e₁ - e₂` goes to the
singular class of the loop running along `e₁` and back along `e₂`.
Source: Hatcher, Algebraic Topology, Cambridge University Press 2002, §2.A, Theorem 2A.1, facts
(i)-(iv) of its proof (a product of paths is homologous to the sum, an inverse path to the
negative; citation not checked against the text); `hg8_H1map`, `HodgeLean.Adapters.loopCycle`. -/
theorem hg8_H1map_two_edge_loop {G : Type} [Group G] {r : ℕ} {g : Fin r → G} {T : Type}
    [TopologicalSpace T] (F : hg8_DeltaMap g T) (ε₁ ε₂ : hg2_Edge G r)
    (z : LinearMap.ker (hg2_bd1 ℤ g))
    (hz : z.1 = Finsupp.single ε₁ 1 - Finsupp.single ε₂ 1)
    (p : C(UnitAddCircle, T))
    (hp : ∀ s : unitInterval,
      p (((s : ℝ) / 2 : ℝ) : UnitAddCircle) = F.edge ε₁ s ∧
        p (((1 + (s : ℝ)) / 2 : ℝ) : UnitAddCircle) = F.edge ε₂ (unitInterval.symm s)) :
    hg8_H1map F (Submodule.Quotient.mk z) =
      ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (HodgeLean.Adapters.loopCycle ℤ p) :=
  CellularLoopPeriodsProofs.hg8_H1map_two_edge_loop_aux F ε₁ ε₂ z hz p hp

/-- The shared convention: the loop simplex of `p` is the path simplex (the convention of the
edge chains `hg5_chain1`) of `p` read on `[0, 1]`, both through `StdSimplex.homeomorphI`, so no
orientation flip hides between the two sides of `hg8_H1map_two_edge_loop`. -/
example {T : Type} [TopologicalSpace T] (p : C(UnitAddCircle, T)) :
    HodgeLean.Adapters.loopSimplex p =
      b3Rest2_pathSimplex (p.comp ⟨fun t : unitInterval ↦ ((t : ℝ) : UnitAddCircle),
        (AddCircle.continuous_mk' 1).comp continuous_subtype_val⟩) := rfl

/-- The degenerate instance `e₁ = e₂`, `z = 0`: the loop that runs along an edge and back has the
class of the zero cellular cycle. -/
example {G : Type} [Group G] {r : ℕ} {g : Fin r → G} {T : Type} [TopologicalSpace T]
    (F : hg8_DeltaMap g T) (ε : hg2_Edge G r) (p : C(UnitAddCircle, T))
    (hp : ∀ s : unitInterval,
      p (((s : ℝ) / 2 : ℝ) : UnitAddCircle) = F.edge ε s ∧
        p (((1 + (s : ℝ)) / 2 : ℝ) : UnitAddCircle) = F.edge ε (unitInterval.symm s)) :
    hg8_H1map F (Submodule.Quotient.mk 0) =
      ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (HodgeLean.Adapters.loopCycle ℤ p) :=
  hg8_H1map_two_edge_loop F ε ε 0 (sub_self _).symm p hp

/-- On a compact Riemann surface, the chosen integral period comparison sends the cellular class of
a two-edge closed edge path to the period of every `C¹` loop in the singular class of the
concatenated loop. Source: Forster, Lectures on Riemann Surfaces, Graduate Texts in Mathematics 81,
Springer 1981, §10 (integrals of closed forms along homotopic curves agree) and §19-§20 (harmonic
differential forms; Abel's theorem, where the period lattice is introduced) (checked against
Forster's table of contents); Hatcher, Algebraic Topology, Cambridge University Press 2002, §2.A
(citation not checked against the text); `hg8_H1map_two_edge_loop`, `b6m_period_comparison`. -/
theorem hg8_period_two_edge_loop {G : Type} [Group G] {r : ℕ} {g : Fin r → G}
    (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C]
    [CompactSpace C] [ConnectedSpace C] (F : hg8_DeltaMap g C) (ε₁ ε₂ : hg2_Edge G r)
    (z : LinearMap.ker (hg2_bd1 ℤ g))
    (hz : z.1 = Finsupp.single ε₁ 1 - Finsupp.single ε₂ 1)
    (p : C(UnitAddCircle, C))
    (hp : ∀ s : unitInterval,
      p (((s : ℝ) / 2 : ℝ) : UnitAddCircle) = F.edge ε₁ s ∧
        p (((1 + (s : ℝ)) / 2 : ℝ) : UnitAddCircle) = F.edge ε₂ (unitInterval.symm s))
    (γ : b3_SmoothLoop ℂ C)
    (hγ : b6m_loopClass C γ =
      ((SingularChainComplex ℤ (TopCat.of C)).sc 1).moduleCatHomologyClass
        (HodgeLean.Adapters.loopCycle ℤ p)) :
    (b6m_period_comparison C).choose (hg8_H1map F (Submodule.Quotient.mk z)) =
      b3_latticePeriod ℂ C γ :=
  CellularLoopPeriodsProofs.hg8_period_two_edge_loop_aux C F ε₁ ε₂ z hz p hp γ hγ

/-- The existential reading: a `C¹` loop in the class of `p` exists
(`b6m_exists_integral_smoothLoop`), so the binder `γ` is always inhabitable. -/
example {G : Type} [Group G] {r : ℕ} {g : Fin r → G}
    (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ω C] [T2Space C]
    [CompactSpace C] [ConnectedSpace C] (F : hg8_DeltaMap g C) (ε₁ ε₂ : hg2_Edge G r)
    (z : LinearMap.ker (hg2_bd1 ℤ g))
    (hz : z.1 = Finsupp.single ε₁ 1 - Finsupp.single ε₂ 1)
    (p : C(UnitAddCircle, C))
    (hp : ∀ s : unitInterval,
      p (((s : ℝ) / 2 : ℝ) : UnitAddCircle) = F.edge ε₁ s ∧
        p (((1 + (s : ℝ)) / 2 : ℝ) : UnitAddCircle) = F.edge ε₂ (unitInterval.symm s)) :
    ∃ γ : b3_SmoothLoop ℂ C,
      b6m_loopClass C γ =
          ((SingularChainComplex ℤ (TopCat.of C)).sc 1).moduleCatHomologyClass
            (HodgeLean.Adapters.loopCycle ℤ p) ∧
        (b6m_period_comparison C).choose (hg8_H1map F (Submodule.Quotient.mk z)) =
          b3_latticePeriod ℂ C γ := by
  obtain ⟨γ, hγ⟩ := b6m_exists_integral_smoothLoop C p
  exact ⟨γ, hγ, hg8_period_two_edge_loop C F ε₁ ε₂ z hz p hp γ hγ⟩

#print axioms hg8_H1map_two_edge_loop
#print axioms hg8_period_two_edge_loop
#print axioms CellularLoopPeriodsProofs.hg8_period_two_edge_loop_aux
#print axioms CellularLoopPeriodsProofs.hg8_H1map_two_edge_loop_aux
#print axioms CellularLoopPeriodsProofs.two_path_loop_chain

end HodgeLean.Foundations.Program
