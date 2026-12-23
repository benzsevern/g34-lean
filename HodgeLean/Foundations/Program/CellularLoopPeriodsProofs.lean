module

public import HodgeLean.Foundations.Program.PrymParabolicSkeletaDefs
public import HodgeLean.Foundations.Program.HurwitzFamilyMarked
public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cPeriods
public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cGeneration

@[expose] public section

/-! Proofs for the cellular-to-period link: a closed edge path of two edges of a `Δ`-map has,
as cellular class, the singular class of the concatenated loop; on a compact Riemann surface, the
chosen integral period comparison sends that class to the period of every `C¹` loop with the same
class. Source: Hatcher, Algebraic Topology, Cambridge University Press 2002, §2.A, Theorem 2A.1 and
facts (i)-(iv) of its proof (citation not checked against the text); Forster, Lectures on Riemann
Surfaces, Graduate Texts in Mathematics 81, Springer 1981, §10 (homotopy invariance of integrals of
closed forms) and §19-§20 (harmonic differential forms; Abel's theorem, where the period lattice is
introduced) (checked against Forster's table of contents).
-/

noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular HodgeLean.Adapters
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.CellularLoopPeriodsProofs

/-- The chain of the loop that runs along `a` on the first half of the circle and back along `b`
on the second half is `[a] - [b]` modulo boundaries. Body from main's `b6m_pathChain_trans` and
`b6m_pathChain_symm` (Hatcher 2A.1 (iii), (iv)); it uses neither statement of this file; the
body of `hg8_H1map_two_edge_loop_aux` lifts it to homology classes. -/
theorem two_path_loop_chain {T : Type} [TopologicalSpace T] (a b : C(unitInterval, T))
    (p : C(UnitAddCircle, T))
    (hp : ∀ s : unitInterval, p (((s : ℝ) / 2 : ℝ) : UnitAddCircle) = a s ∧
      p (((1 + (s : ℝ)) / 2 : ℝ) : UnitAddCircle) = b (unitInterval.symm s)) :
    b6m_chainQuotientMap _ (loopCycle ℤ p).1 = b6m_pathChain a - b6m_pathChain b := by
  have h1 : a 1 = b 1 := by
    have ha := (hp 1).1
    have hb := (hp 0).2
    rw [unitInterval.symm_zero] at hb
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero, add_zero] at ha hb
    exact ha.symm.trans hb
  have h0 : a 0 = b 0 := by
    have ha := (hp 0).1
    have hb := (hp 1).2
    rw [unitInterval.symm_one] at hb
    have e1 : (((1 + ((1 : unitInterval) : ℝ)) / 2 : ℝ) : UnitAddCircle) =
        (((((0 : unitInterval) : ℝ) / 2 : ℝ)) : UnitAddCircle) := by
      simp only [Set.Icc.coe_one, Set.Icc.coe_zero, zero_div, AddCircle.coe_zero]
      norm_num
    rw [e1] at hb
    exact ha.symm.trans hb
  let A : Path (a 0) (a 1) := ⟨a, rfl, rfl⟩
  let B : Path (a 0) (a 1) := ⟨b, h0.symm, h1.symm⟩
  have e : p.comp ⟨fun t : unitInterval ↦ ((t : ℝ) : UnitAddCircle),
      (AddCircle.continuous_mk' 1).comp continuous_subtype_val⟩ =
        (A.trans B.symm).toContinuousMap := by
    ext t
    change p ((t : ℝ) : UnitAddCircle) = (A.trans B.symm) t
    rw [Path.trans_apply]
    split_ifs with ht
    · have h := (hp ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩).1
      change p (((2 * (t : ℝ)) / 2 : ℝ) : UnitAddCircle) = _ at h
      rw [show (2 * (t : ℝ)) / 2 = t by ring] at h
      exact h
    · have h := (hp ⟨2 * (t : ℝ) - 1,
        unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩).2
      change p (((1 + (2 * (t : ℝ) - 1)) / 2 : ℝ) : UnitAddCircle) = _ at h
      rw [show (1 + (2 * (t : ℝ) - 1)) / 2 = t by ring] at h
      exact h
  have hl : (loopCycle ℤ p).1 =
      Simplicial.chainOfSimplex ℤ (b3Rest2_pathSimplex (A.trans B.symm).toContinuousMap) := by
    rw [← e]
    rfl
  rw [hl]
  change b6m_pathChain (A.trans B.symm).toContinuousMap = _
  rw [b6m_pathChain_trans, b6m_pathChain_symm, ← sub_eq_add_neg]

theorem hg8_H1map_two_edge_loop_aux {G : Type} [Group G] {r : ℕ} {g : Fin r → G} {T : Type}
    [TopologicalSpace T] (F : hg8_DeltaMap g T) (ε₁ ε₂ : hg2_Edge G r)
    (z : LinearMap.ker (hg2_bd1 ℤ g))
    (hz : z.1 = Finsupp.single ε₁ 1 - Finsupp.single ε₂ 1)
    (p : C(UnitAddCircle, T))
    (hp : ∀ s : unitInterval,
      p (((s : ℝ) / 2 : ℝ) : UnitAddCircle) = F.edge ε₁ s ∧
        p (((1 + (s : ℝ)) / 2 : ℝ) : UnitAddCircle) = F.edge ε₂ (unitInterval.symm s)) :
    hg8_H1map F (Submodule.Quotient.mk z) =
      ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (HodgeLean.Adapters.loopCycle ℤ p) := by
  obtain ⟨j, hj, hJ⟩ := b6m_homology_chain_embedding T
  apply hj
  refine (hJ (hg8_cycle1 F z)).trans (Eq.trans ?_ (hJ (loopCycle ℤ p)).symm)
  refine Eq.trans ?_ (two_path_loop_chain (F.edge ε₁) (F.edge ε₂) p hp).symm
  have e : ∀ ε, b6m_chainQuotientMap _ (hg5_chain1 F.edge (Finsupp.single ε 1)) =
      b6m_pathChain (F.edge ε) := by
    intro ε
    simp only [hg5_chain1, Finsupp.linearCombination_single]
    erw [one_smul]
    rfl
  change b6m_chainQuotientMap _ (hg5_chain1 F.edge z.1) = _
  rw [hz, map_sub, map_sub, e, e]

theorem hg8_period_two_edge_loop_aux {G : Type} [Group G] {r : ℕ} {g : Fin r → G}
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
      b3_latticePeriod ℂ C γ := by
  rw [hg8_H1map_two_edge_loop_aux F ε₁ ε₂ z hz p hp, ← hγ]
  exact (b6m_period_comparison C).choose_spec γ

end HodgeLean.Foundations.Program.CellularLoopPeriodsProofs
