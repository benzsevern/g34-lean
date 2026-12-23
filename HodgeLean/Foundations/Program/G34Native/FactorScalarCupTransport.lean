module

public import HodgeLean.Foundations.Program.PrymParabolicIntersectionProofs
public import HodgeLean.Foundations.Program.G34Native.FactorCapPairingScale
public import HodgeLean.Foundations.Program.G34Native.CellularCupRepresentatives
public import HodgeLean.Foundations.Program.PrymParabolicIntersectionIsotypicCup

@[expose] public section

/-! # Rational cellular cups on integral period rows -/
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- One sign identifies rational cellular cup evaluation with the original integral
pairing whenever the two characters are integral period rows.
Source: Hatcher, Algebraic Topology, §§3.1–3.3; the Alexander–Whitney formula. -/
theorem attachedRationalCup_pairing_scale_of_cap
    {G : Type} [Group G] [Fintype G] {r : ℕ} {g : Fin r → G}
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
    [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) 1 T]
    (hr : 0 < r) (F : hg8_DeltaMap g T)
    (hp : (List.ofFn g).prod = 1) (hg : Subgroup.closure (Set.range g) = ⊤)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)
    {L : Type} [AddCommGroup L] [Module ℤ L]
    (P : b6m_H1 T →ₗ[ℤ] L) (Q : LinearMap.BilinForm ℤ L)
    (hQ : ∀ x y, Q x y = -Q y x)
    (hcap : ∀ w : Homology ℤ (TopCat.of T) 2,
      (∀ x : T, (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom w =
        b6m_surfaceLocalClass ℤ x) →
      ∀ (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
        (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
        (z : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom),
        Q (P (Simplicial.capHomologyMap ℤ 1 1 φ hφ w))
          (P (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z)) = -φ z.1) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
      ∀ (α β : hg2_Edge G r → ℚ)
        (hα : hg2_delta1 ℚ ℚ g α = 0) (hβ : hg2_delta1 ℚ ℚ g β = 0)
        (a b : b6m_H1 T),
        (∀ z : LinearMap.ker (hg2_bd1 ℤ g),
          z.1.sum (fun e n => (n : ℚ) * α e) =
            (Q (P a) (P (hg8_H1map F (Submodule.Quotient.mk z))) : ℚ)) →
        (∀ z : LinearMap.ker (hg2_bd1 ℤ g),
          z.1.sum (fun e n => (n : ℚ) * β e) =
            (Q (P b) (P (hg8_H1map F (Submodule.Quotient.mk z))) : ℚ)) →
        hga_cupEval ℚ g α β = (c * Q (P a) (P b) : ℤ) := by
  obtain ⟨c, hc, hcup⟩ := attachedCup_pairing_scale_of_cap hr F hp hg he ht P Q hQ hcap
  refine ⟨c, hc, fun α β hα hβ a b ha hb => ?_⟩
  obtain ⟨φ, hφ, heφ⟩ := hga_singular_cocycle_of_functional (TopCat.of T) ((Q (P a)).comp P)
  obtain ⟨ψ, hψ, heψ⟩ := hga_singular_cocycle_of_functional (TopCat.of T) ((Q (P b)).comp P)
  let α' := fun e => φ (hg5_chain1 F.edge (Finsupp.single e 1))
  let β' := fun e => ψ (hg5_chain1 F.edge (Finsupp.single e 1))
  have hevalφ (z : LinearMap.ker (hg2_bd1 ℤ g)) :
      z.1.sum (fun e n => n * α' e) = Q (P a) (P (hg8_H1map F (Submodule.Quotient.mk z))) := by
    rw [← hga_cochain_chain1 F φ]
    exact heφ (hg8_cycle1 F z)
  have hevalψ (z : LinearMap.ker (hg2_bd1 ℤ g)) :
      z.1.sum (fun e n => n * β' e) = Q (P b) (P (hg8_H1map F (Submodule.Quotient.mk z))) := by
    rw [← hga_cochain_chain1 F ψ]
    exact heψ (hg8_cycle1 F z)
  have hα' : hg2_delta1 ℚ ℚ g (fun e => (α' e : ℚ)) = 0 :=
    hga_integral_cocycle_cast ℚ g α' (hga_restriction_cocycle F φ hφ)
  have hchange := cellularCup_eq_of_cycle_evaluations g hp hg α (fun e => (α' e : ℚ))
    β (fun e => (β' e : ℚ)) hα' hβ
    (fun z => (ha z).trans (by
      rw [← hevalφ z]
      simp only [Finsupp.sum, Int.cast_sum, Int.cast_mul]))
    (fun z => (hb z).trans (by
      rw [← hevalψ z]
      simp only [Finsupp.sum, Int.cast_sum, Int.cast_mul]))
  rw [hchange, hga_cupEval_intCast]
  have hsing := hcup φ ψ hφ hψ a b heφ heψ
  rw [hga_aw_cellular_aux F φ ψ] at hsing
  exact congrArg (fun n : ℤ => (n : ℚ)) hsing

end HodgeLean.Foundations.Program.G34Native
