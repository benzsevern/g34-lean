module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.RetainedCoverComparisonProofs
public import HodgeLean.Foundations.Program.G34Native.CurvePeriodContinuationDefs
import HodgeLean.Foundations.Program.G34Native.CurveSingularDeckNaturality

@[expose] public section

noncomputable section
open Set Topology
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

/-! Implication from a labelled punctured-cover comparison over the same sphere
to its compact extension and induced integral period marking. -/

open CategoryTheory AlgebraicTopology.Singular

/-- Extend the original punctured lift over its finite omitted fibres, retaining
both the sphere projection and every deck label.
Source: Forster, Lectures on Riemann Surfaces, §§5, 8; `fill_equivariant_power_germ`. -/
theorem compact_cover_extend_labelled {G : Type} [Group G] [Finite G] {r : ℕ}
    (C D : GaloisCurveCover G r)
    (A : C.puncturedSurface ≃ₜ D.puncturedSurface)
    (hbase : ∀ z, (D.puncturedMap (A z)).val = (C.puncturedMap z).val)
    (hdeck : ∀ (g : G) z, A (g • z) = g • A z) :
    ∃! E : C.C ≃ₜ D.C,
      (∀ z : C.puncturedSurface, E z.val = (A z).val) ∧
      (∀ x, D.map (E x) = C.map x) ∧
      ∀ (g : G) x, E (g • x) = g • E x :=
  compact_cover_extend_labelled_aux C D A hbase hdeck

-- Local power chart with a nonidentity lift and the order-two deck rotation.
-- Evaluate both routes at a nonzero point, as well as the filled centre.
example :
    let lift : ℤ → ℤ := fun z ↦ -z
    let deck : ℤ → ℤ := fun z ↦ -z
    let projection : ℤ → ℤ := fun z ↦ z ^ 2
    (projection (lift 2) = 4 ∧ projection 2 = 4) ∧
    (lift (deck 2) = 2 ∧ deck (lift 2) = 2) ∧
    lift 0 = 0 ∧ lift 2 ≠ 2 ∧ projection ((2 : ℤ) * 2) ≠ projection 2 := by
  decide

/-- The period marking uses the actual homology map of the compact lift.
Source: `b6m_H1Equiv` and `b6m_period_comparison`. -/
def retainedCoverPeriodMark {G : Type} [Group G] {r : ℕ}
    {C D : GaloisCurveCover G r} (E : C.C ≃ₜ D.C) :
    b3_periodLattice ℂ C.C ≃ₗ[ℤ] b3_periodLattice ℂ D.C :=
  (((b6m_period_comparison C.C).choose).symm.trans (b6m_H1Equiv E)).trans
    (b6m_period_comparison D.C).choose

example {G : Type} [Group G] {r : ℕ} {C D : GaloisCurveCover G r}
    (E : C.C ≃ₜ D.C) (x : b3_periodLattice ℂ C.C) :
    retainedCoverPeriodMark (C := C) (D := D) E x =
      (b6m_period_comparison D.C).choose
        (b6m_H1Equiv E ((b6m_period_comparison C.C).choose.symm x)) := rfl

set_option maxHeartbeats 400000 in
/-- The period marking intertwines the same labelled action at both endpoints.
Source: `homologyMap_comp` and `curvePeriodMark_deck`. -/
theorem retainedCoverPeriodMark_action {G : Type} [Group G] [Fintype G] {r : ℕ}
    {C D : GaloisCurveCover G r} (E : C.C ≃ₜ D.C)
    (hdeck : ∀ (g : G) x, E (g • x) = g • E x) (g : G)
    (x : b3_periodLattice ℂ C.C) :
    retainedCoverPeriodMark (C := C) (D := D) E (curvePeriodAction C g x) =
      curvePeriodAction D g (retainedCoverPeriodMark (C := C) (D := D) E x) := by
  let PC := (b6m_period_comparison C.C).choose
  let PD := (b6m_period_comparison D.C).choose
  let a : TopCat.of C.C ⟶ TopCat.of C.C :=
    TopCat.ofHom ⟨fun z ↦ g • z, (C.holomorphic_action g).continuous⟩
  let b : TopCat.of D.C ⟶ TopCat.of D.C :=
    TopCat.ofHom ⟨fun z ↦ g • z, (D.holomorphic_action g).continuous⟩
  let f : TopCat.of C.C ⟶ TopCat.of D.C := TopCat.ofHom ⟨E, E.continuous⟩
  have hs : a ≫ f = f ≫ b := TopCat.ext (hdeck g)
  obtain ⟨z, rfl⟩ := PC.surjective x
  change PD (homologyMap ℤ 1 f (PC.symm (b4_latticeAct ℂ g (PC z)))) =
    b4_latticeAct ℂ g (PD (homologyMap ℤ 1 f (PC.symm (PC z))))
  rw [← show PC (homologyMap ℤ 1 a z) = b4_latticeAct ℂ g (PC z)
    from curvePeriodMark_deck C g z, PC.symm_apply_apply, PC.symm_apply_apply]
  rw [← LinearMap.comp_apply, ← homologyMap_comp, hs, homologyMap_comp,
    LinearMap.comp_apply]
  exact curvePeriodMark_deck D g _

end HodgeLean.Foundations.Program.G34Native
