module

public import HodgeLean.Foundations.Program.G34Native.SingularCharactersNaturality

@[expose] public section

/-! # The normalized period marking and the actual singular deck pullback -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native
variable {G : Type} [Group G] [Fintype G] {r : ℕ}

/-- The normalized integral period comparison intertwines the original singular deck map
with the original lattice action. The equation holds on all integral homology classes.
Source: Farkas–Kra, Riemann Surfaces, Ch. III; Hatcher, Algebraic Topology, §1.3. -/
theorem curvePeriodMark_deck (D : GaloisCurveCover G r) (g : G) (z : b6m_H1 D.C) :
    (b6m_period_comparison D.C).choose
        (homologyMap ℤ 1 (TopCat.ofHom
          ⟨fun c : D.C => g • c, (D.holomorphic_action g).continuous⟩) z) =
      b4_latticeAct ℂ g ((b6m_period_comparison D.C).choose z) := by
  let P := (b6m_period_comparison D.C).choose
  have hP := (b6m_period_comparison D.C).choose_spec
  letI : ContinuousConstSMul G D.C := ⟨fun a => (D.holomorphic_action a).continuous⟩
  let e : D.C ≃ₜ D.C := Homeomorph.smul g
  have h : P.toLinearMap.comp (b6m_H1Equiv e).toLinearMap =
      (b4_latticeAct ℂ (C := D.C) g).toIntLinearMap.comp P.toLinearMap := by
    apply b6m_homology_linearMap_ext D.C
    intro γ
    change P (b6m_H1Equiv e (b6m_loopClass D.C γ)) = b4_latticeAct ℂ g (P (b6m_loopClass D.C γ))
    rw [b6m_H1Equiv_loopClass e γ (b3A_mapLoop e (D.holomorphic_action g) γ)
      (fun _ => rfl), hP, hP]
    exact (b4_latticeAct_isPushforward D.holomorphic_action g γ
      (b3A_mapLoop e (D.holomorphic_action g) γ) rfl).symm
  exact LinearMap.congr_fun h z

/-- The retained singular-period character marking is equivariant for the actual singular
cohomology pullback and lattice pushforward. Both normalizations have coefficient one.
Source: Hatcher, Algebraic Topology, §3.A; Birkenhake–Lange, §§1.1–1.2, 12.1. -/
theorem curveSingularPeriods_deck (D : GaloisCurveCover G r) (g : G)
    (α : Cohomology ℚ (TopCat.of D.C) 1) (x : b3_periodLattice ℂ D.C) :
    curveSingularPeriods D
        (cohomologyMap ℚ 1 (TopCat.ofHom
          ⟨fun c : D.C => g • c, (D.holomorphic_action g).continuous⟩) α) x =
      curveSingularPeriods D α (b4_latticeAct ℂ g x) := by
  let P := (b6m_period_comparison D.C).choose
  change singularH1Characters (TopCat.of D.C) _ (P.symm x) =
    singularH1Characters (TopCat.of D.C) α (P.symm (b4_latticeAct ℂ g x))
  rw [singularH1Characters_natural]
  congr 1
  apply P.injective
  rw [P.apply_symm_apply, curvePeriodMark_deck, P.apply_symm_apply]

#print axioms curvePeriodMark_deck
#print axioms curveSingularPeriods_deck
end HodgeLean.Foundations.Program.G34Native
