module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusValue
public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cPeriods

@[expose] public section

/-! # Integral homology classes of the actual annular slices -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Manifold CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.Adapters
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

variable {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
  {θ : b3_HolForm ℂ T} {p₀ : T}

/-- The actual circle at a specified normal coordinate in a retained annulus. -/
def RegularLevelComponents.annulusCircle (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) (x : ↥(Icc (-(R.radius / 4)) (R.radius / 4))) :
    C(UnitAddCircle, T) :=
  (R.annulus hint i).comp ⟨fun z ↦ (x, z), continuous_const.prodMk continuous_id⟩

/-- All normal slices of the actual annulus have the same integral loop class.
Source: Hatcher, Algebraic Topology, §2.1, homotopy invariance. -/
theorem regularLevel_annulusCircle_class_eq (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) (x y : ↥(Icc (-(R.radius / 4)) (R.radius / 4))) :
    ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (loopCycle ℤ (R.annulusCircle hint i x)) =
      ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (loopCycle ℤ (R.annulusCircle hint i y)) := by
  let D := ↥(Icc (-(R.radius / 4)) (R.radius / 4))
  letI : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (-(R.radius / 4)) (R.radius / 4)).isPathConnected ⟨x, x.property⟩)
  let p : Path x y := PathConnectedSpace.somePath x y
  let H : ContinuousMap.Homotopy (R.annulusCircle hint i x) (R.annulusCircle hint i y) :=
    { toFun := fun a ↦ R.annulus hint i (p a.1, a.2)
      continuous_toFun := (R.annulus hint i).continuous.comp
        ((p.continuous.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun z ↦ by
        change R.annulus hint i (p 0, z) = R.annulus hint i (x, z)
        simp
      map_one_left := fun z ↦ by
        change R.annulus hint i (p 1, z) = R.annulus hint i (y, z)
        simp }
  exact b6m_integral_loopClass_homotopy H

/-- Every annular slice retains the original integral class of its central
smooth level loop.
Source: Hatcher, Algebraic Topology, §2.1, homotopy invariance. -/
theorem regularLevel_annulusCircle_class (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) (x : ↥(Icc (-(R.radius / 4)) (R.radius / 4))) :
    ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (loopCycle ℤ (R.annulusCircle hint i x)) = b6m_loopClass T (R.loop i) := by
  let x₀ : ↥(Icc (-(R.radius / 4)) (R.radius / 4)) :=
    ⟨0, ⟨by linarith [R.radius_pos], by linarith [R.radius_pos]⟩⟩
  have he := regularLevel_annulusCircle_class_eq R hint i x x₀
  have hz : R.annulusCircle hint i x₀ = b3Rest2_circ (R.loop i) := by
    ext z
    exact regularLevel_annulus_centre R hint i x₀ rfl z
  rw [hz] at he
  exact he

end HodgeLean.Foundations.Program.G34Native
