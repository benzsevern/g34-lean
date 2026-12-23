module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusCycle
public import HodgeLean.Foundations.Program.G34Native.SingularSupportedSurfaceClass
public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusClassRestriction
public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulusClassOffSupport

@[expose] public section

/-! # Local normalization of the explicit annular relative chains -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native
variable {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
  {θ : b3_HolForm ℂ T} {p₀ : T}

/-- At a point of the retained fibre, the explicit annular two-triangle
chains give the positive complex local generator. The two ordered triangles
use the downward periodic coordinate.
Source: Hatcher, Algebraic Topology, §3.3, Theorem 3.26, excision and local
orientation; Bott–Tu, Differential Forms in Algebraic Topology, §§5–6. -/
theorem regularLevel_annulus_local_class_aux (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (x : T) (hx : x ∈ b3Unimod_L θ p₀ R.value) :
    let P := TopPair.ofSubset (X := TopCat.of T) (b3Unimod_L θ p₀ R.value)ᶜ
    relativeHomologyMap ℤ 2
      (supportInclusionPairMap (TopCat.of T) (Set.singleton_subset_iff.mpr hx))
      (∑ i, (((relativeChainFunctor ℤ).obj P).sc 2).moduleCatHomologyClass
        (R.annulusRelativeCycle hint i)) = b6m_surfaceLocalClass ℤ x := by
  intro P
  classical
  have hx' := hx
  rw [← R.cover] at hx'
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx'
  obtain ⟨t, ht⟩ := hi
  let n₀ : ↥(Icc (-(R.radius / 4)) (R.radius / 4)) :=
    ⟨0, ⟨by linarith [R.radius_pos], by linarith [R.radius_pos]⟩⟩
  have hxi : x ∈ range (R.annulus hint i) := by
    refine ⟨(n₀, ((t / R.period i : ℝ) : UnitAddCircle)), ?_⟩
    have he : (R.levelCircle i ((t / R.period i : ℝ) : UnitAddCircle) : T) = x := by
      rw [regularLevel_levelCircle_apply]
      have hp : R.period i * (t / R.period i) = t := by
        field_simp [ne_of_gt (R.period_pos i)]
      rw [hp]
      exact ht
    exact (regularLevel_annulus_centre R hint i n₀ rfl _).trans he
  rw [map_sum, Finset.sum_eq_single i]
  · exact regularLevel_annulus_class_at_member R hint i x hx hxi
  · intro j _ hji
    apply regularLevel_annulus_class_off_image R hint j x hx
    intro hxj
    exact Set.disjoint_left.mp (regularLevel_annuli_disjoint R hint hji) hxj hxi
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Point detection compares the explicit relative annular chains with the
specified normalized surface class.
Source: Hatcher, Algebraic Topology, §3.3, Theorem 3.26. -/
theorem regularLevel_annulus_relative_class (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (w : Homology ℤ (TopCat.of T) 2)
    (hw : ∀ x : T,
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom w =
        b6m_surfaceLocalClass ℤ x) :
    let P := TopPair.ofSubset (X := TopCat.of T) (b3Unimod_L θ p₀ R.value)ᶜ
    (relativeHomologyProjection ℤ P 2).hom w =
      ∑ i, (((relativeChainFunctor ℤ).obj P).sc 2).moduleCatHomologyClass
        (R.annulusRelativeCycle hint i) := by
  intro P
  apply surface_supported_two_class_eq_of_local_eq
    ((b3Unimod_isClosed_level hint (by simp) p₀ R.value).isCompact)
  intro x hx
  have hp := b6m_relativeHomologyProjection_support ℤ (TopCat.of T)
    (Set.singleton_subset_iff.mpr hx) 2 w
  exact hp.trans ((hw x).trans (regularLevel_annulus_local_class_aux R hint x hx).symm)

end HodgeLean.Foundations.Program.G34Native
