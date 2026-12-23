module

public import HodgeLean.Foundations.Program.G34Native.AffineCutSegments

@[expose] public section

/-! # A common base point for finitely many straight cuts

A horizontal line above every mark meets each nonhorizontal secant in at most
one point. Avoiding these finitely many intersections gives the common base point.
-/
set_option maxHeartbeats 400000
noncomputable section
open Topology
namespace HodgeLean.Foundations.Program.G34Native

/-- Every finite injective list of affine marks has a common base point strictly above
the marks and off all their secants. No ordering or genericity of the marks is required.
Source: elementary affine plane geometry, finite avoidance on a horizontal line. -/
theorem affineCutBasepoint_exists {J : Type} [Finite J]
    (b : J → ℂ) (hb : Function.Injective b) :
    ∃ o : ℂ, (∀ i, (b i).im < o.im) ∧
      ∀ i j, i ≠ j → cutDet (b i - o) (b j - o) ≠ 0 := by
  classical
  obtain ⟨M, hM⟩ := (Set.finite_range (fun i => (b i).im)).bddAbove
  let H := M + 1
  have hH : ∀ i, (b i).im < H := fun i =>
    lt_of_le_of_lt (hM (Set.mem_range_self i)) (by dsimp [H]; linarith)
  let bad : J × J → ℝ := fun p =>
    ((b p.1).re * ((b p.2).im - H) - ((b p.1).im - H) * (b p.2).re) /
      ((b p.2).im - (b p.1).im)
  obtain ⟨x, hx⟩ := (Set.finite_range bad).exists_notMem
  let o : ℂ := ⟨x, H⟩
  refine ⟨o, hH, ?_⟩
  intro i j hij hz
  have hzero : ((b i).re - x) * ((b j).im - H) -
      ((b i).im - H) * ((b j).re - x) = 0 := hz
  by_cases him : (b j).im = (b i).im
  · have hre : (b i).re = (b j).re := by
      have hh := hH i
      rw [him] at hzero
      have hp : ((b i).re - (b j).re) * ((b i).im - H) = 0 := by
        nlinarith only [hzero]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hh.ne))
    exact hij (hb (Complex.ext hre him.symm))
  · apply hx
    refine ⟨(i, j), ?_⟩
    dsimp [bad]
    apply (div_eq_iff (sub_ne_zero.mpr him)).mpr
    nlinarith only [hzero]

/-- Straight cuts with a shared base point exist for every finite affine branch list.
Source: elementary affine plane geometry; `affineCutBasepoint_exists`. -/
theorem affineCuts_exists {J : Type} [Finite J]
    (b : J → ℂ) (hb : Function.Injective b) :
    ∃ o : ℂ, (∀ i, (b i).im < o.im) ∧
      (∀ i, IsClosedEmbedding (cutSegment o (b i))) ∧
      (∀ i j t u, i ≠ j → cutSegment o (b i) t = cutSegment o (b j) u →
        t = 0 ∧ u = 0) ∧
      ∀ i t, t ≠ 1 → cutSegment o (b i) t ∉ Set.range b := by
  obtain ⟨o, hhigh, hpair⟩ := affineCutBasepoint_exists b hb
  have ho : ∀ i, b i ≠ o := by
    intro i he
    exact (hhigh i).ne (congrArg Complex.im he)
  exact ⟨o, hhigh, cutSegments_geometry b o ho hpair⟩

#print axioms affineCutBasepoint_exists
#print axioms affineCuts_exists
end HodgeLean.Foundations.Program.G34Native
