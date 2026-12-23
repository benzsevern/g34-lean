module

public import HodgeLean.Foundations.Library.Hilbert.RegularityResolution

@[expose] public section

/-! # Coordinate multiplication from the regularity diagonal -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- Every closed cochain one step above the regularity diagonal is a coordinate
sum of closed cochains on that diagonal.
Source: Nitsure §2, Lemma 2.1(a),(b); Mumford, Lecture 14. -/
theorem regular_closed_coordinate_lift {n : ℕ} (D : GradedModule ℂ n) (m : ℤ)
    (hreg : ∀ j : ℕ, 0 < j → Subsingleton (GradedModule.H (D.shift (m - j)) j))
    (i : ℕ) : ∀ a : GradedModule.cochain (D.shift (m - i + 1)) i,
    GradedModule.d (D.shift (m - i + 1)) i a = 0 →
    ∃ b : Fin (n + 1) → GradedModule.cochain (D.shift (m - i)) i,
      (∑ j, coordinateCochain D i (m - i) j (b j)) = a ∧
      (∀ j, GradedModule.d (D.shift (m - i)) i (b j) = 0) := by
  generalize hp : m - (i + 1 : ℕ) = p
  have ht : m - i = p + 1 := by push_cast at hp; omega
  rw [ht]
  intro a ha
  obtain ⟨w, hw⟩ := cochain_coordinate_sum_surjective D (p + 1) i a
  have hw' : wordHorizontal D (p + 1) 0 i w = a := by
    simpa only [wordHorizontal, wordDifferential, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, coordinateCochain] using hw
  have hnext := closed_word_relation_lift D m hreg (i + 1) 0
  rw [hp] at hnext
  have hrel : wordHorizontal D (p + 1) 0 (i + 1)
      (wordVertical D (p + 1) 1 i w) = 0 := by
    rw [← word_square_commutes, hw']
    exact ha
  obtain ⟨c, hc, hcc⟩ := hnext (wordVertical D (p + 1) 1 i w) hrel
    (wordVertical_sq D (p + 1) 1 i w)
  haveI : Subsingleton (GradedModule.H (D.shift p) (i + 1)) := by
    rw [← hp]
    exact hreg (i + 1) (by omega)
  obtain ⟨u, hu⟩ := wordPrimitive D p 2 i c hcc
  let b := w - wordHorizontal D p 1 i u
  have hb : wordHorizontal D (p + 1) 0 i b = a := by
    dsimp only [b]
    rw [map_sub, hw', wordHorizontal_sq, sub_zero]
  have hbc : wordVertical D (p + 1) 1 i b = 0 := by
    dsimp only [b]
    rw [map_sub, word_square_commutes, hu, hc, sub_self]
  refine ⟨b, ?_, fun j => congrFun hbc j⟩
  simpa only [wordHorizontal, wordDifferential, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, coordinateCochain] using hb

/-- Coordinate sums surject on every cohomological row one step above a
regularity diagonal; the positive rows of the source diagonal vanish.
Source: Nitsure §2, Lemma 2.1(a),(b); Mumford, Lecture 14. -/
theorem regular_coordinate_cohomology_surjective {n : ℕ} (D : GradedModule ℂ n) (m : ℤ)
    (hreg : ∀ j : ℕ, 0 < j → Subsingleton (GradedModule.H (D.shift (m - j)) j))
    (i : ℕ) : Function.Surjective
      (fun b : Fin (n + 1) → GradedModule.H (D.shift (m - i)) i =>
        ∑ j, GradedModule.Hom.HMap (coordinateTwistHom D (m - i) j) i (b j)) := by
  classical
  intro q
  obtain ⟨z, rfl⟩ := cechClass_surjective (D.shift (m - i + 1)) i q
  obtain ⟨b, hb, hbc⟩ := regular_closed_coordinate_lift D m hreg i z.1 z.2
  let β : Fin (n + 1) → LinearMap.ker (GradedModule.d (D.shift (m - i)) i) :=
    fun j => ⟨b j, hbc j⟩
  refine ⟨fun j => cechClass (D.shift (m - i)) i (β j), ?_⟩
  simp_rw [cechClass_natural]
  rw [← map_sum]
  apply congrArg (cechClass (D.shift (m - i + 1)) i)
  apply Subtype.ext
  simpa only [Submodule.coe_sum, GradedModule.Hom.cochainMapKer,
    LinearMap.restrict_apply, β, coordinateCochain] using hb

#print axioms regular_closed_coordinate_lift
#print axioms regular_coordinate_cohomology_surjective
end HodgeLean.Foundations.Library.Hilbert
