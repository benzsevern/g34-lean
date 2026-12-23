module

public import HodgeLean.Foundations.Library.Hilbert.CoordinateSyzygies
public import HodgeLean.Foundations.Library.Hilbert.TopCohomology

@[expose] public section

/-! # Removing the first coordinate obstruction below top Čech degree -/

noncomputable section
open ProjSpaceCech
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech

namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: one degree below the top, top-cohomology vanishing removes the
coordinate relation of a lifted cocycle. The resulting coordinate lift consists
of actual closed cochains and sums to the original cocycle, before taking classes.
Source: the first two terms of the coordinate Koszul complex, Hartshorne III.5;
Nitsure, Construction of Hilbert and Quot Schemes, Lemma 2.1(a). -/
theorem closed_coordinate_lift_below_top {n : ℕ} (D : GradedModule ℂ (n + 1))
    (t : ℤ) [Subsingleton (GradedModule.H (D.shift t) (n + 1))]
    (a : GradedModule.cochain (D.shift (t + 1 + 1)) n)
    (ha : GradedModule.d (D.shift (t + 1 + 1)) n a = 0) :
    ∃ b : Fin (n + 2) → GradedModule.cochain (D.shift (t + 1)) n,
      (∀ j, GradedModule.d (D.shift (t + 1)) n (b j) = 0) ∧
      (∑ j, GradedModule.Hom.cochainMap (coordinateTwistHom D (t + 1) j) n (b j)) = a := by
  classical
  let X := fun (j : Fin (n + 2)) (k : ℕ) =>
    GradedModule.Hom.cochainMap (coordinateTwistHom D (t + 1) j) k
  let Y := fun (j : Fin (n + 2)) (k : ℕ) =>
    GradedModule.Hom.cochainMap (coordinateTwistHom D t j) k
  obtain ⟨b, hb⟩ := cochain_coordinate_sum_surjective D (t + 1) n a
  change (∑ j, X j n (b j)) = a at hb
  have hcommX : ∀ j v, GradedModule.d (D.shift (t + 1 + 1)) n (X j n v) =
      X j (n + 1) (GradedModule.d (D.shift (t + 1)) n v) := by
    intro j v
    exact LinearMap.congr_fun
      (GradedModule.Hom.cochainMap_comm (coordinateTwistHom D (t + 1) j) n) v
  have hcommY : ∀ j v, GradedModule.d (D.shift (t + 1)) n (Y j n v) =
      Y j (n + 1) (GradedModule.d (D.shift t) n v) := by
    intro j v
    exact LinearMap.congr_fun
      (GradedModule.Hom.cochainMap_comm (coordinateTwistHom D t j) n) v
  have hrel : ∑ j, X j (n + 1) (GradedModule.d (D.shift (t + 1)) n (b j)) = 0 := by
    simp_rw [← hcommX]
    rw [← map_sum, hb, ha]
  have hfull : ∀ s : Idx (n + 1) (n + 1), (0 : Fin (n + 2)) ∈ Idx.img (n + 1) s := by
    intro s
    rw [Twist.eq_sfull s, Twist.img_sfull]
    exact Finset.mem_univ _
  have hlocal : ∀ s : Idx (n + 1) (n + 1),
      ∃ c : Fin (n + 2) → GradedModule.sec (D.shift t) (Idx.img (n + 1) s),
        c 0 = 0 ∧
        (∀ j, j ≠ 0 → coordinateSection D t (Idx.img (n + 1) s) 0 (c j) =
          GradedModule.d (D.shift (t + 1)) n (b j) s) ∧
        GradedModule.d (D.shift (t + 1)) n (b 0) s =
          -(∑ j, coordinateSection D t (Idx.img (n + 1) s) j (c j)) := by
    intro s
    apply local_coordinate_relation D t (Idx.img (n + 1) s) 0 (hfull s)
    have h := congrFun hrel s
    rw [Finset.sum_apply] at h
    exact h
  choose c hc0 hc hcSum using hlocal
  have hc0' : (fun s => c s 0) = (0 : GradedModule.cochain (D.shift t) (n + 1)) :=
    funext hc0
  have hw : ∀ j : Fin (n + 2), ∃ w : GradedModule.cochain (D.shift t) n,
      GradedModule.d (D.shift t) n w = (fun s => c s j) ∧ (j = 0 → w = 0) := by
    intro j
    by_cases hj : j = 0
    · subst j
      exact ⟨0, by rw [map_zero, hc0'], fun _ => rfl⟩
    · obtain ⟨w, hw⟩ := top_cochain_boundary D t (fun s => c s j)
      exact ⟨w, hw, fun h => (hj h).elim⟩
  choose w hw hw0 using hw
  have hwzero : w 0 = 0 := hw0 0 rfl
  have hdb : ∀ j, j ≠ 0 → GradedModule.d (D.shift (t + 1)) n (b j) =
      Y 0 (n + 1) (fun s => c s j) := by
    intro j hj
    exact funext (fun s => (hc s j hj).symm)
  have hdb0 : GradedModule.d (D.shift (t + 1)) n (b 0) =
      -(∑ j, Y j (n + 1) (fun s => c s j)) := by
    funext s
    change GradedModule.d (D.shift (t + 1)) n (b 0) s =
      -((∑ j, Y j (n + 1) (fun s => c s j)) s)
    rw [Finset.sum_apply]
    exact hcSum s
  let z := ∑ j, Y j n (w j)
  let B := fun j => b j - Y 0 n (w j) + if j = 0 then z else 0
  refine ⟨B, ?_, ?_⟩
  · intro j
    by_cases hj : j = 0
    · subst j
      change GradedModule.d (D.shift (t + 1)) n
        (b 0 - Y 0 n (w 0) + z) = 0
      rw [hwzero, map_zero, sub_zero, map_add, hdb0]
      have hz : GradedModule.d (D.shift (t + 1)) n z =
          ∑ j, Y j (n + 1) (fun s => c s j) := by
        dsimp only [z]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hcommY, hw]
      rw [hz, neg_add_cancel]
    · change GradedModule.d (D.shift (t + 1)) n
        (b j - Y 0 n (w j) + if j = 0 then z else 0) = 0
      rw [if_neg hj, add_zero, map_sub, hdb j hj, hcommY, hw, sub_self]
  · change (∑ j, X j n (B j)) = a
    have hXY : ∀ j, X j n (Y 0 n (w j)) = X 0 n (Y j n (w j)) := by
      intro j
      funext s
      exact coordinateSection_commute D t (Idx.img (n + 1) s) j 0 (w j s)
    have hite : ∀ j, X j n (if j = 0 then z else 0) =
        if j = 0 then X 0 n z else 0 := by
      intro j
      by_cases hj : j = 0
      · subst j; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hj, if_neg hj, map_zero]
    calc
      _ = (∑ j, X j n (b j)) - (∑ j, X j n (Y 0 n (w j))) + X 0 n z := by
        dsimp only [B]
        simp only [map_add, map_sub, hite, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = a - (∑ j, X 0 n (Y j n (w j))) + X 0 n z := by
        rw [hb]
        simp_rw [hXY]
      _ = a := by rw [← map_sum]; exact sub_add_cancel a (X 0 n z)

/-- Checked: multiplication surjects on cohomology one degree below top when
the preceding twist has vanishing top cohomology.
Source: Nitsure Lemma 2.1(a), the first coordinate Koszul obstruction;
Hartshorne III.5. -/
theorem next_to_top_coordinate_sum_surjective {n : ℕ}
    (D : GradedModule ℂ (n + 1)) (t : ℤ)
    [Subsingleton (GradedModule.H (D.shift t) (n + 1))] :
    Function.Surjective
      (fun b : Fin (n + 2) → GradedModule.H (D.shift (t + 1)) n =>
        ∑ j, GradedModule.Hom.HMap (coordinateTwistHom D (t + 1) j) n (b j)) := by
  cases n with
  | zero =>
    intro q
    obtain ⟨b, hb, hsum⟩ := closed_coordinate_lift_below_top D t q.1 q.2
    refine ⟨fun j => ⟨b j, hb j⟩, ?_⟩
    apply Subtype.ext
    change (∑ j, GradedModule.Hom.cochainMap (coordinateTwistHom D (t + 1) j) 0
      (b j)) = q.1
    exact hsum
  | succ k =>
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ z =>
      obtain ⟨b, hb, hsum⟩ := closed_coordinate_lift_below_top D t z.1 z.2
      let β : Fin (k + 1 + 2) → LinearMap.ker (GradedModule.d (D.shift (t + 1)) (k + 1)) :=
        fun j => ⟨b j, hb j⟩
      refine ⟨fun j => Submodule.Quotient.mk (β j), ?_⟩
      change (∑ j, Submodule.Quotient.mk
        (GradedModule.Hom.cochainMapKer (coordinateTwistHom D (t + 1) j) (k + 1)
          (β j))) = Submodule.Quotient.mk z
      simp only [← Submodule.mkQ_apply]
      rw [← map_sum]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      simpa only [Submodule.coe_sum, GradedModule.Hom.cochainMapKer,
        LinearMap.restrict_apply, β] using hsum

/-- Checked: vanishing in the next-to-top degree persists one step when the
preceding twist has vanishing top cohomology.
Source: Nitsure Lemma 2.1(b); Hartshorne III.5. -/
theorem next_to_top_vanishing_succ {n : ℕ} (D : GradedModule ℂ (n + 1)) (t : ℤ)
    [Subsingleton (GradedModule.H (D.shift t) (n + 1))]
    [Subsingleton (GradedModule.H (D.shift (t + 1)) n)] :
    Subsingleton (GradedModule.H (D.shift (t + 1 + 1)) n) :=
  (next_to_top_coordinate_sum_surjective D t).subsingleton

/-- Checked: the top two regularity vanishings propagate together to every
larger twist. This treats the two highest cohomological rows in every dimension.
Source: Nitsure Lemma 2.1(b), the top two stages of the regularity induction. -/
theorem top_two_vanishing_above {n : ℕ} (D : GradedModule ℂ (n + 1)) (t : ℤ)
    [Subsingleton (GradedModule.H (D.shift t) (n + 1))]
    [Subsingleton (GradedModule.H (D.shift (t + 1)) n)] :
    ∀ u : ℤ, t ≤ u →
      Subsingleton (GradedModule.H (D.shift u) (n + 1)) ∧
      Subsingleton (GradedModule.H (D.shift (u + 1)) n) := by
  have hp : ∀ k : ℕ,
      Subsingleton (GradedModule.H (D.shift (t + k)) (n + 1)) ∧
      Subsingleton (GradedModule.H (D.shift (t + k + 1)) n) := by
    intro k
    induction k with
    | zero =>
      simpa only [Nat.cast_zero, add_zero] using
        (And.intro (inferInstance : Subsingleton (GradedModule.H (D.shift t) (n + 1)))
          (inferInstance : Subsingleton (GradedModule.H (D.shift (t + 1)) n)))
    | succ k ih =>
      haveI := ih.1
      haveI := ih.2
      have htop := top_cohomology_vanishing_succ D (t + k)
      have hnext := next_to_top_vanishing_succ D (t + k)
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using And.intro htop hnext
  intro u hu
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ u - t by omega)
  have heq : t + (k : ℤ) = u := by omega
  simpa only [heq] using hp k

#print axioms next_to_top_coordinate_sum_surjective
#print axioms next_to_top_vanishing_succ
#print axioms top_two_vanishing_above

#print axioms closed_coordinate_lift_below_top

end HodgeLean.Foundations.Library.Hilbert
