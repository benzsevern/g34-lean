module

public import HodgeLean.Foundations.Library.BaseChange.CechEvaluation

@[expose] public section

/-! # Inserting a cover member on an open contained in that member -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory
namespace AlgebraicGeometry.OModulePresheaf
open HodgeLean.Foundations.Library.Hilbert

/-- A single nonzero insertion coefficient selects precisely one summand
of the existing finite Koszul homotopy. -/
theorem koszulH_single {ι M : Type*} [Fintype ι] [LinearOrder ι]
    [AddCommGroup M] (p : ι) (m : Finset ι → M) (S : Finset ι) :
    finiteCechKoszulH (Pi.single p (1 : ℤ)) m S =
      if p ∈ S then 0 else finiteCechSign (R := ℤ) S p • m (insert p S) := by
  classical
  unfold finiteCechKoszulH
  by_cases hp : p ∈ S
  · rw [if_pos hp]
    apply Finset.sum_eq_zero
    intro j hj
    have hjp : j ≠ p := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hp)
    rw [Pi.single_eq_of_ne hjp, mul_zero, zero_smul]
  · rw [if_neg hp, Finset.sum_eq_single p]
    · rw [Pi.single_eq_same, mul_one]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, mul_zero, zero_smul]
    · intro hh
      exact (hh (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp⟩)).elim

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of R)} (F : OModulePresheaf f)
    (K : X.OrderedAffineCover) (W : X.Opens) (p : K.ι) (hp : W ≤ K.U p)

/-- The insertion primitive uses the original sections on the enlarged
intersection. Repeated vertices give zero. -/
def coneAt (q : ℕ) (z : F.cochainOn K W (q + 1)) : F.cochainOn K W q := fun s =>
  if h : p ∈ K.indexSet s then 0 else
    finiteCechSign (R := ℤ) (K.indexSet s) p •
      F.evalOn K W (W ⊓ K.inter s) (insert p (K.indexSet s))
        (by rw [Finset.card_insert_of_notMem h, K.card_indexSet]) inf_le_left
        (fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact inf_le_left.trans hp
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
            exact inf_le_right.trans (K.inter_le s k)) z

theorem evalOn_coneAt {q : ℕ} (s : K.Idx q) (V : X.Opens)
    (hW : V ≤ W) (hV : ∀ j ∈ K.indexSet s, V ≤ K.U j)
    (z : F.cochainOn K W (q + 1)) :
    F.evalOn K W V (K.indexSet s) (K.card_indexSet s) hW hV
      (F.coneAt K W p hp q z) =
      if h : p ∈ K.indexSet s then 0 else
        finiteCechSign (R := ℤ) (K.indexSet s) p •
          F.evalOn K W V (insert p (K.indexSet s))
            (by rw [Finset.card_insert_of_notMem h, K.card_indexSet]) hW
            (fun j hj => by
              rcases Finset.mem_insert.mp hj with rfl | hj
              · exact hW.trans hp
              · exact hV j hj) z := by
  rw [F.evalOn_indexSet]
  unfold coneAt
  split_ifs with h
  · exact map_zero _
  · rw [map_zsmul]
    exact congrArg (fun x => finiteCechSign (R := ℤ) (K.indexSet s) p • x)
      (F.res_evalOn K W _ _ _ _ _ _ z)

/-- On an open contained in a cover member, insertion of that member
gives a primitive for every positive-degree closed native cochain.
Source: Hartshorne, Algebraic Geometry, III.4.5, local Čech contraction. -/
theorem dOn_coneAt (q : ℕ) (z : F.cochainOn K W (q + 1))
    (hz : F.dOn K W (q + 1) z = 0) :
    F.dOn K W q (F.coneAt K W p hp q z) = z := by
  classical
  funext s
  let S := K.indexSet s
  let V := W ⊓ K.inter s
  let T := insert p S
  have hU : ∀ j ∈ T, V ≤ K.U j := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact inf_le_left.trans hp
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
      exact inf_le_right.trans (K.inter_le s k)
  let m : Finset K.ι → F.obj V := fun A =>
    if hA : A.card = q + 2 then
      if hAT : A ⊆ T then
        F.evalOn K W V A hA inf_le_left (fun j hj => hU j (hAT hj)) z
      else 0
    else 0
  have hm (A : Finset K.ι) (hA : A.card = q + 2) (hAT : A ⊆ T) :
      m A = F.evalOn K W V A hA inf_le_left (fun j hj => hU j (hAT hj)) z := by
    exact (dif_pos hA).trans (dif_pos hAT)
  have hS : m S = z s := by
    rw [hm S (K.card_indexSet s) (Finset.subset_insert _ _), F.evalOn_indexSet]
    exact F.res_refl_apply _ _
  have hD : F.dOn K W q (F.coneAt K W p hp q z) s =
      finiteCechKoszulD (fun _ => (1 : ℤ))
        (finiteCechKoszulH (Pi.single p (1 : ℤ)) m) S := by
    have he := F.evalOn_dOn_eq_koszul K W V s inf_le_left
      (fun j hj => hU j (Finset.mem_insert_of_mem hj)) (F.coneAt K W p hp q z)
      (finiteCechKoszulH (Pi.single p (1 : ℤ)) m) ?_
    · rw [F.evalOn_indexSet] at he
      change F.res (le_refl _) _ = _ at he
      rw [F.res_refl_apply] at he
      exact he
    · intro j
      rw [koszulH_single, F.evalOn_coneAt]
      split_ifs with hj
      · rfl
      · rw [hm]
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact Finset.mem_insert_self _ _
        · rw [K.indexSet_face] at hk
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mp hk).2
  have hHD : finiteCechKoszulH (Pi.single p (1 : ℤ))
      (finiteCechKoszulD (fun _ => (1 : ℤ)) m) S = 0 := by
    rw [koszulH_single]
    split_ifs with hps
    · rfl
    · have hT : T.card = q + 3 := by
        rw [Finset.card_insert_of_notMem hps, K.card_indexSet]
      let t : K.Idx (q + 2) := K.indexOfSet T hT
      have ht : K.indexSet t = T := K.indexSet_indexOfSet T hT
      have he := F.evalOn_dOn_eq_koszul K W V t inf_le_left
        (fun j hj => hU j (ht ▸ hj)) z m ?_
      · rw [hz, map_zero] at he
        have hzero : finiteCechKoszulD (fun _ => (1 : ℤ)) m T = 0 :=
          (congrArg (finiteCechKoszulD (fun _ => (1 : ℤ)) m) ht).symm.trans he.symm
        rw [hzero, smul_zero]
      · intro j
        apply hm
        intro k hk
        rw [K.indexSet_face] at hk
        exact ht ▸ (Finset.mem_erase.mp hk).2
  have hc := finiteCechKoszul_contract (fun _ : K.ι => (1 : ℤ))
    (Pi.single p (1 : ℤ)) m S
  have hsum : (∑ j : K.ι, (1 : ℤ) * (Pi.single p (1 : ℤ) : K.ι → ℤ) j) = 1 := by
    simp only [one_mul]
    rw [Finset.sum_eq_single p]
    · rw [Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj]
    · intro hh
      exact (hh (Finset.mem_univ p)).elim
  rw [hHD, add_zero, hsum, one_smul] at hc
  exact hD.trans (hc.trans hS)

#print axioms koszulH_single
#print axioms coneAt
#print axioms evalOn_coneAt
#print axioms dOn_coneAt
end AlgebraicGeometry.OModulePresheaf
