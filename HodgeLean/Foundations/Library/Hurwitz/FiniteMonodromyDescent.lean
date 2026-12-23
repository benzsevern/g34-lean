module
-- shake: keep-all

public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Fintype.Basic

public section

noncomputable section

namespace HodgeLean.Foundations.Library.Hurwitz

open Finset

private theorem image_eq_of_quotient_eq {A B G : Type*} [Group A] [Group B] [Group G]
    (q : A →* B) (m : A →* G) (hk : q.ker ≤ m.ker) {a b : A}
    (h : q a = q b) : m a = m b := by
  have hab : a * b⁻¹ ∈ q.ker := by
    change q (a * b⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have hm : m (a * b⁻¹) = 1 := hk hab
  rw [map_mul, map_inv, mul_inv_eq_one] at hm
  exact hm

private def matchingLabels {A B G : Type*} [Group A] [Group B] [Group G] [Fintype G]
    (q : A →* B) (m : A →* G) (b : B) : Finset G := by
  classical
  exact univ.filter (fun g ↦ ∃ a, q a = b ∧ m a = g)

private theorem mem_matchingLabels {A B G : Type*} [Group A] [Group B] [Group G]
    [Fintype G] (q : A →* B) (m : A →* G) (b : B) (g : G) :
    g ∈ matchingLabels q m b ↔ ∃ a, q a = b ∧ m a = g := by
  classical
  simp [matchingLabels]

private theorem matchingLabels_eq_singleton {A B G : Type*} [Group A] [Group B] [Group G]
    [Fintype G] (q : A →* B) (m : A →* G) (hk : q.ker ≤ m.ker) (a : A) :
    matchingLabels q m (q a) = {m a} := by
  classical
  ext g
  rw [mem_matchingLabels, mem_singleton]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact image_eq_of_quotient_eq q m hk hb
  · rintro rfl
    exact ⟨a, rfl, rfl⟩

private def finiteDescendValue {A B G : Type*} [Group A] [Group B] [Group G]
    [Fintype G] (q : A →* B) (m : A →* G) (hk : q.ker ≤ m.ker) (b : B) : G :=
  (matchingLabels q m b).noncommProd id (by
    intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := (mem_matchingLabels q m b u).mp hu
    obtain ⟨a', ha', rfl⟩ := (mem_matchingLabels q m b v).mp hv
    exact (huv (image_eq_of_quotient_eq q m hk (ha.trans ha'.symm))).elim)

private theorem noncommProd_eq_of_eq_singleton {G : Type*} [Group G]
    (labels : Finset G) (hc : (labels : Set G).Pairwise (fun u v ↦ Commute u v))
    (g : G) (hg : labels = {g}) : labels.noncommProd id hc = g := by
  subst labels
  simp

private theorem finiteDescendValue_apply {A B G : Type*} [Group A] [Group B] [Group G]
    [Fintype G] (q : A →* B) (m : A →* G) (hk : q.ker ≤ m.ker) (a : A) :
    finiteDescendValue q m hk (q a) = m a := by
  exact noncommProd_eq_of_eq_singleton _ _ _ (matchingLabels_eq_singleton q m hk a)

/-- Descend a finite-valued homomorphism by multiplying the singleton of matching labels.
Source: Mathlib, `Finset.noncommProd` and the first isomorphism theorem for groups. -/
def finiteDescend {A B G : Type*} [Group A] [Group B] [Group G] [Fintype G]
    (q : A →* B) (m : A →* G) (hq : Function.Surjective q) (hk : q.ker ≤ m.ker) :
    B →* G where
  toFun := finiteDescendValue q m hk
  map_one' := by
    rw [← q.map_one, finiteDescendValue_apply, m.map_one]
  map_mul' b c := by
    obtain ⟨a, rfl⟩ := hq b
    obtain ⟨a', rfl⟩ := hq c
    rw [← q.map_mul, finiteDescendValue_apply, finiteDescendValue_apply,
      finiteDescendValue_apply, m.map_mul]

/-- The finite descent evaluates to the original label on every quotient representative.
Source: the matching-label singleton in `finiteDescend`. -/
theorem finiteDescend_apply {A B G : Type*} [Group A] [Group B] [Group G] [Fintype G]
    (q : A →* B) (m : A →* G) (hq : Function.Surjective q) (hk : q.ker ≤ m.ker) (a : A) :
    finiteDescend q m hq hk (q a) = m a :=
  finiteDescendValue_apply q m hk a

-- Checks evaluation of the finite-valued descent on each representative.
example {A B G : Type*} [Group A] [Group B] [Group G] [Fintype G]
    (q : A →* B) (m : A →* G) (hq : Function.Surjective q) (hk : q.ker ≤ m.ker) (a : A) :
    finiteDescend q m hq hk (q a) = m a :=
  finiteDescend_apply q m hq hk a

end HodgeLean.Foundations.Library.Hurwitz
