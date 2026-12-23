module

public import HodgeLean.Foundations.Library.Hilbert.CechCoordinateDeletion
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! # Deleting a coordinate from native homogeneous fractions -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert
namespace PivotDeletion
variable {n : ℕ} (k : Fin (n + 1 + 1))

/-- Extend an exponent vector by zero at the pivot. -/
def insertExponent (a : Fin (n + 1) → ℕ) : Fin (n + 1 + 1) → ℕ :=
  Fin.insertNth (α := fun _ => ℕ) k 0 a

@[simp] theorem insertExponent_same (a : Fin (n + 1) → ℕ) : insertExponent k a k = 0 :=
  Fin.insertNth_apply_same _ _ _

@[simp] theorem insertExponent_succAbove (a : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    insertExponent k a (k.succAbove j) = a j := Fin.insertNth_apply_succAbove _ _ _ _

/-- Retain the original grades and carrier while deleting the selected coordinate. -/
def dropCoordinate (D : GradedModule ℂ (n + 1)) : GradedModule ℂ n where
  M := D.M
  grade := D.grade
  xMul j := D.xMul (k.succAbove j)
  xMul_mem_grade j := D.xMul_mem_grade (k.succAbove j)
  xMul_comm j l := D.xMul_comm (k.succAbove j) (k.succAbove l)

private theorem noncommProd_image_injective {α β M : Type*} [DecidableEq α]
    [DecidableEq β] [Monoid M] (s : Finset α) (e : α → β) (he : Function.Injective e)
    (f : β → M) (hc : ∀ a b, Commute (f a) (f b)) :
    (s.image e).noncommProd f (fun _ _ _ _ _ => hc _ _) =
      s.noncommProd (fun a => f (e a)) (fun _ _ _ _ _ => hc _ _) := by
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    have hnot : e a ∉ s.image e := by
      rintro h
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp h
      exact ha ((he hab) ▸ hb)
    rw [Finset.image_insert]
    erw [Finset.noncommProd_insert_of_notMem _ _ _ _ hnot,
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih]

/-- Checked: deleting a zero exponent from the coordinate product leaves the
same operator on the original carrier.
Source: Hartshorne II.5, homogeneous localization at coordinate products. -/
theorem dropCoordinate_monMul (D : GradedModule ℂ (n + 1))
    (a : Fin (n + 1) → ℕ) :
    GradedModule.monMul D (insertExponent k a) =
      GradedModule.monMul (dropCoordinate k D) a := by
  have hset : (Finset.univ : Finset (Fin (n + 1 + 1))) =
      insert k (Finset.univ.image k.succAbove) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    exact Fin.succAboveCases k (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) j
  have hnot : k ∉ Finset.univ.image k.succAbove := by
    rintro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    exact Fin.succAbove_ne k j hj
  unfold GradedModule.monMul
  have hcomm : ∀ j l : Fin (n + 1 + 1),
      Commute (D.xMul j ^ insertExponent k a j) (D.xMul l ^ insertExponent k a l) :=
    fun j l => GradedModule.xMul_pow_commute D j l _ _
  have h := Finset.noncommProd_congr hset (fun _ _ => rfl)
    (fun j _ l _ _ => hcomm j l)
  rw [h]
  erw [Finset.noncommProd_insert_of_notMem _ _ _ _ hnot,
    insertExponent_same, pow_zero, one_mul]
  have hi := noncommProd_image_injective Finset.univ k.succAbove (fun _ _ h => (Fin.succAbove_right_injective (p := k)) h)
    (fun j => D.xMul j ^ insertExponent k a j) hcomm
  erw [hi]
  apply Finset.noncommProd_congr rfl
  intro j _
  rw [insertExponent_succAbove]; rfl

/-- Insert a zero exponent at the deleted coordinate. -/
def insertCoordinateFrac (D : GradedModule ℂ (n + 1))
    (S : Finset (Fin (n + 1))) (x : GradedModule.Frac (dropCoordinate k D) S) :
    GradedModule.Frac D (S.image k.succAbove) where
  denExp := insertExponent k x.denExp
  hden j hj := by
    revert hj
    refine Fin.succAboveCases k ?_ (fun l hj => ?_) j
    · intro; exact insertExponent_same _ _
    ·
      simp only [insertExponent_succAbove]
      apply x.hden l
      intro hk
      exact hj (Finset.mem_image.mpr ⟨l, hk, rfl⟩)
  num := x.num
  hnum := by
    change x.num ∈ D.grade (∑ j, ((insertExponent k x.denExp j : ℕ) : ℤ))
    rw [Fin.sum_univ_succAbove _ k]
    have hx : x.num ∈ D.grade (∑ j, (x.denExp j : ℤ)) := x.hnum
    simpa only [insertExponent_same, insertExponent_succAbove, Nat.cast_zero, zero_add] using hx

/-- On the undeleted coordinate intersections, every denominator has zero
exponent at the selected coordinate and restricts to the smaller cover. -/
def dropCoordinateFrac (D : GradedModule ℂ (n + 1))
    (S : Finset (Fin (n + 1))) (x : GradedModule.Frac D (S.image k.succAbove)) :
    GradedModule.Frac (dropCoordinate k D) S where
  denExp j := x.denExp (k.succAbove j)
  hden j hj := x.hden (k.succAbove j) (by
    rintro h
    obtain ⟨l, hk, hkj⟩ := Finset.mem_image.mp h
    exact hj ((Fin.succAbove_right_injective (p := k)) hkj ▸ hk))
  num := x.num
  hnum := by
    have hx0 : x.denExp k = 0 := x.hden k (by
      rintro h
      obtain ⟨l, _, hk⟩ := Finset.mem_image.mp h
      exact Fin.succAbove_ne k l hk)
    have h := x.hnum
    rw [Fin.sum_univ_succAbove _ k, hx0, Nat.cast_zero, zero_add] at h
    exact h

/-- Checked: the inserted denominator exponents and numerator are unchanged
when first deleting, then restoring the unused coordinate.
Source: Hartshorne II.5, restriction to the smaller coordinate cover. -/
theorem insert_dropCoordinateFrac (D : GradedModule ℂ (n + 1))
    (S : Finset (Fin (n + 1))) (x : GradedModule.Frac D (S.image k.succAbove)) :
    insertCoordinateFrac k D S (dropCoordinateFrac k D S x) = x := by
  have hden : insertExponent k (fun j => x.denExp (k.succAbove j)) = x.denExp := by
    funext j
    refine Fin.succAboveCases k ?_ (fun l => ?_) j
    · simp only [insertExponent_same]
      exact (x.hden k (by
        rintro h
        obtain ⟨l, _, hk⟩ := Finset.mem_image.mp h
        exact Fin.succAbove_ne k l hk)).symm
    · exact insertExponent_succAbove k _ l
  have hext : ∀ (x y : GradedModule.Frac D (S.image k.succAbove)),
      x.denExp = y.denExp → x.num = y.num → x = y := by
    rintro ⟨dx, hx, ax, hax⟩ ⟨dy, hy, ay, hay⟩ hd ha
    cases hd
    cases ha
    rfl
  exact hext _ _ hden rfl

private theorem insertExponent_add (a b : Fin (n + 1) → ℕ) :
    (insertExponent k (a + b) : Fin (n + 1 + 1) → ℕ) = insertExponent k a + insertExponent k b := by
  funext j
  refine Fin.succAboveCases k ?_ (fun l => ?_) j
  · simp only [insertExponent_same, Pi.add_apply, zero_add]
  · simp only [insertExponent_succAbove, Pi.add_apply]

/-- Equality of native fractions is preserved and reflected by inserting the
unused coordinate, including the common-denominator witness. -/
theorem insertCoordinateFrac_rel_iff (D : GradedModule ℂ (n + 1))
    (S : Finset (Fin (n + 1))) (x y : GradedModule.Frac (dropCoordinate k D) S) :
    GradedModule.Frac.Rel D (S.image k.succAbove)
      (insertCoordinateFrac k D S x) (insertCoordinateFrac k D S y) ↔
        GradedModule.Frac.Rel (dropCoordinate k D) S x y := by
  constructor
  · rintro ⟨c, hc, heq⟩
    have hc0 : c k = 0 := hc k (by
      rintro h
      obtain ⟨l, _, hk⟩ := Finset.mem_image.mp h
      exact Fin.succAbove_ne k l hk)
    let b := fun j : Fin (n + 1) => c (k.succAbove j)
    have hbc : insertExponent k b = c := by
      funext j
      refine Fin.succAboveCases k ?_ (fun l => ?_) j
      · simpa only [insertExponent_same] using hc0.symm
      · exact insertExponent_succAbove k _ l
    refine ⟨b, fun j hj => hc (k.succAbove j) (by
      rintro h
      obtain ⟨l, hk, hkj⟩ := Finset.mem_image.mp h
      exact hj ((Fin.succAbove_right_injective (p := k)) hkj ▸ hk)), ?_⟩
    change GradedModule.monMul D (c + insertExponent k y.denExp) x.num =
      GradedModule.monMul D (c + insertExponent k x.denExp) y.num at heq
    rw [← hbc, ← insertExponent_add, ← insertExponent_add,
      dropCoordinate_monMul, dropCoordinate_monMul] at heq
    exact heq
  · rintro ⟨c, hc, heq⟩
    refine ⟨insertExponent k c, ?_, ?_⟩
    · intro j
      refine Fin.succAboveCases k ?_ (fun l hk => ?_) j
      · intro; exact insertExponent_same _ _
      · simp only [insertExponent_succAbove]
        apply hc l
        intro h
        exact hk (Finset.mem_image.mpr ⟨l, h, rfl⟩)
    · change GradedModule.monMul D (insertExponent k c + insertExponent k y.denExp) x.num =
        GradedModule.monMul D (insertExponent k c + insertExponent k x.denExp) y.num
      rw [← insertExponent_add, ← insertExponent_add,
        dropCoordinate_monMul, dropCoordinate_monMul]
      exact heq

/-- The actual equivalence of localized sections on the undeleted coordinate
intersections, before identifying any cohomology groups. -/
def insertCoordinateSectionEquiv (D : GradedModule ℂ (n + 1))
    (S : Finset (Fin (n + 1))) :
    GradedModule.sec (dropCoordinate k D) S ≃ GradedModule.sec D (S.image k.succAbove) :=
  Quotient.congr {
    toFun := insertCoordinateFrac k D S
    invFun := dropCoordinateFrac k D S
    left_inv := by
      intro x
      cases x
      simp only [dropCoordinateFrac, insertCoordinateFrac, insertExponent_succAbove]
    right_inv := insert_dropCoordinateFrac k D S }
    (fun x y => (insertCoordinateFrac_rel_iff k D S x y).symm)

/-- Checked: deleting the unused coordinate gives a linear equivalence of
actual localized section spaces, not only a bijection of representatives.
Source: Hartshorne II.5, homogeneous localization on coordinate charts. -/
def insertCoordinateSectionLinearEquiv (D : GradedModule ℂ (n + 1))
    (S : Finset (Fin (n + 1))) :
    GradedModule.sec (dropCoordinate k D) S ≃ₗ[ℂ]
      GradedModule.sec D (S.image k.succAbove) where
  __ := insertCoordinateSectionEquiv k D S
  map_add' := by
    rintro ⟨x⟩ ⟨y⟩
    apply (GradedModule.sec_mk_eq D (S.image k.succAbove)).mpr
    refine ⟨0, fun _ _ => rfl, ?_⟩
    change GradedModule.monMul D (0 + (insertExponent k x.denExp + insertExponent k y.denExp))
        (GradedModule.monMul (dropCoordinate k D) y.denExp x.num +
          GradedModule.monMul (dropCoordinate k D) x.denExp y.num) =
      GradedModule.monMul D (0 + insertExponent k (x.denExp + y.denExp))
        (GradedModule.monMul D (insertExponent k y.denExp) x.num +
          GradedModule.monMul D (insertExponent k x.denExp) y.num)
    simp only [zero_add, ← insertExponent_add, dropCoordinate_monMul]
    rfl
  map_smul' := by
    rintro c ⟨x⟩
    rfl


#print axioms noncommProd_image_injective
#print axioms insertExponent_add
#print axioms insertExponent
#print axioms insertExponent_same
#print axioms insertExponent_succAbove
#print axioms dropCoordinate
#print axioms dropCoordinate_monMul
#print axioms insertCoordinateFrac
#print axioms dropCoordinateFrac
#print axioms insert_dropCoordinateFrac
#print axioms insertCoordinateFrac_rel_iff
#print axioms insertCoordinateSectionEquiv
#print axioms insertCoordinateSectionLinearEquiv
end PivotDeletion
end HodgeLean.Foundations.Library.Hilbert
