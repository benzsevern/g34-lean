module

public import HodgeLean.Foundations.Library.Hilbert.CoordinateLocalization

@[expose] public section

/-! # Deleting a coordinate from native homogeneous fractions -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- Retain the original grades and carrier while deleting the first coordinate. -/
def dropFirstCoordinate {n : ℕ} (D : GradedModule ℂ (n + 1)) : GradedModule ℂ n where
  M := D.M
  grade := D.grade
  xMul j := D.xMul j.succ
  xMul_mem_grade j := D.xMul_mem_grade j.succ
  xMul_comm j k := D.xMul_comm j.succ k.succ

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
theorem dropFirstCoordinate_monMul {n : ℕ} (D : GradedModule ℂ (n + 1))
    (a : Fin (n + 1) → ℕ) :
    GradedModule.monMul D (Fin.cases 0 a) =
      GradedModule.monMul (dropFirstCoordinate D) a := by
  have hset : (Finset.univ : Finset (Fin (n + 1 + 1))) =
      insert 0 (Finset.univ.image Fin.succ) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) j
  have hnot : (0 : Fin (n + 1 + 1)) ∉ Finset.univ.image Fin.succ := by
    rintro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    exact Fin.succ_ne_zero j hj
  unfold GradedModule.monMul
  have hcomm : ∀ j k : Fin (n + 1 + 1),
      Commute (D.xMul j ^ Fin.cases 0 a j) (D.xMul k ^ Fin.cases 0 a k) :=
    fun j k => GradedModule.xMul_pow_commute D j k _ _
  have h := Finset.noncommProd_congr hset (fun _ _ => rfl)
    (fun j _ k _ _ => hcomm j k)
  rw [h]
  erw [Finset.noncommProd_insert_of_notMem _ _ _ _ hnot,
    Fin.cases_zero, pow_zero, one_mul]
  have hi := noncommProd_image_injective Finset.univ Fin.succ (fun _ _ h => Fin.succ_inj.mp h)
    (fun j => D.xMul j ^ Fin.cases 0 a j) hcomm
  erw [hi]
  apply Finset.noncommProd_congr rfl
  intro j _
  rfl

/-- Insert a zero exponent at the deleted coordinate. -/
def insertFirstCoordinateFrac {n : ℕ} (D : GradedModule ℂ (n + 1))
    (S : Finset (Fin (n + 1))) (x : GradedModule.Frac (dropFirstCoordinate D) S) :
    GradedModule.Frac D (S.image Fin.succ) where
  denExp := Fin.cases 0 x.denExp
  hden j hj := by
    revert hj
    refine Fin.cases (fun _ => rfl) (fun k hj => ?_) j
    apply x.hden k
    intro hk
    exact hj (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
  num := x.num
  hnum := by
    change x.num ∈ D.grade (∑ j, ((Fin.cases 0 x.denExp j : ℕ) : ℤ))
    rw [Fin.sum_univ_succ]
    have hx : x.num ∈ D.grade (∑ j, (x.denExp j : ℤ)) := x.hnum
    simpa only [Fin.cases_zero, Fin.cases_succ, Nat.cast_zero, zero_add] using hx

/-- On the undeleted coordinate intersections, every denominator has zero
exponent at the first coordinate and restricts to the smaller cover. -/
def dropFirstCoordinateFrac {n : ℕ} (D : GradedModule ℂ (n + 1))
    (S : Finset (Fin (n + 1))) (x : GradedModule.Frac D (S.image Fin.succ)) :
    GradedModule.Frac (dropFirstCoordinate D) S where
  denExp j := x.denExp j.succ
  hden j hj := x.hden j.succ (by
    rintro h
    obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp h
    exact hj (Fin.succ_inj.mp hkj ▸ hk))
  num := x.num
  hnum := by
    have hx0 : x.denExp 0 = 0 := x.hden 0 (by
      rintro h
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
      exact Fin.succ_ne_zero k hk)
    have h := x.hnum
    rw [Fin.sum_univ_succ, hx0, Nat.cast_zero, zero_add] at h
    exact h

/-- Checked: the inserted denominator exponents and numerator are unchanged
when first deleting, then restoring the unused coordinate.
Source: Hartshorne II.5, restriction to the smaller coordinate cover. -/
theorem insert_dropFirstCoordinateFrac {n : ℕ} (D : GradedModule ℂ (n + 1))
    (S : Finset (Fin (n + 1))) (x : GradedModule.Frac D (S.image Fin.succ)) :
    insertFirstCoordinateFrac D S (dropFirstCoordinateFrac D S x) = x := by
  have hden : Fin.cases 0 (fun j => x.denExp j.succ) = x.denExp := by
    funext j
    refine Fin.cases ?_ (fun _ => rfl) j
    exact (x.hden 0 (by
      rintro h
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
      exact Fin.succ_ne_zero k hk)).symm
  have hext : ∀ (x y : GradedModule.Frac D (S.image Fin.succ)),
      x.denExp = y.denExp → x.num = y.num → x = y := by
    rintro ⟨dx, hx, ax, hax⟩ ⟨dy, hy, ay, hay⟩ hd ha
    cases hd
    cases ha
    rfl
  exact hext _ _ hden rfl

private theorem insertExponent_add {n : ℕ} (a b : Fin (n + 1) → ℕ) :
    (Fin.cases 0 (a + b) : Fin (n + 1 + 1) → ℕ) = Fin.cases 0 a + Fin.cases 0 b := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

/-- Equality of native fractions is preserved and reflected by inserting the
unused coordinate, including the common-denominator witness. -/
theorem insertFirstCoordinateFrac_rel_iff {n : ℕ} (D : GradedModule ℂ (n + 1))
    (S : Finset (Fin (n + 1))) (x y : GradedModule.Frac (dropFirstCoordinate D) S) :
    GradedModule.Frac.Rel D (S.image Fin.succ)
      (insertFirstCoordinateFrac D S x) (insertFirstCoordinateFrac D S y) ↔
        GradedModule.Frac.Rel (dropFirstCoordinate D) S x y := by
  constructor
  · rintro ⟨c, hc, heq⟩
    have hc0 : c 0 = 0 := hc 0 (by
      rintro h
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
      exact Fin.succ_ne_zero k hk)
    let b := fun j : Fin (n + 1) => c j.succ
    have hbc : Fin.cases 0 b = c := by
      funext j
      exact Fin.cases hc0.symm (fun _ => rfl) j
    refine ⟨b, fun j hj => hc j.succ (by
      rintro h
      obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp h
      exact hj (Fin.succ_inj.mp hkj ▸ hk)), ?_⟩
    change GradedModule.monMul D (c + Fin.cases 0 y.denExp) x.num =
      GradedModule.monMul D (c + Fin.cases 0 x.denExp) y.num at heq
    rw [← hbc, ← insertExponent_add, ← insertExponent_add,
      dropFirstCoordinate_monMul, dropFirstCoordinate_monMul] at heq
    exact heq
  · rintro ⟨c, hc, heq⟩
    refine ⟨Fin.cases 0 c, ?_, ?_⟩
    · intro j
      refine Fin.cases (fun _ => rfl) (fun k hk => ?_) j
      apply hc k
      intro h
      exact hk (Finset.mem_image.mpr ⟨k, h, rfl⟩)
    · change GradedModule.monMul D (Fin.cases 0 c + Fin.cases 0 y.denExp) x.num =
        GradedModule.monMul D (Fin.cases 0 c + Fin.cases 0 x.denExp) y.num
      rw [← insertExponent_add, ← insertExponent_add,
        dropFirstCoordinate_monMul, dropFirstCoordinate_monMul]
      exact heq

/-- The actual equivalence of localized sections on the undeleted coordinate
intersections, before identifying any cohomology groups. -/
def insertFirstCoordinateSectionEquiv {n : ℕ} (D : GradedModule ℂ (n + 1))
    (S : Finset (Fin (n + 1))) :
    GradedModule.sec (dropFirstCoordinate D) S ≃ GradedModule.sec D (S.image Fin.succ) :=
  Quotient.congr {
    toFun := insertFirstCoordinateFrac D S
    invFun := dropFirstCoordinateFrac D S
    left_inv := fun _ => rfl
    right_inv := insert_dropFirstCoordinateFrac D S }
    (fun x y => (insertFirstCoordinateFrac_rel_iff D S x y).symm)

/-- Checked: deleting the unused coordinate gives a linear equivalence of
actual localized section spaces, not only a bijection of representatives.
Source: Hartshorne II.5, homogeneous localization on coordinate charts. -/
def insertFirstCoordinateSectionLinearEquiv {n : ℕ} (D : GradedModule ℂ (n + 1))
    (S : Finset (Fin (n + 1))) :
    GradedModule.sec (dropFirstCoordinate D) S ≃ₗ[ℂ]
      GradedModule.sec D (S.image Fin.succ) where
  __ := insertFirstCoordinateSectionEquiv D S
  map_add' := by
    rintro ⟨x⟩ ⟨y⟩
    apply (GradedModule.sec_mk_eq D (S.image Fin.succ)).mpr
    refine ⟨0, fun _ _ => rfl, ?_⟩
    change GradedModule.monMul D (0 + (Fin.cases 0 x.denExp + Fin.cases 0 y.denExp))
        (GradedModule.monMul (dropFirstCoordinate D) y.denExp x.num +
          GradedModule.monMul (dropFirstCoordinate D) x.denExp y.num) =
      GradedModule.monMul D (0 + Fin.cases 0 (x.denExp + y.denExp))
        (GradedModule.monMul D (Fin.cases 0 y.denExp) x.num +
          GradedModule.monMul D (Fin.cases 0 x.denExp) y.num)
    simp only [zero_add, ← insertExponent_add, dropFirstCoordinate_monMul]
    rfl
  map_smul' := by
    rintro c ⟨x⟩
    rfl

/-- Checked: a chart on which a zero coordinate is inverted has no nonzero
sections. This applies to a coordinate hyperplane quotient in every twist.
Source: Hartshorne II.5, localization at an element acting as zero. -/
theorem nativeSection_subsingleton_of_zero_coordinate {n : ℕ} (D : GradedModule ℂ n)
    (k : Fin (n + 1)) (hk : D.xMul k = 0)
    (S : Finset (Fin (n + 1))) (hS : k ∈ S) :
    Subsingleton (GradedModule.sec D S) := by
  constructor
  rintro ⟨x⟩ ⟨y⟩
  apply (GradedModule.sec_mk_eq D S).mpr
  refine ⟨Pi.single k 1, ?_, ?_⟩
  · intro j hj
    exact Pi.single_eq_of_ne (fun h : j = k => hj (h.symm ▸ hS)) 1
  · rw [GradedModule.monMul_add_apply, GradedModule.monMul_add_apply,
      monMul_single_one, hk]
    rfl

#print axioms insertFirstCoordinateSectionLinearEquiv
#print axioms insertFirstCoordinateFrac_rel_iff
#print axioms insertFirstCoordinateSectionEquiv
#print axioms nativeSection_subsingleton_of_zero_coordinate
#print axioms dropFirstCoordinate
#print axioms dropFirstCoordinate_monMul
#print axioms insertFirstCoordinateFrac
#print axioms dropFirstCoordinateFrac
#print axioms insert_dropFirstCoordinateFrac
end HodgeLean.Foundations.Library.Hilbert
