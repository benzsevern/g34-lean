module

public import HodgeLean.Foundations.Library.Hilbert.CechCoverMap
public import HodgeLean.Foundations.Library.Hilbert.CechRedundantSeparation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # Degree-zero separation for deletion of a redundant coordinate -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- A singleton coordinate index. -/
def nativeSingletonIdx {n : ℕ} (k : Fin (n + 1)) : Idx n 0 :=
  ⟨fun _ => k, by intro a b h; have := a.isLt; have := b.isLt; omega⟩

/-- The intersection of the first coordinate chart and one remaining chart. -/
def nativeFirstPairIdx {n : ℕ} (j : Fin (n + 1)) : Idx (n + 1) 1 :=
  ⟨Fin.cases 0 (fun _ => j.succ), by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (lt_irrefl _ hab).elim
    · exact Fin.succ_pos j
    · exact (by simpa using hab : False).elim
    · exact (lt_irrefl _ hab).elim⟩

theorem nativeSingletonIdx_img {n : ℕ} (k : Fin (n + 1)) :
    Idx.img n (nativeSingletonIdx k) = {k} := by
  ext a
  simp only [Idx.img, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

theorem nativeFirstPairIdx_face_zero {n : ℕ} (j : Fin (n + 1)) :
    Idx.face (n + 1) (nativeFirstPairIdx j) 0 = nativeSingletonIdx j.succ := by
  apply Subtype.ext
  funext p
  fin_cases p
  rfl

theorem nativeFirstPairIdx_face_one {n : ℕ} (j : Fin (n + 1)) :
    Idx.face (n + 1) (nativeFirstPairIdx j) 1 = nativeSingletonIdx 0 := by
  apply Subtype.ext
  funext p
  fin_cases p
  rfl

theorem nativeFirstPairIdx_img {n : ℕ} (j : Fin (n + 1)) :
    Idx.img (n + 1) (nativeFirstPairIdx j) = insert j.succ {0} := by
  ext a
  simp only [Idx.img, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp⟩
    fin_cases p
    · exact Or.inr hp.symm
    · exact Or.inl hp.symm
  · rintro (h | h)
    · exact ⟨1, h.symm⟩
    · exact ⟨0, h.symm⟩

private theorem nativeSectionSetEquiv_incl {n : ℕ} (D : GradedModule ℂ n)
    {A B C F : Finset (Fin (n + 1))} (hA : A = B) (hC : C = F)
    (hAC : A ⊆ C) (hBF : B ⊆ F) (y : GradedModule.sec D A) :
    nativeSectionSetEquiv D hC (GradedModule.secIncl D hAC y) =
      GradedModule.secIncl D hBF (nativeSectionSetEquiv D hA y) := by
  induction y using Quotient.inductionOn with
  | _ y => rfl

private theorem nativeSectionSetEquiv_cochain {n i : ℕ} (D : GradedModule ℂ n)
    (x : GradedModule.cochain D i) {s t : Idx n i} (h : s = t) :
    nativeSectionSetEquiv D (congrArg (Idx.img n) h) (x s) = x t := by
  subst t
  generalize x s = y
  induction y using Quotient.inductionOn with
  | _ y => rfl

private theorem nativeCochain_zero_congr {n i : ℕ} (D : GradedModule ℂ n)
    (x : GradedModule.cochain D i) {s t : Idx n i} (h : s = t)
    (ht : x t = 0) : x s = 0 := by
  subst t
  exact ht

/-- Checked: a cochain in the deletion kernel vanishes on every original
intersection avoiding the first coordinate.
Source: Hartshorne III.4, restriction to a subcover. -/
theorem dropFirstCoordinate_kernel_supported {n i : ℕ} (D : GradedModule ℂ (n + 1))
    (x : GradedModule.cochain D i) (hx : dropFirstCoordinateCochain D i x = 0)
    (s : Idx (n + 1) i) (hs : 0 ∉ Idx.img (n + 1) s) : x s = 0 := by
  let q := dropFirstCoordinateIdx s hs
  have h := congrFun hx q
  change (insertFirstCoordinateIdxSectionEquiv D q).symm (x (insertFirstCoordinateIdx q)) = 0 at h
  have he := (insertFirstCoordinateIdxSectionEquiv D q).symm.injective
    (h.trans (map_zero _).symm)
  rwa [insert_dropFirstCoordinateIdx] at he

/-- Checked: the deletion kernel has no nonzero degree-zero cocycles for a
linearly redundant coordinate. This uses the actual coordinate-chart overlaps.
Source: Hartshorne II.2, II.5 and III.4, separation on the affine deleted chart. -/
theorem redundantCoordinate_kernel_zero {n : ℕ} (D : GradedModule ℂ (n + 1))
    (w : Fin (n + 1) → ℂ) (hrel : D.xMul 0 = ∑ j, w j • D.xMul j.succ)
    (x : GradedModule.cochain D 0) (hx : dropFirstCoordinateCochain D 0 x = 0)
    (hc : GradedModule.d D 0 x = 0) : x = 0 := by
  classical
  have hrest : ∀ j : Fin (n + 1), x (nativeSingletonIdx j.succ) = 0 := by
    intro j
    apply dropFirstCoordinate_kernel_supported D x hx
    rw [nativeSingletonIdx_img, Finset.mem_singleton]
    exact (Fin.succ_ne_zero j).symm
  have hoverlap : ∀ j : Fin (n + 1),
      GradedModule.faceRes D (nativeFirstPairIdx j) 1
        (x (Idx.face (n + 1) (nativeFirstPairIdx j) 1)) = 0 := by
    intro j
    have h := congrFun hc (nativeFirstPairIdx j)
    change GradedModule.d D 0 x (nativeFirstPairIdx j) = 0 at h
    rw [GradedModule.d_apply, Fin.sum_univ_two] at h
    have hz : x (Idx.face (n + 1) (nativeFirstPairIdx j) 0) = 0 := by
      exact nativeCochain_zero_congr D x (nativeFirstPairIdx_face_zero j) (hrest j)
    rw [hz, map_zero, smul_zero] at h
    simpa only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, neg_smul, one_smul,
      zero_add, neg_eq_zero] using h
  have hfirst : x (nativeSingletonIdx (0 : Fin (n + 1 + 1))) = 0 := by
    have hs0 : 0 ∈ Idx.img (n + 1) (nativeSingletonIdx (0 : Fin (n + 1 + 1))) := by
      rw [nativeSingletonIdx_img]
      exact Finset.mem_singleton_self _
    apply redundantCoordinate_section_zero D w hrel _ hs0
    intro j
    have he : Idx.img (n + 1) (nativeFirstPairIdx j) =
        insert j.succ (Idx.img (n + 1) (nativeSingletonIdx 0)) := by
      rw [nativeFirstPairIdx_img, nativeSingletonIdx_img]
    have h := congrArg (nativeSectionSetEquiv D he) (hoverlap j)
    rw [map_zero] at h
    have hh := nativeSectionSetEquiv_incl D
      (congrArg (Idx.img (n + 1)) (nativeFirstPairIdx_face_one j)) he
      (Idx.img_face_subset (n + 1) (nativeFirstPairIdx j) 1)
      (Finset.subset_insert j.succ _) (x (Idx.face (n + 1) (nativeFirstPairIdx j) 1))
    rw [nativeSectionSetEquiv_cochain D x (nativeFirstPairIdx_face_one j)] at hh
    exact hh.symm.trans h
  funext s
  change x s = 0
  have he : s = nativeSingletonIdx (s.1 0) := by
    apply Subtype.ext
    funext p
    fin_cases p
    rfl
  rw [he]
  by_cases hz : s.1 0 = 0
  · exact nativeCochain_zero_congr D x (congrArg nativeSingletonIdx hz) hfirst
  · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hz
    rw [← hj]
    exact hrest j

/-- Checked: deleting a linearly redundant coordinate reflects equality of
native global sections. This applies to arbitrary native graded modules.
Source: Hartshorne II.2, II.5 and III.4, separation on a distinguished-open cover. -/
theorem redundantCoordinate_HZero_injective {n : ℕ} (D : GradedModule ℂ (n + 1))
    (w : Fin (n + 1) → ℂ) (hrel : D.xMul 0 = ∑ j, w j • D.xMul j.succ) :
    Function.Injective ((dropFirstCoordinateCoverMap D).cohomology 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  apply Subtype.ext
  apply redundantCoordinate_kernel_zero D w hrel z.1
  · exact congrArg Subtype.val hz
  · exact z.2

/-- Checked: the redundant-coordinate separation theorem holds in every
integer twist. The coordinate operators and their linear relation are retained
literally by shifting the grades.
Source: Hartshorne II.5 and III.4, twisting and the coordinate Čech complex. -/
theorem redundantCoordinate_twisted_HZero_injective {n : ℕ}
    (D : GradedModule ℂ (n + 1)) (w : Fin (n + 1) → ℂ)
    (hrel : D.xMul 0 = ∑ j, w j • D.xMul j.succ) (t : ℤ) :
    Function.Injective ((dropFirstCoordinateCoverMap (D.shift t)).cohomology 0) :=
  redundantCoordinate_HZero_injective (D.shift t) w hrel

#print axioms nativeSingletonIdx
#print axioms nativeFirstPairIdx
#print axioms nativeSingletonIdx_img
#print axioms nativeFirstPairIdx_face_zero
#print axioms nativeFirstPairIdx_face_one
#print axioms nativeFirstPairIdx_img
#print axioms dropFirstCoordinate_kernel_supported
#print axioms redundantCoordinate_HZero_injective
#print axioms redundantCoordinate_twisted_HZero_injective
#print axioms redundantCoordinate_kernel_zero
end HodgeLean.Foundations.Library.Hilbert
