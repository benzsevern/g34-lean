module

public import HodgeLean.Foundations.Library.Hilbert.CechCoordinateDeletion
public import HodgeLean.Foundations.Library.Hilbert.CechSectionSetTransport

@[expose] public section

/-! # The coordinate deletion map on native Čech cochains -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- Raise every index past the omitted first coordinate. -/
def insertFirstCoordinateIdx {n i : ℕ} (s : Idx n i) : Idx (n + 1) i :=
  ⟨fun p => (s.1 p).succ, fun _ _ h => Fin.succ_lt_succ_iff.mpr (s.2 h)⟩

theorem insertFirstCoordinateIdx_image {n i : ℕ} (s : Idx n i) :
    Idx.img (n + 1) (insertFirstCoordinateIdx s) = (Idx.img n s).image Fin.succ := by
  simp only [Idx.img, insertFirstCoordinateIdx, Finset.image_image, Function.comp_def]

theorem insertFirstCoordinateIdx_injective {n i : ℕ} :
    Function.Injective (@insertFirstCoordinateIdx n i) := by
  intro s t h
  apply Subtype.ext
  funext p
  exact Fin.succ_inj.mp (congrFun (congrArg Subtype.val h) p)

/-- A native Čech index avoiding the first coordinate gives a smaller index. -/
def dropFirstCoordinateIdx {n i : ℕ} (s : Idx (n + 1) i)
    (hs : 0 ∉ Idx.img (n + 1) s) : Idx n i := by
  have hpos : ∀ p, 0 < (s.1 p).val := by
    intro p
    have hn : s.1 p ≠ 0 := by
      intro hz
      apply hs
      exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hz⟩
    exact Nat.pos_of_ne_zero (fun h => hn (Fin.ext h))
  refine ⟨fun p => ⟨(s.1 p).val - 1, by have := (s.1 p).isLt; have := hpos p; omega⟩, ?_⟩
  intro p q hpq
  have hlt := s.2 hpq
  have hp := hpos p
  have hq := hpos q
  change (s.1 p).val - 1 < (s.1 q).val - 1
  exact Nat.sub_lt_sub_right (by omega) hlt

theorem insert_dropFirstCoordinateIdx {n i : ℕ} (s : Idx (n + 1) i)
    (hs : 0 ∉ Idx.img (n + 1) s) :
    insertFirstCoordinateIdx (dropFirstCoordinateIdx s hs) = s := by
  apply Subtype.ext
  funext p
  apply Fin.ext
  change (s.1 p).val - 1 + 1 = (s.1 p).val
  have hn : s.1 p ≠ 0 := by
    intro hz
    exact hs (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hz⟩)
  have hp : 0 < (s.1 p).val := Nat.pos_of_ne_zero (fun h => hn (Fin.ext h))
  omega

/-- The localized section comparison on a native increasing Čech index. -/
def insertFirstCoordinateIdxSectionEquiv {n i : ℕ} (D : GradedModule ℂ (n + 1))
    (s : Idx n i) :
    GradedModule.sec (dropFirstCoordinate D) (Idx.img n s) ≃ₗ[ℂ]
      GradedModule.sec D (Idx.img (n + 1) (insertFirstCoordinateIdx s)) :=
  (insertFirstCoordinateSectionLinearEquiv D (Idx.img n s)).trans
    (nativeSectionSetEquiv D (insertFirstCoordinateIdx_image s).symm)

/-- Restrict to the undeleted intersections and remove the unused coordinate
from their actual homogeneous fractions. -/
def dropFirstCoordinateCochain {n : ℕ} (D : GradedModule ℂ (n + 1)) (i : ℕ) :
    GradedModule.cochain D i →ₗ[ℂ] GradedModule.cochain (dropFirstCoordinate D) i :=
  LinearMap.pi fun s => (insertFirstCoordinateIdxSectionEquiv D s).symm.toLinearMap.comp
    (LinearMap.proj (insertFirstCoordinateIdx s))

/-- Checked: if the deleted coordinate acts as zero, the undeleted
intersections determine every native cochain. The remaining sections are zero.
Source: Hartshorne II.5 and III.4, the coordinate Čech cover of a hyperplane. -/
theorem dropFirstCoordinateCochain_injective {n : ℕ} (D : GradedModule ℂ (n + 1))
    (hzero : D.xMul 0 = 0) (i : ℕ) :
    Function.Injective (dropFirstCoordinateCochain D i) := by
  intro x y hxy
  funext s
  by_cases hs : 0 ∈ Idx.img (n + 1) s
  · haveI := nativeSection_subsingleton_of_zero_coordinate D 0 hzero _ hs
    exact Subsingleton.elim _ _
  · let q := dropFirstCoordinateIdx s hs
    have hq : insertFirstCoordinateIdx q = s := insert_dropFirstCoordinateIdx s hs
    have h := (insertFirstCoordinateIdxSectionEquiv D q).symm.injective (congrFun hxy q)
    change x (insertFirstCoordinateIdx q) = y (insertFirstCoordinateIdx q) at h
    rw [hq] at h
    exact h

private theorem dependent_restriction_surjective {A B : Type*} (f : A → B)
    (hf : Function.Injective f) (V : B → Type*) [∀ b, Zero (V b)] :
    Function.Surjective (fun h : ∀ b, V b => fun a => h (f a)) := by
  classical
  intro g
  let h : ∀ b, V b := fun b => if hb : ∃ a, f a = b then
    Eq.mp (congrArg V hb.choose_spec) (g hb.choose) else 0
  refine ⟨h, funext fun a => ?_⟩
  have hb : ∃ c, f c = f a := ⟨a, rfl⟩
  dsimp only [h]
  rw [dif_pos hb]
  have hc : hb.choose = a := hf hb.choose_spec
  have hcast : ∀ (c a : A) (he : f c = f a), c = a →
      Eq.mp (congrArg V he) (g c) = g a := by
    intro c a he hca
    subst a
    rfl
  exact hcast _ _ hb.choose_spec hc

/-- Checked: any cochain on the smaller coordinate cover extends to the
original cover. This part does not require the deleted coordinate to be zero.
Source: Hartshorne III.4, coordinate Čech cochains as products of section spaces. -/
theorem dropFirstCoordinateCochain_surjective {n : ℕ} (D : GradedModule ℂ (n + 1))
    (i : ℕ) : Function.Surjective (dropFirstCoordinateCochain D i) := by
  intro g
  obtain ⟨f, hf⟩ := dependent_restriction_surjective (@insertFirstCoordinateIdx n i)
    insertFirstCoordinateIdx_injective (fun s => GradedModule.sec D (Idx.img (n + 1) s))
    (fun s => insertFirstCoordinateIdxSectionEquiv D s (g s))
  refine ⟨f, funext fun s => ?_⟩
  change (insertFirstCoordinateIdxSectionEquiv D s).symm (f (insertFirstCoordinateIdx s)) = g s
  have hs := congrFun hf s
  change f (insertFirstCoordinateIdx s) = insertFirstCoordinateIdxSectionEquiv D s (g s) at hs
  rw [hs, LinearEquiv.symm_apply_apply]

/-- Checked: deleting a zero coordinate gives linear equivalences of the
actual cochain spaces in every degree.
Source: Hartshorne II.5 and III.4, coordinate Čech complexes on a hyperplane. -/
def dropFirstCoordinateCochainEquiv {n : ℕ} (D : GradedModule ℂ (n + 1))
    (hzero : D.xMul 0 = 0) (i : ℕ) :
    GradedModule.cochain D i ≃ₗ[ℂ] GradedModule.cochain (dropFirstCoordinate D) i :=
  LinearEquiv.ofBijective _ ⟨dropFirstCoordinateCochain_injective D hzero i,
    dropFirstCoordinateCochain_surjective D i⟩

/-- The deletion of fractions commutes with restriction to a face intersection. -/
theorem dropFirstCoordinateSection_face {n i : ℕ} (D : GradedModule ℂ (n + 1))
    (s : Idx n (i + 1)) (j : Fin (i + 2))
    (x : GradedModule.sec D (Idx.img (n + 1)
      (insertFirstCoordinateIdx (Idx.face n s j)))) :
    (insertFirstCoordinateIdxSectionEquiv D s).symm
        (GradedModule.faceRes D (insertFirstCoordinateIdx s) j x) =
      GradedModule.faceRes (dropFirstCoordinate D) s j
        ((insertFirstCoordinateIdxSectionEquiv D (Idx.face n s j)).symm x) := by
  induction x using Quotient.inductionOn with
  | _ x => rfl

/-- Checked: coordinate deletion is a chain map on the actual native Čech
complexes. Face restrictions and their alternating signs are preserved.
Source: Hartshorne III.4, the coordinate Čech differential. -/
theorem dropFirstCoordinateCochain_comm {n : ℕ} (D : GradedModule ℂ (n + 1)) (i : ℕ) :
    (dropFirstCoordinateCochain D (i + 1)).comp (GradedModule.d D i) =
      (GradedModule.d (dropFirstCoordinate D) i).comp (dropFirstCoordinateCochain D i) := by
  apply LinearMap.ext
  intro f
  funext s
  change (insertFirstCoordinateIdxSectionEquiv D s).symm
      (GradedModule.d D i f (insertFirstCoordinateIdx s)) =
    GradedModule.d (dropFirstCoordinate D) i (dropFirstCoordinateCochain D i f) s
  rw [GradedModule.d_apply, GradedModule.d_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  change (-1 : ℂ) ^ (j : ℕ) •
      (insertFirstCoordinateIdxSectionEquiv D s).symm
        (GradedModule.faceRes D (insertFirstCoordinateIdx s) j
          (f (insertFirstCoordinateIdx (Idx.face n s j)))) = _
  rw [dropFirstCoordinateSection_face]
  rfl

#print axioms dropFirstCoordinateSection_face
#print axioms dropFirstCoordinateCochain_comm
#print axioms dropFirstCoordinateCochain_surjective
#print axioms dropFirstCoordinateCochainEquiv
#print axioms insertFirstCoordinateIdx
#print axioms insertFirstCoordinateIdx_image
#print axioms insertFirstCoordinateIdx_injective
#print axioms dropFirstCoordinateIdx
#print axioms insert_dropFirstCoordinateIdx
#print axioms insertFirstCoordinateIdxSectionEquiv
#print axioms dropFirstCoordinateCochain
#print axioms dropFirstCoordinateCochain_injective
end HodgeLean.Foundations.Library.Hilbert
