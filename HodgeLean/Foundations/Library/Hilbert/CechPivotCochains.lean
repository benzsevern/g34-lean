module

public import HodgeLean.Foundations.Library.Hilbert.CechPivotFractions
public import HodgeLean.Foundations.Library.Hilbert.CechCoverMap

@[expose] public section

/-! # Ordered deletion at an arbitrary pivot -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert.PivotDeletion
variable {n : ℕ} (k : Fin (n + 1 + 1))

/-- Include increasing indices while skipping the pivot. -/
def insertIdx {i : ℕ} (s : Idx n i) : Idx (n + 1) i :=
  ⟨fun p => k.succAbove (s.1 p), (Fin.strictMono_succAbove k).comp s.2⟩

theorem insertIdx_image {i : ℕ} (s : Idx n i) :
    Idx.img (n + 1) (insertIdx k s) = (Idx.img n s).image k.succAbove := by
  simp only [Idx.img, insertIdx, Finset.image_image, Function.comp_def]

theorem insertIdx_injective {i : ℕ} : Function.Injective (@insertIdx n k i) := by
  intro s t h
  apply Subtype.ext
  funext p
  exact Fin.succAbove_right_injective (congrFun (congrArg Subtype.val h) p)

/-- Recover an increasing index on the complement of the pivot. -/
def dropIdx {i : ℕ} (s : Idx (n + 1) i) (hs : k ∉ Idx.img (n + 1) s) : Idx n i := by
  have hex : ∀ p, ∃ j, k.succAbove j = s.1 p := by
    intro p
    rcases Fin.eq_self_or_eq_succAbove k (s.1 p) with h | ⟨j, h⟩
    · exact False.elim (hs (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, h⟩))
    · exact ⟨j, h.symm⟩
  refine ⟨fun p => (hex p).choose, ?_⟩
  intro p q hpq
  apply (Fin.strictMono_succAbove k).lt_iff_lt.mp
  rw [(hex p).choose_spec, (hex q).choose_spec]
  exact s.2 hpq

theorem insert_dropIdx {i : ℕ} (s : Idx (n + 1) i)
    (hs : k ∉ Idx.img (n + 1) s) : insertIdx k (dropIdx k s hs) = s := by
  apply Subtype.ext
  funext p
  have hex : ∃ j, k.succAbove j = s.1 p := by
    rcases Fin.eq_self_or_eq_succAbove k (s.1 p) with h | ⟨j, h⟩
    · exact False.elim (hs (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, h⟩))
    · exact ⟨j, h.symm⟩
  exact hex.choose_spec

/-- Transport the actual localized section on an increasing index. -/
def insertIdxSectionEquiv {i : ℕ} (D : GradedModule ℂ (n + 1)) (s : Idx n i) :
    GradedModule.sec (dropCoordinate k D) (Idx.img n s) ≃ₗ[ℂ]
      GradedModule.sec D (Idx.img (n + 1) (insertIdx k s)) :=
  (insertCoordinateSectionLinearEquiv k D (Idx.img n s)).trans
    (nativeSectionSetEquiv D (insertIdx_image k s).symm)

/-- Restrict cochains to the ordered subcover omitting the pivot. -/
def cochain (D : GradedModule ℂ (n + 1)) (i : ℕ) :
    GradedModule.cochain D i →ₗ[ℂ] GradedModule.cochain (dropCoordinate k D) i :=
  LinearMap.pi fun s => (insertIdxSectionEquiv k D s).symm.toLinearMap.comp
    (LinearMap.proj (insertIdx k s))

/-- Restriction to the complement of the pivot commutes with every face. -/
theorem section_face {i : ℕ} (D : GradedModule ℂ (n + 1)) (s : Idx n (i + 1))
    (j : Fin (i + 2)) (x : GradedModule.sec D
      (Idx.img (n + 1) (insertIdx k (Idx.face n s j)))) :
    (insertIdxSectionEquiv k D s).symm
        (GradedModule.faceRes D (insertIdx k s) j x) =
      GradedModule.faceRes (dropCoordinate k D) s j
        ((insertIdxSectionEquiv k D (Idx.face n s j)).symm x) := by
  induction x using Quotient.inductionOn with
  | _ x => rfl

/-- Checked: ordered deletion is a chain map at every pivot.
Source: Hartshorne III.4, the ordered affine Čech differential. -/
theorem cochain_comm (D : GradedModule ℂ (n + 1)) (i : ℕ) :
    (cochain k D (i + 1)).comp (GradedModule.d D i) =
      (GradedModule.d (dropCoordinate k D) i).comp (cochain k D i) := by
  apply LinearMap.ext
  intro f
  funext s
  change (insertIdxSectionEquiv k D s).symm
      (GradedModule.d D i f (insertIdx k s)) =
    GradedModule.d (dropCoordinate k D) i (cochain k D i f) s
  rw [GradedModule.d_apply, GradedModule.d_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  change (-1 : ℂ) ^ (j : ℕ) • (insertIdxSectionEquiv k D s).symm
    (GradedModule.faceRes D (insertIdx k s) j (f (insertIdx k (Idx.face n s j)))) = _
  rw [section_face]
  rfl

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
theorem cochain_surjective (D : GradedModule ℂ (n + 1))
    (i : ℕ) : Function.Surjective (cochain k D i) := by
  intro g
  obtain ⟨f, hf⟩ := dependent_restriction_surjective (@insertIdx n k i)
    (insertIdx_injective k) (fun s => GradedModule.sec D (Idx.img (n + 1) s))
    (fun s => insertIdxSectionEquiv k D s (g s))
  refine ⟨f, funext fun s => ?_⟩
  change (insertIdxSectionEquiv k D s).symm (f (insertIdx k s)) = g s
  have hs := congrFun hf s
  change f (insertIdx k s) = insertIdxSectionEquiv k D s (g s) at hs
  rw [hs, LinearEquiv.symm_apply_apply]

/-- The omitted pivot never occurs in an included index. -/
theorem insertIdx_notMem {i : ℕ} (s : Idx n i) :
    k ∉ Idx.img (n + 1) (insertIdx k s) := by
  rw [insertIdx_image]
  rintro h
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
  exact Fin.succAbove_ne k j hj

/-- The kernel consists exactly of cochains supported on pivot intersections. -/
theorem cochain_zero_iff {i : ℕ} (D : GradedModule ℂ (n + 1))
    (x : GradedModule.cochain D i) : cochain k D i x = 0 ↔
      ∀ s : Idx (n + 1) i, k ∉ Idx.img (n + 1) s → x s = 0 := by
  constructor
  · intro hx s hs
    let q := dropIdx k s hs
    have h := congrFun hx q
    change (insertIdxSectionEquiv k D q).symm (x (insertIdx k q)) = 0 at h
    have he := (insertIdxSectionEquiv k D q).symm.injective
      (h.trans (map_zero _).symm)
    rwa [insert_dropIdx] at he
  · intro hx
    funext s
    change (insertIdxSectionEquiv k D s).symm (x (insertIdx k s)) = 0
    rw [hx _ (insertIdx_notMem k s), map_zero]

/-- The actual cover restriction map. -/
def coverMap (D : GradedModule ℂ (n + 1)) : NativeCechMap D (dropCoordinate k D) :=
  ⟨cochain k D, cochain_comm k D⟩

#print axioms dependent_restriction_surjective
#print axioms insertIdx
#print axioms insertIdx_image
#print axioms insertIdx_injective
#print axioms dropIdx
#print axioms insert_dropIdx
#print axioms insertIdxSectionEquiv
#print axioms cochain
#print axioms section_face
#print axioms cochain_comm
#print axioms cochain_surjective
#print axioms insertIdx_notMem
#print axioms cochain_zero_iff
#print axioms coverMap
end HodgeLean.Foundations.Library.Hilbert.PivotDeletion
