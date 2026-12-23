module

public import HodgeLean.Foundations.Library.Families.AbelianDeformLineDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftLineObstruction
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_pullback_glueOfCocycle_iso
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_isInvertible_glueOfCocycle

import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceUnit
import HodgeLean.Foundations.Library.BaseChange.ResidueFibreSections
import HodgeLean.Foundations.Library.Hilbert.HilbertFibreIdentificationProofs
import HodgeLean.Foundations.Library.Hilbert.PushforwardProjection
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_isUnit_of_isFrameOn_smul
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_pullbackLocalSection
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycleTwistIso
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.FrameFromTrivialization
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Sections.AffineEpi
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.InvertibleCoherence

/-! Proofs for the line lifting criterion. -/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformLine

universe u

open Scheme.Modules.GlueOfCocycle (rO)
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf interMap)

private theorem reduction_restrict {X Y : Scheme.{u}} (i : X ⟶ Y)
    {U V : Y.Opens} (h : V ≤ U) (x : Γ(Y, U)) :
    (i.app V).hom (rO h x) =
      rO (show i ⁻¹ᵁ V ≤ i ⁻¹ᵁ U from fun _ hx => h hx) ((i.app U).hom x) :=
  ConcreteCategory.congr_hom (i.naturality (homOfLE h).op) x

/-- Products of two sections of a square-zero ideal vanish.
Source: Stacks Project (2026), Lemma 37.4.1 (Tag 0C6R), the square-zero ideal of a first order
thickening (citation reused from `affine_units_surjective`, where it is checked against source). -/
theorem AbelianDeformLineProofs.kerSections_mul_eq_zero {X Y : Scheme.{u}} (i : X ⟶ Y)
    [IsClosedImmersion i] (hI : i.ker * i.ker = ⊥) (U : Y.Opens)
    {x y : Γ(Y, U)} (hx : (i.app U).hom x = 0) (hy : (i.app U).hom y = 0) : x * y = 0 := by
  obtain ⟨S, hS, hcover⟩ := Opens.isBasis_iff_cover.mp Y.isBasis_affineOpens U
  let V : S → Y.Opens := Subtype.val
  have hUV : U = iSup V := hcover.trans (sSup_eq_iSup' S)
  let hVU (j : S) : V j ≤ U := (le_iSup V j).trans hUV.ge
  apply TopCat.Sheaf.eq_of_locally_eq' Y.sheaf V U (fun j => homOfLE (hVU j)) hUV.le
  intro j
  change rO (hVU j) (x * y) = rO (hVU j) 0
  rw [map_mul, map_zero]
  let W : Y.affineOpens := ⟨V j, hS j.2⟩
  have hsq : RingHom.ker (i.app (V j)).hom * RingHom.ker (i.app (V j)).hom = ⊥ := by
    have h := congrArg (fun J : Y.IdealSheafData => J.ideal W) hI
    simpa only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
      Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, i.ker_apply] using h
  have hmem (t : Γ(Y, U)) (ht : (i.app U).hom t = 0) :
      rO (hVU j) t ∈ RingHom.ker (i.app (V j)).hom := by
    change (i.app (V j)).hom (rO (hVU j) t) = 0
    rw [reduction_restrict, ht, map_zero]
  have h := Ideal.mul_mem_mul (hmem x hx) (hmem y hy)
  rw [hsq] at h
  exact Ideal.mem_bot.mp h

-- choice-def: private witness; its type LiftedTransitions is the characterisation, used only for Nonempty
private noncomputable def liftTransitions {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    (hI : i.ker * i.ker = ⊥) (K : Y.OrderedAffineCover)
    (hAff : ∀ a b, IsAffineOpen (K.U a ⊓ K.U b))
    (g : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a)) :
    LiftedTransitions i K g := by
  classical
  have lift (a b : K.ι) : ∃ v : Γ(Y, K.U a ⊓ K.U b)ˣ,
      (i.app (K.U a ⊓ K.U b)).hom ↑v = g.u a b := by
    obtain ⟨v, hv⟩ := WeilModuliSmallLiftLineObstruction.affine_units_surjective i
      ((pow_two _).trans hI) _ (hAff a b) (g.isUnit a b).unit
    exact ⟨v, (congrArg Units.val hv).trans (g.isUnit a b).unit_spec⟩
  exact ⟨fun a b => (lift a b).choose, fun a b => (lift a b).choose_spec⟩

private theorem inter_le_pair {Y : Scheme.{u}} {ι : Type u} (U : ι → Y.Opens)
    {m : ℕ} (s : Fin m → ι) (a b : Fin m) : inter U s ≤ U (s a) ⊓ U (s b) := by
  rw [inter_eq_iInf]
  exact le_inf (iInf_le _ a) (iInf_le _ b)

private noncomputable abbrev transitionOn {X Y : Scheme.{u}} {i : X ⟶ Y}
    {K : Y.OrderedAffineCover} {g : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a)}
    (e : LiftedTransitions i K g) {W : Y.Opens} {a b : K.ι} (h : W ≤ K.U a ⊓ K.U b) :
    Γ(Y, W)ˣ :=
  Units.map (rO h).toMonoidHom (e.unit a b)

private theorem transitionOn_reduce {X Y : Scheme.{u}} {i : X ⟶ Y}
    {K : Y.OrderedAffineCover} {g : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a)}
    (e : LiftedTransitions i K g) {W : Y.Opens} {a b : K.ι} (h : W ≤ K.U a ⊓ K.U b) :
    (i.app W).hom ↑(transitionOn e h) =
      rO (show i ⁻¹ᵁ W ≤ i ⁻¹ᵁ K.U a ⊓ i ⁻¹ᵁ K.U b from fun _ hx => h hx) (g.u a b) := by
  change (i.app W).hom (rO h ↑(e.unit a b)) = _
  rw [reduction_restrict, e.reduce]
  rfl

private theorem defectOn_mem {X Y : Scheme.{u}} {i : X ⟶ Y}
    {K : Y.OrderedAffineCover} {g : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a)}
    (e : LiftedTransitions i K g) {W : Y.Opens} {a b c : K.ι}
    (hab : W ≤ K.U a ⊓ K.U b) (hbc : W ≤ K.U b ⊓ K.U c) (hac : W ≤ K.U a ⊓ K.U c) :
    unitDefect (transitionOn e hab) (transitionOn e hbc) (transitionOn e hac) ∈
      idealSections i W := by
  let A := transitionOn e hab
  let B := transitionOn e hbc
  let C := transitionOn e hac
  let f := (i.app W).hom
  have h : f ↑A * f ↑B = f ↑C := by
    dsimp only [A, B, C, f]
    rw [transitionOn_reduce, transitionOn_reduce, transitionOn_reduce]
    exact g.cocycle_le a b c _ _ _
  change f ((↑(A * B * C⁻¹) : Γ(Y, W)) - 1) = 0
  rw [map_sub, map_one, Units.val_mul, Units.val_mul, map_mul, map_mul, h, ← map_mul,
    Units.mul_inv, map_one, sub_self]

private theorem unitDefect_cycle {R : Type*} [CommRing R] (a b c d e f : Rˣ)
    (h₁ : unitDefect d f e * unitDefect a e c = 0)
    (h₂ : unitDefect b f c * unitDefect a d b = 0) :
    unitDefect d f e - unitDefect b f c + unitDefect a e c - unitDefect a d b = 0 := by
  have hp : (d * f * e⁻¹) * (a * e * c⁻¹) = (b * f * c⁻¹) * (a * d * b⁻¹) := by
    calc
      _ = (a * d * f * c⁻¹) * (e⁻¹ * e) := by ac_rfl
      _ = (a * d * f * c⁻¹) * (b⁻¹ * b) := by rw [inv_mul_cancel, inv_mul_cancel]
      _ = _ := by ac_rfl
  have hv := congrArg (fun x : Rˣ => (x : R)) hp
  simp only [Units.val_mul] at hv
  unfold unitDefect at h₁ h₂ ⊢
  simp only [Units.val_mul] at h₁ h₂ ⊢
  linear_combination hv - h₁ + h₂

private noncomputable def defectSection {X Y : Scheme.{u}} {i : X ⟶ Y}
    {K : Y.OrderedAffineCover} {g : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a)}
    (e : LiftedTransitions i K g) (s : Fin 3 → K.ι) : idealSections i (inter K.U s) :=
  ⟨unitDefect (transitionOn e (inter_le_pair K.U s 0 1))
    (transitionOn e (inter_le_pair K.U s 1 2)) (transitionOn e (inter_le_pair K.U s 0 2)),
    defectOn_mem e _ _ _⟩

private noncomputable abbrev sectionProduct {X Y : Scheme.{u}} (i : X ⟶ Y)
    (K : Y.OrderedAffineCover) (n : ℕ) :
    (idealCech i K).X n ≅ ModuleCat.of ℤ (∀ s : Fin (n + 1) → K.ι, idealSections i (inter K.U s)) :=
  ModuleCat.piIsoPi (fun s : Fin (n + 1) → K.ι => (idealPresheaf i).obj (op (inter K.U s)))

private theorem sectionProduct_apply {X Y : Scheme.{u}} (i : X ⟶ Y)
    (K : Y.OrderedAffineCover) (n : ℕ) (x : (idealCech i K).X n)
    (s : Fin (n + 1) → K.ι) :
    (sectionProduct i K n).hom.hom x s =
      (Stacks.CategoryTheory.CechComplex.π K.U (idealPresheaf i) n s).hom x := by
  exact ConcreteCategory.congr_hom (ModuleCat.piIsoPi_hom_ker_subtype _ s) x

private theorem section_d_apply {X Y : Scheme.{u}} (i : X ⟶ Y)
    (K : Y.OrderedAffineCover) (n : ℕ) (x : (idealCech i K).X n) (s : Fin (n + 2) → K.ι) :
    ((sectionProduct i K (n + 1)).hom.hom (((idealCech i K).d n (n + 1)).hom x) s).val =
      ∑ a : Fin (n + 2), (-1 : ℤ) ^ (a : ℕ) •
        rO ((interMap K.U s a.succAbove).le)
          ((sectionProduct i K n).hom.hom x (s ∘ a.succAbove)).val := by
  let ev : ((idealCech i K).X n ⟶ (idealPresheaf i).obj (op (inter K.U s))) →+ Γ(Y, inter K.U s) :=
    { toFun := fun f => (f.hom x).val
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  rw [show ((sectionProduct i K (n + 1)).hom.hom (((idealCech i K).d n (n + 1)).hom x) s).val =
      ev (((idealCech i K).d n (n + 1)) ≫
        Stacks.CategoryTheory.CechComplex.π K.U (idealPresheaf i) (n + 1) s) from
    congrArg Subtype.val (sectionProduct_apply i K (n + 1) (((idealCech i K).d n (n + 1)).hom x) s)]
  rw [Stacks.CategoryTheory.CechComplex.d_comp_π K.U (idealPresheaf i), map_sum ev]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_zsmul]
  exact congrArg (fun t : idealSections i (inter K.U (s ∘ a.succAbove)) =>
    (-1 : ℤ) ^ (a : ℕ) • rO (interMap K.U s a.succAbove).le t.val)
    (sectionProduct_apply i K n x (s ∘ a.succAbove)).symm

private theorem defectSection_restrict {X Y : Scheme.{u}} {i : X ⟶ Y}
    {K : Y.OrderedAffineCover} {g : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a)}
    (e : LiftedTransitions i K g) (s : Fin 3 → K.ι) {W : Y.Opens} (h : W ≤ inter K.U s) :
    rO h (defectSection e s).val =
      unitDefect (transitionOn e (h.trans (inter_le_pair K.U s 0 1)))
        (transitionOn e (h.trans (inter_le_pair K.U s 1 2)))
        (transitionOn e (h.trans (inter_le_pair K.U s 0 2))) := by
  have mapTransition {a b : K.ι} (hab : inter K.U s ≤ K.U a ⊓ K.U b) :
      Units.map (rO h).toMonoidHom (transitionOn e hab) =
        transitionOn e (h.trans hab) := by
    apply Units.ext
    exact Scheme.Modules.GlueOfCocycle.rO_rO hab h _
  let a := transitionOn e (inter_le_pair K.U s 0 1)
  let b := transitionOn e (inter_le_pair K.U s 1 2)
  let c := transitionOn e (inter_le_pair K.U s 0 2)
  change rO h ((↑(a * b * c⁻¹) : Γ(Y, inter K.U s)) - 1) = _
  rw [map_sub, map_one]
  change (↑(Units.map (rO h).toMonoidHom (a * b * c⁻¹)) : Γ(Y, W)) - 1 = _
  simp only [a, b, c, unitDefect, map_mul, map_inv, mapTransition]

private theorem exists_defect_cycle {X Y : Scheme.{u}} {i : X ⟶ Y} [IsClosedImmersion i]
    (hI : i.ker * i.ker = ⊥) {K : Y.OrderedAffineCover}
    {g : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a)} (e : LiftedTransitions i K g) :
    ∃ z : (idealCech i K).cycles 2, e.RepresentsDefect z := by
  let C := idealCech i K
  let x : C.X 2 := (sectionProduct i K 2).inv.hom (defectSection e)
  have hx : (sectionProduct i K 2).hom.hom x = defectSection e :=
    ConcreteCategory.congr_hom (sectionProduct i K 2).inv_hom_id (defectSection e)
  have hd : (C.d 2 3).hom x = 0 := by
    apply (ModuleCat.mono_iff_injective (sectionProduct i K 3).hom).mp inferInstance
    rw [map_zero]
    funext s
    apply Subtype.ext
    rw [section_d_apply, hx]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, defectSection_restrict]
    let W := inter K.U s
    let t (a b : Fin 4) : Γ(Y, W)ˣ := transitionOn e (inter_le_pair K.U s a b)
    have h₁ : unitDefect (t 1 2) (t 2 3) (t 1 3) *
        unitDefect (t 0 1) (t 1 3) (t 0 3) = 0 :=
      AbelianDeformLineProofs.kerSections_mul_eq_zero i hI W (defectOn_mem e _ _ _)
        (defectOn_mem e _ _ _)
    have h₂ : unitDefect (t 0 2) (t 2 3) (t 0 3) *
        unitDefect (t 0 1) (t 1 2) (t 0 2) = 0 :=
      AbelianDeformLineProofs.kerSections_mul_eq_zero i hI W (defectOn_mem e _ _ _)
        (defectOn_mem e _ _ _)
    have he := unitDefect_cycle (t 0 1) (t 0 2) (t 0 3) (t 1 2) (t 1 3) (t 2 3) h₁ h₂
    change (1 : ℤ) • unitDefect (t 1 2) (t 2 3) (t 1 3) +
      ((-1 : ℤ) • unitDefect (t 0 2) (t 2 3) (t 0 3) +
      ((1 : ℤ) • unitDefect (t 0 1) (t 1 3) (t 0 3) +
      (-1 : ℤ) • unitDefect (t 0 1) (t 1 2) (t 0 2))) = 0
    simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg, add_assoc] using he
  have hnext : (ComplexShape.up ℕ).next 2 = 3 := CochainComplex.next ℕ 2
  let z : C.cycles 2 := C.cyclesMk x 3 hnext hd
  have hz : (C.iCycles 2).hom z = x := C.i_cyclesMk x 3 hnext hd
  refine ⟨z, fun s => ?_⟩
  change ((Stacks.CategoryTheory.CechComplex.π K.U (idealPresheaf i) 2 s).hom
    ((C.iCycles 2).hom z)).val = (defectSection e s).val
  rw [hz, ← sectionProduct_apply, hx]

private theorem homologyπ_eq_zero_iff_boundary {X Y : Scheme.{u}} (i : X ⟶ Y)
    (K : Y.OrderedAffineCover) (z : (idealCech i K).cycles 2) :
    let C := idealCech i K
    (C.homologyπ 2).hom z = 0 ↔ ∃ x : C.X 1, (C.d 1 2).hom x = (C.iCycles 2).hom z := by
  let C := idealCech i K
  let S := ShortComplex.mk (C.toCycles 1 2) (C.homologyπ 2) (C.toCycles_comp_homologyπ 1 2)
  have hprev : (ComplexShape.up ℕ).prev 2 = 1 := (ComplexShape.up ℕ).prev_eq' (by rfl)
  have hS : S.Exact :=
    S.exact_of_g_is_cokernel (C.homologyIsCokernel 1 2 hprev)
  change (S.g).hom z = 0 ↔ _
  rw [show S.g.hom z = 0 ↔ ∃ x : S.X₁, S.f.hom x = z from
    ⟨(ShortComplex.moduleCat_exact_iff S).mp hS z, fun ⟨x, hx⟩ => by
      rw [← hx]
      exact ConcreteCategory.congr_hom S.zero x⟩]
  have hcomp (x : C.X 1) :
      (C.iCycles 2).hom (S.f.hom x) = (C.d 1 2).hom x :=
    ConcreteCategory.congr_hom (C.toCycles_i (i := 1) (j := 2)) x
  refine exists_congr fun x => ?_
  rw [← hcomp]
  exact (ModuleCat.mono_iff_injective (C.iCycles 2)).mp inferInstance |>.eq_iff.symm

private theorem pair_le_inter {Y : Scheme.{u}} {ι : Type u} (U : ι → Y.Opens)
    (t : Fin 2 → ι) : U (t 0) ⊓ U (t 1) ≤ inter U t := by
  rw [inter_eq_iInf]
  refine le_iInf fun j => ?_
  fin_cases j <;> first | exact inf_le_left | exact inf_le_right

private noncomputable def pairSection {X Y : Scheme.{u}} (i : X ⟶ Y) (K : Y.OrderedAffineCover)
    (x : (idealCech i K).X 1) (a b : K.ι) : idealSections i (K.U a ⊓ K.U b) :=
  let t : Fin 2 → K.ι := ![a, b]
  let h := pair_le_inter K.U t
  (idealPresheaf i).map (homOfLE h).op |>.hom ((sectionProduct i K 1).hom.hom x t)

private theorem pairSection_restrict {X Y : Scheme.{u}} (i : X ⟶ Y) (K : Y.OrderedAffineCover)
    (x : (idealCech i K).X 1) (t : Fin 2 → K.ι) {W : Y.Opens} (h : W ≤ inter K.U t) :
    rO (h.trans (inter_le_pair K.U t 0 1)) (pairSection i K x (t 0) (t 1)).val =
      rO h ((sectionProduct i K 1).hom.hom x t).val := by
  have ht : t = (![t 0, t 1] : Fin 2 → K.ι) := by
    funext j
    fin_cases j <;> rfl
  obtain ⟨a, b, rfl⟩ : ∃ a b, t = ![a, b] := ⟨t 0, t 1, ht⟩
  exact Scheme.Modules.GlueOfCocycle.rO_rO
    (pair_le_inter K.U (![a, b] : Fin 2 → K.ι)) (h.trans (inter_le_pair K.U ![a, b] 0 1))
    ((sectionProduct i K 1).hom.hom x ![a, b]).val

private theorem section_d_pair {X Y : Scheme.{u}} (i : X ⟶ Y) (K : Y.OrderedAffineCover)
    (x : (idealCech i K).X 1) (s : Fin 3 → K.ι) :
    ((sectionProduct i K 2).hom.hom (((idealCech i K).d 1 2).hom x) s).val =
      rO (inter_le_pair K.U s 0 1) (pairSection i K x (s 0) (s 1)).val +
      rO (inter_le_pair K.U s 1 2) (pairSection i K x (s 1) (s 2)).val -
      rO (inter_le_pair K.U s 0 2) (pairSection i K x (s 0) (s 2)).val := by
  rw [section_d_apply]
  have hface (a : Fin 3) :
      rO (interMap K.U s a.succAbove).le
          ((sectionProduct i K 1).hom.hom x (s ∘ a.succAbove)).val =
        rO ((interMap K.U s a.succAbove).le.trans (inter_le_pair K.U (s ∘ a.succAbove) 0 1))
          (pairSection i K x (s (a.succAbove 0)) (s (a.succAbove 1))).val :=
    (pairSection_restrict i K x (s ∘ a.succAbove) (interMap K.U s a.succAbove).le).symm
  simp only [hface, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (1 : ℤ) • rO (inter_le_pair K.U s 1 2) (pairSection i K x (s 1) (s 2)).val +
    ((-1 : ℤ) • rO (inter_le_pair K.U s 0 2) (pairSection i K x (s 0) (s 2)).val +
      (1 : ℤ) • rO (inter_le_pair K.U s 0 1) (pairSection i K x (s 0) (s 1)).val) = _
  simp only [one_zsmul, neg_one_zsmul, sub_eq_add_neg]
  ac_rfl

private theorem corrected_product {R : Type*} [CommRing R] (a b c : Rˣ) (p q r : R)
    (hd : unitDefect a b c = p + q - r) (hpq : p * q = 0)
    (hdp : (p + q - r) * p = 0) (hdq : (p + q - r) * q = 0) :
    ((a : R) * (1 - p)) * ((b : R) * (1 - q)) = (c : R) * (1 - r) := by
  have hv : ((a : R) * (b : R)) * (↑c⁻¹ : R) = 1 + (p + q - r) := by
    simp only [unitDefect, Units.val_mul] at hd
    linear_combination hd
  have hab : (a : R) * (b : R) = (c : R) * (1 + (p + q - r)) := by
    rw [← hv]
    calc
      _ = ((a : R) * (b : R)) * ((c : R) * (↑c⁻¹ : R)) := by rw [Units.mul_inv, mul_one]
      _ = _ := by ac_rfl
  calc
    _ = ((a : R) * (b : R)) * ((1 - p) * (1 - q)) := by ac_rfl
    _ = _ := by
      rw [hab]
      linear_combination
        ((c : R) * (1 + (p + q - r))) * hpq - (c : R) * hdp - (c : R) * hdq

private theorem unitCocycle_ext {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens}
    {c g : Scheme.Modules.UnitCocycle U} (h : c.u = g.u) : c = g := by
  cases c
  cases g
  cases h
  rfl

private theorem exists_cocycle_of_boundary {X Y : Scheme.{u}} {i : X ⟶ Y}
    [IsClosedImmersion i] (hI : i.ker * i.ker = ⊥) {K : Y.OrderedAffineCover}
    {g : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a)}
    (e : LiftedTransitions i K g) {z : (idealCech i K).cycles 2} (hz : e.RepresentsDefect z)
    (x : (idealCech i K).X 1)
    (hx : ((idealCech i K).d 1 2).hom x = ((idealCech i K).iCycles 2).hom z) :
    ∃ c : Scheme.Modules.UnitCocycle K.U, c.comap i = g := by
  let v (a b : K.ι) : Γ(Y, K.U a ⊓ K.U b) := ↑(e.unit a b) * (1 - (pairSection i K x a b).val)
  have vunit (a b : K.ι) : IsUnit (v a b) := by
    let p := pairSection i K x a b
    have hp : IsNilpotent (-p.val) := ⟨2, by
      rw [pow_two, neg_mul_neg]
      exact AbelianDeformLineProofs.kerSections_mul_eq_zero i hI _ p.property p.property⟩
    have hpu : IsUnit (1 - p.val) := by
      simpa only [sub_eq_add_neg] using hp.isUnit_one_add
    exact (e.unit a b).isUnit.mul hpu
  have vcocycle (a b c : K.ι) {W : Y.Opens}
      (hab : W ≤ K.U a ⊓ K.U b) (hbc : W ≤ K.U b ⊓ K.U c) (hac : W ≤ K.U a ⊓ K.U c) :
      rO hab (v a b) * rO hbc (v b c) = rO hac (v a c) := by
    let s : Fin 3 → K.ι := ![a, b, c]
    let h : W ≤ inter K.U s := by
      rw [inter_eq_iInf]
      refine le_iInf fun j => ?_
      fin_cases j
      · exact hab.trans inf_le_left
      · exact hab.trans inf_le_right
      · exact hbc.trans inf_le_right
    let p := rO hab (pairSection i K x a b).val
    let q := rO hbc (pairSection i K x b c).val
    let r := rO hac (pairSection i K x a c).val
    have hd : unitDefect (transitionOn e hab) (transitionOn e hbc) (transitionOn e hac) =
        p + q - r := by
      have he := hz s
      change ((Stacks.CategoryTheory.CechComplex.π K.U (idealPresheaf i) 2 s).hom
        (((idealCech i K).iCycles 2).hom z)).val = (defectSection e s).val at he
      rw [← hx, ← sectionProduct_apply, section_d_pair] at he
      have hr := congrArg (rO h) he
      rw [map_sub, map_add, defectSection_restrict] at hr
      simp only [Scheme.Modules.GlueOfCocycle.rO_rO] at hr
      exact hr.symm
    have hker {a b : K.ι} (h' : W ≤ K.U a ⊓ K.U b) :
        (i.app W).hom (rO h' (pairSection i K x a b).val) = 0 := by
      rw [reduction_restrict, show (i.app _).hom (pairSection i K x a b).val = 0 from
        (pairSection i K x a b).property, map_zero]
    have hdker : (i.app W).hom (p + q - r) = 0 := hd ▸ defectOn_mem e hab hbc hac
    dsimp only [v]
    simp only [map_mul, map_sub, map_one]
    exact corrected_product (transitionOn e hab) (transitionOn e hbc) (transitionOn e hac)
      p q r hd
      (AbelianDeformLineProofs.kerSections_mul_eq_zero i hI W (hker hab) (hker hbc))
      (AbelianDeformLineProofs.kerSections_mul_eq_zero i hI W hdker (hker hab))
      (AbelianDeformLineProofs.kerSections_mul_eq_zero i hI W hdker (hker hbc))
  let c : Scheme.Modules.UnitCocycle K.U :=
    { u := v
      refl := fun a => by
        have h := vcocycle a a a le_rfl le_rfl le_rfl
        rw [Scheme.Modules.GlueOfCocycle.rO_refl] at h
        exact (vunit a a).mul_right_cancel (h.trans (one_mul _).symm)
      cocycle := fun a b c => vcocycle a b c _ _ _ }
  refine ⟨c, unitCocycle_ext ?_⟩
  funext a b
  change (i.app _).hom (v a b) = g.u a b
  rw [show v a b = (e.unit a b).val * (1 - (pairSection i K x a b).val) from rfl,
    map_mul, e.reduce, map_sub, map_one,
    show (i.app _).hom (pairSection i K x a b).val = 0 from (pairSection i K x a b).property,
    sub_zero]
  exact mul_one _

private def unitRatio {R : Type*} [CommRing R] (a b : Rˣ) : R :=
  (↑(a * b⁻¹) : R) - 1

private theorem unitRatio_mem {X Y : Scheme.{u}} {i : X ⟶ Y}
    {K : Y.OrderedAffineCover} {g : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a)}
    (e f : LiftedTransitions i K g) {W : Y.Opens} {a b : K.ι} (h : W ≤ K.U a ⊓ K.U b) :
    unitRatio (transitionOn e h) (transitionOn f h) ∈ idealSections i W := by
  let ρ := Units.map (i.app W).hom.toMonoidHom
  have heq : ρ (transitionOn e h) = ρ (transitionOn f h) := by
    apply Units.ext
    exact (transitionOn_reduce e h).trans (transitionOn_reduce f h).symm
  change (i.app W).hom ((↑(transitionOn e h * (transitionOn f h)⁻¹) : Γ(Y, W)) - 1) = 0
  rw [map_sub, map_one]
  change (↑(ρ (transitionOn e h * (transitionOn f h)⁻¹)) : Γ(X, i ⁻¹ᵁ W)) - 1 = 0
  rw [map_mul, map_inv, heq, mul_inv_cancel, Units.val_one, sub_self]

private theorem unitRatio_restrict {X Y : Scheme.{u}} {i : X ⟶ Y}
    {K : Y.OrderedAffineCover} {g : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a)}
    (e f : LiftedTransitions i K g) {V W : Y.Opens} (h : W ≤ V)
    {a b : K.ι} (hab : V ≤ K.U a ⊓ K.U b) :
    rO h (unitRatio (transitionOn e hab) (transitionOn f hab)) =
      unitRatio (transitionOn e (h.trans hab)) (transitionOn f (h.trans hab)) := by
  let ρ := Units.map (rO h).toMonoidHom
  have heq (t : LiftedTransitions i K g) :
      ρ (transitionOn t hab) = transitionOn t (h.trans hab) := by
    apply Units.ext
    exact Scheme.Modules.GlueOfCocycle.rO_rO hab h _
  unfold unitRatio
  rw [map_sub, map_one]
  change (↑(ρ (transitionOn e hab * (transitionOn f hab)⁻¹)) : Γ(Y, W)) - 1 = _
  rw [map_mul, map_inv, heq, heq]

private theorem unitDefect_eq_ratio_sum {R : Type*} [CommRing R]
    (a b c A B C : Rˣ) (h : A * B = C)
    (h₁ : unitRatio a A * unitRatio b B = 0)
    (h₂ : unitRatio c C * unitDefect a b c = 0) :
    unitDefect a b c = unitRatio a A + unitRatio b B - unitRatio c C := by
  have hp : (a * A⁻¹) * (b * B⁻¹) = (c * C⁻¹) * (a * b * c⁻¹) := by
    calc
      _ = (a * b) * (B⁻¹ * A⁻¹) := by ac_rfl
      _ = (a * b) * C⁻¹ := by rw [← mul_inv_rev, h]
      _ = ((a * b) * C⁻¹) * (c * c⁻¹) := by rw [mul_inv_cancel, mul_one]
      _ = _ := by ac_rfl
  have hv := congrArg (fun x : Rˣ => (x : R)) hp
  simp only [unitRatio, unitDefect, Units.val_mul] at hv h₁ h₂ ⊢
  linear_combination -hv + h₁ - h₂

/-- A defect cycle has zero class when its line cocycle is the reduction of a cocycle on the
thickening.
Source: Stacks Project (2026), Lemma 37.4.1 (Tag 0C6R), units on a first order thickening
(citation reused from `affine_units_surjective`, where it is checked against source). -/
theorem AbelianDeformLineProofs.homologyπ_eq_zero_of_comap_eq {X Y : Scheme.{u}} {i : X ⟶ Y}
    [IsClosedImmersion i] (hI : i.ker * i.ker = ⊥) {K : Y.OrderedAffineCover}
    {g : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a)}
    (e : LiftedTransitions i K g) {z : (idealCech i K).cycles 2} (hz : e.RepresentsDefect z)
    (c : Scheme.Modules.UnitCocycle K.U) (hc : c.comap i = g) :
    ((idealCech i K).homologyπ 2).hom z = 0 := by
  let f : LiftedTransitions i K g :=
    ⟨fun a b => (c.isUnit a b).unit, fun a b => by
      rw [(c.isUnit a b).unit_spec, ← hc]
      rfl⟩
  let y (t : Fin 2 → K.ι) : idealSections i (inter K.U t) :=
    let h := inter_le_pair K.U t 0 1
    ⟨unitRatio (transitionOn e h) (transitionOn f h), unitRatio_mem e f h⟩
  let x := (sectionProduct i K 1).inv.hom y
  have hx : (sectionProduct i K 1).hom.hom x = y :=
    ConcreteCategory.congr_hom (sectionProduct i K 1).inv_hom_id y
  apply (homologyπ_eq_zero_iff_boundary i K z).mpr
  refine ⟨x, ?_⟩
  apply (ModuleCat.mono_iff_injective (sectionProduct i K 2).hom).mp inferInstance
  funext s
  apply Subtype.ext
  have he := hz s
  change ((Stacks.CategoryTheory.CechComplex.π K.U (idealPresheaf i) 2 s).hom
    (((idealCech i K).iCycles 2).hom z)).val = (defectSection e s).val at he
  rw [section_d_apply, hx, sectionProduct_apply, he]
  simp only [y, unitRatio_restrict, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  let W := inter K.U s
  let h (a b : Fin 3) : W ≤ K.U (s a) ⊓ K.U (s b) := inter_le_pair K.U s a b
  let m (a b : Fin 3) := transitionOn e (h a b)
  let n (a b : Fin 3) := transitionOn f (h a b)
  have hn : n 0 1 * n 1 2 = n 0 2 := by
    apply Units.ext
    change rO (h 0 1) ↑((c.isUnit (s 0) (s 1)).unit) *
      rO (h 1 2) ↑((c.isUnit (s 1) (s 2)).unit) = rO (h 0 2) ↑((c.isUnit (s 0) (s 2)).unit)
    simp only [IsUnit.unit_spec]
    exact c.cocycle_le _ _ _ _ _ _
  have eq := unitDefect_eq_ratio_sum (m 0 1) (m 1 2) (m 0 2) (n 0 1) (n 1 2) (n 0 2) hn
    (AbelianDeformLineProofs.kerSections_mul_eq_zero i hI W (unitRatio_mem e f (h 0 1))
      (unitRatio_mem e f (h 1 2)))
    (AbelianDeformLineProofs.kerSections_mul_eq_zero i hI W (unitRatio_mem e f (h 0 2))
      (defectOn_mem e _ _ _))
  change (1 : ℤ) • unitRatio (m 1 2) (n 1 2) +
    ((-1 : ℤ) • unitRatio (m 0 2) (n 0 2) + (1 : ℤ) • unitRatio (m 0 1) (n 0 1)) =
      unitDefect (m 0 1) (m 1 2) (m 0 2)
  simp only [one_zsmul, neg_one_zsmul, eq, sub_eq_add_neg]
  ac_rfl

private theorem isFrameOn_of_local_frames {Y : Scheme.{u}} {M : Y.Modules}
    {U : Y.Opens} (s : Γ(M, U))
    (h : ∀ p : U, ∃ (V : Y.Opens) (hVU : V ≤ U), p.val ∈ V ∧
      Scheme.Modules.IsFrameOn (M.presheaf.map (homOfLE hVU).op s) V) :
    Scheme.Modules.IsFrameOn s U := by
  classical
  choose V hVU hpV hframe using h
  intro W hWU _
  let T (p : W) : Y.Opens := V ⟨p.val, hWU p.property⟩ ⊓ W
  let hTW (p : W) : T p ≤ W := inf_le_right
  have hcover : W ≤ ⨆ p, T p := by
    intro p hp
    exact Opens.mem_iSup.mpr ⟨⟨p, hp⟩, hpV ⟨p, hWU hp⟩, hp⟩
  let res {A : Y.Opens} (hAU : A ≤ U) : Γ(M, A) := M.presheaf.map (homOfLE hAU).op s
  have res_res {A B : Y.Opens} (hAB : A ≤ B) (hBU : B ≤ U) :
      M.presheaf.map (homOfLE hAB).op (res hBU) = res (hAB.trans hBU) := by
    change (M.presheaf.map (homOfLE hAB).op) ((M.presheaf.map (homOfLE hBU).op) s) = _
    rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
    rfl
  have hbij (p : W) {A : Y.Opens} (hAT : A ≤ T p) :
      Function.Bijective (fun r : Γ(Y, A) => r • res (hAT.trans ((hTW p).trans hWU))) := by
    have hAV : A ≤ V ⟨p.val, hWU p.property⟩ := hAT.trans inf_le_left
    have hb := (hframe ⟨p.val, hWU p.property⟩).bijective hAV hAV
    change Function.Bijective (fun r : Γ(Y, A) =>
      r • M.presheaf.map (homOfLE hAV).op (res (hVU ⟨p.val, hWU p.property⟩))) at hb
    rwa [res_res] at hb
  have restrict_smul {A B : Y.Opens} (hAB : A ≤ B) (hBU : B ≤ U) (r : Γ(Y, B)) :
      M.presheaf.map (homOfLE hAB).op (r • res hBU) =
        rO hAB r • res (hAB.trans hBU) := by
    rw [M.map_smul, res_res]
  let F : TopCat.Sheaf AddCommGrpCat.{u} Y.carrier := ⟨M.presheaf, M.isSheaf⟩
  constructor
  · intro v w hvw
    apply TopCat.Sheaf.eq_of_locally_eq' Y.sheaf T W (fun p => homOfLE (hTW p)) hcover
    intro p
    change rO (hTW p) v = rO (hTW p) w
    apply (hbij p le_rfl).injective
    exact (restrict_smul (hTW p) hWU v).symm.trans
      ((congrArg (M.presheaf.map (homOfLE (hTW p)).op) hvw).trans
      (restrict_smul (hTW p) hWU w))
  · intro y
    have hy (p : W) : ∃ a : Γ(Y, T p), a • res ((hTW p).trans hWU) =
        M.presheaf.map (homOfLE (hTW p)).op y := (hbij p le_rfl).surjective _
    choose a ha using hy
    have hac (p q : W) :
        rO (inf_le_left : T p ⊓ T q ≤ T p) (a p) =
        rO (inf_le_right : T p ⊓ T q ≤ T q) (a q) := by
      let hpq : T p ⊓ T q ≤ T p := inf_le_left
      let hqp : T p ⊓ T q ≤ T q := inf_le_right
      apply (hbij p inf_le_left).injective
      change rO hpq (a p) • res (hpq.trans ((hTW p).trans hWU)) =
        rO hqp (a q) • res (hqp.trans ((hTW q).trans hWU))
      rw [← restrict_smul hpq ((hTW p).trans hWU),
        ← restrict_smul hqp ((hTW q).trans hWU), ha, ha,
        ← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← M.presheaf.map_comp,
        ← M.presheaf.map_comp]
      have hcomp : (homOfLE (hTW p)).op ≫ (homOfLE hpq).op =
          (homOfLE (hTW q)).op ≫ (homOfLE hqp).op := Subsingleton.elim _ _
      rw [hcomp]
    obtain ⟨v, hv, _⟩ := Y.sheaf.existsUnique_gluing' T W (fun p => homOfLE (hTW p)) hcover a hac
    let w : Γ(Y, W) := v
    refine ⟨w, ?_⟩
    apply TopCat.Sheaf.eq_of_locally_eq' F T W (fun p => homOfLE (hTW p)) hcover
    intro p
    change M.presheaf.map (homOfLE (hTW p)).op (w • res hWU) =
      M.presheaf.map (homOfLE (hTW p)).op y
    rw [restrict_smul, show rO (hTW p) w = a p from hv p, ha]

private theorem isUnit_of_reduction_isUnit {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    (hI : i.ker * i.ker = ⊥) {V : Y.Opens} (hV : IsAffineOpen V)
    (r : Γ(Y, V)) (hr : IsUnit ((i.app V).hom r)) : IsUnit r := by
  let w : Γ(X, i ⁻¹ᵁ V)ˣ := hr.unit
  have hw : (w : Γ(X, i ⁻¹ᵁ V)) = (i.app V).hom r := hr.unit_spec
  obtain ⟨b, hb⟩ := i.app_surjective V hV (↑w⁻¹ : Γ(X, i ⁻¹ᵁ V))
  change (i.app V).hom b = _ at hb
  have hker : (i.app V).hom (r * b - 1) = 0 := by
    rw [map_sub, map_mul, hb, ← hw, Units.mul_inv, map_one, sub_self]
  have hnil : IsNilpotent (r * b - 1) :=
    ⟨2, (pow_two _).trans (AbelianDeformLineProofs.kerSections_mul_eq_zero i hI V hker hker)⟩
  have hunit : IsUnit (r * b) := by
    simpa only [add_comm (1 : Γ(Y, V)), sub_add_cancel] using hnil.isUnit_one_add
  exact isUnit_of_mul_isUnit_left hunit

private theorem isFrameOn_of_reduction {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    (hI : i.ker * i.ker = ⊥) {M : Y.Modules} (hM : Scheme.Modules.IsInvertible M)
    {U : Y.Opens} (s : Γ(M, U))
    (hs : Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection i s) (i ⁻¹ᵁ U)) :
    Scheme.Modules.IsFrameOn s U := by
  apply isFrameOn_of_local_frames s
  intro p
  obtain ⟨T, hpT, ⟨eT⟩⟩ := hM.exists_trivialization p.val
  obtain ⟨t, ht⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit T eT
  obtain ⟨_, ⟨V, hV, rfl⟩, hpV, hVTU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (show p.val ∈ T ⊓ U from ⟨hpT, p.property⟩)
      (T ⊓ U).2
  let hVT : V ≤ T := hVTU.trans inf_le_left
  let hVU : V ≤ U := hVTU.trans inf_le_right
  obtain ⟨r, hr⟩ := (ht.bijective hVT hVT).surjective (M.presheaf.map (homOfLE hVU).op s)
  change r • M.presheaf.map (homOfLE hVT).op t = M.presheaf.map (homOfLE hVU).op s at hr
  let hXVT : i ⁻¹ᵁ V ≤ i ⁻¹ᵁ T := fun _ hx => hVT hx
  let hXVU : i ⁻¹ᵁ V ≤ i ⁻¹ᵁ U := fun _ hx => hVU hx
  have hred : (i.app V).hom r • ((Scheme.Modules.pullback i).obj M).presheaf.map
      (homOfLE hXVT).op (Scheme.Modules.pullbackLocalSection i t) =
      ((Scheme.Modules.pullback i).obj M).presheaf.map (homOfLE hXVU).op
        (Scheme.Modules.pullbackLocalSection i s) := by
    rw [Scheme.Modules.map_homOfLE_pullbackLocalSection i hVT,
      Scheme.Modules.map_homOfLE_pullbackLocalSection i hVU,
      ← Scheme.Modules.pullbackLocalSection_smul, hr]
  have hunit : IsUnit ((i.app V).hom r) := by
    apply (ht.pullbackLocalSection i).isUnit_of_isFrameOn_smul _ hXVT hXVT
    rw [hred]
    exact (hs.map (homOfLE hXVU)).mono hXVU
  refine ⟨V, hVU, hpV, ?_⟩
  rw [← hr]
  exact Scheme.Modules.GlueT2.isFrameOn_unit_smul ((ht.map (homOfLE hVT)).mono hVT)
    r (isUnit_of_reduction_isUnit i hI hV r hunit)

open HodgeLean.Foundations.Library.Hilbert in
private theorem lift_section_on_affine {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    {M : Y.Modules} (hM : Scheme.Modules.IsInvertible M) (U : Y.Opens) (hU : IsAffineOpen U) :
    Function.Surjective (Scheme.Modules.pullbackLocalSection i (L := M) (U := U)) := by
  haveI hMqc : M.IsQuasicoherent := by
    haveI := Scheme.Modules.isQuasicoherent_unit_module Y
    have h := hM.isQuasicoherent_tensorPow (𝟙_ Y.Modules) 1
    exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
      ((Scheme.Modules.sheafOfModulesEquivalence Y).functor.mapIso
        (λ_ _ ≪≫ Scheme.Modules.tensorPowOneIso M)) h
  let N := (Scheme.Modules.pullback i).obj M
  let φ : M ⟶ (Scheme.Modules.pushforward i).obj N :=
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M
  haveI : N.IsQuasicoherent := HilbertFibreIdentificationProofs.pullback_isQuasicoherent i M
  haveI : ((Scheme.Modules.pushforward i).obj N).IsQuasicoherent :=
    Scheme.Modules.pushforward_isQuasicoherent_of_qcqs i N
  obtain ⟨ψ, hψ⟩ := pushforwardPullbackUnit_tensor_iso i M hM
  haveI := PushforwardProjectionProofs.closedImmersion_unit_epi i
  haveI : Epi ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (𝟙_ Y.Modules) ▷ M) :=
    Functor.map_epi (MonoidalCategory.tensorRight M)
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (𝟙_ Y.Modules))
  haveI : Epi φ := by
    haveI : Epi ((λ_ M).hom ≫ φ) := by
      rw [← hψ]
      infer_instance
    exact epi_of_epi (λ_ M).hom φ
  exact φ.app_surjective_of_epi_of_isAffineOpen U hU

private theorem matching_cocycle_of_frames {X Y : Scheme.{u}} {i : X ⟶ Y}
    {K : Y.OrderedAffineCover} {g : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a)}
    {M : Y.Modules} (φ : (Scheme.Modules.pullback i).obj M ≅ Scheme.Modules.glueOfCocycle g)
    (s : ∀ a, Γ(M, K.U a)) (hs : ∀ a, Scheme.Modules.IsFrameOn (s a) (K.U a))
    (hr : ∀ a, φ.hom.app (i ⁻¹ᵁ K.U a) (Scheme.Modules.pullbackLocalSection i (s a)) =
      Scheme.Modules.glueFrame g a) :
    ∃ c : Scheme.Modules.UnitCocycle K.U, c.comap i = g := by
  classical
  let sec {W : Y.Opens} {a : K.ι} (h : W ≤ K.U a) : Γ(M, W) :=
    M.presheaf.map (homOfLE h).op (s a)
  have restrict_sec {W V : Y.Opens} {a : K.ι} (h : W ≤ V) (h' : V ≤ K.U a) :
      M.presheaf.map (homOfLE h).op (sec h') = sec (h.trans h') := by
    change M.presheaf.map (homOfLE h).op (M.presheaf.map (homOfLE h').op (s a)) = _
    rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
    rfl
  let trans (a b : K.ι) : Γ(Y, K.U a ⊓ K.U b) :=
    ((hs a).bijective inf_le_left inf_le_left).surjective (sec (a := b) inf_le_right) |>.choose
  have htrans (a b : K.ι) : trans a b • sec (a := a) inf_le_left = sec (a := b) inf_le_right :=
    ((hs a).bijective inf_le_left inf_le_left).surjective (sec (a := b) inf_le_right) |>.choose_spec
  have htrans' (a b : K.ι) {W : Y.Opens} (h : W ≤ K.U a ⊓ K.U b) :
      rO h (trans a b) • sec (h.trans inf_le_left) = sec (h.trans inf_le_right) := by
    have he := congrArg (M.presheaf.map (homOfLE h).op) (htrans a b)
    simpa only [M.map_smul, restrict_sec] using he
  let c : Scheme.Modules.UnitCocycle K.U :=
    { u := trans
      refl := fun a => by
        apply ((hs a).bijective inf_le_left inf_le_left).injective
        exact (htrans a a).trans (one_smul _ _).symm
      cocycle := fun a b c => by
        let W := K.U a ⊓ K.U b ⊓ K.U c
        let hab : W ≤ K.U a ⊓ K.U b := inf_le_left
        let hbc : W ≤ K.U b ⊓ K.U c := le_inf (inf_le_left.trans inf_le_right) inf_le_right
        let hac : W ≤ K.U a ⊓ K.U c := le_inf (inf_le_left.trans inf_le_left) inf_le_right
        apply ((hs a).bijective (hab.trans inf_le_left) (hab.trans inf_le_left)).injective
        change (rO hab (trans a b) * rO hbc (trans b c)) • sec (hab.trans inf_le_left) =
          rO hac (trans a c) • sec (hac.trans inf_le_left)
        rw [mul_comm, mul_smul, htrans' a b hab, htrans' b c hbc, htrans' a c hac] }
  have heq : (c.comap i).u = g.u := by
    funext a b
    let W := K.U a ⊓ K.U b
    let V := i ⁻¹ᵁ W
    let G := Scheme.Modules.glueOfCocycle g
    have hsec {j : K.ι} (h : W ≤ K.U j) :
        φ.hom.app V (Scheme.Modules.pullbackLocalSection i (sec h)) =
          G.presheaf.map (homOfLE (show V ≤ i ⁻¹ᵁ K.U j from fun _ hx => h hx)).op
            (Scheme.Modules.glueFrame g j) := by
      let k := homOfLE (show V ≤ i ⁻¹ᵁ K.U j from fun _ hx => h hx)
      rw [show Scheme.Modules.pullbackLocalSection i (sec h) =
        ((Scheme.Modules.pullback i).obj M).presheaf.map k.op
          (Scheme.Modules.pullbackLocalSection i (s j)) from
            (Scheme.Modules.map_homOfLE_pullbackLocalSection i h (s j)).symm]
      have hn := NatTrans.naturality_apply φ.hom.mapPresheaf k.op
        (Scheme.Modules.pullbackLocalSection i (s j))
      change φ.hom.app V (((Scheme.Modules.pullback i).obj M).presheaf.map k.op
        (Scheme.Modules.pullbackLocalSection i (s j))) =
        G.presheaf.map k.op (φ.hom.app (i ⁻¹ᵁ K.U j) (Scheme.Modules.pullbackLocalSection i (s j))) at hn
      rw [hn, hr j]
    apply ((Scheme.Modules.isFrameOn_glueFrame g a).bijective inf_le_left inf_le_left).injective
    have h := congrArg (fun t : Γ(M, W) =>
      φ.hom.app V (Scheme.Modules.pullbackLocalSection i t)) (htrans a b)
    rw [Scheme.Modules.pullbackLocalSection_smul, Scheme.Modules.Hom.app_smul, hsec, hsec] at h
    exact h.trans (Scheme.Modules.map_glueFrame_eq_smul g a b)
  exact ⟨c, unitCocycle_ext heq⟩

#print axioms reduction_restrict
#print axioms AbelianDeformLineProofs.kerSections_mul_eq_zero
#print axioms liftTransitions
#print axioms inter_le_pair
#print axioms transitionOn
#print axioms transitionOn_reduce
#print axioms defectOn_mem
#print axioms unitDefect_cycle
#print axioms defectSection
#print axioms sectionProduct
#print axioms sectionProduct_apply
#print axioms section_d_apply
#print axioms defectSection_restrict
#print axioms exists_defect_cycle
#print axioms homologyπ_eq_zero_iff_boundary
#print axioms pair_le_inter
#print axioms pairSection
#print axioms pairSection_restrict
#print axioms section_d_pair
#print axioms corrected_product
#print axioms unitCocycle_ext
#print axioms exists_cocycle_of_boundary
#print axioms unitRatio
#print axioms unitRatio_mem
#print axioms unitRatio_restrict
#print axioms unitDefect_eq_ratio_sum
#print axioms AbelianDeformLineProofs.homologyπ_eq_zero_of_comap_eq
#print axioms isFrameOn_of_local_frames
#print axioms isUnit_of_reduction_isUnit
#print axioms isFrameOn_of_reduction
#print axioms lift_section_on_affine
#print axioms matching_cocycle_of_frames

theorem line_lift_obstruction_eq_zero_iff_aux
    {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (hI : i.ker * i.ker = ⊥)
    (K : Y.OrderedAffineCover) (hAff : ∀ a b, IsAffineOpen (K.U a ⊓ K.U b))
    (g : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a))
    (L : X.Modules) (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L)) :
    let C := idealCech i K
    Nonempty (LiftedTransitions i K g) ∧
      ∀ e : LiftedTransitions i K g, ∃ z : C.cycles 2, e.RepresentsDefect z ∧
        ((C.homologyπ 2).hom z = 0 ↔
          ∃ M : Y.Modules, Scheme.Modules.IsInvertible M ∧
            Nonempty ((Scheme.Modules.pullback i).obj M ≅ L)) := by
  refine ⟨⟨liftTransitions i hI K hAff g⟩, fun e => ?_⟩
  obtain ⟨z, hz⟩ := exists_defect_cycle hI e
  refine ⟨z, hz, ?_⟩
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (homologyπ_eq_zero_iff_boundary i K z).mp h
    obtain ⟨c, hc⟩ := exists_cocycle_of_boundary hI e hz x hx
    obtain ⟨φ, _⟩ := Scheme.Modules.exists_pullback_glueOfCocycle_iso i K.iSup_eq_top c
    obtain ⟨ψ⟩ := hL
    refine ⟨Scheme.Modules.glueOfCocycle c, Scheme.Modules.isInvertible_glueOfCocycle K.iSup_eq_top c,
      ⟨φ.trans ?_⟩⟩
    rw [hc]
    exact ψ
  · rintro ⟨M, hM, ⟨φ⟩⟩
    classical
    obtain ⟨ψ⟩ := hL
    let κ := φ.trans ψ.symm
    have lift (a : K.ι) : ∃ s : Γ(M, K.U a), Scheme.Modules.pullbackLocalSection i s =
        κ.inv.app (i ⁻¹ᵁ K.U a) (Scheme.Modules.glueFrame g a) :=
      lift_section_on_affine i hM (K.U a) (K.isAffineOpen a) _
    choose s hs using lift
    have hκ (a : K.ι) : κ.hom.app (i ⁻¹ᵁ K.U a) (Scheme.Modules.pullbackLocalSection i (s a)) =
        Scheme.Modules.glueFrame g a := by
      rw [hs]
      change (κ.inv.app (i ⁻¹ᵁ K.U a) ≫ κ.hom.app (i ⁻¹ᵁ K.U a))
        (Scheme.Modules.glueFrame g a) = _
      rw [← Scheme.Modules.Hom.comp_app, κ.inv_hom_id, Scheme.Modules.Hom.id_app]
      rfl
    have hf (a : K.ι) : Scheme.Modules.IsFrameOn (s a) (K.U a) := by
      apply isFrameOn_of_reduction i hI hM
      rw [hs]
      exact (Scheme.Modules.isFrameOn_glueFrame g a).map_iso κ.symm
    obtain ⟨c, hc⟩ := matching_cocycle_of_frames κ s hf hκ
    exact AbelianDeformLineProofs.homologyπ_eq_zero_of_comap_eq hI e hz c hc

#print axioms line_lift_obstruction_eq_zero_iff_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformLine
