module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredChartDefs

import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

noncomputable section

open Set HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredChart

open MarkedFullBaseChart (position)

private theorem fibre_homeomorph {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (f : B → X → X)
    (hc : Continuous fun p : B × X ↦ f p.1 p.2)
    (hb : ∀ b, Function.Bijective (f b)) :
    ∃ E : (B × X) ≃ₜ (B × X), ∀ b x, E (b, x) = (b, f b x) := by
  let F : B × X → B × X := fun p ↦ (p.1, f p.1 p.2)
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨b, x⟩ ⟨b', x'⟩ h
      have h₁ : b = b' := congrArg Prod.fst h
      subst b'
      exact Prod.ext rfl ((hb b).1 (congrArg Prod.snd h))
    · rintro ⟨b, y⟩
      obtain ⟨x, hx⟩ := (hb b).2 y
      exact ⟨(b, x), Prod.ext rfl hx⟩
  have hcl : IsClosedMap F := by
    intro S hS
    let A : Set ((B × X) × X) := {p | (p.1.1, p.2) ∈ S ∧ f p.1.1 p.2 = p.1.2}
    have hA : IsClosed A := (hS.preimage
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).inter
        (isClosed_eq (hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
          (continuous_snd.comp continuous_fst))
    have himg : F '' S = Prod.fst '' A := by
      ext p
      constructor
      · rintro ⟨⟨b, x⟩, hx, rfl⟩
        exact ⟨((b, f b x), x), ⟨hx, rfl⟩, rfl⟩
      · rintro ⟨⟨⟨b, y⟩, x⟩, ⟨hx, he⟩, rfl⟩
        exact ⟨(b, x), hx, Prod.ext rfl he⟩
    rw [himg]
    exact isClosedMap_fst_of_compactSpace _ hA
  exact ⟨(Equiv.ofBijective F hF).toHomeomorphOfContinuousClosed
    (continuous_fst.prodMk hc) hcl, fun _ _ ↦ rfl⟩

private theorem sphere_pushes_continuous {B : Type} [TopologicalSpace B] {n : ℕ}
    (c : Fin n → ℂ) (v : B → Fin n → ℂ) (hv : Continuous v)
    (R : ℝ) (hR : 0 < R) (l : List (Fin n)) :
    Continuous fun p : B × OnePoint ℂ ↦ OnePoint.map (b65x_pushList c (v p.1) R l) p.2 := by
  let M : ℝ := ∑ j, ‖c j‖
  have hM (j : Fin n) : ‖c j‖ ≤ M :=
    Finset.single_le_sum (fun k _ ↦ norm_nonneg (c k)) (Finset.mem_univ j)
  have hfar (b : B) (z : ℂ) (hz : M + R ≤ ‖z‖) :
      b65x_pushList c (v b) R l z = z := by
    apply b65x_pushList_of_far c (v b) hR l
    intro j _
    have ht := dist_triangle z (c j) 0
    simp only [dist_zero_right] at ht
    linarith [hM j]
  exact b65x_lift_continuous (fun b ↦ b65x_pushList c (v b) R l)
    ((b65x_pushList_continuous c R l).comp
      ((hv.comp continuous_fst).prodMk continuous_snd)) (M + R) hfar

theorem centredChart_isHomeomorph_aux (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j)) :
    IsHomeomorph (centredChart c hR hsep) := by
  have hparam : Continuous (fun b : CentredParameters c R ↦ b.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hpower : Continuous (fun b : CentredParameters c R ↦ fun k : Fin 17 ↦
      ((markedRootPlumbingRadius : ℂ) * b.val.val k) ^ markedRootPlumbingExponent k) :=
    continuous_pi fun k ↦ (continuous_const.mul ((continuous_apply k).comp hparam)).pow _
  have hdisplacement : Continuous (fun b : CentredParameters c R ↦
      fun j ↦ position b.val j - position c j) :=
    continuous_pi fun j ↦ ((MarkedPlumbingAtlasDefs.plumbingPosition_continuous
      j.val (MarkedPlumbingAtlasDefs.plumbingChain j)).comp hpower).sub continuous_const
  have hc : Continuous (fun p : CentredParameters c R × OnePoint ℂ ↦
      centredSphereMove c p.1 p.2) := by
    unfold centredSphereMove b65x_round
    exact sphere_pushes_continuous (B := CentredParameters c R) (n := 20)
      (position c) (fun b j ↦ position b.val j - position c j) hdisplacement R hR
      (List.finRange 20)
  have hb (b : CentredParameters c R) : Function.Bijective (centredSphereMove c b) :=
    b65x_map_bijective (b65x_pushList_bijective (position c)
      (fun j ↦ position b.val j - position c j) hR b.property (List.finRange 20))
  obtain ⟨E, hE⟩ := fibre_homeomorph (B := CentredParameters c R) (X := OnePoint ℂ)
    (centredSphereMove c (R := R)) hc hb
  have hbranch (b : CentredParameters c R) (j : Fin 20) :
      centredSphereMove c b (position c j : OnePoint ℂ) = (position b.val j : OnePoint ℂ) := by
    have htrack := b65x_round_centre (position c)
      (fun k ↦ position b.val k - position c k) hR b.property hsep j
    rw [add_sub_cancel] at htrack
    exact congrArg OnePoint.some htrack
  let lift (p : CentredConfiguration c R) : CentredParameters c R × OnePoint ℂ :=
    (⟨p.val.val.1, p.property⟩, p.val.val.2)
  have hlift : Continuous lift :=
    (((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val)
  have hpre (p : CentredConfiguration c R) :
      E (E.symm (lift p)) = lift p := E.apply_symm_apply _
  have hcoords (p : CentredConfiguration c R) :
      (E.symm (lift p)).1 = (lift p).1 ∧
        centredSphereMove c (E.symm (lift p)).1 (E.symm (lift p)).2 = (lift p).2 :=
    Prod.mk.inj ((hE _ _).symm.trans (hpre p))
  let chart : (CentredParameters c R × CentreComplement c) ≃ₜ CentredConfiguration c R :=
    { toFun := centredChart c hR hsep
      invFun := fun p ↦ ((E.symm (lift p)).1, ⟨(E.symm (lift p)).2, by
        rintro ⟨j, hj⟩
        have he := (hbranch (E.symm (lift p)).1 j).symm.trans
          (congrArg (centredSphereMove c (E.symm (lift p)).1) hj)
        rw [(hcoords p).2, (hcoords p).1] at he
        exact p.val.property ⟨j, he⟩⟩)
      left_inv := by
        intro p
        have he : E.symm (lift (centredChart c hR hsep p)) = (p.1, p.2.val) := by
          change E.symm (p.1, centredSphereMove c p.1 p.2.val) = _
          rw [← hE, E.symm_apply_apply]
        have hfst := congrArg (fun q : CentredParameters c R × OnePoint ℂ ↦ q.1) he
        have hsnd := congrArg (fun q : CentredParameters c R × OnePoint ℂ ↦ q.2) he
        exact Prod.ext hfst (Subtype.ext hsnd)
      right_inv := by
        intro p
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext (congrArg Subtype.val (hcoords p).1) (hcoords p).2
      continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk
        (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).subtype_mk
          _ |>.subtype_mk _
      continuous_invFun := by
        have hi := E.symm.continuous.comp hlift
        exact (continuous_fst.comp hi).prodMk ((continuous_snd.comp hi).subtype_mk _) }
  exact chart.isHomeomorph

#print axioms centredChart_isHomeomorph_aux

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseCentredChart
