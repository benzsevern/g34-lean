module

public import HodgeLean.Adapters.NormalConeB4Defs
public import HodgeLean.Adapters.NormalConeB2
public import Mathlib.AlgebraicGeometry.FunctionField

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

theorem a3b4b_relSeries_last_eq_head {α : Type*} [Preorder α] (p : LTSeries α)
    (h : p.length = 0) : p.last = p.head := by
  change p (Fin.last p.length) = p 0
  congr 1
  exact Fin.ext (by simp [h])

theorem a3b4b_lt_iff {X : Scheme.{u}} {a b : X} : a < b ↔ b ⤳ a ∧ a ≠ b := by
  rw [lt_iff_le_not_ge, Scheme.le_iff_specializes, Scheme.le_iff_specializes]
  refine and_congr_right fun hba => ⟨fun h hab => h (hab ▸ specializes_rfl), fun h hab => h ?_⟩
  exact (hab.antisymm hba).eq

theorem a3b4b_coheight_lift {X Y Z : Scheme.{u}} (F : X ⟶ Y) (hF : GeneralizingMap F)
    (m : X ⟶ Z) (hm : Topology.IsEmbedding m) :
    ∀ (n : ℕ) (x : X) (p : LTSeries Y), p.head = F x → p.length = n →
      ∃ x', F x' = p.last ∧ (n : ℕ∞) + Order.coheight (m x') ≤ Order.coheight (m x) := by
  intro n
  induction n with
  | zero =>
    intro x p hp hn
    exact ⟨x, by rw [a3b4b_relSeries_last_eq_head p hn, hp], by simp⟩
  | succ n ih =>
    intro x p hp hn
    have hlen : p.length ≠ 0 := by omega
    have hstep : p.head < p 1 := p.strictMono (Fin.lt_def.2 (by
      simp [Nat.mod_eq_of_lt (show 1 < p.length + 1 by omega)]))
    rw [hp, a3b4b_lt_iff] at hstep
    obtain ⟨hsp, hne⟩ := hstep
    obtain ⟨x₁, hx₁, hFx₁⟩ := hF hsp
    have hxx₁ : m x < m x₁ := by
      rw [a3b4b_lt_iff]
      refine ⟨hx₁.map m.continuous, fun h => hne ?_⟩
      rw [← hFx₁, hm.injective h]
    obtain ⟨x', hx', hc⟩ := ih x₁ (p.tail hlen) (by rw [RelSeries.head_tail, hFx₁])
      (by simp [hn])
    refine ⟨x', by rw [hx', RelSeries.last_tail], ?_⟩
    calc ((n + 1 : ℕ) : ℕ∞) + Order.coheight (m x') =
        ((n : ℕ∞) + Order.coheight (m x')) + 1 := by push_cast; ring
      _ ≤ Order.coheight (m x₁) + 1 := by gcongr
      _ ≤ Order.coheight (m x) := Order.coheight_add_one_le hxx₁

theorem a3b4b_range_primeIdeal {Y : Scheme.{u}} (u : Y) :
    Set.range (ccm3_primeIdeal Y u).subschemeι = closure {u} := by
  rw [Scheme.IdealSheafData.range_subschemeι, ccm3_primeIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

theorem a3b4b_coheight_product {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k)) (u v : Y) (cV cW : ℕ)
    (hcV : Order.coheight u = cV) (hcW : Order.coheight v = cW) (P : (pullback p p : Scheme.{u}))
    (h₁ : pullback.fst p p P ∈ closure {u}) (h₂ : pullback.snd p p P ∈ closure {v}) :
    ((cV + cW : ℕ) : ℕ∞) ≤ Order.coheight P := by
  set ιV := (ccm3_primeIdeal Y u).subschemeι

  let mT := pullback.fst (pullback.fst p p) ιV
  have hF : GeneralizingMap (mT ≫ pullback.snd p p) := by
    have : mT ≫ pullback.snd p p = (pullbackSymmetry _ _).hom ≫
        (pullbackRightPullbackFstIso p p ιV).hom ≫ pullback.snd (ιV ≫ p) p := by
      rw [pullbackRightPullbackFstIso_hom_snd, pullbackSymmetry_hom_comp_snd_assoc]
    rw [this]
    exact Flat.generalizingMap _
  obtain ⟨a, ha⟩ : pullback.fst p p P ∈ Set.range ιV := by
    rw [a3b4b_range_primeIdeal]
    exact h₁
  obtain ⟨P', hP', -⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.fst p p)
    (g := ιV) P a ha.symm

  have hv : (cW : ℕ∞) ≤ Order.coheight (pullback.snd p p P) := by
    rw [← hcW]
    exact Order.coheight_anti (Scheme.le_iff_specializes.2 (specializes_iff_mem_closure.2 h₂))
  obtain ⟨s, hs, hsl⟩ := Order.exists_series_of_le_coheight _ hv
  obtain ⟨Q, hQ, hcQ⟩ := a3b4b_coheight_lift (mT ≫ pullback.snd p p) hF mT
    (pullback.fst (pullback.fst p p) ιV).isClosedEmbedding.isEmbedding cW P' s
    (by rw [hs, Scheme.Hom.comp_apply, hP']) hsl
  rw [hP'] at hcQ

  have hQu : pullback.fst p p (mT Q) ∈ closure {u} := by
    rw [← a3b4b_range_primeIdeal]
    exact ⟨pullback.snd (pullback.fst p p) ιV Q, by rw [← Scheme.Hom.comp_apply, ←
        pullback.condition,
      Scheme.Hom.comp_apply]⟩
  have hu : (cV : ℕ∞) ≤ Order.coheight (pullback.fst p p (mT Q)) := by
    rw [← hcV]
    exact Order.coheight_anti (Scheme.le_iff_specializes.2 (specializes_iff_mem_closure.2 hQu))
  obtain ⟨s', hs', hsl'⟩ := Order.exists_series_of_le_coheight _ hu
  obtain ⟨Q', -, hcQ'⟩ := a3b4b_coheight_lift (pullback.fst p p) (Flat.generalizingMap _)
    (𝟙 _) Topology.IsEmbedding.id cV (mT Q) s' hs' hsl'
  calc ((cV + cW : ℕ) : ℕ∞) = (cW : ℕ∞) + cV := by push_cast; ring
    _ ≤ (cW : ℕ∞) + Order.coheight (mT Q) := by
        gcongr
        exact le_trans le_self_add hcQ'
    _ ≤ Order.coheight P := hcQ

theorem a3b4b_mem_product_support {k : Type u} [Field k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (u v : Y) (P : (pullback p p : Scheme.{u})) :
    P ∈ (a3b3_productIdeal p u v).support ↔
      pullback.fst p p P ∈ closure {u} ∧ pullback.snd p p P ∈ closure {v} := by
  simp only [a3b3_productIdeal, Scheme.IdealSheafData.support_sup,
    Scheme.IdealSheafData.support_comap]
  change pullback.fst p p P ∈ ((ccm3_primeIdeal Y u).support : Set Y) ∧
    pullback.snd p p P ∈ ((ccm3_primeIdeal Y v).support : Set Y) ↔ _
  rw [ccm3_primeIdeal, ccm3_primeIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

instance a3b4b_punctured_isOpenImmersion (k : Type u) [Field k] :
    IsOpenImmersion (a3b2_punctured k) := by
  have : CommRingCat.ofHom (Polynomial.toLaurent : Polynomial k →+* LaurentPolynomial k) =
      CommRingCat.ofHom (algebraMap (Polynomial k) (LaurentPolynomial k)) := by
    congr 1
  rw [a3b2_punctured, this]
  exact IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial k)

theorem a3b4b_genericPoint_mem_punctured (k : Type u) [Field k] :
    genericPoint (a3b2_line k) ∈ Set.range (a3b2_punctured k) := by
  refine ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (LaurentPolynomial k)), ?_⟩
  rw [genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  change Ideal.comap Polynomial.toLaurent ⊥ = ⊥
  rw [← RingHom.ker_eq_comap_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).1 Polynomial.toLaurent_injective

theorem a3b4b_family_coheight {k : Type u} [Field k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)}
    (D : A3b2Deformation k (pullback p p : Scheme.{u}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    (u v : Y)
    (DV : A3b2Deformation k (a3b3_productIdeal p u v).subscheme
      ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι))
    (f : DV.M ⟶ D.M) (hX : f ≫ D.toX = DV.toX ≫ (a3b3_productIdeal p u v).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine) (cV cW : ℕ)
    (hcV : Order.coheight u = cV) (hcW : Order.coheight v = cW) (ξ : D.M)
    (hξ : ξ ∈ Set.range f) : ((cV + cW : ℕ) : ℕ∞) ≤ Order.coheight ξ := by
  obtain ⟨m₀, rfl⟩ := hξ
  have := a3b2_flat DV
  obtain ⟨m₁, hm₁, hm₁L⟩ := Flat.generalizingMap DV.toLine
    ((genericPoint_spec (a3b2_line k)).specializes (Set.mem_univ (DV.toLine m₀)))
  have h01 : Order.coheight (f m₁) ≤ Order.coheight (f m₀) :=
    Order.coheight_anti (Scheme.le_iff_specializes.2 (hm₁.map f.continuous))
  refine le_trans ?_ h01
  obtain ⟨ℓ, hℓ⟩ := a3b4b_genericPoint_mem_punctured k
  obtain ⟨ξ', hξ', -⟩ := Scheme.Pullback.exists_preimage_pullback (f := D.toLine)
    (g := a3b2_punctured k) (f m₁) ℓ (by rw [← Scheme.Hom.comp_apply, hL, hm₁L, hℓ])
  have hP := (a3b4b_mem_product_support (p := p) u v (D.toX (f m₁))).1 (by
    rw [← Scheme.Hom.comp_apply, hX, Scheme.Hom.comp_apply]
    exact (Set.ext_iff.1 (Scheme.IdealSheafData.range_subschemeι
      (a3b3_productIdeal p u v)) _).1 ⟨_, rfl⟩)
  have hc := a3b4b_coheight_product p u v cV cW hcV hcW _ hP.1 hP.2
  obtain ⟨s, hs, hsl⟩ := Order.exists_series_of_le_coheight _ hc
  have := a3b2_punctured_isIso D
  have hF : GeneralizingMap (pullback.fst D.toLine (a3b2_punctured k) ≫ D.toX) := by
    have : pullback.fst D.toLine (a3b2_punctured k) ≫ D.toX = a3b2_puncturedComparison D ≫
        pullback.fst (pullback.fst p p ≫ p) (a3b2_puncturedToBase k) :=
      (pullback.lift_fst _ _ _).symm
    rw [this]
    exact Flat.generalizingMap _
  obtain ⟨ξ'', -, hc'⟩ := a3b4b_coheight_lift _ hF (pullback.fst D.toLine (a3b2_punctured k))
    (pullback.fst D.toLine (a3b2_punctured k)).isOpenEmbedding.isEmbedding _ ξ' s
    (by rw [hs, Scheme.Hom.comp_apply, hξ']) hsl
  rw [hξ'] at hc'
  exact le_trans le_self_add hc'

end HodgeLean.Adapters
