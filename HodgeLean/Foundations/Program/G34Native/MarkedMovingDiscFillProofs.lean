module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedMovingDiscFillDefs

public import HodgeLean.Foundations.Library.Hurwitz.CoveringLiftCriterion
import Mathlib.Analysis.Complex.CoveringMap

/-! Auxiliary targets for the moving disc fill. -/

@[expose] public section

noncomputable section

open Set HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedMovingDiscFill

open MarkedFullBaseChart (position)
open MarkedFullBaseCentredChart

private theorem covering_prod_id {P E X : Type*}
    [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} (hf : IsCoveringMap f) :
    IsCoveringMap (Prod.map (id : P → P) f) := by
  intro x
  obtain ⟨hI, U, hx, hU, hpre, H, hH⟩ := hf x.2
  let source := Homeomorph.Set.prod (Set.univ : Set P) (f ⁻¹' U)
  let target := Homeomorph.Set.prod (Set.univ : Set P) U
  have heq : (Prod.map (id : P → P) f) ⁻¹' (Set.univ ×ˢ U) =
      Set.univ ×ˢ (f ⁻¹' U) := rfl
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨hI, Set.univ ×ˢ U, ⟨Set.mem_univ _, hx⟩, isOpen_univ.prod hU, ?_, ?_, ?_⟩
  · rw [heq]
    exact isOpen_univ.prod hpre
  · exact (Homeomorph.setCongr heq).trans (source.trans
      (((Homeomorph.refl _).prodCongr H).trans
        ((Homeomorph.prodAssoc _ _ _).symm.trans (target.symm.prodCongr (Homeomorph.refl _)))))
  · intro z
    exact Prod.ext rfl (hH (source (Homeomorph.setCongr heq z)).2)

private theorem mapOfEq_round_trip
    {E F X : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
    (p : C(E, X)) (q : C(F, X)) {e : E} {f : F} (h : q f = p e)
    (a : FundamentalGroup E e) (b : FundamentalGroup F f)
    (hab : FundamentalGroup.map p e a = FundamentalGroup.mapOfEq q h b) :
    FundamentalGroup.mapOfEq p h.symm a = FundamentalGroup.map q f b := by
  rw [FundamentalGroup.mapOfEq_apply] at hab ⊢
  have hpath : (FundamentalGroup.map p e a).toPath =
      (Path.Homotopic.Quotient.map b.toPath q).cast h.symm h.symm :=
    congrArg FundamentalGroup.toPath hab
  change FundamentalGroup.fromPath ((FundamentalGroup.map p e a).toPath.cast h h) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.map b.toPath q)
  rw [hpath, Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]

theorem punctured_disc_power_isCoveringMap_aux
    (P : Type*) [TopologicalSpace P] {k : ℕ} (hk : 0 < k) :
    IsCoveringMap (PowerDisc.puncturedProjection P hk) :=
  by
    let U : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < 1}
    let power : ℂ → ℂ := fun z ↦ z ^ k
    have hpre : U = power ⁻¹' U := by
      ext z
      change (z ≠ 0 ∧ ‖z‖ < 1) ↔ (z ^ k ≠ 0 ∧ ‖z ^ k‖ < 1)
      rw [norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg z) hk.ne']
      refine and_congr_left' ⟨pow_ne_zero k, ?_⟩
      intro hz he
      apply hz
      rw [he, zero_pow hk.ne']
    have hU : U ⊆ ({(0 : ℂ)} : Set ℂ)ᶜ := fun _ hz ↦ hz.1
    have hpower := ((isCoveringMapOn_npow (𝕜 := ℂ) k
      (Nat.cast_ne_zero.mpr hk.ne')).mono hU).isCoveringMap_restrictPreimage
    let restrict : PowerDisc.Punctured → PowerDisc.Punctured :=
      U.restrictPreimage power ∘ Homeomorph.setCongr hpre
    have hrestrict : IsCoveringMap restrict := hpower.comp_homeomorph (Homeomorph.setCongr hpre)
    exact covering_prod_id (P := P) hrestrict

theorem moving_disc_sheet_comparison_aux
    (c : boundary_punctured 17) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (x : DiscSheets c hR hsep b j)
    [LocallyPathConnectedSpace (pathComponent x)]
    [PathConnectedSpace (pathComponent b × PowerDisc.Punctured)]
    [LocallyPathConnectedSpace (pathComponent b × PowerDisc.Punctured)]
    (hcover : IsCoveringMap (discSheetProjection x))
    (hloops : (FundamentalGroup.mapOfEq (discSheetProjection x) (discModelPoint_projects x)).range =
      (FundamentalGroup.map (PowerDisc.puncturedProjection _ (k := 2) (by decide)) (discModelPoint x)).range) :
    ∃ e : (pathComponent b × PowerDisc.Punctured) ≃ₜ pathComponent x,
      e (discModelPoint x) = ⟨x, Joined.refl x⟩ ∧
      ∀ w, discSheetProjection x (e w) = PowerDisc.puncturedProjection _ (k := 2) (by decide) w :=
  by
    let p := PowerDisc.puncturedProjection (pathComponent b) (k := 2) (by decide)
    let q := discSheetProjection x
    let e₀ := discModelPoint x
    let f₀ : pathComponent x := ⟨x, Joined.refl x⟩
    have he : q f₀ = p e₀ := discModelPoint_projects x
    letI : PathConnectedSpace (pathComponent x) :=
      isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
    have hf : (FundamentalGroup.map p e₀).range ≤ (FundamentalGroup.mapOfEq q he).range :=
      hloops.ge
    have hg : (FundamentalGroup.map q f₀).range ≤
        (FundamentalGroup.mapOfEq p he.symm).range := by
      rintro _ ⟨loop, rfl⟩
      have hmem : FundamentalGroup.mapOfEq q he loop ∈ (FundamentalGroup.map p e₀).range :=
        hloops.le ⟨loop, rfl⟩
      obtain ⟨lift, hlift⟩ := hmem
      exact ⟨lift, mapOfEq_round_trip p q he lift loop hlift⟩
    obtain ⟨e, hbased, hproj, _⟩ := covering_conjugacy_of_range_le p q
      (punctured_disc_power_isCoveringMap_aux _ (by decide : 0 < 2)) hcover
      (Homeomorph.refl _) e₀ f₀ he hf hg
    exact ⟨e, hbased, hproj⟩

end HodgeLean.Foundations.Program.G34Native.MarkedMovingDiscFill
