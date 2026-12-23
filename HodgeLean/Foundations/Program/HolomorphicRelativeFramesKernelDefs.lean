module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HolomorphicRelativeFramesPlumbingDefs

@[expose] public section

/-! # Glued forms of a family plumbing datum: definitions
The family of glued forms `b ↦ rf4_glue (F.S b) (k (β b))` of a family plumbing datum
`F : AtlasFamilyPlumbing A U D` and a family `k` of source data indexed by the base coordinate:
the `HolomorphicFamilyAtlas` form of `rf5_relGlue` (`RelativeFrameChartsDefs`). The closure of this
file has no `Papers` module.
-/

noncomputable section

open scoped Manifold ContDiff
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily

namespace HodgeLean.Foundations.Program.HolomorphicRelativeFrames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}}

open Classical in
/-- **The glued forms of a family plumbing datum.** For a family `k : E → rf4_Src D` of source data
indexed by the base coordinate and an open set `Ω` of base coordinates, the glued function
`rf4_glue (F.S b) (k (β b))` on the tangent bundle of `C b` at every `b ∈ U` with `β b ∈ Ω`, and
zero at the other points of the base. This is `rf5_relGlue` (`RelativeFrameChartsDefs.lean`) with
the G32 polydisc parameter replaced by the base coordinate of the atlas. Source: `rf5_relGlue`; each
kernel element glues to a form on the fibre; Forster, *Lectures on Riemann Surfaces*, §9. -/
def atlasRelGlue {A : HolomorphicFamilyAtlas E β π C e} {U : Set B}
    {C₀ : Type} [TopologicalSpace C₀] [ChartedSpace ℂ C₀] [IsManifold 𝓘(ℂ, ℂ) ω C₀]
    {O : Set C₀} {D : rf4_OuterData C₀ O} (F : AtlasFamilyPlumbing A U D) (Ω : Set E)
    (k : E → rf4_Src D) : (b : B) → TangentBundle 𝓘(ℂ, ℂ) (C b) → ℂ :=
  fun b ↦ if h : b ∈ U ∧ β b ∈ Ω then rf4_glue (F.S ⟨b, h.1⟩) (k (β b)) else 0

/-- At a point of `U` whose base coordinate lies in `Ω`, the glued family is the glued form of
the fibre.
Source: `atlasRelGlue`; Mathlib `dif_pos`. -/
theorem atlasRelGlue_of_mem {A : HolomorphicFamilyAtlas E β π C e} {U : Set B}
    {C₀ : Type} [TopologicalSpace C₀] [ChartedSpace ℂ C₀] [IsManifold 𝓘(ℂ, ℂ) ω C₀]
    {O : Set C₀} {D : rf4_OuterData C₀ O} (F : AtlasFamilyPlumbing A U D) {Ω : Set E}
    (k : E → rf4_Src D) {b : B} (hb : b ∈ U) (hbΩ : β b ∈ Ω) :
    atlasRelGlue F Ω k b = rf4_glue (F.S ⟨b, hb⟩) (k (β b)) :=
  dif_pos ⟨hb, hbΩ⟩

/-- Off `U`, or where the base coordinate leaves `Ω`, the glued family is zero.
Source: `atlasRelGlue`; Mathlib `dif_neg`. -/
theorem atlasRelGlue_of_not_mem {A : HolomorphicFamilyAtlas E β π C e} {U : Set B}
    {C₀ : Type} [TopologicalSpace C₀] [ChartedSpace ℂ C₀] [IsManifold 𝓘(ℂ, ℂ) ω C₀]
    {O : Set C₀} {D : rf4_OuterData C₀ O} (F : AtlasFamilyPlumbing A U D) {Ω : Set E}
    (k : E → rf4_Src D) {b : B} (hb : ¬ (b ∈ U ∧ β b ∈ Ω)) : atlasRelGlue F Ω k b = 0 :=
  dif_neg hb

/-- The zero family of source data glues to the zero family of functions. -/
example {A : HolomorphicFamilyAtlas E β π C e} {U : Set B}
    {C₀ : Type} [TopologicalSpace C₀] [ChartedSpace ℂ C₀] [IsManifold 𝓘(ℂ, ℂ) ω C₀]
    {O : Set C₀} {D : rf4_OuterData C₀ O} (F : AtlasFamilyPlumbing A U D) (Ω : Set E) (b : B) :
    atlasRelGlue F Ω (fun _ ↦ 0) b = 0 := by
  by_cases h : b ∈ U ∧ β b ∈ Ω
  · rw [atlasRelGlue_of_mem F _ h.1 h.2]
    funext q
    simp only [rf4_glue, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
    split_ifs <;>
      first
      | exact mul_eq_zero_of_left (by simp [rf4_extendBdd, rf4_sectorCoeff]) _
      | rfl
  · exact atlasRelGlue_of_not_mem F _ h

end HodgeLean.Foundations.Program.HolomorphicRelativeFrames
