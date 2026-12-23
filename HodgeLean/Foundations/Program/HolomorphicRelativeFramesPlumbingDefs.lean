module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HolomorphicRelativeFramesDefs
public import HodgeLean.Foundations.Program.RelativeFrameOperatorDefs

@[expose] public section

/-! # Plumbing data over a holomorphic family atlas: definitions
The family plumbing datum `rf5_FamilyPlumbing` of the G32 polydisc (`RelativeFrameChartsDefs`),
stated over a `HolomorphicFamilyAtlas`: one reference curve `C₀` with outer data `D`, moving
disc values `ε` analytic in the base coordinate, a plumbing datum `rf4_Plumbing` of every fibre
over `U`, and outer and disc coordinates of the fibres that are restrictions of analytic
functions on the total space. The closure of this file has no `Papers` module.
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

/-- **A family plumbing datum over `U`** of a holomorphic family atlas: the fibres over `U` are
plumbings of one reference curve `C₀` (outer data `D`) at moving disc values `ε (β b)`, analytic in
the base coordinate; the outer charts and the disc coordinates of every fibre over `U` are
restrictions of functions `outerTot i`, `wTot x` on the total space that are analytic in every chart
of the atlas, on open sets `outerSrc i`, `wSrc x` that cut out their sources on each fibre. This is
`rf5_FamilyPlumbing` (fields `ε`, `ε_analytic`, `S`, `outer_analytic` with `h_eq`, `wTot`, `wSrc`,
`wSrc_open`, `w_analytic`, `w_source`, `w_eq`) with the product total of the G32 polydisc replaced
by the total space of the atlas. Source: `rf5_FamilyPlumbing` (`RelativeFrameChartsDefs.lean`);
Kodaira, *Complex Manifolds and Deformation of Complex Structures*, §2.1 (local coordinates `(t, z)`
adapted to a family). -/
structure AtlasFamilyPlumbing (A : HolomorphicFamilyAtlas E β π C e) (U : Set B)
    {C₀ : Type} [TopologicalSpace C₀] [ChartedSpace ℂ C₀] [IsManifold 𝓘(ℂ, ℂ) ω C₀]
    {O : Set C₀} (D : rf4_OuterData C₀ O) where
  /-- The moving disc values, as a function of the base coordinate. -/
  ε : E → Fin D.m → ℂ
  ε_analytic : AnalyticOnNhd ℂ ε (β '' U)
  /-- The plumbing datum of each fibre over `U`. -/
  S : ∀ b : U, rf4_Plumbing D (ε (β b)) (C b)
  /-- The outer charts, as functions on the total space. -/
  outerTot : Fin D.P.n → X → ℂ
  outerSrc : Fin D.P.n → Set X
  outerSrc_open : ∀ i, IsOpen (outerSrc i)
  outer_analytic : ∀ i, ∀ φ ∈ A.chart.atlas,
    AnalyticOn ℂ (outerTot i ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' outerSrc i)
  outer_source : ∀ (b : U) (i : Fin D.P.n) (y : C b),
    (S b).h.symm y ∈ (D.P.chart i).source ↔ (e b y).val ∈ outerSrc i
  outer_eq : ∀ (b : U) (i : Fin D.P.n) (y : C b), (S b).h.symm y ∈ (D.P.chart i).source →
    D.P.chart i ((S b).h.symm y) = outerTot i (e b y).val
  /-- The disc coordinates, as functions on the total space. -/
  wTot : Fin D.m → X → ℂ
  wSrc : Fin D.m → Set X
  wSrc_open : ∀ x, IsOpen (wSrc x)
  w_analytic : ∀ x, ∀ φ ∈ A.chart.atlas,
    AnalyticOn ℂ (wTot x ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' wSrc x)
  w_source : ∀ (b : U) (x : Fin D.m) (y : C b), y ∈ ((S b).w x).source ↔ (e b y).val ∈ wSrc x
  w_eq : ∀ (b : U) (x : Fin D.m) (y : C b), y ∈ ((S b).w x).source →
    (S b).w x y = wTot x (e b y).val

/-- Any two fibres over `U` of a family plumbing datum are homeomorphic, through the reference
curve: `C b ≃ₜ C₀ ≃ₜ C b'`. So the datum is a real constraint: it forces constant topology over
`U`.
Source: `rf4_Plumbing.h`; Mathlib `Homeomorph.trans`. -/
def AtlasFamilyPlumbing.fibreHomeomorph {A : HolomorphicFamilyAtlas E β π C e} {U : Set B}
    {C₀ : Type} [TopologicalSpace C₀] [ChartedSpace ℂ C₀] [IsManifold 𝓘(ℂ, ℂ) ω C₀]
    {O : Set C₀} {D : rf4_OuterData C₀ O} (F : AtlasFamilyPlumbing A U D) (b b' : U) :
    C b ≃ₜ C b' :=
  (F.S b).h.symm.trans (F.S b').h

example {A : HolomorphicFamilyAtlas E β π C e} {U : Set B}
    {C₀ : Type} [TopologicalSpace C₀] [ChartedSpace ℂ C₀] [IsManifold 𝓘(ℂ, ℂ) ω C₀]
    {O : Set C₀} {D : rf4_OuterData C₀ O} (F : AtlasFamilyPlumbing A U D) (b : U) (y : C b) :
    F.fibreHomeomorph b b y = y := by
  simp only [AtlasFamilyPlumbing.fibreHomeomorph, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply]

end HodgeLean.Foundations.Program.HolomorphicRelativeFrames
