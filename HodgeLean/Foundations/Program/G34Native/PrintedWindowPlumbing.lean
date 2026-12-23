module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.PrintedWindowHurwitzFamily
public import HodgeLean.Foundations.Program.G34Native.PrintedWindowRelativeFramesBasic
public import HodgeLean.Foundations.Program.HurwitzFamilyPlumbing

/-! Implication from `HasPrintedWindowHurwitzFamilies` to a family plumbing datum
`AtlasFamilyPlumbing` near every `c`, through `HurwitzFamilyAtlas.exists_atlasFamilyPlumbing`: the
reference curve is `C_c = centreCover c`, the discs sit over the twenty branch values
`positionPoly c j`, and the moving disc values are
`ε u k = positionPoly u (idx k) − positionPoly c (idx k)`. This is the plumbing input `F` of
`relForm_extension_of_plumbing` on G34. Not claimed: unit i.1 itself. -/

public section

noncomputable section

open scoped Manifold ContDiff Topology
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
open HodgeLean.Foundations.Program.HurwitzFamilyAtlas
open HodgeLean.Foundations.Program.HolomorphicRelativeFrames
open HodgeLean.Foundations.Program.HurwitzFamilyPlumbing
open HodgeLean.Foundations.Program.G34Native.PrintedWindowHurwitzFamily
open HodgeLean.Foundations.Program.G34Native.PrintedWindowRelativeFrames

namespace HodgeLean.Foundations.Program.G34Native.PrintedWindowPlumbing

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily
  printedCommonWindow)
open MarkedFullBaseGlobalSheet (centreCover)
open PrintedWindowHolomorphicFamily (windowTotal windowProjection windowFibre)

attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold

/-- **The G34 branch values move.** The seventeenth branch position is `17` at the all-ones
scale and `plumbingCenter 1 = 17/2` at the zero scale (its chain `[1, 12]` starts with the scale
of interval `1`, whose exponent is positive). So no family over a neighbourhood of the scales has
constant branch values, and the moving disc values of `printed_window_plumbing` are not all zero.
Source: `positionPoly`, `MarkedPlumbingAtlasDefs.plumbingPosition_one`,
`MarkedPlumbingAtlasDefs.plumbingChain`, `MarkedPlumbingAtlasDefs.plumbingCenter`. -/
theorem positionPoly_zero_ne_one : positionPoly 0 17 ≠ positionPoly 1 17 := by
  have hexp : markedRootPlumbingExponent 1 ≠ 0 := by decide
  have h1 : positionPoly 1 17 = ((17 : Fin 20).val : ℂ) := by
    have h : (fun k : Fin 17 ↦ ((markedRootPlumbingRadius : ℂ) * (1 : Fin 17 → ℂ) k) ^
        markedRootPlumbingExponent k) = 1 := by
      funext k
      simp [markedRootPlumbingRadius]
    unfold positionPoly
    rw [h]
    exact MarkedPlumbingAtlasDefs.plumbingPosition_one _ _
  have h0 : positionPoly 0 17 = MarkedPlumbingAtlasDefs.plumbingCenter 1 := by
    unfold positionPoly
    have hc : MarkedPlumbingAtlasDefs.plumbingChain (17 : Fin 20) = [1, 12] := rfl
    rw [hc]
    simp only [MarkedPlumbingAtlasDefs.plumbingPosition, Pi.zero_apply, mul_zero,
      zero_pow hexp, zero_mul, add_zero]
  have h17 : (17 : Fin 20).val = 17 := rfl
  rw [h0, h1, h17]
  norm_num [MarkedPlumbingAtlasDefs.plumbingCenter, MarkedPlumbingAtlasDefs.plumbingLeft,
    MarkedPlumbingAtlasDefs.plumbingRight]

/-- On G34 the trivial witness `ε = 0` is excluded on every neighbourhood of every scale in the
base: every open `V ∋ c` holds a scale `u` that moves the seventeenth branch value. Otherwise
`u ↦ positionPoly u 17` would be constant near `c`, hence constant on the connected `ℂ ^ 17` by the
identity theorem (it is a polynomial, `positionPoly_analyticOnNhd`), against
`positionPoly_zero_ne_one`.
Source: `positionPoly_analyticOnNhd`, `positionPoly_zero_ne_one`; Mathlib
`AnalyticOnNhd.eq_of_eventuallyEq`. -/
theorem exists_positionPoly_ne (c : boundary_punctured 17) (V : Set (Fin 17 → ℂ))
    (hV : IsOpen V) (hc : c.val ∈ V) :
    ∃ u ∈ V, positionPoly u 17 ≠ positionPoly c.val 17 := by
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  have hg : AnalyticOnNhd ℂ (fun u ↦ positionPoly u 17) Set.univ := fun u hu ↦
    analyticAt_pi_iff.1 (positionPoly_analyticOnNhd u hu) 17
  have heq : (fun u ↦ positionPoly u 17) = fun _ ↦ positionPoly c.val 17 :=
    hg.eq_of_eventuallyEq analyticOnNhd_const (Filter.eventually_of_mem (hV.mem_nhds hc) hcon)
  exact positionPoly_zero_ne_one ((congrFun heq 0).trans (congrFun heq 1).symm)

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)

local notation "F" => printedCommonWindowFamily hcover hmono

/-- **The G34 plumbing datum from unit i.1.** Given `HasPrintedWindowHurwitzFamilies`, every `c`
has an open simply connected window `U ⊆ W c` with a Hurwitz family atlas `A` on its total, a
radius `ρ > 0`, outer data `D` of `C_c` over its outer region of radius `ρ` whose disc centres are
branch values `positionPoly c (idx k)`, with every branch value of `C_c` that some point of `C_c`
lies over among them, an open `V ∋ c` of the window and a family plumbing datum of `A` over `V`
with moving disc values `positionPoly u (idx k) − positionPoly c (idx k)`.
Source: `HurwitzFamilyAtlas.exists_atlasFamilyPlumbing`, `window_coordinate_isOpenEmbedding`,
`windowProjection_isProperMap`; weil-qsqrt3 v1.5, §8.1, proof of Lemma 8.1, TeX l. 472 (a tame
cover is `z ↦ z^e` near a branch point; checked against source) and §6, proof of Theorem 6.2,
TeX l. 369 (over a small polydisc the covers form an analytic family; checked against source). -/
theorem printed_window_plumbing (h : HasPrintedWindowHurwitzFamilies hcover hmono)
    (c : boundary_punctured 17) :
    ∃ U : Set (boundary_punctured 17), IsOpen U ∧ IsSimplyConnected U ∧ ∃ hc : c ∈ U,
      U ⊆ printedCommonWindow c ∧
      ∃ A : HurwitzFamilyAtlas (Fin 17 → ℂ) (fun b : U ↦ b.val.val)
          (windowProjection hcover hmono U) (fun b : U ↦ (centreCover b.val).C)
          (windowFibre hcover hmono U) 20 (fun b : U ↦ (centreCover b.val).map)
          (fun y : windowTotal hcover hmono U ↦ (F).sphere y.val) positionPoly,
        ∃ (ρ : ℝ) (D : rf4_OuterData (centreCover c).C
            (outerRegion (fun b : U ↦ (centreCover b.val).map)
              (fun b : U ↦ positionPoly b.val.val) ⟨c, hc⟩ ρ))
          (idx : Fin D.m → Fin 20) (V : Set U), 0 < ρ ∧ IsOpen V ∧ ⟨c, hc⟩ ∈ V ∧
          (∀ k, D.c k = positionPoly c.val (idx k)) ∧
          (∀ j, (∃ x : (centreCover c).C,
              (centreCover c).map x = (positionPoly c.val j : OnePoint ℂ)) → ∃ k, idx k = j) ∧
          ∃ P : AtlasFamilyPlumbing A.toHolomorphicFamilyAtlas V D,
            ∀ u k, P.ε u k = positionPoly u (idx k) - positionPoly c.val (idx k) := by
  obtain ⟨U, hUo, hUs, hcU, hUW, ⟨A⟩⟩ := h c
  obtain ⟨ρ, D, idx, V, hρ, hV, hcV, hD, hidx, P, hP⟩ :=
    A.exists_atlasFamilyPlumbing (window_coordinate_isOpenEmbedding hUo)
      (windowProjection_isProperMap hcover hmono U) ⟨c, hcU⟩
  exact ⟨U, hUo, hUs, hcU, hUW, A, ρ, D, idx, V, hρ, hV, hcV, hD, hidx, P, hP⟩

/-- **The G34 plumbing datum is not the trivial one.** On the actual family, every `c` has a
plumbing datum over an open `V ∋ c` with a scale `b ∈ V` and a disc `k` whose moving disc value is
nonzero, so `ε = 0` (and the empty datum `D.m = 0`) is excluded. The curve `C_c` has a point over
the seventeenth branch value (`GaloisCurveCover.surjective`), so the coverage conjunct gives a
disc `k` with `idx k = 17`; the image of `V` in `ℂ ^ 17` is open
(`window_coordinate_isOpenEmbedding`), so `exists_positionPoly_ne` gives a scale of `V` that moves
`positionPoly · 17`, and the formula for `P.ε` turns that move into `P.ε b k ≠ 0`.
Source: `printed_window_plumbing`, `GaloisCurveCover.surjective`, `exists_positionPoly_ne`,
`window_coordinate_isOpenEmbedding`. -/
example (h : HasPrintedWindowHurwitzFamilies hcover hmono) (c : boundary_punctured 17) :
    ∃ (U : Set (boundary_punctured 17)) (hc : c ∈ U)
      (A : HurwitzFamilyAtlas (Fin 17 → ℂ) (fun b : U ↦ b.val.val)
        (windowProjection hcover hmono U) (fun b : U ↦ (centreCover b.val).C)
        (windowFibre hcover hmono U) 20 (fun b : U ↦ (centreCover b.val).map)
        (fun y : windowTotal hcover hmono U ↦ (F).sphere y.val) positionPoly) (ρ : ℝ)
      (D : rf4_OuterData (centreCover c).C (outerRegion (fun b : U ↦ (centreCover b.val).map)
        (fun b : U ↦ positionPoly b.val.val) ⟨c, hc⟩ ρ)) (V : Set U),
      ⟨c, hc⟩ ∈ V ∧ ∃ P : AtlasFamilyPlumbing A.toHolomorphicFamilyAtlas V D,
        ∃ b ∈ V, ∃ k, P.ε b.val.val k ≠ 0 := by
  obtain ⟨U, hUo, _hUs, hcU, _hUW, A, ρ, D, idx, V, _hρ, hV, hcV, _hD, hidx, P, hP⟩ :=
    printed_window_plumbing hcover hmono h c
  obtain ⟨x, hx⟩ := (centreCover c).surjective (positionPoly c.val 17 : OnePoint ℂ)
  obtain ⟨k, hk⟩ := hidx 17 ⟨x, hx⟩
  have hVo : IsOpen ((fun b : U ↦ b.val.val) '' V) :=
    (window_coordinate_isOpenEmbedding hUo).isOpenMap V hV
  obtain ⟨u, ⟨b, hbV, rfl⟩, hu⟩ := exists_positionPoly_ne c _ hVo ⟨⟨c, hcU⟩, hcV, rfl⟩
  refine ⟨U, hcU, A, ρ, D, V, hcV, P, b, hbV, k, ?_⟩
  rw [hP, hk]
  exact sub_ne_zero.2 hu

/-- On G34 the plumbing datum makes every printed fibre near `c` homeomorphic to `C_c`. -/
example (h : HasPrintedWindowHurwitzFamilies hcover hmono) (c : boundary_punctured 17) :
    ∃ U : Set (boundary_punctured 17), c ∈ U ∧ ∃ V : Set U, (∀ b ∈ V, b.val ∈ U) ∧
      ∀ b ∈ V, Nonempty ((centreCover b.val).C ≃ₜ (centreCover c).C) := by
  obtain ⟨U, _hUo, _hUs, hc, _hUW, _A, _ρ, _D, _idx, V, _hρ, _hV, hcV, _hD, _hidx, P, _hP⟩ :=
    printed_window_plumbing hcover hmono h c
  exact ⟨U, hc, V, fun b _ ↦ b.property, fun b hb ↦ ⟨P.fibreHomeomorph ⟨b, hb⟩ ⟨⟨c, hc⟩, hcV⟩⟩⟩

end

#print axioms positionPoly_zero_ne_one
#print axioms exists_positionPoly_ne
#print axioms printed_window_plumbing

end HodgeLean.Foundations.Program.G34Native.PrintedWindowPlumbing
