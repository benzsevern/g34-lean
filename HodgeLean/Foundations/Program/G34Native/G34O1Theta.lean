module

public import HodgeLean.Foundations.Program.G34Native.G34O1ThetaProofs
public import HodgeLean.Foundations.Program.G34Native.G34O1ThetaLocalFrame

/-! # Normalized cubic theta frames for the G34 native witness

Implication from the selected graph theta chart and the marked family
to an adapted index for the retained cubic presentations. The algebraic lifts
use projective linear substitution. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeLean.Papers Module
open NeronModelInfra GoodReductionJacobian
open HodgeLean.Foundations.Library.Analytic
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
open scoped BigOperators ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34O1Theta

open G34CTrimAffineClassifiersProofs G34PaperHmwc G34PaperModuliA2W G34RetainedCubic

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "PeriodBase" => wtr_Domain 4
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "H" => (Fin 8 → ZMod 3)
local notation "frame(" b ")" => graphCubeFrameAt b
local notation "X[" m "]" => g32t_Sixfold.X (wtr_UniversalFamily.univ boundary_g34_universalFamily m)

open G34O1ThetaProofs

/-- The two third-period shifts of the principal level-three theta series.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §3.1;
the phases use the normalization of `b2_levelThreeTheta`. -/
theorem b2_levelThreeTheta_thirdPeriod
    {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ)
    (hSym : ∀ i j, Ω i j = Ω j i)
    (hPos : ∀ x : Fin g → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (Ω i j).im * x j)
    (z : Fin g → ℂ) (a : Fin g → ZMod 3) (v u : Fin g → ℤ) :
    let r : Fin g → ℂ := fun i ↦ (v i : ℂ) / 3
    let k := fun (m : Fin g → ZMod 3) i ↦ (ZMod.finEquiv 3).symm (m i)
    let θ := b2_levelThreeTheta (fun _ : Fin g ↦ 1) Ω
    θ (fun i ↦ z i + ∑ j, Ω i j * r j) (k a) =
      Complex.exp (-3 * Real.pi * Complex.I *
        ((∑ i, ∑ j, r i * Ω i j * r j) + 2 * ∑ i, r i * z i)) *
        θ z (k (a + fun i ↦ (v i : ZMod 3))) ∧
    θ (fun i ↦ z i + (u i : ℂ) / 3) (k a) =
      Complex.exp (2 * Real.pi * Complex.I * (∑ i, (a i).val * (u i : ℂ)) / 3) *
        θ z (k a) :=
  b2_levelThreeTheta_thirdPeriod_aux Ω hSym hPos z a v u

/-- Every point in the cubic translation kernel has an algebraic lift with its indicated action
on the pullback of the presented sections.
Source: Mumford, *Abelian Varieties* (1970), §23, Theorem 1 (theta group);
`abq_over_hom_ext_of_point_map` and `ProjectiveLinearTwist.pullback_twistingSheaf_iso`. -/
theorem g34ThetaPts_of_retainedFrame
    {b : PeriodBase} {n : ℕ} (w : frame(b).domain)
    (e : Fin (frame(b).n + 1) ≃ H)
    (hTheta : GraphCubeThetaPresentation frame(b).values frame(b).basis e)
    (A : PolarisedAbelianScheme 8 (g34N + 1) n ℂ) (δ : Over.mk A.f ≅ X[w.val])
    (P : A.pol.ProjPresentation A.f frame(b).n)
    (hP : P.toProj = δ.hom.left ≫ retainedCubicImmersion w) :
    let t := 𝟙 CSpec
    let σ : Fin (frame(b).n + 1) →
        Γ((Scheme.Modules.pullback (pullback.fst A.f t)).obj A.pol, ⊤) :=
      fun i ↦ Scheme.Modules.pullbackLocalSection (pullback.fst A.f t) (P.σ i)
    ∃ labels : {x : SchemeHomOver t A.f // A.L.nsmul t 3 x = A.L.one t} ≃
        (H × AddChar H ℂ),
      ∀ x, ∃ θ : Polarisation.ThetaPt A.f A.L A.pol t,
        θ.pt = x.val ∧ ∀ i, θ.act (σ i) =
          Polarisation.baseScalar A.f t ((labels x).2 (e i)) •
            σ (e.symm ((labels x).1 + e i)) :=
  g34ThetaPts_of_retainedFrame_aux w e hTheta A δ P hP

/-- The retained sections on the marked fibre give the indexed Schrödinger frame.
Source: Mumford, *Abelian Varieties* (1970), §23, Theorem 1 (citation from the O1 pin).
Use `g34RetainedSections_analytify_eq_graphBasis` on `P` for the normalized values
and `g34ThetaPts_of_retainedFrame` for the actions. -/
theorem g34SchrodingerFrame_of_retainedFrame
    {b : PeriodBase} {n : ℕ} (D : MarkedFibres n) (w : frame(b).domain)
    (e : Fin (frame(b).n + 1) ≃ H)
    (hTheta : GraphCubeThetaPresentation frame(b).values frame(b).basis e)
    (δ : Over.mk (D.obj w.val).f ≅ X[w.val])
    (P : (D.obj w.val).pol.ProjPresentation (D.obj w.val).f frame(b).n)
    (hP : P.toProj = δ.hom.left ≫ retainedCubicImmersion w) :
    let A := D.obj w.val
    let t := 𝟙 CSpec
    ∃ F : Polarisation.SchrodingerFrame A.f A.L A.pol t g34Delta,
      ∀ i, F.σ (e i) =
        (Scheme.Modules.pullbackLocalSection (pullback.fst A.f t) (P.σ i) :
          Γ((Scheme.Modules.pullback (pullback.fst A.f t)).obj A.pol,
            (pullback.fst A.f t) ⁻¹ᵁ ⊤)) :=
  g34SchrodingerFrame_of_retainedFrame_aux D w e hTheta δ P hP

/-- The index in the selected graph frame makes every retained presentation theta adapted.
Source: G34 v1.5, §2.1 (marked moduli context) and FLT (2026), at 6e837e75,
Definition `FramedPolarisedAbelianScheme.IsThetaAdapted`. -/
theorem cTrimThetaAdapted_of_retainedFrames
    {b : PeriodBase} {n : ℕ} (D : MarkedFibres n)
    (W₀ : TopologicalSpace.Opens frame(b).domain)
    (F : W₀ → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hPolarised : ∀ w, (F w).toPolarisedAbelianScheme =
      (D.obj w.val.val).toPolarisedAbelianScheme)
    (δ : ∀ w, Over.mk (g34_atChartRank (g34_graphCubeFrameAt_rank b) (F w)).f ≅ X[w.val.val])
    (hFrame : ∀ w, (g34_atChartRank (g34_graphCubeFrameAt_rank b) (F w)).frame.toProj =
      (δ w).hom.left ≫ retainedCubicImmersion w.val) :
    ∃ e : Fin (frame(b).n + 1) ≃ H, GraphCubeThetaPresentation frame(b).values frame(b).basis e ∧
      ∀ w, (g34_atChartRank (g34_graphCubeFrameAt_rank b) (F w)).IsThetaAdapted g34Delta e :=
  cTrimThetaAdapted_of_retainedFrames_aux D W₀ F hPolarised δ hFrame

example (τ : PeriodBase) :
    ∃ (U : TopologicalSpace.Opens PeriodBase) (_ : τ ∈ U) (n : ℕ), n + 1 = 3 ^ 8 := by
  obtain ⟨U, hτ, n, _, _, _, _, e, _⟩ := graphCubeLocalFrame_theta_exists τ
  refine ⟨U, hτ, n, ?_⟩
  simpa [Fintype.card_pi, ZMod.card] using Fintype.card_congr e

example {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ)
    (hSym : ∀ i j, Ω i j = Ω j i)
    (hPos : ∀ x : Fin g → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (Ω i j).im * x j)
    (z : Fin g → ℂ) (u : Fin g → ℤ) :
    let θ := b2_levelThreeTheta (fun _ : Fin g ↦ 1) Ω
    θ (fun i ↦ z i + (u i : ℂ) / 3) (fun _ ↦ 0) = θ z (fun _ ↦ 0) := by
  simpa using (b2_levelThreeTheta_thirdPeriod Ω hSym hPos z 0 0 u).2

example {b : PeriodBase} {n : ℕ} (w : frame(b).domain)
    (e : Fin (frame(b).n + 1) ≃ H)
    (hTheta : GraphCubeThetaPresentation frame(b).values frame(b).basis e)
    (A : PolarisedAbelianScheme 8 (g34N + 1) n ℂ) (δ : Over.mk A.f ≅ X[w.val])
    (P : A.pol.ProjPresentation A.f frame(b).n)
    (hP : P.toProj = δ.hom.left ≫ retainedCubicImmersion w)
    (x : SchemeHomOver (𝟙 CSpec) A.f)
    (hx : A.L.nsmul (𝟙 CSpec) 3 x = A.L.one (𝟙 CSpec)) :
    ∃ θ : Polarisation.ThetaPt A.f A.L A.pol (𝟙 CSpec), θ.pt = x := by
  obtain ⟨_, hlifts⟩ := g34ThetaPts_of_retainedFrame w e hTheta A δ P hP
  obtain ⟨θ, hpt, _⟩ := hlifts ⟨x, hx⟩
  exact ⟨θ, hpt⟩

example {b : PeriodBase} {n : ℕ} (D : MarkedFibres n) (w : frame(b).domain)
    (e : Fin (frame(b).n + 1) ≃ H)
    (hTheta : GraphCubeThetaPresentation frame(b).values frame(b).basis e)
    (δ : Over.mk (D.obj w.val).f ≅ X[w.val])
    (P : (D.obj w.val).pol.ProjPresentation (D.obj w.val).f frame(b).n)
    (hP : P.toProj = δ.hom.left ≫ retainedCubicImmersion w) :
    let A := D.obj w.val
    let t := 𝟙 CSpec
    ∃ F : Polarisation.SchrodingerFrame A.f A.L A.pol t g34Delta,
      F.σ (e 0) =
        (Scheme.Modules.pullbackLocalSection (pullback.fst A.f t) (P.σ 0) :
          Γ((Scheme.Modules.pullback (pullback.fst A.f t)).obj A.pol,
            (pullback.fst A.f t) ⁻¹ᵁ ⊤)) := by
  obtain ⟨F, h⟩ := g34SchrodingerFrame_of_retainedFrame D w e hTheta δ P hP
  exact ⟨F, h 0⟩

example {b : PeriodBase} {n : ℕ} (D : MarkedFibres n)
    (W₀ : TopologicalSpace.Opens frame(b).domain)
    (F : W₀ → FramedPolarisedAbelianScheme 8 g34N n ℂ)
    (hPolarised : ∀ w, (F w).toPolarisedAbelianScheme =
      (D.obj w.val.val).toPolarisedAbelianScheme)
    (δ : ∀ w, Over.mk (g34_atChartRank (g34_graphCubeFrameAt_rank b) (F w)).f ≅ X[w.val.val])
    (hFrame : ∀ w, (g34_atChartRank (g34_graphCubeFrameAt_rank b) (F w)).frame.toProj =
      (δ w).hom.left ≫ retainedCubicImmersion w.val) (w : W₀) :
    ∃ e : Fin (frame(b).n + 1) ≃ H,
      (g34_atChartRank (g34_graphCubeFrameAt_rank b) (F w)).IsThetaAdapted g34Delta e := by
  obtain ⟨e, _, h⟩ := cTrimThetaAdapted_of_retainedFrames D W₀ F hPolarised δ hFrame
  exact ⟨e, h w⟩

#print axioms b2_levelThreeTheta_thirdPeriod
#print axioms g34ThetaPts_of_retainedFrame
#print axioms g34SchrodingerFrame_of_retainedFrame
#print axioms cTrimThetaAdapted_of_retainedFrames

end HodgeLean.Foundations.Program.G34Native.G34O1Theta
