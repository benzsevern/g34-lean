module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundarySubbundlePullback
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryWeightOneTransversality

@[expose] public section

/-! # Inverse image of an effective polarized weight-one variation -/
noncomputable section
open Manifold
open scoped ContDiff
namespace HodgeLean.Foundations.Program

variable {E E' B C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
  [TopologicalSpace C] [ChartedSpace E' C] [IsManifold 𝓘(ℂ, E') ω C]

/-- In an effective weight-one Hodge filtration, the second step vanishes.
Source: Deligne, Théorie de Hodge II, §1.2 (opposed filtrations).
-/
theorem boundary_weightOne_Ftwo (V : d1_PolarizedVHS E B)
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤) (b : B) : V.F 2 b = ⊥ := by
  have h := (V.polarized b).hodge.isCompl 2
  rw [hw, show (1 : ℤ) - 2 + 1 = 0 by omega, h0 b, d1_map_sigmaQ_top] at h
  exact disjoint_top.mp h.disjoint

/-- Holomorphic inverse image of an effective polarized weight-one VHS, including its
flat connection transversality. The filtration, form and rational fibres are retained.
Source: Griffiths, Periods of integrals III, Publ. Math. IHÉS 38 (1970), §1.
-/
def boundary_pullbackVHS (V : d1_PolarizedVHS E B)
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    (f : C(C, B)) (hf : ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, E) ω f) :
    d1_PolarizedVHS E' C where
  L := V.L.pullback f
  weight := V.weight
  F p c := V.F p (f c)
  Q c := V.Q (f c)
  holomorphic p := boundary_pullback_subbundle V.L f hf (V.F p) (V.holomorphic p)
  transversal := boundary_weightOne_transversal _ _
    (fun c ↦ (V.polarized (f c)).hodge.antitone)
    (fun c ↦ h0 (f c)) (fun c ↦ boundary_weightOne_Ftwo V hw h0 (f c))
  flat c d γ x y := V.flat (f c) (f d) (γ.map f) x y
  polarized c := V.polarized (f c)

/-- Effectiveness and weight survive inverse image, with no change of reference fibre.
Source: Griffiths, Periods of integrals III, §1.
-/
theorem boundary_pullbackVHS_effective (V : d1_PolarizedVHS E B)
    (hw : V.weight = 1) (h0 : ∀ b, V.F 0 b = ⊤)
    (f : C(C, B)) (hf : ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, E) ω f) :
    (boundary_pullbackVHS V hw h0 f hf).weight = 1 ∧
      ∀ c, (boundary_pullbackVHS V hw h0 f hf).F 0 c = ⊤ := ⟨hw, fun c ↦ h0 (f c)⟩

end HodgeLean.Foundations.Program
