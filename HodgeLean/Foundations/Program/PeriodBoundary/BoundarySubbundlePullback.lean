module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLocalSystemPullback
public import HodgeLean.Foundations.Program.VariationHodge

@[expose] public section

/-! # Inverse image of a holomorphic flat subbundle -/
noncomputable section
open Manifold
open scoped ContDiff TensorProduct
namespace HodgeLean.Foundations.Program

variable {E E' B C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace B] [ChartedSpace E B] [TopologicalSpace C] [ChartedSpace E' C]

/-- Flat transport in an inverse image agrees with the original transport on a base chart.
Source: Deligne, LNM 163, I.1 (inverse image of local systems).
-/
theorem boundary_pullback_flatTransport (L : d1_LocalSystem B) (f : C(C, B))
    (U : Set B) (hU : IsSimplyConnected U) (W : Set C) (hW : IsSimplyConnected W)
    (hf : Set.MapsTo f W U) (c d : W) (x : L.cFiber (f c)) :
    (L.pullback f).flatTransport W hW c d x =
      L.flatTransport U hU ⟨f c, hf c.property⟩ ⟨f d, hf d.property⟩ x := by
  have hp : (d1_LocalSystem.classIn W hW c d).map f =
      d1_LocalSystem.classIn U hU ⟨f c, hf c.property⟩ ⟨f d, hf d.property⟩ := by
    letI := hW.simplyConnectedSpace
    let γ := PathConnectedSpace.somePath c d
    rw [d1per_classIn_eq W hW c d (γ.map continuous_subtype_val)
      (fun t ↦ (γ t).property), ← Path.Homotopic.Quotient.mk_map]
    let δ : Path (f c) (f d) := (γ.map continuous_subtype_val).map f.continuous
    have hδ : ∀ t, δ t ∈ U := by
      intro t
      exact hf (γ t).property
    exact (d1per_classIn_eq U hU ⟨f c, hf c.property⟩ ⟨f d, hf d.property⟩ δ hδ).symm
  change LinearEquiv.baseChange ℚ ℂ _ _ ((L.pullback f).transport _) x = _
  rw [d1_LocalSystem.pullback_transport, hp]
  rfl

/-- Holomorphic subbundles of a flat bundle pull back along holomorphic base maps.
The fibre and the sections are the literal inverse images, with no new marking.
Source: Griffiths, Periods of integrals III, Publ. Math. IHÉS 38 (1970), §1.
-/
theorem boundary_pullback_subbundle (L : d1_LocalSystem B) (f : C(C, B))
    (hf : ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, E) ω f)
    (G : ∀ b, Submodule ℂ (L.cFiber b)) (hG : L.IsHolomorphicSubbundle E G) :
    (L.pullback f).IsHolomorphicSubbundle E' (fun c ↦ G (f c)) := by
  intro c₁
  obtain ⟨U, hU, hb, hUo, r, s, hs, hspan⟩ := hG (f c₁)
  obtain ⟨W, hWo, hW, hc, hWU⟩ :=
    d1per_exists_simplyConnected_nhds E' (hUo.preimage f.continuous) hb
  refine ⟨W, hW, hc, hWo, r, fun i c ↦ s i (f c), fun i ↦ ?_,
    fun c h ↦ hspan (f c) (hWU h)⟩
  have hcomp := (hs i).comp hf.contMDiffOn hWU
  apply hcomp.congr
  intro c h
  simp only [Function.comp_apply]
  congr 1
  simp only [d1_LocalSystem.flatCoord, h, show f c ∈ U from hWU h, ↓reduceDIte]
  exact boundary_pullback_flatTransport L f U hU W hW hWU ⟨c, h⟩ ⟨c₁, hc⟩ _

end HodgeLean.Foundations.Program
