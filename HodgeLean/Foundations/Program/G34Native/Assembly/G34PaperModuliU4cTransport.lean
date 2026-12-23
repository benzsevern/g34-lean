module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4acDefs
import HodgeLean.Foundations.SingularComparisonNatural
import Other.AlgebraicTopology.Singular.SupportNaturality

/-! # A2-W U4c-1: independence of the normalized trivialization

The transition between two product trivializations gives a homotopy between their
fibre transports along a path in the G34 period domain. Singular cohomology and
the natural comparison identify their constant-sheaf pullbacks.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters HodgeLean.Foundations.Program
open HodgeLean.Topology.RationalSheafComparison (sheafPullback)
open HodgeLean.Foundations.Library.Hilbert.FlatFamilyFibreClassProps (homeoHom)

namespace HodgeLean.Foundations.Program.G34Native

namespace G34PaperModuliA2W

open G34HModFamilyIso

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

private theorem sheafPullback_eq_of_homotopy {X Y : Over (Spec (CommRingCat.of ℂ))}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    {f g : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y)}
    (H : TopCat.Homotopy f g) (v : HQ Y 1) : sheafPullback f 1 v = sheafPullback g 1 v := by
  let e := rationalCohomologyLinearEquivSingular Y 1
  have hv : e.symm (e v) = v := e.symm_apply_apply v
  have hf := comparisonSing_natural X Y f 1 (e v)
  have hg := comparisonSing_natural X Y g 1 (e v)
  change _ = sheafPullback f 1 (e.symm (e v)) at hf
  change _ = sheafPullback g 1 (e.symm (e v)) at hg
  rw [hv] at hf hg
  have hp := LinearMap.congr_fun (cohomologyMap_eq_of_homotopy ℚ 1 H) (e v)
  exact hf.symm.trans ((congrArg (rationalCohomologyLinearEquivSingular X 1).symm hp).trans hg)

set_option maxHeartbeats 400000 in
/-- Proof of `comparisonLocallyConstant_of_transport` (U4c-1). Source: Bredon, *Sheaf Theory*, 2nd
ed. (1997), §II.11 (homotopy invariance; citation not checked against the text). -/
theorem comparisonLocallyConstant_of_transport_aux : comparisonLocallyConstant_of_transport_target := by
  intro M relativeA q fibreIso φ₀ hφ₀ hΦ₀ hlc
  intro φ hφ hΦ
  obtain ⟨Φ₀, hΦ₀⟩ := hΦ₀
  obtain ⟨Φ, hΦ⟩ := hΦ
  let T := ComplexPoint (b1_complexFiber relativeA (q origin)).total
  let changeFrame : B × T ≃ₜ B × T := Φ.trans Φ₀.symm
  have hchange (b : B) (y : T) : changeFrame (b, y) = (b, (φ₀ b).symm (φ b y)) := by
    apply Φ₀.injective
    change Φ₀ (Φ₀.symm (Φ (b, y))) = _
    rw [Φ₀.apply_symm_apply]
    apply Subtype.ext
    rw [hΦ, hΦ₀, (φ₀ b).apply_symm_apply]
  have := contractibleSpace_domain
  have heq : markedComparison M relativeA q fibreIso φ = markedComparison M relativeA q fibreIso φ₀ := by
    funext m
    obtain ⟨γ⟩ := PathConnectedSpace.joined origin m
    let source := Point.isoMapHomeomorph (fibreIso origin).symm
    let target := (φ₀ m).trans (Point.isoMapHomeomorph (fibreIso m))
    let H : TopCat.Homotopy
        (homeoHom (g34FibreTransport M relativeA q fibreIso φ₀ m))
        (homeoHom (g34FibreTransport M relativeA q fibreIso φ m)) :=
      { toFun := fun p ↦ target (changeFrame (γ p.1, source p.2)).2
        continuous_toFun := target.continuous.comp (continuous_snd.comp (changeFrame.continuous.comp
          ((γ.continuous.comp continuous_fst).prodMk (source.continuous.comp continuous_snd))))
        map_zero_left := fun y ↦ by
          change target (changeFrame (γ 0, source y)).2 = target (source y)
          rw [γ.source, hchange, hφ, hφ₀]
          rfl
        map_one_left := fun y ↦ by
          change target (changeFrame (γ 1, source y)).2 =
            Point.isoMapHomeomorph (fibreIso m) (φ m (source y))
          rw [γ.target, hchange]
          change Point.isoMapHomeomorph (fibreIso m) (φ₀ m ((φ₀ m).symm (φ m (source y)))) = _
          rw [(φ₀ m).apply_symm_apply] }
    have hp (v : HQ ((F).univ m).X 1) :
        sheafPullback (homeoHom (g34FibreTransport M relativeA q fibreIso φ₀ m)) 1 v =
          sheafPullback (homeoHom (g34FibreTransport M relativeA q fibreIso φ m)) 1 v :=
      sheafPullback_eq_of_homotopy H v
    funext f l
    unfold markedComparison
    rw [hp]
  exact heq.symm ▸ hlc

/-- **U4c-1: transport independence.** One normalized trivializing transport with locally constant marked comparison
gives `ComparisonLocallyConstant`. Source: Bredon, *Sheaf Theory*, 2nd ed. (1997), §II.11 (homotopy invariance;
citation not checked against the text); Voisin, *Hodge Theory and Complex Algebraic Geometry I* (2002), §9.1.1
(citation not checked against the text). -/
theorem comparisonLocallyConstant_of_transport : comparisonLocallyConstant_of_transport_target :=
  comparisonLocallyConstant_of_transport_aux

end G34PaperModuliA2W

end HodgeLean.Foundations.Program.G34Native

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W.comparisonLocallyConstant_of_transport_aux
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W.comparisonLocallyConstant_of_transport
