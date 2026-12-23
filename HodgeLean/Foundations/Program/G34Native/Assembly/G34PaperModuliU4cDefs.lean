module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4acDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModForgetFrameCarrier

/-! # A2-W, U4c: the re-marking target (statement)

PAPER: weil-qsqrt3-v1.5.tex §6 lem:locus l.354-360 (the family over `ℳ` and its pullback); checked against source.

- `g34ReMarking_target` (U4c): along a holomorphic theta lift, the fibre identifications can be chosen with locally
  constant marked comparison. The body `g34ReMarking_of_targets` (`G34PaperModuliU4cSteps`) obtains it from the
  steps U4c-1 `comparisonLocallyConstant_of_transport_target` and U4c-2 `reMarking_atTransport_target`
  (`G34PaperModuliU4acDefs`).
The text names `PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily` and `thetaTypeLocally_stable`, so this
module imports `G34HModForgetFrameCarrier`, whose closure has the proof
`PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_polarizationBlock` (HM-A2P-pol).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily

namespace G34PaperModuliA2W

open G34HModForgetFrameCarrier G34HModFamilyIso

/-- U4c target (lattice-dependent): along a holomorphic theta lift, the fibre identifications can be chosen
with locally constant marked comparison.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6 lem:locus l.354-360 (checked against
source); Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.2 and §8.1 (isomorphisms of complex tori
from lattice maps; period matrices; citation not checked against the text). -/
def g34ReMarking_target (n : ℕ) (hn : 3 ≤ n)
    (e : Fin (g34N + 1) ≃ ((i : Fin 8) → ZMod (g34Delta i))) : Prop :=
  ∀ {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme 8 g34N n S → SchemeHomOver s πH},
    FramedPolarisedAbelianScheme.IsFineModuli 8 g34N n H πH ptH →
    ∀ {Hθ : Scheme.{0}} (ι : Hθ ⟶ H), IsClosedImmersion ι →
    ∀ [LocallyOfFiniteType (Over.mk (ι ≫ πH)).hom] [QuasiCompact (Over.mk (ι ≫ πH)).hom]
      [IsSeparated (Over.mk (ι ≫ πH)).hom],
    (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme 8 g34N n S),
      X.IsThetaAdapted g34Delta e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1) →
    ∀ {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
      {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
        PolarisedAbelianScheme.Satisfying 8 (g34N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) S →
          SchemeHomOver s πM}
      (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli 8 (g34N + 1) n
        (PolarisedAbelianScheme.ThetaTypeLocally g34Delta) M πM pt)
      (κ : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
      (hκ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
        (X : FramedPolarisedAbelianScheme 8 g34N n S)
        (hX : PolarisedAbelianScheme.ThetaTypeLocally g34Delta S X.toPolarisedAbelianScheme)
        (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
          y ≫ κ.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1),
    ∀ (obj : B → FramedPolarisedAbelianScheme 8 g34N n ℂ) (hθ : ∀ m, (obj m).IsThetaAdapted g34Delta e)
      (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
      (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1),
    an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) B) (f4_analytification (Over.mk (ι ≫ πH))) q' →
    (∀ m, Nonempty (Over.mk (obj m).f ≅ ((F).univ m).X)) →
    ∃ objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X,
      ComparisonLocallyConstant (Over.mk (ι ≫ πH))
        (b1_baseChange (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn
          (thetaTypeLocally_stable g34Delta) (isUnit_natCast_of_three_le hn) hM) κ.left) q'
        (forgetFrameFibreIso ι
          (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily hn (thetaTypeLocally_stable g34Delta)
            (isUnit_natCast_of_three_le hn) hM)
          (PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso hn
            (thetaTypeLocally_stable g34Delta) (isUnit_natCast_of_three_le hn) hM)
          κ hκ obj
          (fun m ↦ thetaTypeLocally_of_thetaAdapted_complex g34Delta g34Delta_prod e (obj m) (hθ m))
          q' hq' objIso)

end G34PaperModuliA2W

end HodgeLean.Foundations.Program.G34Native

end
