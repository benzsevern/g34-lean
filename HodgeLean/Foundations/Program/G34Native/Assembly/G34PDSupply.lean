module

public import HodgeLean.Foundations.Library.Hilbert.FlatFibreGysin
public import HodgeLean.Foundations.SingularComparisonNatural
public import HodgeLean.Foundations.Program.LocalSystemFrameCoherence
public import HodgeLean.Foundations.Program.WeilSpreadingFrame
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PDBridgeDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PD4LatticeCylinder

/-! # Adapters for the flat-family fibre class: the smooth-base, comparison and frame-coherence inputs

The propositions `PD1FibreGysinSmoothBase`, `PD3ComparisonEq`, `PD3ComparisonNatural`
(`Library/Hilbert/FlatFamilyFibreClassProps.lean`) and `G34PD6FrameCoherent`
(`Assembly/G34PDBridgeDefs.lean`), each derived from the theorem named in its source line:
- `g34_pd1_supply` from `fibreGysin_of_flat_smoothBase` at `i := K.subschemeι`, with the
  kernel identity `flatFibreMap_subschemeι_ker`: the fibre map `K_s ⟶ Z_s` has kernel
  `K.comap (pullback.fst h s)`, so both image cycles agree (`imageCycle_eq_of_ker_eq`);
- `g34_pd3eq_supply` from `rationalCohomologyLinearEquivSingular_eq_comparison`, reversed;
- `g34_pd3nat_supply` from `comparisonSing_natural` at the continuous map of the
  homeomorphism;
- `g34_pd4_supply` from `g34_latticeCylinder_hmark`;
- `g34_pd6_supply` from `d1_LocalSystem.transportFrame_coherent` at the identity marking of the
  fibres of `topBettiL`, the base being path connected by `wtr_domain_simplyConnectedSpace`. The
  bridge `g34_hCycleLocallyConstant_of_pd` takes `PD3ComparisonNatural`, `G34PD4LatticeCylinderMark`
  and `G34PD6FrameCoherent`; `PD1FibreGysinSmoothBase` and `PD3ComparisonEq` are binders of the
  bridge falsifiers. Contract checks: `G34PDSupplyChecks`. Implication from the three source
  theorems; no statement of the sources or of the consumer is changed.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Papers HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Library.Hilbert
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.G34PDSupply

local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : wtr_Domain 4)

/-- The fibre of a closed subscheme over a complex point of the base is cut out by the pulled-back
ideal: the fibre map `K_s ⟶ Z_s` of `K.subschemeι` has kernel `K.comap (pullback.fst h s)`. Source:
Mathlib `Scheme.IdealSheafData.ker_fst_of_isClosedImmersion`, `Scheme.Hom.ker_comp_of_isIso`,
`Scheme.IdealSheafData.ker_subschemeι`; the pullback square
`FlatFibreGysinProofs.flatFibreMap_isPullback`; Stacks Project, Tag 01JU (citation not checked
against the text). -/
theorem flatFibreMap_subschemeι_ker {Z S : Scheme.{0}} (K : Z.IdealSheafData) (h : Z ⟶ S)
    (s : Spec (CommRingCat.of ℂ) ⟶ S) :
    (flatFibreMap K.subschemeι h _ rfl s).ker = K.comap (pullback.fst h s) := by
  rw [← (FlatFibreGysinProofs.flatFibreMap_isPullback K.subschemeι h _ rfl s).flip.isoPullback_hom_fst,
    Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    Scheme.IdealSheafData.ker_subschemeι]

/-- The image cycle depends only on the kernel: two morphisms into a Noetherian scheme with the same
kernel have the same image cycle.
Source: definition of `HodgeLean.Adapters.a3b3_imageCycle` (`a3b2_idealCycle` of the kernel). -/
theorem imageCycle_eq_of_ker_eq {A A' N : Scheme.{0}} (g : A ⟶ N) (g' : A' ⟶ N)
    (hN hN' : IsNoetherian N) (hker : g.ker = g'.ker) :
    a3b3_imageCycle g hN = a3b3_imageCycle g' hN' := by
  unfold a3b3_imageCycle
  generalize_proofs h1 h2 h3 h4
  revert h1 h2
  rw [hker]
  intro h1 h2
  rfl

/-- **PD1 supply.** `PD1FibreGysinSmoothBase` holds: the normalized class of a closed subscheme
`K` flat over a smooth base restricts on the fibre `Z_s` to a normalized class of the image cycle of
`K.comap (pullback.fst h s)`.
Source: `HodgeLean.Foundations.Library.Hilbert.fibreGysin_of_flat_smoothBase`
(`Library/Hilbert/FlatFibreGysin.lean`), at `i := K.subschemeι`, with
`flatFibreMap_subschemeι_ker`; Fulton, Intersection Theory, 2nd ed. (1998), §10.1 and §19.2
(citation not checked against the text). -/
theorem g34_pd1_supply : FlatFamilyFibreClassProps.PD1FibreGysinSmoothBase := by
  intro Z S q _ _ _ _ h _ qS _ hq K hflat c hc β hβ s hs _ _ _ _
  have H := fibreGysin_of_flat_smoothBase (q := q) h qS hq K.subschemeι inferInstance _ rfl
    hflat c hc β hβ s hs
  refine FlatFibreGysinProofs.isCycleClass_congr_cycle _ _ c β _ _ ?_ H
  apply imageCycle_eq_of_ker_eq
  rw [Scheme.IdealSheafData.ker_subschemeι, flatFibreMap_subschemeι_ker]

/-- **PD3 supply, first statement.** `PD3ComparisonEq` holds: the natural comparison is
`comparisonSing`.
Source: `HodgeLean.Foundations.rationalCohomologyLinearEquivSingular_eq_comparison`
(`Foundations/SingularComparisonNatural.lean`), reversed; Bredon, Sheaf Theory, 2nd ed. (GTM 170,
1997), III.1, Theorem 1.1 (checked against source). -/
theorem g34_pd3eq_supply : FlatFamilyFibreClassProps.PD3ComparisonEq := by
  intro X _ _ _ n hX v
  exact (rationalCohomologyLinearEquivSingular_eq_comparison X hX n v).symm

/-- **PD3 supply, second statement.** `PD3ComparisonNatural` holds: `comparisonSing` intertwines
pullback along a homeomorphism of complex points. Source:
`HodgeLean.Foundations.comparisonSing_natural` (`Foundations/SingularComparisonNatural.lean`) at
`homeoHom f`; Bredon, Sheaf Theory, 2nd ed. (GTM 170, 1997), III.1, Theorem 1.1 (checked against
source). -/
theorem g34_pd3nat_supply : FlatFamilyFibreClassProps.PD3ComparisonNatural := by
  intro X X' _ _ _ _ _ _ f n v
  exact comparisonSing_natural X X' (FlatFamilyFibreClassProps.homeoHom f) n v

/-- **PD6 supply.** `G34PD6FrameCoherent` holds: a frame of `topBettiL` given by transport to
`origin` along every path class is coherent with transport. Source:
`HodgeLean.Foundations.Program.d1_LocalSystem.transportFrame_coherent`
(`Program/LocalSystemFrameCoherence.lean`) at `A := topBettiL.fiber`, `mark := LinearEquiv.refl`,
with `wtr_domain_simplyConnectedSpace 4`; Hatcher, Algebraic Topology (2002), §1.1 (citation not
checked against the text). -/
theorem g34_pd6_supply : G34PDBridge.G34PD6FrameCoherent := by
  intro frame hframe m m' γ
  letI := wtr_domain_simplyConnectedSpace 4
  have H := d1_LocalSystem.transportFrame_coherent topBettiL origin
    (fun m ↦ LinearEquiv.refl ℚ (topBettiL.fiber m)) frame
    (fun m path ↦ by rw [hframe m path, LinearEquiv.refl_trans]) γ
  simpa only [LinearEquiv.refl_symm, LinearEquiv.refl_trans] using H

/-- **PD4 supply (marking).** `G34PD4LatticeCylinderMark` holds: a continuous map of complex points
of G34 fibres compatible in degree one with the fixed dual local system along a path class is
compatible with `mark8` along it. Source: Hatcher, Algebraic Topology (2002), §3.2, naturality of
the cup product (citation not checked against the text). -/
theorem g34_pd4_supply : G34PDBridge.G34PD4LatticeCylinderMark :=
  G34PD4LatticeCylinder.g34_latticeCylinder_hmark

end HodgeLean.Foundations.Program.G34Native.G34PDSupply

#print axioms HodgeLean.Foundations.Program.G34Native.G34PDSupply.flatFibreMap_subschemeι_ker
#print axioms HodgeLean.Foundations.Program.G34Native.G34PDSupply.imageCycle_eq_of_ker_eq
#print axioms HodgeLean.Foundations.Program.G34Native.G34PDSupply.g34_pd1_supply
#print axioms HodgeLean.Foundations.Program.G34Native.G34PDSupply.g34_pd3eq_supply
#print axioms HodgeLean.Foundations.Program.G34Native.G34PDSupply.g34_pd3nat_supply
#print axioms HodgeLean.Foundations.Program.G34Native.G34PDSupply.g34_pd4_supply
#print axioms HodgeLean.Foundations.Program.G34Native.G34PDSupply.g34_pd6_supply
