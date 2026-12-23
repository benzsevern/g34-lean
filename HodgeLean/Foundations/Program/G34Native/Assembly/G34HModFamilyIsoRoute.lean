module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModFamilyIso
public import HodgeLean.Foundations.Library.Families.RelativeTorusTrivialization
public import HodgeLean.Foundations.Program.G34Native.AlgebraicModuliCarrierDefs

/-! # H-mod family comparison: the route through the library trivialization

`g34HModFamilyFibreIso_of_marked`: for H-mod data over a smooth `M` with `q` continuous, if the
data condition `G34FibreIsoMarked` holds for every fibre transport `φ` normalized at `origin` that
comes with a trivialization of the pulled-back family, then `G34HModFamilyFibreIso` holds. It is
an implication from the library statement `relTorus_pullback_trivialization` and
`g34HModFamilyFibreIso_of_trivialization`; `B` is contractible (`contractibleSpace_domain`).

`g34HModFamilyFibreIso_of_carrier` (the final supplier): the same at the four fields
`C.M`, `C.A`, `C.q`, `C.fibreIso` of an H-mod carrier `C : AlgebraicModuliCarrier`, whose
continuity of `C.q` is part of `C.holomorphic`. The carrier of the paper (ℳ = Γ(ℓ)\ℋₙ, its
universal abelian scheme, the base map and the fibre isomorphisms) is H-mod's units HM-A1, HM-A2u,
HM-B3, not constructed. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

namespace G34HModFamilyIso

set_option maxHeartbeats 400000 in
/-- **H-mod family comparison from the data condition.** Over a smooth `M`, with `q` continuous,
the data condition for every normalized fibre transport of a trivialization of the pulled-back
family gives `G34HModFamilyFibreIso`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §6, Lemma 6.1 (lem:locus,
TeX l.355-361; checked against source); `relTorus_pullback_trivialization`,
`g34HModFamilyFibreIso_of_trivialization`. -/
theorem g34HModFamilyFibreIso_of_marked (M : Over (Spec (CommRingCat.of ℂ))) [Smooth M.hom]
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (hq : Continuous q)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (hMarked : ∀ φ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
        ComplexPoint (b1_complexFiber relativeA (q m)).total,
      φ origin = Homeomorph.refl _ →
      (∃ Φ : B × ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
          {x : B × ComplexPoint (Over.mk (relativeA.total.hom ≫ M.hom)) //
            Point.map (G34PDBridge.totalProj M relativeA) x.2 = q x.1},
        ∀ m y, (Φ (m, y)).1 = (m, G34PDBridge.fibreIncl M relativeA (q m) (φ m y))) →
      G34FibreIsoMarked M relativeA q fibreIso φ) :
    G34PDBridge.G34HModFamilyFibreIso M relativeA q fibreIso := by
  letI := contractibleSpace_domain
  obtain ⟨φ, Φ, h0, hΦ⟩ :=
    Library.Families.relTorus_pullback_trivialization M relativeA q hq origin
  exact g34HModFamilyFibreIso_of_trivialization M relativeA q fibreIso φ Φ hΦ
    (hMarked φ h0 ⟨Φ, hΦ⟩)

set_option maxHeartbeats 400000 in
/-- **Final supplier at an H-mod carrier.** For a carrier `C` over `B` of the G34 fibres with
smooth `C.M`, the data condition for every normalized fibre transport of a trivialization gives
`G34HModFamilyFibreIso` at `C.M`, `C.A`, `C.q`, `C.fibreIso`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §2.2 subsec:moduli (TeX l.150)
and §6, Lemma 6.1 (lem:locus, TeX l.355-361; checked against source);
`g34HModFamilyFibreIso_of_marked`, `AlgebraicModuliCarrier.holomorphic`. -/
theorem g34HModFamilyFibreIso_of_carrier
    (C : AlgebraicModuliCarrier (Fin (4 ^ 2) → ℂ) B (fun m ↦ ((F).univ m).X))
    [Smooth C.M.hom]
    (hMarked : ∀ φ : ∀ m : B, ComplexPoint (b1_complexFiber C.A (C.q origin)).total ≃ₜ
        ComplexPoint (b1_complexFiber C.A (C.q m)).total,
      φ origin = Homeomorph.refl _ →
      (∃ Φ : B × ComplexPoint (b1_complexFiber C.A (C.q origin)).total ≃ₜ
          {x : B × ComplexPoint (Over.mk (C.A.total.hom ≫ C.M.hom)) //
            Point.map (G34PDBridge.totalProj C.M C.A) x.2 = C.q x.1},
        ∀ m y, (Φ (m, y)).1 = (m, G34PDBridge.fibreIncl C.M C.A (C.q m) (φ m y))) →
      G34FibreIsoMarked C.M C.A C.q C.fibreIso φ) :
    G34PDBridge.G34HModFamilyFibreIso C.M C.A C.q C.fibreIso :=
  g34HModFamilyFibreIso_of_marked C.M C.A C.q C.holomorphic.1 C.fibreIso hMarked

end G34HModFamilyIso

end HodgeLean.Foundations.Program.G34Native
