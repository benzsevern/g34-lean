module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModFamilyIsoDefs

/-! # A2-W, U2: the marked comparison of H-mod data (definitions)

PAPER: weil-qsqrt3-v1.5.tex lem:locus l.354-360 (the family over `ℳ` and its pullback).

- `markedComparison`: for H-mod data `(M, relativeA, q, fibreIso)` and a fibre transport `φ`, the periods at the
  fixed marking at `origin` of the transport to `origin` of the class at `m` with marked periods `f`.
- `ComparisonLocallyConstant`: for every normalized fibre transport of a trivialization, the marked comparison is
  locally constant on `B`. Binder 28 (`hMarked`) of the route (ii) supplier reduces to it
  (`hMarked_of_comparisonLocallyConstant`, `G34PaperModuliA2W.lean`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Adapters
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hilbert.FlatFamilyFibreClassProps (homeoHom)

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)
local macro "FixedMarkings" : term =>
  `(weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ boundary_g34_universalFamily_fibres)

namespace G34PaperModuliA2W

open G34HModFamilyIso

/-- U2 Defs: the marked comparison at `m`. For a marked class `f` (periods on the fixed lattice), the periods at the
fixed marking at `origin` of the transport by `g34FibreTransport m` of the class at `m` with marked periods `f`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6 lem:locus l.354-360 (checked against source); Birkenhake–Lange,
*Complex Abelian Varieties*, 2nd ed. (2004), §1.1 (`H¹(X, ℤ) = Hom(Λ, ℤ)`, citation not checked against the text);
`G34HModFamilyIso.G34FibreIsoMarked`. -/
def markedComparison (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (φ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total) (m : B) :
    (weil_period_Lattice (Fin 4 ⊕ Fin 4) →+ ℚ) → weil_period_Lattice (Fin 4 ⊕ Fin 4) → ℚ :=
  fun f l ↦ abelianPeriodEquiv ((F).univ origin).X
    (HodgeLean.Topology.RationalSheafComparison.sheafPullback
      (homeoHom (g34FibreTransport M relativeA q fibreIso φ m)) 1
      ((abelianPeriodEquiv ((F).univ m).X).symm (f.comp (FixedMarkings m).symm.toAddMonoidHom)))
    (FixedMarkings origin l)

/-- U2 Defs: for every normalized fibre transport of a trivialization, the marked comparison is locally constant on
`B`. Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6 lem:locus l.354-360 (checked against source); Voisin, *Hodge
Theory and Complex Algebraic Geometry I* (2002), §9.1 (the local system `R¹f_*ℤ` of a family, citation not checked
against the text); `markedComparison`. -/
def ComparisonLocallyConstant (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X) : Prop :=
  ∀ φ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total,
    φ origin = Homeomorph.refl _ →
    (∃ Φ : B × ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
        {x : B × ComplexPoint (Over.mk (relativeA.total.hom ≫ M.hom)) //
          Point.map (G34PDBridge.totalProj M relativeA) x.2 = q x.1},
      ∀ m y, (Φ (m, y)).1 = (m, G34PDBridge.fibreIncl M relativeA (q m) (φ m y))) →
    IsLocallyConstant (markedComparison M relativeA q fibreIso φ)

end G34PaperModuliA2W

end HodgeLean.Foundations.Program.G34Native
