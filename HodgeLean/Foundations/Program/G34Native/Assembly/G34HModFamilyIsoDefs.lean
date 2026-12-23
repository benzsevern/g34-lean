module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PDBridgeDefs
public import HodgeLean.Foundations.Library.Families.RelativeTorusPeriodTransfer

/-! # H-mod family comparison: the data condition and the fibre frames

Definitions for the family isomorphism over `ℳ`:
- `g34TorusFrame m`, a homeomorphism `ℝ¹⁶/ℤ¹⁶ ≃ₜ X_m(ℂ)` of the G34 fibre from the S12
  uniformization (`complexPointTorusHomeomorph`) and `dim X_m = 8`;
- `g34FibreTransport`, the homeomorphism `X_origin(ℂ) ≃ₜ X_m(ℂ)` obtained from a fibre transport
  `φ m : A_{q origin}(ℂ) ≃ₜ A_{q m}(ℂ)` of the pulled-back family through `fibreIso`;
- `G34FibreIsoMarked`, the condition on the H-mod data `(relativeA, q, fibreIso)` together with
  `φ`: every `g34FibreTransport m` carries the fixed integral period marking at `origin` to the
  one at `m` in degree one (periods of `ψ_m^* x` at `μ_origin l` equal periods of `x` at `μ_m l`).

DEPARTS: paper silent (lem:locus, TeX l.352-362, takes the family `A` over `M` and its pullback
without comparing fibres topologically); `G34FibreIsoMarked` is the added condition under which
`G34PDBridge.G34HModFamilyFibreIso` follows from a trivialization of the pulled-back family.
Without it the proposition can fail for the same `M`, `relativeA`, `q`: precomposing `fibreIso m`
with `[-1]` on part of `B` changes the sign of the degree-one transport there. -/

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

namespace G34HModFamilyIso

/-- `2 · dim X_m = 16` for every G34 fibre.
Source: `wtr_PolarizedWeil.dim_eq` at `(F).member m`. -/
theorem two_mul_dim_eq (m : B) : 2 * dim ((F).univ m).X.left = 16 := by
  rw [((F).member m).polarized.dim_eq]

/-- A homeomorphism of `ℝ¹⁶/ℤ¹⁶` with the complex points of the G34 fibre at `m`: the inverse of
the S12 uniformization, after reindexing `Fin (2 · dim X_m) ≃ Fin 16`.
Source: `complexPointTorusHomeomorph` (Birkenhake–Lange, Complex Abelian Varieties, 2nd ed.
(2004), §1.1, citation not checked against the text); `two_mul_dim_eq`. -/
def g34TorusFrame (m : B) : G34PDBridge.G34Torus ≃ₜ ComplexPoint ((F).univ m).X :=
  (Homeomorph.piCongrLeft (Y := fun _ : Fin 16 ↦ UnitAddCircle)
      (finCongr (two_mul_dim_eq m))).symm.trans
    (complexPointTorusHomeomorph ((F).univ m).X (dim ((F).univ m).X.left)).symm

example (m : B) : G34PDBridge.G34Torus ≃ₜ ComplexPoint ((F).univ m).X := g34TorusFrame m

/-- The homeomorphism `X_origin(ℂ) ≃ₜ X_m(ℂ)` given by a fibre transport `φ` of the pulled-back
family, read through `fibreIso` at both ends.
Source: `Point.isoMapHomeomorph` (upstream `ComplexPoint`). -/
def g34FibreTransport (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (φ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total) (m : B) :
    ComplexPoint ((F).univ origin).X ≃ₜ ComplexPoint ((F).univ m).X :=
  ((Point.isoMapHomeomorph (fibreIso origin).symm).trans (φ m)).trans
    (Point.isoMapHomeomorph (fibreIso m))

example (M : Over (Spec (CommRingCat.of ℂ))) (relativeA : RelativeAbelianScheme M.left)
    (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (φ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total) (m : B)
    (y : ComplexPoint ((F).univ origin).X) :
    g34FibreTransport M relativeA q fibreIso φ m y =
      Point.map (fibreIso m).hom (φ m (Point.map (fibreIso origin).inv y)) := rfl

/-- **The data condition (H-mod).** The fibre transports `g34FibreTransport m`, built from a fibre
transport `φ` of the pulled-back family and `fibreIso`, carry the fixed integral period marking at
`origin` to the one at `m` in degree one. Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd
ed. (2004), §1.1 (`H¹(X, ℤ) = Hom(Λ, ℤ)`, citation not checked against the text); Voisin, Hodge
Theory and Complex Algebraic Geometry I, 2002, §9.1 (the local system `R¹f_*ℤ` of a family, citation
not checked against the text); `weilPeriodIntegralMarking`. -/
def G34FibreIsoMarked (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X)
    (φ : ∀ m : B, ComplexPoint (b1_complexFiber relativeA (q origin)).total ≃ₜ
      ComplexPoint (b1_complexFiber relativeA (q m)).total) : Prop :=
  ∀ (m : B) (x : HQ ((F).univ m).X 1) (l : weil_period_Lattice (Fin 4 ⊕ Fin 4)),
    abelianPeriodEquiv ((F).univ origin).X
        (HodgeLean.Topology.RationalSheafComparison.sheafPullback
          (homeoHom (g34FibreTransport M relativeA q fibreIso φ m)) 1 x)
        (FixedMarkings origin l) =
      abelianPeriodEquiv ((F).univ m).X x (FixedMarkings m l)

end G34HModFamilyIso

end HodgeLean.Foundations.Program.G34Native
