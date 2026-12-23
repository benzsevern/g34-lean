module

public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationDefs

/-! First-order frames on the split thickening `X ×_k Spec k[ε]`: local frames over the preimages of
an ordered affine cover whose change of frame on each overlap is `1 + ε z` for a Čech 1-cochain `z`
of the structure sheaf of the closed fibre. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.CategoryTheory.CechComplex (inter interπ)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

open AbelianDeformCohomology (structureCech structureSections)

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "t" => SquareZero.toBase k k

/-- Frames `m i` of a module `M` on the split thickening over the preimages of the charts of `K`,
whose change of frame on each ordered overlap `ij` is `1 + ε z_ij`: the restriction of `m (ij 1)`
is `1 + ε z_ij` times the restriction of `m (ij 0)`.
Source: Hartshorne, *Deformation Theory*, GTM 257 (2010), Ch. 1, Proposition 2.6 (lifts of a line
bundle to `X × Spec k[ε]` through the truncated exponential `c ↦ 1 + εc`), checked against
source; NYLL port, `Scheme.Modules.IsFrameOn` (local frames). -/
def FirstOrderFrames (X : Over B) (K : X.left.OrderedAffineCover)
    {M : (pullback X.hom t).Modules} (m : ∀ i, Γ(M, pullback.fst X.hom t ⁻¹ᵁ K.U i))
    (z : (structureCech X K).X 1) : Prop :=
  (∀ i, Scheme.Modules.IsFrameOn (m i) (pullback.fst X.hom t ⁻¹ᵁ K.U i)) ∧
    ∀ ij : Fin 2 → K.ι,
      M.presheaf.map (homOfLE ((pullback.fst X.hom t).preimage_mono
          (leOfHom (interπ K.U ij 1)))).op (m (ij 1)) =
        (1 + epsilonSection X (pullback.fst X.hom t ⁻¹ᵁ inter K.U ij) *
            ((pullback.fst X.hom t).app (inter K.U ij)).hom
              ((Stacks.CategoryTheory.CechComplex.π K.U (structureSections X) 1 ij).hom z)) •
          M.presheaf.map (homOfLE ((pullback.fst X.hom t).preimage_mono
            (leOfHom (interπ K.U ij 0)))).op (m (ij 0))

example (X : Over B) (K : X.left.OrderedAffineCover) {M : (pullback X.hom t).Modules}
    (m : ∀ i, Γ(M, pullback.fst X.hom t ⁻¹ᵁ K.U i)) (z : (structureCech X K).X 1)
    (h : FirstOrderFrames X K m z) (i : K.ι) :
    Scheme.Modules.IsFrameOn (m i) (pullback.fst X.hom t ⁻¹ᵁ K.U i) :=
  h.1 i

#print axioms FirstOrderFrames

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
