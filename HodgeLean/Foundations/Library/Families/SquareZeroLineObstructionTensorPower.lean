module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftLineObstruction
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowerFrames
import HodgeLean.Foundations.Library.Families.SquareZeroLineObstructionTensorPowerProofs

/-! # Tensor powers of the square-zero line obstruction

On a common frame cover, tensor power multiplies the additive obstruction by the
exponent. The line modules can belong to any square-zero closed immersion.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeLean.Foundations.Library.Families.SquareZeroLineObstructionTensorPower

open WeilModuliSmallLiftLineObstruction

open Scheme.Modules

/-- On the same cover, the transition ratio for the tensor powers has additive
obstruction equal to the exponent times the original additive obstruction.
Source: Stacks Project (2026), Lemma 37.4.1 (Tag 0C6R), for the units exact sequence. -/
public theorem squareZero_lineIso_obstruction_tensorPow
    {X X₀ : Scheme.{u}} (r : X₀ ⟶ X) [IsClosedImmersion r] (hr : r.ker ^ 2 = ⊥)
    {M N : X.Modules} {I : Type u} {U : I → X.Opens}
    {a : ∀ i, Γ(M, U i)} {b : ∀ i, Γ(N, U i)}
    (ha : ∀ i, IsFrameOn (a i) (U i)) (hb : ∀ i, IsFrameOn (b i) (U i))
    {cM cN c : UnitCocycle U}
    (hM : FrameTransitions a cM) (hN : FrameTransitions b cN)
    (hc : ∀ i j, c.u i j * cN.u i j = cM.u i j)
    (hred : ∀ i j, (r.app (U i ⊓ U j)).hom (c.u i j) = 1) (k : ℕ) :
    ∃ cM' cN' c' : UnitCocycle U,
      FrameTransitions (fun i => tensorPowSection (a i) k) cM' ∧
      FrameTransitions (fun i => tensorPowSection (b i) k) cN' ∧
      (∀ i j, c'.u i j * cN'.u i j = cM'.u i j) ∧
      (∀ i j, (r.app (U i ⊓ U j)).hom (c'.u i j) = 1) ∧
      ∀ i j, c'.u i j - 1 = k • (c.u i j - 1) :=
  squareZero_lineIso_obstruction_tensorPow_aux r hr ha hb hM hN hc hred k

#print axioms squareZero_lineIso_obstruction_tensorPow

end HodgeLean.Foundations.Library.Families.SquareZeroLineObstructionTensorPower
