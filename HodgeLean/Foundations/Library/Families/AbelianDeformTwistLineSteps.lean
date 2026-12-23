module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistLineStepsProofs

/-! The unit 6 identity of unit 17 (piece 17c of the SM.b split). The line coordinate of
the logarithmic-derivative class of a deformation class is the wedge of its twist coordinate
with the closed-fibre logarithmic derivative of the line, for a line coordinate normalized
on lifted cup cocycles and a twist coordinate normalized on the derivation cocycles that
the tangent-point translations give. Consumer: `line_logDerivative_twist_coordinates_aux`
(`AbelianDeformTwistHandoffProofs.lean`, unit 17), at `line := T₉.line`, `twist := Q.twist`
and the cycle transported along the comparison `J`; also `exists_compatible_twist_coordinates_aux`
(same file) on the cover itself.

Not claimed: the existence of a line coordinate or a twist coordinate with these normalizations (the
producers of pieces 17b and 16 export bare existentials), and any statement about the product cover.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped TensorProduct
open Stacks.CategoryTheory.CechComplex (inter)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff

open AbelianDeformCohomology (structureCech structureSections cupComponent)
open AbelianDeformGluing (LiftAtlas MarkedSmoothLift derivationCech derivationPresheaf)
open AbelianDeformJointLift (wedgeTwist)
open AbelianDeformLine (idealCech idealPresheaf)
open AbelianDeformLineTwist (LiftCover)
open AbelianDeformPolarisation (Lie TranslationCocycle epsilonSection tangentPoint)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "CD[" f ";" π ";" K "]" => derivationCech (f ≫ σ[π]) (RingHom.ker π) K
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "front[" a "," b "]" =>
  Fin.castLE (Nat.succ_le_succ (Nat.le_add_right a b))
local notation "back[" a "," b "]" =>
  fun i : Fin (b + 1) => Fin.cast (Eq.symm (Nat.add_assoc a b 1)) (Fin.natAdd a i)

variable {k R' R : Type u} [Field k] [CommRing R'] [CommRing R] [Algebra k R'] [Algebra k R]

/-- Unit 6 identity. Let `line` send the class of an ideal 2-cycle whose components are
`l_s · a`, with `l_s` a lift of the closed-fibre cup component `x_{s₀s₁} · y_{s₁s₂}`, to
`[x] ∧ [y] ⊗ a` (`hline`), and let `twist` send the class of a derivation 1-cycle whose
component on each pair and affine `W` is `h ↦ y ⊗ a`, with `y` a lift of `x_{t₀t₁} · ∂_v h`,
to `([x] ⊗ v) ⊗ a` (`htwist`); here `∂_v h` is the `ε`-coefficient of the translate of `h`
by the tangent point of `v`, the translation that the closed-fibre cocycle `C` uses. Then
for every deformation 1-cycle `ξ` and every ideal 2-cycle `δ` representing the logarithmic
derivative of the line's transition units along `ξ`, `line [δ] = wedgeTwist C.onH (twist [ξ])`.
The binders `hle` and `hW` are inclusions of opens that always hold; they are quantified so
that the statement needs no proof terms. Consumer: `line_logDerivative_twist_coordinates_aux`
(`AbelianDeformTwistHandoffProofs.lean`, unit 17), with `line := T₉.line`, `twist := Q.twist`
and `δ` the cycle transported along `J`; also `exists_compatible_twist_coordinates_aux`.
Source: G34 v1.5, §2.1 `subsec:moduli` (TeX l.149) and Theorem `thm:transfer`
(TeX l.364-371), whose deformation input is this change of the line obstruction (locations
checked against source; the paper does not spell out the cocycle computation). -/
theorem line_logDerivative_eq_wedgeTwist
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (j : X ⟶ X)
    {K : X.OrderedAffineCover} (P : TwistClosedFibre (ρ : R →+* k) f j K)
    (A : LiftAtlas (π : R' →+* R) f K)
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    {L : MarkedSmoothLift f (π : R' →+* R)} (B : LiftCover A L)
    (g : Scheme.Modules.UnitCocycle K.U) (g₀ : Scheme.Modules.UnitCocycle P.cover.U)
    (hg₀ : Nonempty (Scheme.Modules.glueOfCocycle g₀ ≅
      (Scheme.Modules.pullback P.reduction).obj (Scheme.Modules.glueOfCocycle g)))
    (C : TranslationCocycle P.fibre P.group g₀)
    (line : letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
      (idealCech L.reduction B.cover).homology 2 →ₗ[ℤ]
        (⋀[k]^2 ((structureCech P.fibre P.cover).homology 1)) ⊗[k] RingHom.ker (π : R' →+* R))
    (hline : letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
      ∀ (x y : (structureCech P.fibre P.cover).cycles 1) (a : RingHom.ker (π : R' →+* R))
        (w : (idealCech L.reduction B.cover).cycles 2)
        (l : ∀ s : Fin 3 → P.cover.ι, Γ(L.Y, inter B.cover.U (P.index ∘ s)))
        (hle : ∀ s : Fin 3 → P.cover.ι,
          inter P.cover.U s ≤ (P.reduction ≫ L.reduction) ⁻¹ᵁ inter B.cover.U (P.index ∘ s)),
        (∀ s, ((P.reduction ≫ L.reduction).appLE (inter B.cover.U (P.index ∘ s))
            (inter P.cover.U s) (hle s)).hom (l s) =
          cupComponent (X := P.fibre) (K := P.cover) (a := 1) (b := 1) s
            ((cechπ P.cover.U (structureSections P.fibre) 1 (s ∘ front[1, 1])).hom
              (((structureCech P.fibre P.cover).iCycles 1).hom x))
            ((cechπ P.cover.U (structureSections P.fibre) 1 (s ∘ back[1, 1])).hom
              (((structureCech P.fibre P.cover).iCycles 1).hom y))) →
        (∀ s, ((cechπ B.cover.U (idealPresheaf L.reduction) 2 (P.index ∘ s)).hom
            (((idealCech L.reduction B.cover).iCycles 2).hom w)).val =
          letI := sectionAlg L.g (inter B.cover.U (P.index ∘ s))
          l s * algebraMap R' Γ(L.Y, inter B.cover.U (P.index ∘ s)) (a : R')) →
        line (((idealCech L.reduction B.cover).homologyπ 2).hom w) =
          exteriorPower.ιMulti k 2 ![((structureCech P.fibre P.cover).homologyπ 1).hom x,
            ((structureCech P.fibre P.cover).homologyπ 1).hom y] ⊗ₜ[k] a)
    (twist : letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
      (CD[f; (π : R' →+* R); K].homology 1) ≃ₗ[ℤ]
        (((structureCech P.fibre P.cover).homology 1 ⊗[k] Lie P.fibre P.group) ⊗[k]
          RingHom.ker (π : R' →+* R)))
    (htwist : letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
      ∀ (x : (structureCech P.fibre P.cover).cycles 1) (v : Lie P.fibre P.group)
        (a : RingHom.ker (π : R' →+* R)) (ξ : CD[f; (π : R' →+* R); K].cycles 1),
        (∀ (t : Fin 2 → P.cover.ι)
            (W : {W : X.Opens // W ≤ inter K.U (P.index ∘ t) ∧ IsAffineOpen W})
            (hW : P.reduction ⁻¹ᵁ W.val ≤ inter P.cover.U t)
            (h y : Γ(X, W.val)) (d : Γ(P.fibre.left, P.reduction ⁻¹ᵁ W.val)),
            (let pv := tangentPoint P.fibre P.group v
              let proj := pullback.fst P.fibre.hom (SquareZero.toBase k k)
              let tr := P.group.mulRight (SquareZero.toBase k k) ⟨pv.val, pv.property.1⟩
              let U₀ := P.reduction ⁻¹ᵁ W.val
              (tr.appLE U₀ (proj ⁻¹ᵁ U₀) (le_of_eq (C.opens_eq v U₀))).hom
                  ((P.reduction.app W.val).hom h) =
                (proj.app U₀).hom ((P.reduction.app W.val).hom h) +
                  epsilonSection P.fibre (proj ⁻¹ᵁ U₀) * (proj.app U₀).hom d) →
            (P.reduction.app W.val).hom y =
              (P.fibre.left.presheaf.map (homOfLE hW).op).hom
                ((cechπ P.cover.U (structureSections P.fibre) 1 t).hom
                  (((structureCech P.fibre P.cover).iCycles 1).hom x)) * d →
            letI := sectionAlg (f ≫ σ[(π : R' →+* R)]) W.val
            ((cechπ K.U (derivationPresheaf (f ≫ σ[(π : R' →+* R)])
                (RingHom.ker (π : R' →+* R))) 1 (P.index ∘ t)).hom
                ((CD[f; (π : R' →+* R); K].iCycles 1).hom ξ)).val W h =
              y ⊗ₜ[R'] a) →
        twist ((CD[f; (π : R' →+* R); K].homologyπ 1).hom ξ) =
          (((structureCech P.fibre P.cover).homologyπ 1).hom x ⊗ₜ[k] v) ⊗ₜ[k] a) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    ∀ (ξ : CD[f; (π : R' →+* R); K].cycles 1) (δ : (idealCech L.reduction B.cover).cycles 2),
      B.RepresentsLogDerivative (fun s => hAff s) g ξ δ →
      line (((idealCech L.reduction B.cover).homologyπ 2).hom δ) =
        wedgeTwist C.onH (twist ((CD[f; (π : R' →+* R); K].homologyπ 1).hom ξ)) :=
  line_logDerivative_eq_wedgeTwist_aux π ρ hπ hsmall f j P A hAff B g g₀ hg₀ C line hline twist
    htwist

#print axioms line_logDerivative_eq_wedgeTwist

end HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff
