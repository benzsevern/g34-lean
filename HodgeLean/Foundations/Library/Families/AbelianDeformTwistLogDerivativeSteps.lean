module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistLogDerivativeStepsProofs

/-! The two logarithmic-derivative steps of the unit 6 identity of unit 17 (piece 17c, part A).
(1) Class descent: two ideal 2-cycles that represent the logarithmic derivative of one unit
cocycle along two homologous derivation 1-cycles have the same class. (2) Reduced
representative: for a closed-fibre line cocycle `g₀` whose glued sheaf is the pullback of the
sheaf glued from `g`, and a translation cocycle `C` of `g₀`, each tangent vector `v` has a
closed-fibre 1-cycle of class `C.onH v` that normalizes the reduced transition units of `g`
under the tangent-point translation. Consumer: the private assembly
`line_logDerivative_eq_wedgeTwist_of_steps` (`AbelianDeformTwistLineStepsProofs.lean`), which
reduces `line_logDerivative_eq_wedgeTwist_aux` (same file) to these two steps and two more.

Not claimed: the existence of a logarithmic-derivative 2-cycle (that is the private step
`exists_logDerivative_cycle` of `AbelianDeformLineTwistProofs.lean`, under `B.Realizes e`), the
twist and cup normalizations of the other two steps of the assembly, and any statement about
the product cover. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open Stacks.CategoryTheory.CechComplex (inter)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff

open AbelianDeformCohomology (structureCech structureSections)
open AbelianDeformGluing (LiftAtlas MarkedSmoothLift derivationCech)
open AbelianDeformLine (idealCech)
open AbelianDeformLineTwist (LiftCover)
open AbelianDeformPolarisation (Lie TranslationCocycle epsilonSection tangentPoint)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "CD[" f ";" π ";" K "]" => derivationCech (f ≫ σ[π]) (RingHom.ker π) K
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

/-- Class descent of the logarithmic derivative. Let the kernel `I` of `π` square to zero. If the
ideal 2-cycles `δ` and `δ'` represent the logarithmic derivative of the unit cocycle `g` along the
derivation 1-cycles `ξ` and `ξ'` (`B.RepresentsLogDerivative`: on each triple `s`, the chart-`s₀`
coefficient of `δ_s` is `g₁₂⁻¹ ξ_{s₀s₁}(g₁₂)`), and `[ξ] = [ξ']`, then `[δ] = [δ']`. Route: if
`ξ - ξ' = dη`, the ideal 1-cochain with chart-`i` coefficient `g_{ij}⁻¹ η_i(g_{ij})` has coboundary
`δ - δ'`, by the cocycle identity of `g` and the Leibniz rule; `I² = 0` makes the ideal coefficient
independent of the chart. Consumer: the hypothesis `hdesc` of the private assembly
`line_logDerivative_eq_wedgeTwist_of_steps` (`AbelianDeformTwistLineStepsProofs.lean`), at
`π := (π : R' →+* R)`, with `I² = 0` from its `hsmall`. Source: G34 v1.5, Theorem `thm:transfer`,
proof, TeX l.369 (the period map of rank `n²` over a polydisc `D` with an analytic family of covers;
checked against source). bookkeeping: paper silent (the paper does not state the cocycle
computation). Standard source (citation not checked against the text): Hartshorne, Algebraic
Geometry (GTM 52, 1977), Ch. III, Ex. 4.5 (`Pic X` is `H¹(X, 𝒪_X^*)`) and Ex. 7.4(c) (the
homomorphism `dlog`), as combined in Ch. V, Ex. 1.8 (the `dlog` class of a line bundle; here it is
contracted with the derivation class). -/
theorem logDerivative_homology_eq_of_homology_eq
    {R' R : Type u} [CommRing R'] [CommRing R]
    (π : R' →+* R) (hsq : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    {K : X.OrderedAffineCover} (A : LiftAtlas π f K)
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    {L : MarkedSmoothLift f π} (B : LiftCover A L)
    (g : Scheme.Modules.UnitCocycle K.U)
    (ξ ξ' : CD[f; π; K].cycles 1) (δ δ' : (idealCech L.reduction B.cover).cycles 2)
    (hδ : B.RepresentsLogDerivative (fun s => hAff s) g ξ δ)
    (hδ' : B.RepresentsLogDerivative (fun s => hAff s) g ξ' δ')
    (hξ : (CD[f; π; K].homologyπ 1).hom ξ = (CD[f; π; K].homologyπ 1).hom ξ') :
    ((idealCech L.reduction B.cover).homologyπ 2).hom δ =
      ((idealCech L.reduction B.cover).homologyπ 2).hom δ' :=
  logDerivative_homology_eq_of_homology_eq_aux π hsq f A hAff B g ξ ξ' δ δ' hδ hδ' hξ

/-- Reduced representative of the closed-fibre logarithmic derivative. Let `g₀` be a unit cocycle on
the closed-fibre cover whose glued sheaf is isomorphic to the pullback along `P.reduction` of the
sheaf glued from `g`, and let `C` be a translation cocycle of `g₀`. Then for each tangent vector `v`
there is a closed-fibre 1-cycle `c` of class `C.onH v` such that on each pair `t` of the
closed-fibre cover the reduction `u` of `g_{t₀t₁}` (indices through `P.index`) has translate
`tr^* u = (1 + ε c_t) u` under the tangent-point translation of `v` (the shape of
`TranslationCocycle.on_overlap`). Route: the isomorphism gives units `h_i` on the cover with
`red^* g = h · g₀ · h⁻¹`, and `c = C.cycles v - d(h⁻¹ ∂_v h)`, where `tr^* h = (1 + ε h⁻¹ ∂_v h) h`.
The binder `hle` is an inclusion of opens that always holds; it is quantified so that the statement
needs no proof term. Consumer: the hypothesis `hlogDerivative` of the private assembly
`line_logDerivative_eq_wedgeTwist_of_steps` (`AbelianDeformTwistLineStepsProofs.lean`), at
`ρ := (ρ : R →+* k)`, for each `v`. Source: G34 v1.5, Theorem `thm:transfer`, proof, TeX l.369 (the
period map of rank `n²` over a polydisc `D` with an analytic family of covers; checked against
source). bookkeeping: paper silent (the paper does not state the cocycle computation). Standard
source (citation not checked against the text): Hartshorne, Algebraic Geometry (GTM 52, 1977), Ch.
III, Ex. 4.5 (isomorphic line bundles have cohomologous transition cocycles, `Pic X = H¹(X, 𝒪_X^*)`)
and Ex. 7.4(c) (the homomorphism `dlog`). -/
theorem exists_reduced_logDerivative_cycle
    {k R : Type u} [Field k] [CommRing R] (ρ : R →+* k)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (j : X ⟶ X)
    {K : X.OrderedAffineCover} (P : TwistClosedFibre ρ f j K)
    (g : Scheme.Modules.UnitCocycle K.U) (g₀ : Scheme.Modules.UnitCocycle P.cover.U)
    (hg₀ : Nonempty (Scheme.Modules.glueOfCocycle g₀ ≅
      (Scheme.Modules.pullback P.reduction).obj (Scheme.Modules.glueOfCocycle g)))
    (C : TranslationCocycle P.fibre P.group g₀) (v : Lie P.fibre P.group) :
    ∃ c : (structureCech P.fibre P.cover).cycles 1,
      ((structureCech P.fibre P.cover).homologyπ 1).hom c = C.onH v ∧
      (∀ (t : Fin 2 → P.cover.ι)
          (hle : inter P.cover.U t ≤
            P.reduction ⁻¹ᵁ (K.U (P.index (t 0)) ⊓ K.U (P.index (t 1)))),
          (let pv := tangentPoint P.fibre P.group v
           let proj := pullback.fst P.fibre.hom (SquareZero.toBase k k)
           let tr := P.group.mulRight (SquareZero.toBase k k) ⟨pv.val, pv.property.1⟩
           let U₀ := inter P.cover.U t
           let unit := (P.reduction.appLE _ U₀ hle).hom (g.u (P.index (t 0)) (P.index (t 1)))
           let c₀ := (cechπ P.cover.U (structureSections P.fibre) 1 t).hom
              (((structureCech P.fibre P.cover).iCycles 1).hom c)
           (tr.appLE U₀ (proj ⁻¹ᵁ U₀) (le_of_eq (C.opens_eq v U₀))).hom unit =
              (1 + epsilonSection P.fibre (proj ⁻¹ᵁ U₀) * (proj.app U₀).hom c₀) *
                (proj.app U₀).hom unit)) :=
  exists_reduced_logDerivative_cycle_aux ρ f j P g g₀ hg₀ C v

#print axioms logDerivative_homology_eq_of_homology_eq
#print axioms exists_reduced_logDerivative_cycle

end HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff
