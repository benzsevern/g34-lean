module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistCycleStepsProofs

/-! The two cycle-existence steps of unit 17c, piece B (SM.b). Step c3: every closed-fibre
1-cycle `x`, tangent vector `v` and ideal element `a` give a derivation 1-cycle with the twist
normalization at `(x, v, a)`. Step c4: such a derivation cycle and a closed-fibre
logarithmic-derivative cycle `c` of `v` give an ideal 2-cycle that represents the logarithmic
derivative of the line along it, with the cup normalization at `(x, c, a)`. Consumer: the
private step `line_logDerivative_eq_wedgeTwist_of_steps` (`AbelianDeformTwistLineStepsProofs.lean`),
which assembles `line_logDerivative_eq_wedgeTwist_aux` (unit 17c) from these two steps and two
more (the class step and the closed-fibre logarithmic-derivative step, piece A).

Not claimed: anything about the class of the cycles beyond their components, the other two
steps of unit 17c, or uniqueness of the cycles. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped TensorProduct
open Stacks.CategoryTheory.CechComplex (inter)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff

open AbelianDeformCohomology (structureCech structureSections cupComponent)
open AbelianDeformGluing (LiftAtlas MarkedSmoothLift derivationCech derivationPresheaf)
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

/-- Step c3 of unit 17c (the `htwistCycle` step). For a small extension `π` (with
`ker π · ker (ρ ∘ π) = 0`), a closed-fibre 1-cycle `x`, a tangent vector `v` and `a ∈ ker π`, there
is a derivation 1-cycle `ξ` of the twist normalization: on each pair `t` of the fibre cover and each
affine `W` below the matching intersection of `K`, `ξ` sends `h` to `y ⊗ a` whenever the translate
of the reduction of `h` by the tangent point of `v` is `h + ε d` and the reduction of `y` is
`x_t · d`. So the component is `h ↦ lift(x_t · ∂_v h) ⊗ a`, the translation-invariant vector field
of `v` times `x`, lifted and tensored with `a`; `hsmall` and `hπ` make the lift immaterial. The
binders `hW`, `y` and `d` are quantified so that the statement needs no proof terms or choices.
Consumer: `line_logDerivative_eq_wedgeTwist_of_steps` (`AbelianDeformTwistLineStepsProofs.lean`,
unit 17c), at each `(x, v, a)` of a pure twist. Paper: G34 v1.5 (weil-qsqrt3-v1.5.tex), proof of
Theorem `thm:transfer`, TeX l.369 (period map of rank `n²` over a polydisc `D` with an analytic
family of covers); this cycle step is not stated there. bookkeeping: paper silent. Source:
Edixhoven–van der Geer–Moonen, *Abelian Varieties* (2011), Ch. III, Prop. 3.15 (invariant vector
fields trivialize the tangent sheaf; as cited for `translation_trivializes_derivationPresheaf_exp`,
citation not checked against the text), and Hartshorne, *Deformation Theory* (GTM 257, Springer
2010), Prop. 3.6 (derivations are maps out of the differentials; as cited at
`AbelianDeformInvariantDifferentials.lean:88`, checked against source there). -/
theorem exists_twistNormalized_derivation_cycle
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (j : X ⟶ X)
    {K : X.OrderedAffineCover} (P : TwistClosedFibre (ρ : R →+* k) f j K)
    {g₀ : Scheme.Modules.UnitCocycle P.cover.U} (C : TranslationCocycle P.fibre P.group g₀)
    (x : (structureCech P.fibre P.cover).cycles 1) (v : Lie P.fibre P.group)
    (a : RingHom.ker (π : R' →+* R)) :
    ∃ ξ : CD[f; (π : R' →+* R); K].cycles 1,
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
            y ⊗ₜ[R'] a) :=
  exists_twistNormalized_derivation_cycle_aux π ρ hπ hsmall f j P C x v a

/-- Step c4 of unit 17c (the `hidealCycle` step). Let `ξ` be a derivation 1-cycle of the twist
normalization at `(x, v, a)` (`hξ`, the conclusion of step c3) and `c` a closed-fibre 1-cycle whose
components are the logarithmic derivatives along `v` of the reduced transition units of `g` (`hc`:
the translate of `u` is `(1 + ε c_t) u`). Then there is an ideal 2-cycle `δ` that represents the
logarithmic derivative of `g` along `ξ`, together with lifts `l s` of the closed-fibre cup
components `x_{s₀s₁} · c_{s₁s₂}` such that `δ_s = l s · a`: the two premises of the cup
normalization of the line coordinate. The binders `hle` are inclusions of opens that always hold;
they are quantified so that the statement needs no proof terms. Consumer:
`line_logDerivative_eq_wedgeTwist_of_steps` (`AbelianDeformTwistLineStepsProofs.lean`, unit 17c), at
the cycle of step c3 and the cycle `c` of the closed-fibre step. Paper: G34 v1.5
(weil-qsqrt3-v1.5.tex), proof of Theorem `thm:transfer`, TeX l.369 (period map of rank `n²` over a
polydisc `D` with an analytic family of covers); this cycle step is not stated there. bookkeeping:
paper silent. Source: Hartshorne, *Deformation Theory* (GTM 257, Springer 2010), Thm. 6.4(a) (the
obstruction to extending a line over a small extension is a class in `H²(J ⊗ 𝒪_X)`) and Ex. 10.6(c)
(its value for a deformation of class `ξ` is a cup product with the logarithmic derivative of the
line); both, checked against source there. -/
theorem exists_cupNormalized_logDerivative_cycle
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (j : X ⟶ X)
    {K : X.OrderedAffineCover} (P : TwistClosedFibre (ρ : R →+* k) f j K)
    (A : LiftAtlas (π : R' →+* R) f K)
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    {L : MarkedSmoothLift f (π : R' →+* R)} (B : LiftCover A L)
    (g : Scheme.Modules.UnitCocycle K.U)
    {g₀ : Scheme.Modules.UnitCocycle P.cover.U} (C : TranslationCocycle P.fibre P.group g₀)
    (x : (structureCech P.fibre P.cover).cycles 1) (v : Lie P.fibre P.group)
    (a : RingHom.ker (π : R' →+* R)) (ξ : CD[f; (π : R' →+* R); K].cycles 1)
    (c : (structureCech P.fibre P.cover).cycles 1)
    (hξ : ∀ (t : Fin 2 → P.cover.ι)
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
          y ⊗ₜ[R'] a)
    (hc : ∀ (t : Fin 2 → P.cover.ι)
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
              (proj.app U₀).hom unit)) :
    ∃ (δ : (idealCech L.reduction B.cover).cycles 2)
      (l : ∀ s : Fin 3 → P.cover.ι, Γ(L.Y, inter B.cover.U (P.index ∘ s)))
      (hle : ∀ s : Fin 3 → P.cover.ι,
        inter P.cover.U s ≤ (P.reduction ≫ L.reduction) ⁻¹ᵁ inter B.cover.U (P.index ∘ s)),
      B.RepresentsLogDerivative (fun s => hAff s) g ξ δ ∧
      (∀ s, ((P.reduction ≫ L.reduction).appLE (inter B.cover.U (P.index ∘ s))
          (inter P.cover.U s) (hle s)).hom (l s) =
        cupComponent (X := P.fibre) (K := P.cover) (a := 1) (b := 1) s
          ((cechπ P.cover.U (structureSections P.fibre) 1 (s ∘ front[1, 1])).hom
            (((structureCech P.fibre P.cover).iCycles 1).hom x))
          ((cechπ P.cover.U (structureSections P.fibre) 1 (s ∘ back[1, 1])).hom
            (((structureCech P.fibre P.cover).iCycles 1).hom c))) ∧
      (∀ s, ((cechπ B.cover.U (idealPresheaf L.reduction) 2 (P.index ∘ s)).hom
          (((idealCech L.reduction B.cover).iCycles 2).hom δ)).val =
        letI := sectionAlg L.g (inter B.cover.U (P.index ∘ s))
        l s * algebraMap R' Γ(L.Y, inter B.cover.U (P.index ∘ s)) (a : R')) :=
  exists_cupNormalized_logDerivative_cycle_aux π ρ hπ hsmall f j P A hAff B g C x v a ξ c hξ hc

#print axioms exists_twistNormalized_derivation_cycle
#print axioms exists_cupNormalized_logDerivative_cycle

end HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff
