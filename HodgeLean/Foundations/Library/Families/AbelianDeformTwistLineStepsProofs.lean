module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoffDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformTwistCycleSteps
import HodgeLean.Foundations.Library.Families.AbelianDeformTwistLogDerivativeSteps
import HodgeLean.Foundations.Library.LinearAlgebra.WedgeComplementFrame

/-! Body of the unit 6 identity of unit 17 (piece 17c), from the four steps of pieces A and B.
For a line coordinate normalized on lifted cup cocycles and a twist coordinate normalized on
derivation cocycles built from the tangent-point translations, the line coordinate of the
logarithmic-derivative class is the wedge of the twist coordinate with the closed-fibre
logarithmic derivative. -/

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

/-- The unit 6 identity from four steps: the logarithmic-derivative cycle depends only on
the class of the derivation cycle (`logDerivative_homology_eq_of_homology_eq`, with `I² = 0`
from `hsmall`); for each `v` the reduction of `g` has a logarithmic-derivative cycle `c` along
the tangent-point translation, of class `C.onH v` (`exists_reduced_logDerivative_cycle`, from
`hg₀`); each `(x, v, a)` has a derivation cycle of the twist normalization
(`htwistCycle`); and such a derivation cycle has a logarithmic-derivative cycle with the cup
normalization at `x` and `c` (`hidealCycle`). The proof is the induction over pure tensors of
the twist coordinate. -/
private theorem line_logDerivative_eq_wedgeTwist_of_steps
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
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
          (((structureCech P.fibre P.cover).homologyπ 1).hom x ⊗ₜ[k] v) ⊗ₜ[k] a)
    (htwistCycle : ∀ (x : (structureCech P.fibre P.cover).cycles 1) (v : Lie P.fibre P.group)
        (a : RingHom.ker (π : R' →+* R)),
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
                y ⊗ₜ[R'] a))
    (hidealCycle : ∀ (x : (structureCech P.fibre P.cover).cycles 1) (v : Lie P.fibre P.group)
        (a : RingHom.ker (π : R' →+* R)) (ξ : CD[f; (π : R' →+* R); K].cycles 1)
        (c : (structureCech P.fibre P.cover).cycles 1),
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
                    (proj.app U₀).hom unit)) →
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
            l s * algebraMap R' Γ(L.Y, inter B.cover.U (P.index ∘ s)) (a : R'))) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    ∀ (ξ : CD[f; (π : R' →+* R); K].cycles 1) (δ : (idealCech L.reduction B.cover).cycles 2),
      B.RepresentsLogDerivative (fun s => hAff s) g ξ δ →
      line (((idealCech L.reduction B.cover).homologyπ 2).hom δ) =
        wedgeTwist C.onH (twist ((CD[f; (π : R' →+* R); K].homologyπ 1).hom ξ)) := by
  intro ξ δ hδ
  let _ : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
  have rep_add : ∀ (ξ₁ ξ₂ : CD[f; (π : R' →+* R); K].cycles 1)
      (δ₁ δ₂ : (idealCech L.reduction B.cover).cycles 2),
      B.RepresentsLogDerivative (fun s => hAff s) g ξ₁ δ₁ →
      B.RepresentsLogDerivative (fun s => hAff s) g ξ₂ δ₂ →
      B.RepresentsLogDerivative (fun s => hAff s) g (ξ₁ + ξ₂) (δ₁ + δ₂) := by
    intro ξ₁ ξ₂ δ₁ δ₂ h₁ h₂ s
    have e₁ := h₁ s
    have e₂ := h₂ s
    dsimp only at e₁ e₂ ⊢
    simp only [map_add]
    refine Eq.trans ?_ ((congrArg₂ (· + ·) e₁ e₂).trans ?_)
    · refine (congrArg
        (fun z : (idealPresheaf L.reduction).obj (Opposite.op (inter B.U s)) =>
          (B.sections s 0).hom z.val)
        (map_add (cechπ B.U (idealPresheaf L.reduction) 2 s).hom _ _)).trans ?_
      exact Eq.symm (map_add _ _ _).symm
    · exact (map_add _ _ _).symm.trans (congrArg _ (smul_add _ _ _).symm)
  let Q : ((structureCech P.fibre P.cover).homology 1 ⊗[k] Lie P.fibre P.group) ⊗[k]
      RingHom.ker (π : R' →+* R) → Prop := fun T =>
    ∃ (ξ' : CD[f; (π : R' →+* R); K].cycles 1) (δ' : (idealCech L.reduction B.cover).cycles 2),
      twist ((CD[f; (π : R' →+* R); K].homologyπ 1).hom ξ') = T ∧
        B.RepresentsLogDerivative (fun s => hAff s) g ξ' δ' ∧
        line (((idealCech L.reduction B.cover).homologyπ 2).hom δ') = wedgeTwist C.onH T
  have hadd : ∀ T₁ T₂, Q T₁ → Q T₂ → Q (T₁ + T₂) := by
    rintro T₁ T₂ ⟨ξ₁, δ₁, e₁, r₁, l₁⟩ ⟨ξ₂, δ₂, e₂, r₂, l₂⟩
    refine ⟨ξ₁ + ξ₂, δ₁ + δ₂, ?_, rep_add _ _ _ _ r₁ r₂, ?_⟩
    · exact (congrArg twist (map_add (CD[f; (π : R' →+* R); K].homologyπ 1).hom ξ₁ ξ₂)).trans
        ((LinearEquiv.map_add twist _ _).trans (congrArg₂ (· + ·) e₁ e₂))
    · exact (congrArg line
        (map_add ((idealCech L.reduction B.cover).homologyπ 2).hom δ₁ δ₂)).trans
        ((LinearMap.map_add line _ _).trans ((congrArg₂ (· + ·) l₁ l₂).trans
          (map_add (wedgeTwist C.onH) T₁ T₂).symm))
  have wpair : ∀ (κ : Lie P.fibre P.group →ₗ[k] (structureCech P.fibre P.cover).homology 1)
      (w : (structureCech P.fibre P.cover).homology 1) (v : Lie P.fibre P.group)
      (t : RingHom.ker (π : R' →+* R)),
      wedgeTwist κ ((w ⊗ₜ[k] v) ⊗ₜ[k] t) = exteriorPower.ιMulti k 2 ![w, κ v] ⊗ₜ[k] t := by
    intro κ w v t
    have hp : Fin.append (fun _ : Fin 1 => w) (fun _ : Fin 1 => κ v) = ![w, κ v] := by
      funext i
      fin_cases i <;> rfl
    simp only [wedgeTwist, TensorProduct.map_tmul, TensorProduct.lift.tmul,
      LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.id_apply,
      LinearEquiv.coe_toLinearMap, exteriorPower.oneEquiv_symm_apply,
      WedgeComplementFrame.wedge_ιMulti, hp]
  have hpair : ∀ (h : (structureCech P.fibre P.cover).homology 1) (v : Lie P.fibre P.group)
      (a : RingHom.ker (π : R' →+* R)), Q ((h ⊗ₜ[k] v) ⊗ₜ[k] a) := by
    intro h v a
    obtain ⟨x, rfl⟩ :=
      (ModuleCat.epi_iff_surjective ((structureCech P.fibre P.cover).homologyπ 1)).mp
        inferInstance h
    obtain ⟨c, hc, hcv⟩ := exists_reduced_logDerivative_cycle (ρ : R →+* k) f j P g g₀ hg₀ C v
    obtain ⟨ξ', hξ'⟩ := htwistCycle x v a
    obtain ⟨δ', l, hle, hδ', hcup, hw⟩ := hidealCycle x v a ξ' c hξ' hcv
    exact ⟨ξ', δ', htwist x v a ξ' hξ', hδ', (hline x c a δ' l hle hcup hw).trans
      ((congrArg (fun z => exteriorPower.ιMulti k 2
          ![((structureCech P.fibre P.cover).homologyπ 1).hom x, z] ⊗ₜ[k] a) hc).trans
        (wpair C.onH _ v a).symm)⟩
  have hall : ∀ T, Q T := by
    intro T
    induction T using TensorProduct.inductionOn with
    | tmul t a =>
      induction t using TensorProduct.inductionOn with
      | tmul h v => exact hpair h v a
      | add t₁ t₂ h₁ h₂ => simpa only [TensorProduct.add_tmul] using hadd _ _ h₁ h₂
    | add T₁ T₂ h₁ h₂ => exact hadd _ _ h₁ h₂
  obtain ⟨ξ', δ', hT, hδ', hl⟩ := hall (twist ((CD[f; (π : R' →+* R); K].homologyπ 1).hom ξ))
  have hsq : RingHom.ker (π : R' →+* R) * RingHom.ker (π : R' →+* R) = ⊥ := by
    refine le_bot_iff.mp ((Ideal.mul_mono_right ?_).trans hsmall.le)
    intro x hx
    rw [RingHom.mem_ker] at hx ⊢
    change ρ (π x) = 0
    rw [show π x = 0 from hx, map_zero]
  exact (congrArg line (logDerivative_homology_eq_of_homology_eq (π : R' →+* R) hsq f A hAff B g
    ξ ξ' δ δ' hδ hδ' (LinearEquiv.injective twist hT.symm))).trans hl

theorem line_logDerivative_eq_wedgeTwist_aux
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
  line_logDerivative_eq_wedgeTwist_of_steps π ρ hsmall f j P A hAff B g g₀ hg₀ C line hline twist
    htwist (fun x v a => exists_twistNormalized_derivation_cycle π ρ hπ hsmall f j P C x v a)
    (fun x v a ξ c hξ hc =>
      exists_cupNormalized_logDerivative_cycle π ρ hπ hsmall f j P A hAff B g C x v a ξ c hξ hc)

end HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff
