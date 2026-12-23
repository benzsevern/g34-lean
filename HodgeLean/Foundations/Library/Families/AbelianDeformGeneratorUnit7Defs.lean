module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorComposition
public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationDefs
public import HodgeLean.Foundations.Library.BaseChange.AffineCoverPullback
public import Mathlib.Algebra.DualNumber

/-! Normalization of invariant tangent coordinates on paired affine Čech covers. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct
open Stacks.CategoryTheory.CechComplex (inter)
attribute [local instance 1100] Preorder.smallCategory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open AbelianDeformMorphism
open AbelianDeformCohomology (CechPullback structureCech structureSections)
open AbelianDeformPolarisation (Lie tangentPoint)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "BC[" ρ "]" => Over.pullback (σ[AlgHom.toRingHom ρ])
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom
local notation "CM[" f ";" π ";" j ";" F "]" =>
  morphismCech (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π) F

/-- The closed-fibre reduction of a pure invariant coefficient is obtained by
translating the reduced map by the indicated dual-number point. Its epsilon
coefficient is multiplied by the source section and tensored with the ideal element.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def IsPureInvariantDerivation
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    (j : X ⟶ X) {O : X.left.Opens × X.left.Opens} (P : AffinePair j.left O) :
    let X₀ := BC[ρ].obj X
    let φ : X₀.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
    let G₀ := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
      (Functor.grpObjObj (F := BC[ρ]) (G := X))
    Γ(X₀.left, φ ⁻¹ᵁ P.source) → Lie X₀ G₀ → RingHom.ker (π : R' →+* R) →
      derivationsAlongAt (p := X.hom ≫ σ[(π : R' →+* R)])
        (q := X.hom ≫ σ[(π : R' →+* R)]) j.left (RingHom.ker (π : R' →+* R))
        P.le_preimage → Prop := by
  intro X₀ φ G₀ a v i d
  let U := φ ⁻¹ᵁ P.source
  let V := φ ⁻¹ᵁ P.target
  let A := Γ(X₀.left, U)
  let I := RingHom.ker (π : R' →+* R)
  letI := sectionAlg X₀.hom U
  letI := sectionAlg (X.hom ≫ σ[(π : R' →+* R)]) P.source
  letI : IsAffineHom φ := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback X.hom σ[(ρ : R →+* k)]).flip
    (isAffineHom_of_isAffine σ[(ρ : R →+* k)])
  let fromSpec := (P.affine_source.preimage φ).fromSpec
  let r : DualNumber k →ₐ[k] DualNumber A := DualNumber.lift
    ⟨(Algebra.ofId k (DualNumber A), DualNumber.eps),
      DualNumber.eps_mul_eps, fun _ => mul_comm _ _⟩
  let b := σ[(TrivSqZeroExt.inlHom A A)] ≫ fromSpec ≫ (BC[ρ].map j).left
  let t := σ[r.toRingHom] ≫ (tangentPoint X₀ G₀ v).val
  letI := Functor.grpObjObj (F := BC[ρ]) (G := X)
  exact ∃ (h : t ≫ X₀.hom = b ≫ X₀.hom)
    (c : (Γ(X.left, P.source) ⊗[R'] I) ≃+ (A ⊗[k] I)),
    (∀ s i', c (s ⊗ₜ[R'] i') = (φ.appLE P.source U le_rfl).hom s ⊗ₜ[k] i') ∧
    let b' : Over.mk (b ≫ X₀.hom) ⟶ X₀ := Over.homMk b rfl
    let t' : Over.mk (b ≫ X₀.hom) ⟶ X₀ := Over.homMk t h
    ∃ hV : ⊤ ≤ (b' * t').left ⁻¹ᵁ V,
      ∀ s : Γ(X.left, P.target),
        let s₀ := (φ.appLE P.target V le_rfl).hom s
        let e := (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).hom.hom
          (((b' * t').left.appLE V ⊤ hV).hom s₀)
        c (d.val s) = (a * e.snd) ⊗ₜ[k] i

/-- Joint coordinates for degree-one defects on every paired cover. The inverse
on a pure tensor is fixed by actual affine evaluations, and refinements of the
closed-fibre cover act on the coherent factor.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure InvariantDefectCoordinates
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    (K : X.left.OrderedAffineCover) where
  equiv :
    let X₀ := BC[ρ].obj X
    let G₀ := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
      (Functor.grpObjObj (F := BC[ρ]) (G := X))
    ∀ (j : X ⟶ X) (F : MorphismCover j.left K K) (K₀ : X₀.left.OrderedAffineCover),
      (CM[X.hom; (π : R' →+* R); j.left; F]).homology 1 ≃+
        (((structureCech X₀ K₀).homology 1 ⊗[k] Lie X₀ G₀) ⊗[k] RingHom.ker (π : R' →+* R))
  refine_coherent :
    let X₀ := BC[ρ].obj X
    ∀ (j : X ⟶ X) (F : MorphismCover j.left K K) {K₀ J₀ : X₀.left.OrderedAffineCover}
      (Q : CechPullback (𝟙 X₀) K₀ J₀) (x : (CM[X.hom; (π : R' →+* R); j.left; F]).homology 1),
      equiv j F J₀ x = TensorProduct.map (TensorProduct.map (Q.onH 1) LinearMap.id)
        LinearMap.id (equiv j F K₀ x)
  pure_cycle :
    let X₀ := BC[ρ].obj X
    let G₀ := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
      (Functor.grpObjObj (F := BC[ρ]) (G := X))
    let φ : X₀.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
    letI : IsAffineHom φ := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback X.hom σ[(ρ : R →+* k)]).flip
      (isAffineHom_of_isAffine σ[(ρ : R →+* k)])
    letI : HasProducts.{u} (ModuleCat.{u} k) :=
      fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := k)
    letI : HasProducts.{u} (ModuleCat.{u} R') :=
      fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := R')
    let p := X.hom ≫ σ[(π : R' →+* R)]
    let I := RingHom.ker (π : R' →+* R)
    ∀ (j : X ⟶ X) (F : MorphismCover j.left K K),
      let J := F.cover.affinePullback φ
      let C := structureCech X₀ J
      let M := CM[X.hom; (π : R' →+* R); j.left; F]
      ∀ (w : C.cycles 1) (v : Lie X₀ G₀) (i : I), ∃ z : M.cycles 1,
        equiv j F J ((M.homologyπ 1).hom z) = (((C.homologyπ 1).hom w) ⊗ₜ[k] v) ⊗ₜ[k] i ∧
        ∀ (s : Fin 2 → F.cover.ι) (P : AffinePair j.left (inter F.opens s)),
          ∃ hU : φ ⁻¹ᵁ P.source ≤ inter J.U s,
            let a := (cechπ J.U (structureSections X₀) 1 s).hom ((C.iCycles 1).hom w)
            let d := (cechπ F.opens (derivationsAlongPresheaf (p := p) (q := p) j.left I) 1 s).hom
              ((M.iCycles 1).hom z)
            IsPureInvariantDerivation π ρ X j P (sectionRes X₀.hom hU a) v i (d.val P)

/-- Coherent pullback and differential on the closed fibre of the abelian scheme.
Composition is contravariant on coherent cohomology and covariant on the Lie
space. Integer powers refer to the pointwise group law.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) (degree-one actions). -/
structure DegreeOneEndomorphismOperators
    {k R : Type u} [Field k] [CommRing R] [Algebra k R] (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    (K₀ : (BC[ρ].obj X).left.OrderedAffineCover) where
  coherent : (X ⟶ X) → (structureCech (BC[ρ].obj X) K₀).homology 1 →ₗ[k]
    (structureCech (BC[ρ].obj X) K₀).homology 1
  lie :
    let X₀ := BC[ρ].obj X
    let G₀ := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
      (Functor.grpObjObj (F := BC[ρ]) (G := X))
    (X ⟶ X) → Lie X₀ G₀ →ₗ[k] Lie X₀ G₀
  coherent_pullback :
    let X₀ := BC[ρ].obj X
    ∀ (j : X ⟶ X) {J₀ : X₀.left.OrderedAffineCover}
      (P : CechPullback (BC[ρ].map j) K₀ J₀) (Q : CechPullback (𝟙 X₀) K₀ J₀) (w),
      P.onH 1 w = Q.onH 1 (coherent j w)
  lie_tangentPoint :
    let X₀ := BC[ρ].obj X
    let G₀ := @GoodReductionJacobian.relativeGroupLawOfGrpObj k _ _ X₀.hom
      (Functor.grpObjObj (F := BC[ρ]) (G := X))
    ∀ (j : X ⟶ X) [IsMonHom j] (v : Lie X₀ G₀),
      (tangentPoint X₀ G₀ (lie j v)).val = (tangentPoint X₀ G₀ v).val ≫ (BC[ρ].map j).left
  coherent_id : coherent (𝟙 X) = LinearMap.id
  lie_id : lie (𝟙 X) = LinearMap.id
  coherent_comp (j l : X ⟶ X) : coherent (j ≫ l) = (coherent j).comp (coherent l)
  lie_comp (j l : X ⟶ X) [IsMonHom j] [IsMonHom l] :
    lie (j ≫ l) = (lie l).comp (lie j)
  coherent_mul (j l : X ⟶ X) : coherent (j * l) = coherent j + coherent l
  lie_mul (j l : X ⟶ X) : lie (j * l) = lie j + lie l
  coherent_zpow (j : X ⟶ X) (n : ℤ) : coherent (j ^ n) = n • coherent j
  lie_zpow (j : X ⟶ X) (n : ℤ) : lie (j ^ n) = n • lie j

set_option maxHeartbeats 400000 in
example
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    (j : X ⟶ X) {O : X.left.Opens × X.left.Opens} (P : AffinePair j.left O)
    (a v i d) (h : IsPureInvariantDerivation π ρ X j P a v i d) :
    IsPureInvariantDerivation π ρ X j P a v 0 0 := by
  let X₀ := BC[ρ].obj X
  let φ : X₀.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
  let U := φ ⁻¹ᵁ P.source
  letI : Algebra k Γ(X₀.left, U) := sectionAlg X₀.hom U
  obtain ⟨ht, c, hc, hV, _⟩ := h
  exact ⟨ht, c, hc, hV, fun _ =>
    (AddEquiv.map_zero c).trans
      (TensorProduct.tmul_zero (R := k) (M := Γ(X₀.left, U)) (RingHom.ker (π : R' →+* R)) _).symm⟩

example
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    {K : X.left.OrderedAffineCover} (coord : InvariantDefectCoordinates π ρ X K)
    (j : X ⟶ X) (F : MorphismCover j.left K K) (K₀ : (BC[ρ].obj X).left.OrderedAffineCover)
    (x : (CM[X.hom; (π : R' →+* R); j.left; F]).homology 1)
    (hx : x ≠ 0) : coord.equiv j F K₀ x ≠ 0 := by
  intro h
  apply hx
  apply (coord.equiv j F K₀).injective
  exact h.trans (map_zero (coord.equiv j F K₀)).symm

example
    {k R : Type u} [Field k] [CommRing R] [Algebra k R] (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    {K₀ : (BC[ρ].obj X).left.OrderedAffineCover} (ops : DegreeOneEndomorphismOperators ρ X K₀)
    (j : X ⟶ X) :
    ops.coherent (j ^ (2 : ℤ)) = ops.coherent j + ops.coherent j ∧
      ops.lie (j ^ (2 : ℤ)) = ops.lie j + ops.lie j := by
  rw [ops.coherent_zpow, ops.lie_zpow]
  exact ⟨two_zsmul _, two_zsmul _⟩

#print axioms IsPureInvariantDerivation
#print axioms InvariantDefectCoordinates
#print axioms DegreeOneEndomorphismOperators

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
