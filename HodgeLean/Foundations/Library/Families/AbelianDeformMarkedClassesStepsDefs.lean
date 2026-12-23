module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_SquareZeroDeformation

/-!
# Definitions for the marked-class steps

Three pieces of vocabulary for the step statements of
`AbelianDeformMarkedClassesSteps`, all for split square-zero extensions
`π[k, I] : k ⊕ I → k` of a field by a coefficient module `I`:

* `idealTensorCoeff`: on one open `W`, the map `Γ(W) ⊗[k] k → Γ(W) ⊗[k ⊕ I] ker π[k, I]`
  that multiplies by a coefficient `a ∈ I`;
* `IsIdealTensorComparison`: an additive equivalence from the degree-one Čech
  cohomology of derivations, tensored with `I`, to the degree-one cohomology of the
  ideal-valued derivation complex, which sends `[D] ⊗ a` to the class of `D · a`;
* `AtlasBaseChange`, with `sectionMap` and `Relates`: chart morphisms between two lift
  atlases on one cover that exhibit the second as the base change of the first along
  `SquareZero.specMap k φ`, and the induced compatibility of overlap transitions.

No choice is used.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGluing

universe u

local notation "π[" k "," I "]" => AlgHom.toRingHom (TrivSqZeroExt.fstHom k k I)
local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

/-- On one open `W`, multiplication by a coefficient `a ∈ I`: the map
`Γ(W) ⊗[k] k → Γ(W) ⊗[k ⊕ I] ker π[k, I]`, `g ⊗ c ↦ (c • g) ⊗ (0, a)`. It turns a
`k`-derivation with values in `Γ(W) ⊗[k] k` into a derivation over `k ⊕ I` with values
in `Γ(W) ⊗[k ⊕ I] ker π[k, I]`.
Source: G34 v1.5 §2.1 `subsec:moduli` (TeX l.149–150, moduli setting, checked against
source). -/
def idealTensorCoeff {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    (a : I) (W : X.Opens) :
    (letI := sectionAlg f W; Γ(X, W) ⊗[k] k) →
      (letI := sectionAlg (f ≫ σ[π[k, I]]) W;
        Γ(X, W) ⊗[TrivSqZeroExt k I] RingHom.ker π[k, I]) :=
  fun t =>
    letI := sectionAlg (f ≫ σ[π[k, I]]) W
    (letI := sectionAlg f W; TensorProduct.rid k Γ(X, W) t) ⊗ₜ[TrivSqZeroExt k I]
      (⟨TrivSqZeroExt.inr a, RingHom.mem_ker.mpr (TrivSqZeroExt.fst_inr k a)⟩ :
        RingHom.ker π[k, I])

/-- An additive equivalence `H¹(derivations) ⊗[k] I ≃ H¹(ideal-valued derivations)` sends
the class of every cycle `D` tensored with `a ∈ I` to the class of every cycle `D'` whose
components are `idealTensorCoeff a` applied to those of `D`, on every affine open of every
pairwise intersection. Pure tensors span, and such a `D'` exists for each `D` and `a`, so
the property fixes the equivalence.
Source: G34 v1.5 §2.1 `subsec:moduli` (TeX l.149–150, checked against source).
Representative property: `[D] ⊗ a ↦ [D · a]`. -/
def IsIdealTensorComparison {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (K : X.OrderedAffineCover)
    (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    (compare : (derivationCech f k K).homology 1 ⊗[k] I ≃+
      (derivationCech (f ≫ σ[π[k, I]]) (RingHom.ker π[k, I]) K).homology 1) : Prop :=
  ∀ (D : (derivationCech f k K).cycles 1) (a : I)
    (D' : (derivationCech (f ≫ σ[π[k, I]]) (RingHom.ker π[k, I]) K).cycles 1),
    (∀ (s : Fin 2 → K.ι) (W : X.Opens)
      (h : W ≤ Stacks.CategoryTheory.CechComplex.inter K.U s) (hW : IsAffineOpen W)
      (x : Γ(X, W)),
      ((Stacks.CategoryTheory.CechComplex.π K.U
          (derivationPresheaf (f ≫ σ[π[k, I]]) (RingHom.ker π[k, I])) 1 s).hom
          (((derivationCech (f ≫ σ[π[k, I]]) (RingHom.ker π[k, I]) K).iCycles 1).hom D')).val
          ⟨W, h, hW⟩ x =
        idealTensorCoeff f I a W
          (((Stacks.CategoryTheory.CechComplex.π K.U (derivationPresheaf f k) 1 s).hom
            (((derivationCech f k K).iCycles 1).hom D)).val ⟨W, h, hW⟩ x)) →
    compare (((derivationCech f k K).homologyπ 1).hom D ⊗ₜ[k] a) =
      ((derivationCech (f ≫ σ[π[k, I]]) (RingHom.ker π[k, I]) K).homologyπ 1).hom D'

/-- Chart morphisms exhibiting the lift atlas `A'` over `π[k, J]` as the base change of
the lift atlas `A` over `π[k, I]` along `SquareZero.specMap k φ`, chart by chart: each
square is a pullback, the chart morphism respects the marks, and it pulls the lifted opens
of `A` back to those of `A'`.
Source: G34 v1.5 §2.1 `subsec:moduli` (TeX l.149–150, checked against source). -/
structure AtlasBaseChange {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of k)} {K : X.OrderedAffineCover}
    {I J : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J]
    (φ : I →ₗ[k] J) (A : LiftAtlas π[k, I] f K) (A' : LiftAtlas π[k, J] f K) where
  /-- The chart morphism over `specMap k φ`. -/
  chartMap : ∀ i, (A'.chart i).lift.Y ⟶ (A.chart i).lift.Y
  /-- Each chart of `A'` is the pullback of the chart of `A`. -/
  isPullback : ∀ i, IsPullback (chartMap i) (A'.chart i).lift.g (A.chart i).lift.g
    (SquareZero.specMap k φ)
  /-- The chart morphisms respect the marks. -/
  reduction : ∀ i, (A'.chart i).lift.reduction ≫ chartMap i = (A.chart i).lift.reduction
  /-- The lifted opens of `A'` are the preimages of those of `A`. -/
  liftOpen : ∀ i (W : X.Opens) (h : W ≤ K.U i),
    (A'.chart i).liftOpen ⟨W, h⟩ = chartMap i ⁻¹ᵁ (A.chart i).liftOpen ⟨W, h⟩

namespace AtlasBaseChange

variable {k : Type u} [Field k] {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of k)} {K : X.OrderedAffineCover}
  {I J : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
  [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J]
  {φ : I →ₗ[k] J} {A : LiftAtlas π[k, I] f K} {A' : LiftAtlas π[k, J] f K}

/-- The ring map on the sections of a lifted open induced by a chart morphism.
Source: G34 v1.5 §2.1 `subsec:moduli` (TeX l.149–150, checked against source). -/
def sectionMap (B : AtlasBaseChange φ A A') (i : K.ι) {W : X.Opens} (h : W ≤ K.U i) :
    A.ring i h ⟶ A'.ring i h :=
  (B.chartMap i).appLE ((A.chart i).liftOpen ⟨W, h⟩) ((A'.chart i).liftOpen ⟨W, h⟩)
    (B.liftOpen i W h).le

/-- Transitions `e'` of `A'` are the base change of transitions `e` of `A`: on every open
of every overlap the section maps of the charts intertwine the two overlap maps.
Source: G34 v1.5 §2.1 `subsec:moduli` (TeX l.149–150, checked against source). -/
def Relates (B : AtlasBaseChange φ A A') (e : A.Transitions) (e' : A'.Transitions) : Prop :=
  ∀ (i j : K.ι) (W : X.Opens) (hi : W ≤ K.U i) (hj : W ≤ K.U j),
    (e.app i j W hi hj).hom ≫ B.sectionMap i hi = B.sectionMap j hj ≫ (e'.app i j W hi hj).hom

end AtlasBaseChange

/-- The zero coefficient gives the zero map. -/
example {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    (W : X.Opens) (t : letI := sectionAlg f W; Γ(X, W) ⊗[k] k) :
    idealTensorCoeff f I 0 W t = 0 := by
  have h0 : (⟨TrivSqZeroExt.inr (0 : I), RingHom.mem_ker.mpr (TrivSqZeroExt.fst_inr k 0)⟩ :
      RingHom.ker π[k, I]) = 0 := Subtype.ext (by simp)
  simp only [idealTensorCoeff, h0, TensorProduct.tmul_zero]

end HodgeLean.Foundations.Library.Families.AbelianDeformGluing
