module

public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationFirstOrderFramesProofs

/-! # First-order frames of translation differences

The three steps of `translationClass_pullback_eq_of_iso` (Unit 8.6), over an arbitrary field `k`,
on the split thickening `X ×_k Spec k[ε]`.

* Implication from a translation cocycle and a gluing of the line to first-order frames of the
  translation difference `t_p^* L ⊗ L^∨`, with change of frame `1 + ε c(u)` on the preimage cover.
* Implication from first-order frames with a cycle `z` and a Čech pullback datum `F` over a
  morphism `f` to first-order frames of the pullback along `f × 1`, with the cycle `F z`.
* Implication from an isomorphism of two modules with first-order frames over the same cover to
  equality of the degree-one classes of their cycles.

Not claimed here: any converse, any statement for a cover other than the preimage of an ordered
affine cover of the closed fibre, any thickening other than `Spec k[ε]`, and any statement about
cochains that are not cycles. The consumer is the body of `translationClass_pullback_eq_of_iso_aux`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory GoodReductionJacobian
open HodgeLean.Foundations.Library.Families.AbelianDeformCohomology (CechPullback structureCech)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

universe u

/-- The translation difference of a dual-number point has first-order frames over the preimage of
the chart cover, with change of frame `1 + ε c(u)` given by the translation cocycle.
Source: Hartshorne, *Deformation Theory*, GTM 257 (2010), Ch. 1, Proposition 2.6 (the truncated
exponential `c ↦ 1 + εc` on transition units; checked against source); NYLL port,
`Scheme.Modules.glueFrame` and `Scheme.Modules.isFrameOn_glueFrame` (frames of a glued line);
G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem translationDifference_firstOrderFrames
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (L : X.left.Modules) {K : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L)) (C : TranslationCocycle X G g)
    (u : Lie X G) :
    let t := SquareZero.toBase k k
    let Δ := (Scheme.Modules.pullback (G.mulRight t
          ⟨(tangentPoint X G u).val, (tangentPoint X G u).property.1⟩)).obj L ⊗
        (Scheme.Modules.pullback (pullback.fst X.hom t)).obj (Scheme.Modules.dual L)
    ∃ m : ∀ i, Γ(Δ, pullback.fst X.hom t ⁻¹ᵁ K.U i),
      FirstOrderFrames X K m (((structureCech X K).iCycles 1).hom (C.cycles u)) :=
  translationDifference_firstOrderFrames_aux X G L g hL C u

/-- First-order frames pull back along `f × 1` to first-order frames over a refining cover, with
the cycle pulled back by the Čech pullback datum.
Source: Hartshorne, *Deformation Theory*, GTM 257 (2010), Ch. 1, Proposition 2.6 (checked against
source), functoriality of `c ↦ 1 + εc` under pullback; G34 v1.5 §2.1 (moduli setting, checked
against source) and the `CechPullback` component formula of `AbelianDeformCohomologyDefs`. -/
theorem firstOrderFrames_pullback
    {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    {K : X.left.OrderedAffineCover} {K' : Y.left.OrderedAffineCover}
    (f : Y ⟶ X) (F : CechPullback f K K')
    {M : (pullback X.hom (SquareZero.toBase k k)).Modules}
    {m : ∀ i, Γ(M, pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ K.U i)}
    (z : (structureCech X K).cycles 1)
    (hm : FirstOrderFrames X K m (((structureCech X K).iCycles 1).hom z)) :
    let t := SquareZero.toBase k k
    let φ : pullback Y.hom t ⟶ pullback X.hom t :=
      pullback.map Y.hom t X.hom t f.left (𝟙 _) (𝟙 _) (by simp [Over.w f]) (by simp)
    ∃ m' : ∀ i, Γ((Scheme.Modules.pullback φ).obj M, pullback.fst Y.hom t ⁻¹ᵁ K'.U i),
      FirstOrderFrames Y K' m'
        (((structureCech Y K').iCycles 1).hom ((HomologicalComplex.cyclesMap F.cochain 1).hom z)) :=
  firstOrderFrames_pullback_aux f F z hm

/-- Isomorphic modules on the split thickening with first-order frames over the same cover have
cycles with equal degree-one classes.
Source: Hartshorne, *Deformation Theory*, GTM 257 (2010), Ch. 1, Proposition 2.6 (injectivity of
`H¹(X, O_X) → H¹(X × Spec k[ε], O^*)` through `c ↦ 1 + εc`; checked against source). -/
theorem homologyπ_eq_of_iso_firstOrderFrames
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {K : X.left.OrderedAffineCover}
    {M N : (pullback X.hom (SquareZero.toBase k k)).Modules} (e : M ≅ N)
    {m : ∀ i, Γ(M, pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ K.U i)}
    {n : ∀ i, Γ(N, pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ K.U i)}
    (a b : (structureCech X K).cycles 1)
    (hm : FirstOrderFrames X K m (((structureCech X K).iCycles 1).hom a))
    (hn : FirstOrderFrames X K n (((structureCech X K).iCycles 1).hom b)) :
    ((structureCech X K).homologyπ 1).hom a = ((structureCech X K).homologyπ 1).hom b :=
  homologyπ_eq_of_iso_firstOrderFrames_aux X e a b hm hn

example {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {K : X.left.OrderedAffineCover}
    {M : (pullback X.hom (SquareZero.toBase k k)).Modules}
    {m : ∀ i, Γ(M, pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ K.U i)}
    (a : (structureCech X K).cycles 1)
    (hm : FirstOrderFrames X K m (((structureCech X K).iCycles 1).hom a)) :
    ((structureCech X K).homologyπ 1).hom a = ((structureCech X K).homologyπ 1).hom a :=
  homologyπ_eq_of_iso_firstOrderFrames X (Iso.refl M) a a hm hm

example {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {K K' : X.left.OrderedAffineCover} (F : CechPullback (𝟙 X) K K')
    {M : (pullback X.hom (SquareZero.toBase k k)).Modules}
    {m : ∀ i, Γ(M, pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ K.U i)}
    (z : (structureCech X K).cycles 1)
    (hm : FirstOrderFrames X K m (((structureCech X K).iCycles 1).hom z)) :=
  firstOrderFrames_pullback (𝟙 X) F z hm

example {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (L : X.left.Modules) {K : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U)
    (hL : Nonempty (Scheme.Modules.glueOfCocycle g ≅ L)) (C : TranslationCocycle X G g)
    (u : Lie X G) :=
  translationDifference_firstOrderFrames X G L g hL C u

#print axioms translationDifference_firstOrderFrames
#print axioms firstOrderFrames_pullback
#print axioms homologyπ_eq_of_iso_firstOrderFrames

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation
