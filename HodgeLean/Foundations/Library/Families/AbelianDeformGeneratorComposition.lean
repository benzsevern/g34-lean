module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGluing
public import HodgeLean.Foundations.Library.Families.AbelianDeformMorphism
public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationDefs
public import HodgeLean.Foundations.Library.AlgebraicGeometry.AffineCompositeNeighborhoods
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorChartChange
public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorLocalComposition
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorLocalComposition
import all HodgeLean.Foundations.Library.Families.AbelianDeformMorphismProofs
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Local coefficient formulas and refinement for the defect of a composite. -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open AbelianDeformGluing AbelianDeformMorphism

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "CD[" f ";" π ";" K "]" => derivationCech (f ≫ σ[π]) (RingHom.ker π) K
local notation "CM[" f ";" π ";" j ";" F "]" =>
  morphismCech (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π) F

section

open Stacks.CategoryTheory.CechComplex (inter interπ interMap inter_eq_iInf)

attribute [local instance 1100] Preorder.smallCategory

local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom

section CompositionCoefficients

variable {S : Type u} [CommRing S] {X : Scheme.{u}}
  {p : X ⟶ Spec (CommRingCat.of S)} {j : X ⟶ X} (hj : j ≫ p = p) (I : Ideal S)

/-- An affine middle open together with the two affine pairs of `j` it connects, so that
the composite pair of `j ≫ j` factors through it.
Source: Hartshorne, *Algebraic Geometry* (1977), §II.2 (affine opens form a
base, citation not checked against the text). -/
structure CompositeAffinePair (j : X ⟶ X) (B C : X.Opens × X.Opens) (U W : X.Opens) where
  middle : X.Opens
  le_source : U ≤ B.1
  le_firstTarget : middle ≤ B.2
  le_secondSource : middle ≤ C.1
  le_target : W ≤ C.2
  affine_source : IsAffineOpen U
  affine_middle : IsAffineOpen middle
  affine_target : IsAffineOpen W
  le_firstPreimage : U ≤ j ⁻¹ᵁ middle
  le_secondPreimage : middle ≤ j ⁻¹ᵁ W

/-- The first affine pair of `j`, from the source to the middle open. -/
abbrev CompositeAffinePair.first {B C : X.Opens × X.Opens} {U W : X.Opens}
    (P : CompositeAffinePair j B C U W) : AffinePair j B :=
  ⟨U, P.middle, P.le_source, P.le_firstTarget, P.affine_source, P.affine_middle, P.le_firstPreimage⟩

/-- The second affine pair of `j`, from the middle open to the target. -/
abbrev CompositeAffinePair.second {B C : X.Opens × X.Opens} {U W : X.Opens}
    (P : CompositeAffinePair j B C U W) : AffinePair j C :=
  ⟨P.middle, W, P.le_secondSource, P.le_target, P.affine_middle, P.affine_target, P.le_secondPreimage⟩

/-- The source lies over the target along `j ≫ j`. -/
abbrev CompositeAffinePair.le_preimage {B C : X.Opens × X.Opens} {U W : X.Opens}
    (P : CompositeAffinePair j B C U W) : U ≤ (j ≫ j) ⁻¹ᵁ W :=
  P.le_firstPreimage.trans (j.preimage_mono P.le_secondPreimage)

private abbrev CompositeAffinePair.face
    {K : X.OrderedAffineCover} {F : MorphismCover j K K}
    {H : MorphismCover j F.cover F.cover} {s : Fin 3 → H.cover.ι}
    {U W : X.Opens} (P : CompositeAffinePair j (inter F.opens (H.source.index ∘ s))
      (inter F.opens (H.target ∘ s)) U W) (i : Fin 3) :
    CompositeAffinePair j (inter F.opens (H.source.index ∘ (s ∘ i.succAbove)))
      (inter F.opens (H.target ∘ (s ∘ i.succAbove))) U W :=
  let incSrc := leOfHom (interMap F.opens (H.source.index ∘ s) i.succAbove)
  let incTgt := leOfHom (interMap F.opens (H.target ∘ s) i.succAbove)
  { P with
    le_source := P.le_source.trans incSrc.1
    le_firstTarget := P.le_firstTarget.trans incSrc.2
    le_secondSource := P.le_secondSource.trans incTgt.1
    le_target := P.le_target.trans incTgt.2 }

private noncomputable def pullCompositionCoefficient {U V : X.Opens} (h : U ≤ j ⁻¹ᵁ V) :
    letI := sectionAlg p U
    letI := sectionAlg p V
    Γ(X, V) ⊗[S] I →ₗ[S] Γ(X, U) ⊗[S] I :=
  letI := sectionAlg p U
  letI := sectionAlg p V
  TensorProduct.map (pullSections j hj h).toLinearMap LinearMap.id

private theorem compositionSections_restrict {U U' V V' : X.Opens} (s : U' ≤ U) (t : V' ≤ V)
    (h : U ≤ j ⁻¹ᵁ V) (h' : U' ≤ j ⁻¹ᵁ V') :
    j.appLE V U h ≫ X.presheaf.map (homOfLE s).op =
      X.presheaf.map (homOfLE t).op ≫ j.appLE V' U' h' :=
  (j.appLE_map h (homOfLE s).op).trans (j.map_appLE h' (homOfLE t).op).symm

private theorem pullCompositionCoefficient_restrict {U U' V V' : X.Opens}
    (s : U' ≤ U) (t : V' ≤ V) (h : U ≤ j ⁻¹ᵁ V) (h' : U' ≤ j ⁻¹ᵁ V') :
    letI := sectionAlg p V
    ∀ x : Γ(X, V) ⊗[S] I,
      restrictIdealCoefficient p I s (pullCompositionCoefficient hj I h x) =
        pullCompositionCoefficient hj I h' (restrictIdealCoefficient p I t x) := by
  letI := sectionAlg p U
  letI := sectionAlg p U'
  letI := sectionAlg p V
  letI := sectionAlg p V'
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a i =>
    simp only [restrictIdealCoefficient, pullCompositionCoefficient, TensorProduct.map_tmul,
      LinearMap.id_apply, AlgHom.toLinearMap_apply]
    exact congrArg (· ⊗ₜ[S] i) (ConcreteCategory.congr_hom (compositionSections_restrict s t h h') a)
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem restrictIdealCoefficient_trans {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V) :
    letI := sectionAlg p U
    ∀ x : Γ(X, U) ⊗[S] I, restrictIdealCoefficient p I k (restrictIdealCoefficient p I h x) =
      restrictIdealCoefficient p I (k.trans h) x := by
  letI := sectionAlg p U
  letI := sectionAlg p W
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a i =>
    simp only [restrictIdealCoefficient, TensorProduct.map_tmul, LinearMap.id_apply,
      AlgHom.toLinearMap_apply]
    exact congrArg (· ⊗ₜ[S] i)
      (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE h).op (homOfLE k).op).symm a)
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem mapIdealCoefficient_smul
    {A B : Type u} [CommRing A] [CommRing B] [Algebra S A] [Algebra S B]
    (g : A →ₐ[S] B) (a : A) (x : A ⊗[S] I) :
    TensorProduct.map g.toLinearMap LinearMap.id (a • x) =
      g a • TensorProduct.map g.toLinearMap LinearMap.id x := by
  induction x using TensorProduct.inductionOn with
  | tmul b i =>
    simp only [TensorProduct.smul_tmul', TensorProduct.map_tmul, LinearMap.id_apply, smul_eq_mul,
      AlgHom.toLinearMap_apply, map_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

private theorem pullCompositionCoefficient_smul {U V : X.Opens} (h : U ≤ j ⁻¹ᵁ V) (a : Γ(X, V)) :
    letI := sectionAlg p U
    letI := sectionAlg p V
    ∀ x : Γ(X, V) ⊗[S] I, pullCompositionCoefficient hj I h (a • x) =
      (j.appLE V U h).hom a • pullCompositionCoefficient hj I h x := by
  letI := sectionAlg p U
  letI := sectionAlg p V
  exact fun x => mapIdealCoefficient_smul I (pullSections j hj h) a x

/-- A derivation along `j` on the second pair, with coefficients pulled back along the first `j`:
the coherent summand of a composite defect. Source: Consumer:
`invariant_degreeOne_composite_summands`. -/
noncomputable def compositionPullback {B C : X.Opens × X.Opens} {U W : X.Opens}
    (P : CompositeAffinePair j B C U W)
    (D : derivationsAlongOn (p := p) (q := p) j I C) :
    derivationsAlongAt (p := p) (q := p) (j ≫ j) I P.le_preimage := by
  letI := sectionAlg p U
  letI := sectionAlg p P.middle
  letI := sectionAlg p W
  let d := D.val P.second
  let g := pullCompositionCoefficient hj I P.le_firstPreimage
  refine ⟨g.comp d.val, ?_⟩
  intro a b
  change g (d.val (a * b)) = _
  have h := Scheme.Hom.appLE_comp_appLE j j W P.middle U P.le_secondPreimage P.le_firstPreimage
  rw [d.property, map_add]
  change pullCompositionCoefficient hj I P.le_firstPreimage (_ • _) +
    pullCompositionCoefficient hj I P.le_firstPreimage (_ • _) = _
  rw [pullCompositionCoefficient_smul, pullCompositionCoefficient_smul,
    ← ConcreteCategory.congr_hom h a, ← ConcreteCategory.congr_hom h b]
  rfl

/-- A derivation along `j` on the first pair, precomposed with the section pullback along the second
`j`: the Lie summand of a composite defect. Source: Consumer:
`invariant_degreeOne_composite_summands`. -/
noncomputable def compositionPrecompose {B C : X.Opens × X.Opens} {U W : X.Opens}
    (P : CompositeAffinePair j B C U W)
    (D : derivationsAlongOn (p := p) (q := p) j I B) :
    derivationsAlongAt (p := p) (q := p) (j ≫ j) I P.le_preimage := by
  letI := sectionAlg p U
  letI := sectionAlg p P.middle
  letI := sectionAlg p W
  let d := D.val P.first
  let g := pullSections j hj P.le_secondPreimage
  refine ⟨d.val.comp g.toLinearMap, ?_⟩
  intro a b
  change d.val (g (a * b)) = _
  have h := Scheme.Hom.appLE_comp_appLE j j W P.middle U P.le_secondPreimage P.le_firstPreimage
  rw [map_mul, d.property, ← ConcreteCategory.congr_hom h a, ← ConcreteCategory.congr_hom h b]
  rfl

private theorem compositionCoefficients_restrict {B C : X.Opens × X.Opens} {U U' W W' : X.Opens}
    (P : CompositeAffinePair j B C U W) (Q : CompositeAffinePair j B C U' W')
    (hU : U' ≤ U) (hV : Q.middle ≤ P.middle) (hW : W' ≤ W)
    (D : derivationsAlongOn (p := p) (q := p) j I B)
    (E : derivationsAlongOn (p := p) (q := p) j I C) (a : Γ(X, W)) :
    restrictIdealCoefficient p I hU ((compositionPullback hj I P E).val a) =
      (compositionPullback hj I Q E).val (sectionRes p hW a) ∧
    restrictIdealCoefficient p I hU ((compositionPrecompose hj I P D).val a) =
      (compositionPrecompose hj I Q D).val (sectionRes p hW a) := by
  letI := sectionAlg p U
  letI := sectionAlg p U'
  letI := sectionAlg p P.middle
  letI := sectionAlg p Q.middle
  letI := sectionAlg p W
  letI := sectionAlg p W'
  constructor
  · exact (pullCompositionCoefficient_restrict hj I hU hV P.le_firstPreimage Q.le_firstPreimage
      ((E.val P.second).val a)).trans
      (congrArg (pullCompositionCoefficient hj I Q.le_firstPreimage) (E.property Q.second P.second hV hW a))
  · exact (D.property Q.first P.first hU hV ((j.appLE W P.middle P.le_secondPreimage).hom a)).trans
      (congrArg (D.val Q.first).val (ConcreteCategory.congr_hom
        (compositionSections_restrict hV hW P.le_secondPreimage Q.le_secondPreimage) a))

-- Both terms agree near each point after comparing the two choices of middle open.
private theorem compositionCoefficients_agree_near {B C : X.Opens × X.Opens} {U U' W : X.Opens}
    (P : CompositeAffinePair j B C U W) (Q : CompositeAffinePair j B C U' W)
    (D : derivationsAlongOn (p := p) (q := p) j I B)
    (E : derivationsAlongOn (p := p) (q := p) j I C) {x : X} (hx : x ∈ U) (hx' : x ∈ U') :
    ∃ (V : X.Opens) (s : V ≤ U) (t : V ≤ U'), x ∈ V ∧ IsAffineOpen V ∧
      ∀ a : Γ(X, W),
        restrictIdealCoefficient p I s ((compositionPullback hj I P E).val a) =
          restrictIdealCoefficient p I t ((compositionPullback hj I Q E).val a) ∧
        restrictIdealCoefficient p I s ((compositionPrecompose hj I P D).val a) =
          restrictIdealCoefficient p I t ((compositionPrecompose hj I Q D).val a) := by
  obtain ⟨M, hMa, hxM, hM⟩ := exists_isAffineOpen_mem_and_subset
    (show j x ∈ P.middle ⊓ Q.middle from ⟨P.le_firstPreimage hx, Q.le_firstPreimage hx'⟩)
  obtain ⟨V, hVa, hxV, hV⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (U ⊓ U') ⊓ j ⁻¹ᵁ M from ⟨⟨hx, hx'⟩, hxM⟩)
  let s : V ≤ U := hV.trans (inf_le_left.trans inf_le_left)
  let t : V ≤ U' := hV.trans (inf_le_left.trans inf_le_right)
  have hMP : M ≤ P.middle := hM.trans inf_le_left
  have hMQ : M ≤ Q.middle := hM.trans inf_le_right
  let A : CompositeAffinePair j B C V W :=
    ⟨M, s.trans P.le_source, hMP.trans P.le_firstTarget, hMP.trans P.le_secondSource,
      P.le_target, hVa, hMa, P.affine_target, hV.trans inf_le_right, hMP.trans P.le_secondPreimage⟩
  refine ⟨V, s, t, hxV, hVa, fun a => ?_⟩
  have hP := compositionCoefficients_restrict hj I P A s hMP le_rfl D E a
  have hQ := compositionCoefficients_restrict hj I Q A t hMQ le_rfl D E a
  exact ⟨hP.1.trans hQ.1.symm, hP.2.trans hQ.2.symm⟩

end CompositionCoefficients

set_option maxHeartbeats 400000 in
private theorem compositeDefect_value
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    (hj : j ≫ (f ≫ σ[π]) = f ≫ σ[π])
    {K : X.OrderedAffineCover} {F : MorphismCover j K K} {A : LiftAtlas π f K}
    (H : MorphismCover j F.cover F.cover) (e : A.Transitions) (he : e.IsCocycle)
    {m : LocalMaps j F A A} {z : (CM[f; π; j; F]).X 1}
    (hz : m.RepresentsDefect e e z)
    {zz : (CM[f; π; j ≫ j; compositeMorphismCover F F H]).X 1}
    (hzz : (compositeLocalMaps H e m).RepresentsDefect e e zz)
    (s : Fin 2 → H.cover.ι)
    (P : AffinePair (j ≫ j) (inter (compositeMorphismCover F F H).opens s))
    (Q : CompositeAffinePair j (inter F.opens (H.source.index ∘ s))
      (inter F.opens (H.target ∘ s)) P.source P.target) (y : Γ(X, P.target)) :
    let I := RingHom.ker π
    let B := derivationsAlongPresheaf (p := f ≫ σ[π]) (q := f ≫ σ[π]) (j ≫ j) I
    let C := derivationsAlongPresheaf (p := f ≫ σ[π]) (q := f ≫ σ[π]) j I
    let d := (Stacks.CategoryTheory.CechComplex.π (compositeMorphismCover F F H).opens B 1 s).hom
    let b := (Stacks.CategoryTheory.CechComplex.π F.opens C 1 (H.source.index ∘ s)).hom z
    let c := (Stacks.CategoryTheory.CechComplex.π F.opens C 1 (H.target ∘ s)).hom z
    ((d zz).val P).val y = (compositionPullback hj I Q c).val y +
      (compositionPrecompose hj I Q b).val y := by
  letI := sectionAlg (f ≫ σ[π]) P.source
  letI := sectionAlg (f ≫ σ[π]) Q.middle
  letI := sectionAlg (f ≫ σ[π]) P.target
  intro I B C d b c
  let V := Q.middle
  let J := compositeMorphismCover F F H
  let hsrc (i : Fin 2) := P.le_source.trans (leOfHom (interπ J.opens s i)).1
  let htgt (i : Fin 2) := P.le_target.trans (leOfHom (interπ J.opens s i)).2
  obtain ⟨x, rfl⟩ := (A.idealSections (J.target (s 1)) P.target (htgt 1) P.affine_target).surj y
  let hmid (i : Fin 2) := Q.le_firstTarget.trans (leOfHom (interπ F.opens (H.source.index ∘ s) i)).2
  let hmid' (i : Fin 2) := Q.le_secondSource.trans (leOfHom (interπ F.opens (H.target ∘ s) i)).1
  let T := (e.app (J.target (s 0)) (J.target (s 1)) P.target (htgt 0) (htgt 1)).hom
  let E := (e.app (J.source.index (s 0)) (J.source.index (s 1)) P.source
    ((hsrc 0).trans (J.source.le_open (s 0))) ((hsrc 1).trans (J.source.le_open (s 1)))).hom
  let coeff := (A.idealSections (J.source.index (s 0)) P.source
    ((hsrc 0).trans (J.source.le_open (s 0))) P.affine_source).coeff
  let red := ((A.chart (J.target (s 1))).reduce (htgt 1)).hom
  have h := hzz s P x
  change ((compositeLocalMaps H e m).app (s 0) P.source P.target
      (hsrc 0) (htgt 0) (Q.le_firstPreimage.trans (j.preimage_mono Q.le_secondPreimage))).hom (T.hom x) -
    E.hom (((compositeLocalMaps H e m).app (s 1) P.source P.target
      (hsrc 1) (htgt 1) (Q.le_firstPreimage.trans (j.preimage_mono Q.le_secondPreimage))).hom x) =
      coeff (((d zz).val P).val (red x)) at h
  rw [compositeLocalMaps_app_eq H e m (s 0) P.source V P.target (hsrc 0)
      (hmid 0) (hmid' 0) (htgt 0) Q.le_firstPreimage Q.le_secondPreimage,
    compositeLocalMaps_app_eq H e m (s 1) P.source V P.target (hsrc 1)
      (hmid 1) (hmid' 1) (htgt 1) Q.le_firstPreimage Q.le_secondPreimage] at h
  have hsum := localMaps_composite_overlap_defect_pullback hj e he hz
    (H.source.index ∘ s) (H.target ∘ s) P.source V P.target Q.le_source Q.le_firstTarget
    Q.le_secondSource Q.le_target P.affine_source Q.affine_middle P.affine_target
    Q.le_firstPreimage Q.le_secondPreimage x
  change ((d zz).val P).val (red x) =
    pullCompositionCoefficient hj I Q.le_firstPreimage (((c.val Q.second).val) (red x)) +
      (b.val Q.first).val ((j.appLE P.target V Q.le_secondPreimage).hom (red x))
  apply (A.idealSections (J.source.index (s 0)) P.source
    ((hsrc 0).trans (J.source.le_open (s 0))) P.affine_source).injective
  exact h.symm.trans hsum

set_option maxHeartbeats 400000 in
private theorem derivationAlongAt_glue
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    (A : LiftAtlas π f K) (i : K.ι) [Surjective (A.chart i).lift.reduction]
    {m : X ⟶ X} {W V : X.Opens} (h : W ≤ m ⁻¹ᵁ V) (hW : W ≤ K.U i) (hWa : IsAffineOpen W)
    {J : Type u} (U : J → X.Opens) (hU : ∀ b, U b ≤ W) (ha : ∀ b, IsAffineOpen (U b))
    (hcover : ∀ x ∈ W, ∃ b, x ∈ U b)
    (d : ∀ b, derivationsAlongAt (p := f ≫ σ[π]) (q := f ≫ σ[π]) m
      (RingHom.ker π) ((hU b).trans h)) (hnear : ∀ (a : Γ(X, V)) b c x, x ∈ U b → x ∈ U c →
      ∃ (Z : X.Opens) (s : Z ≤ U b) (t : Z ≤ U c), x ∈ Z ∧ IsAffineOpen Z ∧
        restrictIdealCoefficient (f ≫ σ[π]) (RingHom.ker π) s ((d b).val a) =
          restrictIdealCoefficient (f ≫ σ[π]) (RingHom.ker π) t ((d c).val a)) :
    ∃ D : derivationsAlongAt (p := f ≫ σ[π]) (q := f ≫ σ[π]) m (RingHom.ker π) h,
      ∀ b a, restrictIdealCoefficient (f ≫ σ[π]) (RingHom.ker π) (hU b) (D.val a) = (d b).val a := by
  let p := f ≫ σ[π]
  let I := RingHom.ker π
  letI := sectionAlg p W
  letI := sectionAlg p V
  choose v hv using fun (a : Γ(X, V)) =>
    idealCoefficient_exists_of_local_data A i hW hWa U hU ha hcover (fun b => (d b).val a) (hnear a)
  have detect {v₁ v₂ : Γ(X, W) ⊗[R'] I}
      (e : ∀ b, restrictIdealCoefficient p I (hU b) v₁ = restrictIdealCoefficient p I (hU b) v₂) :
      v₁ = v₂ := idealCoefficient_eq_of_locally_eq A i hW hWa v₁ v₂ fun x hx => by
    obtain ⟨b, hb⟩ := hcover x hx
    exact ⟨U b, hU b, hb, ha b, e b⟩
  refine ⟨⟨{ toFun := v, map_add' := ?_, map_smul' := ?_ }, ?_⟩, fun b a => hv a b⟩
  · intro a b
    apply detect
    intro c
    rw [map_add, hv, hv, hv, map_add]
  · intro r a
    change v (r • a) = r • v a
    apply detect
    intro c
    calc
      _ = (d c).val (r • a) := hv (r • a) c
      _ = r • (d c).val a := (d c).val.map_smul r a
      _ = _ := by rw [(restrictIdealCoefficient p I (hU c)).map_smul, hv]
  · intro a b
    change v (a * b) = (m.appLE V W h).hom a • v b + (m.appLE V W h).hom b • v a
    apply detect
    intro c
    letI := sectionAlg p (U c)
    let g := Scheme.TwoAffineOpenCover.restrictAlgHom p (hU c)
    have hp (a : Γ(X, V)) : g ((m.appLE V W h).hom a) = (m.appLE V (U c) ((hU c).trans h)).hom a :=
      ConcreteCategory.congr_hom (m.appLE_map h (homOfLE (hU c)).op) a
    rw [map_add, hv]
    change (d c).val (a * b) =
      TensorProduct.map g.toLinearMap LinearMap.id ((m.appLE V W h).hom a • v b) +
        TensorProduct.map g.toLinearMap LinearMap.id ((m.appLE V W h).hom b • v a)
    rw [mapIdealCoefficient_smul, mapIdealCoefficient_smul, hp, hp]
    exact ((d c).property a b).trans (congrArg₂ (· + ·)
      (congrArg ((m.appLE V (U c) ((hU c).trans h)).hom a • ·) (hv b c).symm)
      (congrArg ((m.appLE V (U c) ((hU c).trans h)).hom b • ·) (hv a c).symm))

set_option maxHeartbeats 400000 in
private theorem compositionDerivations_glue
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R} [Surjective σ[π]]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    (hj : j ≫ (f ≫ σ[π]) = f ≫ σ[π]) {K : X.OrderedAffineCover} (A : LiftAtlas π f K)
    {F : MorphismCover j K K} (H : MorphismCover j F.cover F.cover) {n : ℕ}
    (s : Fin (n + 1) → H.cover.ι)
    (D : derivationsAlongOn (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π)
      (inter F.opens (H.source.index ∘ s)))
    (E : derivationsAlongOn (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π)
      (inter F.opens (H.target ∘ s))) :
    let J := compositeMorphismCover F F H
    let B := inter F.opens (H.source.index ∘ s)
    let C := inter F.opens (H.target ∘ s)
    let O := inter J.opens s
    ∃ v w : derivationsAlongOn (p := f ≫ σ[π]) (q := f ≫ σ[π]) (j ≫ j) (RingHom.ker π) O,
      ∀ (P : AffinePair (j ≫ j) O) (U : X.Opens) (hU : U ≤ P.source)
        (Q : CompositeAffinePair j B C U P.target) (a : Γ(X, P.target)),
        restrictIdealCoefficient (f ≫ σ[π]) (RingHom.ker π) hU ((v.val P).val a) =
          (compositionPullback hj (RingHom.ker π) Q E).val a ∧
        restrictIdealCoefficient (f ≫ σ[π]) (RingHom.ker π) hU ((w.val P).val a) =
          (compositionPrecompose hj (RingHom.ker π) Q D).val a := by
  intro J B C O
  let i := J.source.index (s 0)
  have hchart (P : AffinePair (j ≫ j) O) : P.source ≤ K.U i :=
    P.le_source.trans ((leOfHom (interπ J.opens s 0)).1.trans (J.source.le_open (s 0)))
  letI : Surjective (A.chart i).lift.reduction :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
      (A.chart i).lift.pullback.flip inferInstance
  have glueAt (P : AffinePair (j ≫ j) O) :
      ∃ v w : derivationsAlongAt (p := f ≫ σ[π]) (q := f ≫ σ[π]) (j ≫ j) (RingHom.ker π) P.le_preimage,
        ∀ (U : X.Opens) (hU : U ≤ P.source) (Q : CompositeAffinePair j B C U P.target)
          (a : Γ(X, P.target)),
          restrictIdealCoefficient (f ≫ σ[π]) (RingHom.ker π) hU (v.val a) =
            (compositionPullback hj (RingHom.ker π) Q E).val a ∧
          restrictIdealCoefficient (f ≫ σ[π]) (RingHom.ker π) hU (w.val a) =
            (compositionPrecompose hj (RingHom.ker π) Q D).val a := by
    let L := Σ U : {U : X.Opens // U ≤ P.source}, CompositeAffinePair j B C U.val P.target
    let U (b : L) : X.Opens := b.1.val
    have hcover (x : X) (hx : x ∈ P.source) : ∃ b : L, x ∈ U b := by
      obtain ⟨V, M, hxV, hVa, hMa, hVP, hVB, hMB, hMC, hW, hVM, hMW⟩ :=
        compositeOverlap_affine_neighborhood F F H s P hx
      exact ⟨⟨⟨V, hVP⟩, ⟨M, hVB, hMB, hMC, hW, hVa, hMa, P.affine_target, hVM, hMW⟩⟩, hxV⟩
    have hnear (b c : L) (x : X) (hb : x ∈ U b) (hc : x ∈ U c) :=
      compositionCoefficients_agree_near hj (RingHom.ker π) b.2 c.2 D E hb hc
    obtain ⟨v, hv⟩ := derivationAlongAt_glue A i P.le_preimage (hchart P) P.affine_source U
      (fun b => b.1.property) (fun b => b.2.affine_source) hcover
      (fun b => compositionPullback hj (RingHom.ker π) b.2 E) (by
        intro a b c x hb hc
        obtain ⟨V, l, r, hxV, hVa, h⟩ := hnear b c x hb hc
        exact ⟨V, l, r, hxV, hVa, (h a).1⟩)
    obtain ⟨w, hw⟩ := derivationAlongAt_glue A i P.le_preimage (hchart P) P.affine_source U
      (fun b => b.1.property) (fun b => b.2.affine_source) hcover
      (fun b => compositionPrecompose hj (RingHom.ker π) b.2 D) (by
        intro a b c x hb hc
        obtain ⟨V, l, r, hxV, hVa, h⟩ := hnear b c x hb hc
        exact ⟨V, l, r, hxV, hVa, (h a).2⟩)
    exact ⟨v, w, fun V hV Q a => ⟨hv ⟨⟨V, hV⟩, Q⟩ a, hw ⟨⟨V, hV⟩, Q⟩ a⟩⟩
  choose v w hlocal using glueAt
  refine ⟨⟨v, ?_⟩, ⟨w, ?_⟩, hlocal⟩
  all_goals
    intro P Q hS hT a
    apply idealCoefficient_eq_of_locally_eq A i (hchart P) P.affine_source
    intro x hx
    obtain ⟨U, M, hxU, hUa, hMa, hUP, hUB, hMB, hMC, hW, hUM, hMW⟩ :=
      compositeOverlap_affine_neighborhood F F H s P hx
    let L : CompositeAffinePair j B C U P.target :=
      ⟨M, hUB, hMB, hMC, hW, hUa, hMa, P.affine_target, hUM, hMW⟩
    have htarget : O.2 = C.2 := by
      change (inter J.opens s).2 = (inter F.opens (H.target ∘ s)).2
      rw [inter_eq_iInf, Prod.snd_iInf, inter_eq_iInf, Prod.snd_iInf] <;> rfl
    let L' : CompositeAffinePair j B C U Q.target :=
      ⟨M, hUB, hMB, hMC, Q.le_target.trans htarget.le, hUa, hMa, Q.affine_target, hUM,
        hMW.trans (j.preimage_mono hT)⟩
    let p := f ≫ σ[π]
    have hsmall := hlocal P U hUP L (sectionRes p hT a)
    have hbig := hlocal Q U (hUP.trans hS) L' a
    have hmid := compositionCoefficients_restrict hj (RingHom.ker π) L' L le_rfl le_rfl hT D E a
    letI := sectionAlg p U
    have hrefl : restrictIdealCoefficient p (RingHom.ker π) (le_rfl : U ≤ U) = LinearMap.id := by
      unfold restrictIdealCoefficient
      have hr : (sectionRes p (le_rfl : U ≤ U)).toLinearMap = LinearMap.id :=
        LinearMap.ext fun b => ConcreteCategory.congr_hom (X.presheaf.map_id _) b
      rw [hr, TensorProduct.map_id]
    refine ⟨U, hUP, hxU, hUa, ?_⟩
    rw [restrictIdealCoefficient_trans]
  · exact hbig.1.trans ((LinearMap.congr_fun hrefl _).symm.trans (hmid.1.trans hsmall.1.symm))
  · exact hbig.2.trans ((LinearMap.congr_fun hrefl _).symm.trans (hmid.2.trans hsmall.2.symm))

-- The alternating differential uses the same three affine opens on every face.
set_option maxHeartbeats 400000 in
private theorem compositionCoefficients_d_one
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    (hj : j ≫ (f ≫ σ[π]) = f ≫ σ[π])
    {K : X.OrderedAffineCover} {F : MorphismCover j K K}
    (H : MorphismCover j F.cover F.cover) (s : Fin 3 → H.cover.ι)
    {U W : X.Opens}
    (P : CompositeAffinePair j (inter F.opens (H.source.index ∘ s))
      (inter F.opens (H.target ∘ s)) U W)
    (z : (CM[f; π; j; F]).X 1) (a : Γ(X, W)) :
    let p := f ≫ σ[π]
    let I := RingHom.ker π
    letI := sectionAlg p U
    let B := derivationsAlongPresheaf (p := p) (q := p) j I
    let z' := ((CM[f; π; j; F]).d 1 2).hom z
    let src (n : ℕ) (t : Fin (n + 1) → H.cover.ι) x :=
      (Stacks.CategoryTheory.CechComplex.π F.opens B n (H.source.index ∘ t)).hom x
    let tgt (n : ℕ) (t : Fin (n + 1) → H.cover.ι) x :=
      (Stacks.CategoryTheory.CechComplex.π F.opens B n (H.target ∘ t)).hom x
    let pull (i : Fin 3) :=
      (compositionPullback hj I (P.face (H := H) (s := s) i) (tgt 1 (s ∘ i.succAbove) z)).val a
    let pre (i : Fin 3) :=
      (compositionPrecompose hj I (P.face (H := H) (s := s) i) (src 1 (s ∘ i.succAbove) z)).val a
    (compositionPullback hj I P (tgt 2 s z')).val a = pull 0 - pull 1 + pull 2 ∧
      (compositionPrecompose hj I P (src 2 s z')).val a = pre 0 - pre 1 + pre 2 := by
  intro p I B z' src tgt pull pre
  constructor
  · let g := pullCompositionCoefficient hj I P.le_firstPreimage
    let faceValue (i : Fin 3) :=
      ((tgt 1 (s ∘ i.succAbove) z).val (P.face (H := H) (s := s) i).second).val a
    change g (((tgt 2 s z').val P.second).val a) =
      g (faceValue 0) - g (faceValue 1) + g (faceValue 2)
    calc
      _ = g (faceValue 0 - faceValue 1 + faceValue 2) := congrArg g
        (AbelianDeformMorphism.along_d_one_eval (p := p) (q := p) I F (H.target ∘ s) P.second z a)
      _ = _ := by rw [map_add g, map_sub g]
  · exact AbelianDeformMorphism.along_d_one_eval (p := p) (q := p) I F (H.source.index ∘ s) P.first z
      ((j.appLE W P.middle P.le_secondPreimage).hom a)

-- Assemble the two local terms and compare their sum with the signed composite defect.
set_option maxHeartbeats 400000 in
private theorem compositeDefect_eq_add
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R} [Surjective σ[π]]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    (hj : j ≫ (f ≫ σ[π]) = f ≫ σ[π])
    {K : X.OrderedAffineCover} {F : MorphismCover j K K} {A : LiftAtlas π f K}
    (H : MorphismCover j F.cover F.cover) (e : A.Transitions) (he : e.IsCocycle)
    {m : LocalMaps j F A A} {z : (CM[f; π; j; F]).X 1} (hz : m.RepresentsDefect e e z)
    {zz : (CM[f; π; j ≫ j; compositeMorphismCover F F H]).X 1}
    (hzz : (compositeLocalMaps H e m).RepresentsDefect e e zz) :
    let p := f ≫ σ[π]
    let I := RingHom.ker π
    let J := compositeMorphismCover F F H
    let B := derivationsAlongPresheaf (p := p) (q := p) (j ≫ j) I
    let C := derivationsAlongPresheaf (p := p) (q := p) j I
    ∃ v w : (CM[f; π; j ≫ j; J]).X 1, zz = v + w ∧
      ∀ (s : Fin 2 → H.cover.ι) (P : AffinePair (j ≫ j) (inter J.opens s))
        (U : X.Opens) (hU : U ≤ P.source)
        (Q : CompositeAffinePair j (inter F.opens (H.source.index ∘ s))
          (inter F.opens (H.target ∘ s)) U P.target) (a : Γ(X, P.target)),
        let d := (Stacks.CategoryTheory.CechComplex.π J.opens B 1 s).hom
        let c := (Stacks.CategoryTheory.CechComplex.π F.opens C 1 (H.target ∘ s)).hom z
        let b := (Stacks.CategoryTheory.CechComplex.π F.opens C 1 (H.source.index ∘ s)).hom z
        restrictIdealCoefficient p I hU (((d v).val P).val a) = (compositionPullback hj I Q c).val a ∧
        restrictIdealCoefficient p I hU (((d w).val P).val a) = (compositionPrecompose hj I Q b).val a := by
  intro p I J B C
  let proj (s : Fin 2 → H.cover.ι) := (Stacks.CategoryTheory.CechComplex.π J.opens B 1 s).hom
  let projF (s : Fin 2 → F.cover.ι) := (Stacks.CategoryTheory.CechComplex.π F.opens C 1 s).hom
  have glue (s : Fin 2 → H.cover.ι) := compositionDerivations_glue (F := F) hj A H (n := 1) s
    (projF (H.source.index ∘ s) z) (projF (H.target ∘ s) z)
  dsimp only at glue
  choose v w hlocal using glue
  have hvv := (cochain_projections_bijective J.opens B 1).2 v
  have hww := (cochain_projections_bijective J.opens B 1).2 w
  refine ⟨hvv.choose, hww.choose, ?_, fun s P U hU Q a => ?_⟩
  · apply (cochain_projections_bijective J.opens B 1).1
    funext s
    change proj s zz = proj s (hvv.choose + hww.choose)
    rw [map_add, show proj s hvv.choose = v s from congrFun hvv.choose_spec s,
      show proj s hww.choose = w s from congrFun hww.choose_spec s]
    apply Subtype.ext
    funext P
    letI := sectionAlg p P.source
    letI := sectionAlg p P.target
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    let i := J.source.index (s 0)
    have hchart : P.source ≤ K.U i :=
      P.le_source.trans ((leOfHom (interπ J.opens s 0)).1.trans (J.source.le_open (s 0)))
    letI : Surjective (A.chart i).lift.reduction :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
        (A.chart i).lift.pullback.flip inferInstance
    apply idealCoefficient_eq_of_locally_eq A i hchart P.affine_source
    intro x hx
    have hnbhd := compositeOverlap_affine_neighborhood F F H s P hx
    choose U V hxU hUa hVa hUP hU hV hV' hW hUV hVW using hnbhd
    let Q := CompositeAffinePair.mk V hU hV hV' hW hUa hVa P.affine_target hUV hVW
    let P' : AffinePair (j ≫ j) (inter J.opens s) :=
      ⟨U, P.target, hUP.trans P.le_source, P.le_target, hUa, P.affine_target, Q.le_preimage⟩
    refine ⟨U, hUP, hxU, hUa, ?_⟩
    change restrictIdealCoefficient p I hUP (((proj s zz).val P).val a) =
      restrictIdealCoefficient p I hUP (((v s).val P).val a + ((w s).val P).val a)
    rw [map_add, (hlocal s P U hUP Q a).1, (hlocal s P U hUP Q a).2]
    have hid : sectionRes p (le_refl P.target) a = a :=
      ConcreteCategory.congr_hom (X.presheaf.map_id (Opposite.op P.target)) a
    have hres : restrictIdealCoefficient p I hUP (((proj s zz).val P).val a) =
        ((proj s zz).val P').val (sectionRes p (le_refl P.target) a) :=
      (proj s zz).property P' P hUP le_rfl a
    have hvalue := compositeDefect_value (π := π) (F := F) (A := A) (m := m) (z := z) (zz := zz)
      hj H e he hz hzz s P' Q a
    exact hres.trans ((congrArg (fun y : Γ(X, P.target) => ((proj s zz).val P').val y) hid).trans hvalue)
  · let property (x y : B.obj (Opposite.op (inter J.opens s))) : Prop :=
      restrictIdealCoefficient p I hU ((x.val P).val a) =
        (compositionPullback hj I Q (projF (H.target ∘ s) z)).val a ∧
      restrictIdealCoefficient p I hU ((y.val P).val a) =
        (compositionPrecompose hj I Q (projF (H.source.index ∘ s) z)).val a
    have hproj : property (proj s hvv.choose) (proj s hww.choose) = property (v s) (w s) :=
      congrArg₂ property (congrFun hvv.choose_spec s) (congrFun hww.choose_spec s)
    exact hproj.mpr (hlocal s P U hU Q a)

local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

set_option maxHeartbeats 400000 in
private theorem along_d_one_restrict
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {g : X ⟶ X}
    {K : X.OrderedAffineCover} (J : MorphismCover g K K) (s : Fin 3 → J.cover.ι)
    (P : AffinePair g (inter J.opens s)) {U : X.Opens} (hU : U ≤ P.source)
    (v : (CM[f; π; g; J]).X 1) (a : Γ(X, P.target)) :
    let p := f ≫ σ[π]
    let I := RingHom.ker π
    let B := derivationsAlongPresheaf (p := p) (q := p) g I
    letI : Limits.HasProducts.{u} (ModuleCat.{u} R') :=
      fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := R')
    letI := sectionAlg p U
    let res := restrictIdealCoefficient p I hU
    let face (i : Fin 3) :=
      res ((((cechπ J.opens B 1 (s ∘ i.succAbove)).hom v).val
        (AbelianDeformMorphism.affinePair_face (F := J) P i)).val a)
    res ((((cechπ J.opens B 2 s).hom (((CM[f; π; g; J]).d 1 2).hom v)).val P).val a) =
      face 0 - face 1 + face 2 := by
  intro p I B res face
  letI : Limits.HasProducts.{u} (ModuleCat.{u} R') :=
    fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := R')
  letI := sectionAlg p P.source
  let value (i : Fin 3) : Γ(X, P.source) ⊗[R'] I :=
    ((((cechπ J.opens B 1 (s ∘ i.succAbove)).hom v).val
      (AbelianDeformMorphism.affinePair_face (F := J) P i)).val a)
  have h := congrArg res (AbelianDeformMorphism.along_d_one_eval (p := p) (q := p) I J s P v a)
  calc
    _ = res (value 0 - value 1 + value 2) := h
    _ = _ := (map_add res (value 0 - value 1) (value 2)).trans
      (congrArg (fun b => b + res (value 2)) (map_sub res (value 0) (value 1)))

open Stacks.CategoryTheory.CechComplex in
set_option maxHeartbeats 400000 in
private theorem along_d_one_eq_zero_of_locally_zero
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R} [Surjective σ[π]]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {g : X ⟶ X}
    {K : X.OrderedAffineCover} (A : LiftAtlas π f K) (J : MorphismCover g K K)
    (v : (CM[f; π; g; J]).X 1)
    (hloc : let p := f ≫ σ[π]
      let I := RingHom.ker π
      let B := derivationsAlongPresheaf (p := p) (q := p) g I
      ∀ (s : Fin 3 → J.cover.ι) (P : AffinePair g (inter J.opens s))
        (a : Γ(X, P.target)) (x : X), x ∈ P.source →
        ∃ (U : X.Opens) (hU : U ≤ P.source), x ∈ U ∧ IsAffineOpen U ∧
          restrictIdealCoefficient p I hU
            ((((cechπ J.opens B 2 s).hom (((CM[f; π; g; J]).d 1 2).hom v)).val P).val a) = 0) :
    ((CM[f; π; g; J]).d 1 2).hom v = 0 := by
  let p := f ≫ σ[π]
  let I := RingHom.ker π
  let B := derivationsAlongPresheaf (p := p) (q := p) g I
  apply (cochain_projections_bijective J.opens B 2).1
  funext s
  change (cechπ J.opens B 2 s).hom (((CM[f; π; g; J]).d 1 2).hom v) =
    (cechπ J.opens B 2 s).hom 0
  rw [map_zero]
  apply Subtype.ext
  funext P
  letI := sectionAlg p P.source
  letI := sectionAlg p P.target
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  let i := J.source.index (s 0)
  have hchart : P.source ≤ K.U i :=
    P.le_source.trans ((leOfHom (interπ J.opens s 0)).1.trans (J.source.le_open (s 0)))
  letI : Surjective (A.chart i).lift.reduction :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
      (A.chart i).lift.pullback.flip inferInstance
  apply idealCoefficient_eq_of_locally_eq A i hchart P.affine_source
  intro x hx
  obtain ⟨U, hU, hxU, hUa, hzero⟩ := hloc s P a x hx
  refine ⟨U, hU, hxU, hUa, ?_⟩
  exact hzero.trans ((restrictIdealCoefficient p I hU).map_zero.symm)

open Stacks.CategoryTheory.CechComplex in
set_option maxHeartbeats 400000 in
private theorem compositionCochains_d_one_eq_zero
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R} [Surjective σ[π]]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    (hj : j ≫ (f ≫ σ[π]) = f ≫ σ[π])
    {K : X.OrderedAffineCover} {F : MorphismCover j K K} (A : LiftAtlas π f K)
    (H : MorphismCover j F.cover F.cover) (z : (CM[f; π; j; F]).X 1)
    (hz : ((CM[f; π; j; F]).d 1 2).hom z = 0)
    (v w : (CM[f; π; j ≫ j; compositeMorphismCover F F H]).X 1)
    (hlocal : let p := f ≫ σ[π]
      let I := RingHom.ker π
      let J := compositeMorphismCover F F H
      let B := derivationsAlongPresheaf (p := p) (q := p) (j ≫ j) I
      let C := derivationsAlongPresheaf (p := p) (q := p) j I
      ∀ (s : Fin 2 → H.cover.ι) (P : AffinePair (j ≫ j) (inter J.opens s))
        (U : X.Opens) (hU : U ≤ P.source)
        (Q : CompositeAffinePair j (inter F.opens (H.source.index ∘ s))
          (inter F.opens (H.target ∘ s)) U P.target) (a : Γ(X, P.target)),
        let d := (cechπ J.opens B 1 s).hom
        let c := (cechπ F.opens C 1 (H.target ∘ s)).hom z
        let b := (cechπ F.opens C 1 (H.source.index ∘ s)).hom z
        restrictIdealCoefficient p I hU (((d v).val P).val a) = (compositionPullback hj I Q c).val a ∧
        restrictIdealCoefficient p I hU (((d w).val P).val a) = (compositionPrecompose hj I Q b).val a) :
    let J := compositeMorphismCover F F H
    ((CM[f; π; j ≫ j; J]).d 1 2).hom v = 0 ∧
      ((CM[f; π; j ≫ j; J]).d 1 2).hom w = 0 := by
  intro J
  let p := f ≫ σ[π]
  let I := RingHom.ker π
  let C := derivationsAlongPresheaf (p := p) (q := p) j I
  letI : Limits.HasProducts.{u} (ModuleCat.{u} R') :=
    fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := R')
  constructor
  all_goals
    apply along_d_one_eq_zero_of_locally_zero A J
    intro _p _I _B s P a x hx
    obtain ⟨U, M, hxU, hUa, hMa, hUP, hUB, hMB, hMC, hW, hUM, hMW⟩ :=
      compositeOverlap_affine_neighborhood F F H s P hx
    let Q : CompositeAffinePair j (inter F.opens (H.source.index ∘ s))
        (inter F.opens (H.target ∘ s)) U P.target :=
      ⟨M, hUB, hMB, hMC, hW, hUa, hMa, P.affine_target, hUM, hMW⟩
    have hface (i : Fin 3) :=
      hlocal (s ∘ i.succAbove) (AbelianDeformMorphism.affinePair_face (F := J) P i) U hUP
        (Q.face (H := H) (s := s) i) a
    have hd := compositionCoefficients_d_one hj H s Q z a
    dsimp only at hd
    refine ⟨U, hUP, hxU, hUa, ?_⟩
    letI := sectionAlg p U
  · have hsum := congrArg₂ (· + ·)
      (congrArg₂ (· - ·) (hface 0).1 (hface 1).1) (hface 2).1
    refine (along_d_one_restrict J s P hUP v a).trans (hsum.trans (hd.1.symm.trans ?_))
    let proj := (cechπ F.opens C 2 (H.target ∘ s)).hom
    have hzero := (congrArg proj hz).trans proj.map_zero
    calc
      _ = (compositionPullback hj I Q 0).val a :=
        congrArg (fun b => (compositionPullback hj I Q b).val a) hzero
      _ = 0 := (pullCompositionCoefficient hj I Q.le_firstPreimage).map_zero
  · have hsum := congrArg₂ (· + ·)
      (congrArg₂ (· - ·) (hface 0).2 (hface 1).2) (hface 2).2
    refine (along_d_one_restrict J s P hUP w a).trans (hsum.trans (hd.2.symm.trans ?_))
    let proj := (cechπ F.opens C 2 (H.source.index ∘ s)).hom
    have hzero := (congrArg proj hz).trans proj.map_zero
    calc
      _ = (compositionPrecompose hj I Q 0).val a :=
        congrArg (fun b => (compositionPrecompose hj I Q b).val a) hzero
      _ = 0 := rfl

private theorem cycles_eq_add_of_cochain_eq_add
    {S : Type u} [CommRing S] (N : CochainComplex (ModuleCat.{u} S) ℕ)
    (zz : N.cycles 1) (v w : N.X 1) (hv : (N.d 1 2).hom v = 0)
    (hw : (N.d 1 2).hom w = 0) (hadd : (N.iCycles 1).hom zz = v + w) :
    ∃ v' w' : N.cycles 1, zz = v' + w' ∧ (N.iCycles 1).hom v' = v ∧ (N.iCycles 1).hom w' = w := by
  have hnext : (ComplexShape.up ℕ).next 1 = 2 :=
    (ComplexShape.up ℕ).next_eq' (show 1 + 1 = 2 from rfl)
  let v' : N.cycles 1 := N.cyclesMk v 2 hnext hv
  let w' : N.cycles 1 := N.cyclesMk w 2 hnext hw
  have hv' : (N.iCycles 1).hom v' = v := N.i_cyclesMk v 2 hnext hv
  have hw' : (N.iCycles 1).hom w' = w := N.i_cyclesMk w 2 hnext hw
  refine ⟨v', w', ?_, hv', hw'⟩
  apply (ModuleCat.mono_iff_injective (N.iCycles 1)).mp inferInstance
  rw [map_add, hv', hw']
  exact hadd

set_option maxHeartbeats 400000 in
private theorem compositeDefect_cycles_eq_add
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R} [Surjective σ[π]]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    (hj : j ≫ (f ≫ σ[π]) = f ≫ σ[π])
    {K : X.OrderedAffineCover} {F : MorphismCover j K K} {A : LiftAtlas π f K}
    (H : MorphismCover j F.cover F.cover) (e : A.Transitions) (he : e.IsCocycle)
    {m : LocalMaps j F A A} (z : (CM[f; π; j; F]).cycles 1)
    (hz : m.RepresentsDefect e e (((CM[f; π; j; F]).iCycles 1).hom z))
    (zz : (CM[f; π; j ≫ j; compositeMorphismCover F F H]).cycles 1)
    (hzz : (compositeLocalMaps H e m).RepresentsDefect e e
      (((CM[f; π; j ≫ j; compositeMorphismCover F F H]).iCycles 1).hom zz)) :
    let p := f ≫ σ[π]
    let I := RingHom.ker π
    let J := compositeMorphismCover F F H
    let M := CM[f; π; j; F]
    let N := CM[f; π; j ≫ j; J]
    let B := derivationsAlongPresheaf (p := p) (q := p) (j ≫ j) I
    let C := derivationsAlongPresheaf (p := p) (q := p) j I
    ∃ (v w : N.X 1) (v' w' : N.cycles 1),
      zz = v' + w' ∧ (N.iCycles 1).hom v' = v ∧ (N.iCycles 1).hom w' = w ∧
      ∀ (s : Fin 2 → H.cover.ι) (P : AffinePair (j ≫ j) (inter J.opens s))
        (U : X.Opens) (hU : U ≤ P.source)
        (Q : CompositeAffinePair j (inter F.opens (H.source.index ∘ s))
          (inter F.opens (H.target ∘ s)) U P.target) (a : Γ(X, P.target)),
        let d := (cechπ J.opens B 1 s).hom
        let c := (cechπ F.opens C 1 (H.target ∘ s)).hom ((M.iCycles 1).hom z)
        let b := (cechπ F.opens C 1 (H.source.index ∘ s)).hom ((M.iCycles 1).hom z)
        restrictIdealCoefficient p I hU (((d v).val P).val a) = (compositionPullback hj I Q c).val a ∧
        restrictIdealCoefficient p I hU (((d w).val P).val a) = (compositionPrecompose hj I Q b).val a := by
  intro p I J M N B C
  let z₁ := (M.iCycles 1).hom z
  have hd : (M.d 1 2).hom z₁ = 0 := ConcreteCategory.congr_hom (M.iCycles_d 1 2) z
  have hsumLocal := compositeDefect_eq_add (F := F) hj H e he
    (z := z₁) (zz := (N.iCycles 1).hom zz) hz hzz
  obtain ⟨v, w, hadd, hlocal⟩ := hsumLocal
  have hcycles := compositionCochains_d_one_eq_zero (F := F) hj A H z₁ hd v w hlocal
  obtain ⟨hv, hw⟩ := hcycles
  have hsplit := cycles_eq_add_of_cochain_eq_add N zz v w hv hw hadd
  obtain ⟨v', w', hsum, hv', hw'⟩ := hsplit
  exact ⟨v, w, v', w', hsum, hv', hw', hlocal⟩

private abbrev refineMorphismCoverSource
    {X : Scheme.{u}} {g : X ⟶ X} {K L : X.OrderedAffineCover}
    (F : MorphismCover g K K) (r : Refinement L F.cover) : MorphismCover g K K where
  cover := L
  source := ⟨F.source.index ∘ r.index, fun i => (r.le_open i).trans (F.source.le_open (r.index i))⟩
  target := F.target ∘ r.index
  le_preimage i := (r.le_open i).trans (F.le_preimage (r.index i))

section SourceRefinement

open Stacks.CategoryTheory.CechComplex (interLift lift lift_comp_π)

variable {S : Type u} [CommRing S] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of S)}
    {g : X ⟶ X} {K L : X.OrderedAffineCover} (F : MorphismCover g K K)
    (r : Refinement L F.cover) (I : Ideal S)

private noncomputable def pairedTupleRestriction {n : ℕ} (s : Fin n → L.ι) :
    @Quiver.Hom (X.Opens × X.Opens) (Preorder.smallCategory (X.Opens × X.Opens)).toQuiver
      (inter (refineMorphismCoverSource F r).opens s) (inter F.opens (r.index ∘ s)) :=
  interLift F.opens fun i =>
    let inc := leOfHom (interπ (refineMorphismCoverSource F r).opens s i)
    homOfLE ⟨inc.1.trans (r.le_open (s i)), inc.2⟩

private noncomputable def refineMorphismCochains (n : ℕ) :
    (morphismCech (p := p) (q := p) g I F).X n ⟶
      (morphismCech (p := p) (q := p) g I (refineMorphismCoverSource F r)).X n :=
  let B := derivationsAlongPresheaf (p := p) (q := p) g I
  lift (refineMorphismCoverSource F r).opens B fun s =>
    cechπ F.opens B n (r.index ∘ s) ≫ B.map (pairedTupleRestriction F r s).op

private noncomputable def refineMorphismCochainMap :
    morphismCech (p := p) (q := p) g I F ⟶
      morphismCech (p := p) (q := p) g I (refineMorphismCoverSource F r) :=
  chartRefinementCochainMap F.opens (derivationsAlongPresheaf (p := p) (q := p) g I)
    (refineMorphismCoverSource F r).opens r.index
    (fun i => homOfLE ⟨r.le_open i, le_rfl⟩)

private theorem refineMorphismCochainMap_homologyπ (n : ℕ)
    (z : (morphismCech (p := p) (q := p) g I F).cycles n)
    (z' : (morphismCech (p := p) (q := p) g I (refineMorphismCoverSource F r)).cycles n)
    (h : (refineMorphismCochains (p := p) F r I n).hom
          (((morphismCech (p := p) (q := p) g I F).iCycles n).hom z) =
        ((morphismCech (p := p) (q := p) g I (refineMorphismCoverSource F r)).iCycles n).hom z') :
    (HomologicalComplex.homologyMap (refineMorphismCochainMap (p := p) F r I) n).hom
        (((morphismCech (p := p) (q := p) g I F).homologyπ n).hom z) =
      ((morphismCech (p := p) (q := p) g I (refineMorphismCoverSource F r)).homologyπ n).hom z' := by
  let N := morphismCech (p := p) (q := p) g I (refineMorphismCoverSource F r)
  let R := refineMorphismCochainMap (p := p) F r I
  have hz : (HomologicalComplex.cyclesMap R n).hom z = z' := by
    apply (ModuleCat.mono_iff_injective (N.iCycles n)).mp inferInstance
    exact (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i R n) z).trans h
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality R n) z).trans
    (congrArg (N.homologyπ n).hom hz)

set_option maxHeartbeats 400000 in
private theorem refineMorphismCochains_apply (n : ℕ) (s : Fin (n + 1) → L.ι)
    (P : AffinePair g (inter (refineMorphismCoverSource F r).opens s))
    (v : (morphismCech (p := p) (q := p) g I F).X n) (a : Γ(X, P.target)) :
    let B := derivationsAlongPresheaf (p := p) (q := p) g I
    let inc := leOfHom (pairedTupleRestriction F r s)
    let P' : AffinePair g (inter F.opens (r.index ∘ s)) :=
      { P with le_source := P.le_source.trans inc.1, le_target := P.le_target.trans inc.2 }
    (((cechπ (refineMorphismCoverSource F r).opens B n s).hom
        ((refineMorphismCochains (p := p) F r I n).hom v)).val P).val a =
      (((cechπ F.opens B n (r.index ∘ s)).hom v).val P').val a := by
  intro B inc P'
  have h := ConcreteCategory.congr_hom
    (lift_comp_π (refineMorphismCoverSource F r).opens B
      (fun t => cechπ F.opens B n (r.index ∘ t) ≫ B.map (pairedTupleRestriction F r t).op) s) v
  change (cechπ (refineMorphismCoverSource F r).opens B n s).hom
      ((refineMorphismCochains (p := p) F r I n).hom v) =
    (B.map (pairedTupleRestriction F r s).op).hom ((cechπ F.opens B n (r.index ∘ s)).hom v) at h
  let ev (d : B.obj (Opposite.op (inter (refineMorphismCoverSource F r).opens s))) :=
    (d.val P).val a
  exact congrArg ev h

end SourceRefinement

private abbrev CompositionCochainFormulas
    {S : Type u} [CommRing S] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of S)}
    {j : X ⟶ X} (hj : j ≫ p = p) (I : Ideal S)
    {K : X.OrderedAffineCover} {F : MorphismCover j K K}
    (H : MorphismCover j F.cover F.cover) (z : (morphismCech (p := p) (q := p) j I F).X 1)
    (v w : (morphismCech (p := p) (q := p) (j ≫ j) I (compositeMorphismCover F F H)).X 1) : Prop :=
    let J := compositeMorphismCover F F H
    let B := derivationsAlongPresheaf (p := p) (q := p) (j ≫ j) I
    let C := derivationsAlongPresheaf (p := p) (q := p) j I
    ∀ (s : Fin 2 → H.cover.ι) (P : AffinePair (j ≫ j) (inter J.opens s))
      (U : X.Opens) (hU : U ≤ P.source)
      (Q : CompositeAffinePair j (inter F.opens (H.source.index ∘ s))
        (inter F.opens (H.target ∘ s)) U P.target) (a : Γ(X, P.target)),
      let d := (cechπ J.opens B 1 s).hom
      let c := (cechπ F.opens C 1 (H.target ∘ s)).hom z
      let b := (cechπ F.opens C 1 (H.source.index ∘ s)).hom z
      restrictIdealCoefficient p I hU (((d v).val P).val a) = (compositionPullback hj I Q c).val a ∧
      restrictIdealCoefficient p I hU (((d w).val P).val a) = (compositionPrecompose hj I Q b).val a

set_option maxHeartbeats 400000 in
private theorem compositionCochainFormulas_refine
    {S : Type u} [CommRing S] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of S)}
    {j : X ⟶ X} (hj : j ≫ p = p) (I : Ideal S)
    {K L : X.OrderedAffineCover} {F : MorphismCover j K K}
    (H : MorphismCover j F.cover F.cover) (r : Refinement L H.cover)
    {z : (morphismCech (p := p) (q := p) j I F).X 1}
    {v w : (morphismCech (p := p) (q := p) (j ≫ j) I (compositeMorphismCover F F H)).X 1}
    (h : CompositionCochainFormulas hj I H z v w) :
    let restrict := (refineMorphismCochains (p := p) (compositeMorphismCover F F H) r I 1).hom
    CompositionCochainFormulas hj I (refineMorphismCoverSource H r) z (restrict v) (restrict w) := by
  intro restrict s P U hU Q a
  let J := compositeMorphismCover F F H
  let inc := leOfHom (pairedTupleRestriction J r s)
  let P' : AffinePair (j ≫ j) (inter J.opens (r.index ∘ s)) :=
    { P with le_source := P.le_source.trans inc.1, le_target := P.le_target.trans inc.2 }
  have hOld := h (r.index ∘ s) P' U hU Q a
  exact ⟨(congrArg (restrictIdealCoefficient p I hU)
      (refineMorphismCochains_apply (p := p) J r I 1 s P v a)).trans hOld.1,
    (congrArg (restrictIdealCoefficient p I hU)
      (refineMorphismCochains_apply (p := p) J r I 1 s P w a)).trans hOld.2⟩

set_option maxHeartbeats 400000 in
private theorem along_one_eq_of_locally_eq
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R} [Surjective σ[π]]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {g : X ⟶ X}
    {K : X.OrderedAffineCover} (A : LiftAtlas π f K) (J : MorphismCover g K K)
    (v w : (CM[f; π; g; J]).X 1)
    (hloc : let p := f ≫ σ[π]
      let I := RingHom.ker π
      let B := derivationsAlongPresheaf (p := p) (q := p) g I
      ∀ (s : Fin 2 → J.cover.ι) (P : AffinePair g (inter J.opens s))
        (a : Γ(X, P.target)) (x : X), x ∈ P.source →
        ∃ (U : X.Opens) (hU : U ≤ P.source), x ∈ U ∧ IsAffineOpen U ∧
          restrictIdealCoefficient p I hU ((((cechπ J.opens B 1 s).hom v).val P).val a) =
            restrictIdealCoefficient p I hU ((((cechπ J.opens B 1 s).hom w).val P).val a)) :
    v = w := by
  let p := f ≫ σ[π]
  let I := RingHom.ker π
  let B := derivationsAlongPresheaf (p := p) (q := p) g I
  apply (cochain_projections_bijective J.opens B 1).1
  funext s
  apply Subtype.ext
  funext P
  letI := sectionAlg p P.source
  letI := sectionAlg p P.target
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  let i := J.source.index (s 0)
  have hchart : P.source ≤ K.U i :=
    P.le_source.trans ((leOfHom (interπ J.opens s 0)).1.trans (J.source.le_open (s 0)))
  letI : Surjective (A.chart i).lift.reduction :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
      (A.chart i).lift.pullback.flip inferInstance
  exact idealCoefficient_eq_of_locally_eq A i hchart P.affine_source _ _ (hloc s P a)

set_option maxHeartbeats 400000 in
private theorem compositionCochainFormulas_unique
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R} [Surjective σ[π]]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    (hj : j ≫ (f ≫ σ[π]) = f ≫ σ[π])
    {K : X.OrderedAffineCover} {F : MorphismCover j K K} (A : LiftAtlas π f K)
    (H : MorphismCover j F.cover F.cover) {z : (CM[f; π; j; F]).X 1}
    {v v' w w' : (CM[f; π; j ≫ j; compositeMorphismCover F F H]).X 1}
    (h : CompositionCochainFormulas hj (RingHom.ker π) H z v w)
    (h' : CompositionCochainFormulas hj (RingHom.ker π) H z v' w') : v = v' ∧ w = w' := by
  constructor
  all_goals
    apply along_one_eq_of_locally_eq A (compositeMorphismCover F F H)
    intro _p _I _B s P a x hx
    obtain ⟨U, M, hxU, hUa, hMa, hUP, hUB, hMB, hMC, hW, hUM, hMW⟩ :=
      compositeOverlap_affine_neighborhood F F H s P hx
    let Q : CompositeAffinePair j (inter F.opens (H.source.index ∘ s))
        (inter F.opens (H.target ∘ s)) U P.target :=
      ⟨M, hUB, hMB, hMC, hW, hUa, hMa, P.affine_target, hUM, hMW⟩
    have h₁ := h s P U hUP Q a
    have h₂ := h' s P U hUP Q a
    refine ⟨U, hUP, hxU, hUa, ?_⟩
  · exact h₁.1.trans h₂.1.symm
  · exact h₁.2.trans h₂.2.symm

set_option maxHeartbeats 400000 in
private theorem compositionCochains_eq_on_refinement
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R} [Surjective σ[π]]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    (hj : j ≫ (f ≫ σ[π]) = f ≫ σ[π])
    {K L : X.OrderedAffineCover} {F : MorphismCover j K K} (A : LiftAtlas π f K)
    (H : MorphismCover j F.cover F.cover) (r : Refinement L H.cover)
    {z : (CM[f; π; j; F]).X 1}
    {v w : (CM[f; π; j ≫ j; compositeMorphismCover F F H]).X 1}
    {v' w' : (CM[f; π; j ≫ j; compositeMorphismCover F F (refineMorphismCoverSource H r)]).X 1}
    (h : CompositionCochainFormulas hj (RingHom.ker π) H z v w)
    (h' : CompositionCochainFormulas hj (RingHom.ker π) (refineMorphismCoverSource H r) z v' w') :
    let restrict := (refineMorphismCochains (p := f ≫ σ[π]) (compositeMorphismCover F F H) r
      (RingHom.ker π) 1).hom
    restrict v = v' ∧ restrict w = w' :=
  compositionCochainFormulas_unique hj A (refineMorphismCoverSource H r)
    (compositionCochainFormulas_refine hj (RingHom.ker π) H r h) h'

private theorem compositionClasses_eq_on_refinement
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R} [Surjective σ[π]]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    (hj : j ≫ (f ≫ σ[π]) = f ≫ σ[π])
    {K L : X.OrderedAffineCover} {F : MorphismCover j K K} (A : LiftAtlas π f K)
    (H : MorphismCover j F.cover F.cover) (r : Refinement L H.cover)
    {z : (CM[f; π; j; F]).X 1} :
    let J := compositeMorphismCover F F H
    let N := CM[f; π; j ≫ j; J]
    let N' := CM[f; π; j ≫ j; compositeMorphismCover F F (refineMorphismCoverSource H r)]
    let onH := HomologicalComplex.homologyMap
      (refineMorphismCochainMap (p := f ≫ σ[π]) J r (RingHom.ker π)) 1
    ∀ (v w : N.cycles 1) (v' w' : N'.cycles 1),
      CompositionCochainFormulas hj (RingHom.ker π) H z
        ((N.iCycles 1).hom v) ((N.iCycles 1).hom w) →
      CompositionCochainFormulas hj (RingHom.ker π) (refineMorphismCoverSource H r) z
        ((N'.iCycles 1).hom v') ((N'.iCycles 1).hom w') →
      onH.hom ((N.homologyπ 1).hom v) = (N'.homologyπ 1).hom v' ∧
      onH.hom ((N.homologyπ 1).hom w) = (N'.homologyπ 1).hom w' := by
  intro J N N' onH v w v' w' hv hv'
  obtain ⟨hv, hw⟩ := compositionCochains_eq_on_refinement hj A H r hv hv'
  exact ⟨refineMorphismCochainMap_homologyπ J r (RingHom.ker π) 1 v v' hv,
    refineMorphismCochainMap_homologyπ J r (RingHom.ker π) 1 w w' hw⟩

end

open Stacks.CategoryTheory.CechComplex (inter)

attribute [local instance 1100] Preorder.smallCategory

/-- Each composition summand has the same class under the two paired chart
assignments on a common source refinement.
Source: G34 v1.5 §2.1 (moduli setting, checked against source).
The mixed-pair coboundary uses the refinement homotopy in the opening
paragraph of Stacks Project (2026), §20.15, and the Čech differential in
§20.9, Eq. (20.9.0.1), checked against source. -/
def CompositionSummandsAgreeOnRefinement : Prop :=
  ∀ {S : Type u} [CommRing S] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of S)}
    {j : X ⟶ X} (hj : j ≫ p = p) (I : Ideal S)
    {K : X.OrderedAffineCover} {F : MorphismCover j K K}
    (H H' : MorphismCover j F.cover F.cover),
    let J := compositeMorphismCover F F H
    let J' := compositeMorphismCover F F H'
    let C := morphismCech (p := p) (q := p) j I F
    let N := morphismCech (p := p) (q := p) (j ≫ j) I J
    let N' := morphismCech (p := p) (q := p) (j ≫ j) I J'
    let B := derivationsAlongPresheaf (p := p) (q := p) (j ≫ j) I
    ∀ {L : X.OrderedAffineCover} (Q : MorphismCover (j ≫ j) K L)
      (l : Q.cover.ι → J.cover.ι) (r : Q.cover.ι → J'.cover.ι)
      (hl : ∀ i, Q.opens i ≤ J.opens (l i)) (hr : ∀ i, Q.opens i ≤ J'.opens (r i))
      (z : C.cycles 1) (v w : N.cycles 1) (v' w' : N'.cycles 1),
      CompositionCochainFormulas hj I H ((C.iCycles 1).hom z)
        ((N.iCycles 1).hom v) ((N.iCycles 1).hom w) →
      CompositionCochainFormulas hj I H' ((C.iCycles 1).hom z)
        ((N'.iCycles 1).hom v') ((N'.iCycles 1).hom w') →
      let left := (HomologicalComplex.homologyMap
        (chartRefinementCochainMap J.opens B Q.opens l (fun i => homOfLE (hl i))) 1).hom
      let right := (HomologicalComplex.homologyMap
        (chartRefinementCochainMap J'.opens B Q.opens r (fun i => homOfLE (hr i))) 1).hom
      left ((N.homologyπ 1).hom v) = right ((N'.homologyπ 1).hom v') ∧
      left ((N.homologyπ 1).hom w) = right ((N'.homologyπ 1).hom w')

example (compare : CompositionSummandsAgreeOnRefinement.{u})
    {S : Type u} [CommRing S] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of S)}
    {j : X ⟶ X} (hj : j ≫ p = p) (I : Ideal S)
    {K L : X.OrderedAffineCover} {F : MorphismCover j K K}
    (H : MorphismCover j F.cover F.cover) (Q : MorphismCover (j ≫ j) K L) :
    let J := compositeMorphismCover F F H
    let C := morphismCech (p := p) (q := p) j I F
    let N := morphismCech (p := p) (q := p) (j ≫ j) I J
    let B := derivationsAlongPresheaf (p := p) (q := p) (j ≫ j) I
    ∀ (l r : Q.cover.ι → J.cover.ι)
      (hl : ∀ i, Q.opens i ≤ J.opens (l i)) (hr : ∀ i, Q.opens i ≤ J.opens (r i))
      (z : C.cycles 1) (v w : N.cycles 1),
      CompositionCochainFormulas hj I H ((C.iCycles 1).hom z)
        ((N.iCycles 1).hom v) ((N.iCycles 1).hom w) →
      (HomologicalComplex.homologyMap
        (chartRefinementCochainMap J.opens B Q.opens l (fun i => homOfLE (hl i))) 1).hom
          ((N.homologyπ 1).hom v) =
        (HomologicalComplex.homologyMap
          (chartRefinementCochainMap J.opens B Q.opens r (fun i => homOfLE (hr i))) 1).hom
          ((N.homologyπ 1).hom v) := by
  intro J C N B l r hl hr z v w hz
  exact (compare hj I H H Q l r hl hr z v w v w hz hz).1

#print axioms compositeDefect_value
#print axioms compositeDefect_eq_add
#print axioms compositionCoefficients_restrict
#print axioms restrictIdealCoefficient_trans
#print axioms derivationAlongAt_glue
#print axioms compositionDerivations_glue
#print axioms compositionCoefficients_d_one
#print axioms compositionCochains_d_one_eq_zero
#print axioms compositeDefect_cycles_eq_add
#print axioms compositionCochains_eq_on_refinement
#print axioms compositionClasses_eq_on_refinement
#print axioms CompositionSummandsAgreeOnRefinement

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
