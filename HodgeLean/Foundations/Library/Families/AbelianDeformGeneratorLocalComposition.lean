module

public import HodgeLean.Foundations.Library.Families.AbelianDeformMorphism
import Mathlib.Tactic.Abel
import HodgeLean.Foundations.Library.AlgebraicGeometry.AffineCompositeNeighborhoods

/-! The signed local defect of a composite and gluing of its tensor coefficients. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open AbelianDeformGluing AbelianDeformMorphism

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "CM[" f ";" π ";" j ";" F "]" =>
  morphismCech (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π) F

private theorem overlap_composition_sub
    {S₀ S₁ M₀ M₁ N₀ N₁ B₀ B₁ : Type u}
    [AddCommGroup S₀] [AddCommGroup S₁] [AddCommGroup M₀] [AddCommGroup M₁]
    [AddCommGroup N₀] [AddCommGroup N₁] [AddCommGroup B₀] [AddCommGroup B₁]
    (a₀ : M₀ →+ S₀) (a₁ : M₁ →+ S₁) (b₀ : B₀ →+ N₀) (b₁ : B₁ →+ N₁)
    (c₀ : N₀ →+ M₀) (c₁ : N₁ →+ M₁)
    (s : S₁ →+ S₀) (m : M₁ →+ M₀) (n : N₁ →+ N₀) (t : B₁ →+ B₀)
    (h : ∀ y, c₀ (n y) = m (c₁ y)) (x : B₁) :
    a₀ (c₀ (b₀ (t x))) - s (a₁ (c₁ (b₁ x))) =
      a₀ (c₀ (b₀ (t x) - n (b₁ x))) +
        (a₀ (m (c₁ (b₁ x))) - s (a₁ (c₁ (b₁ x)))) := by
  rw [map_sub c₀, map_sub a₀, h]
  abel

section

open Stacks.CategoryTheory.CechComplex (inter interπ inter_eq_iInf)

attribute [local instance 1100] Preorder.smallCategory

local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom

/-- A cover for the first map into the refinement of the second supplies both indices.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
public abbrev compositeMorphismCover
    {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} {L : Z.OrderedAffineCover}
    (F : MorphismCover f K J) (G : MorphismCover g J L)
    (H : MorphismCover f F.cover G.cover) : MorphismCover (f ≫ g) K L where
  cover := H.cover
  source := ⟨F.source.index ∘ H.source.index,
    fun i => (H.source.le_open i).trans (F.source.le_open (H.source.index i))⟩
  target := G.target ∘ H.target
  le_preimage i := (H.le_preimage i).trans (f.preimage_mono (G.le_preimage (H.target i)))

-- On a composite overlap, choose the intermediate affine before shrinking the source.
private theorem compositeOverlap_affine_neighborhood
    {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} {L : Z.OrderedAffineCover}
    (F : MorphismCover f K J) (G : MorphismCover g J L)
    (H : MorphismCover f F.cover G.cover) {n : ℕ} (s : Fin n → H.cover.ι)
    (P : AffinePair (f ≫ g) (inter (compositeMorphismCover F G H).opens s))
    {x : X} (hx : x ∈ P.source) :
    ∃ (U : X.Opens) (V : Y.Opens), x ∈ U ∧ IsAffineOpen U ∧ IsAffineOpen V ∧
      U ≤ P.source ∧ U ≤ (inter F.opens (H.source.index ∘ s)).1 ∧
      V ≤ (inter F.opens (H.source.index ∘ s)).2 ∧
      V ≤ (inter G.opens (H.target ∘ s)).1 ∧ P.target ≤ (inter G.opens (H.target ∘ s)).2 ∧
      U ≤ f ⁻¹ᵁ V ∧ V ≤ g ⁻¹ᵁ P.target := by
  have hcover (i : Fin n) : P.source ≤ H.cover.U (s i) :=
    P.le_source.trans (leOfHom (interπ (compositeMorphismCover F G H).opens s i)).1
  have hsource (i : Fin n) : P.source ≤ F.cover.U (H.source.index (s i)) :=
    (hcover i).trans (H.source.le_open (s i))
  have hsourceInter : P.source ≤ (inter F.opens (H.source.index ∘ s)).1 := by
    have eq : (inter F.opens (H.source.index ∘ s)).1 = ⨅ i, (F.opens (H.source.index (s i))).1 := by
      simp only [inter_eq_iInf, Prod.fst_iInf, Function.comp_apply]
    exact (le_iInf hsource).trans eq.ge
  have hmiddleF : f x ∈ (inter F.opens (H.source.index ∘ s)).2 := by
    rw [inter_eq_iInf, Prod.snd_iInf]
    change f x ∈ ((⨅ i, (F.opens (H.source.index (s i))).2 : Y.Opens) : Set Y)
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr fun i => F.le_preimage _ (hsource i hx)
  have hmiddleG : f x ∈ (inter G.opens (H.target ∘ s)).1 := by
    rw [inter_eq_iInf, Prod.fst_iInf]
    change f x ∈ ((⨅ i, (G.opens (H.target (s i))).1 : Y.Opens) : Set Y)
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr fun i => H.le_preimage _ (hcover i hx)
  have htargetInter : P.target ≤ (inter G.opens (H.target ∘ s)).2 := by
    have hcomposite : (inter (compositeMorphismCover F G H).opens s).2 =
        (inter G.opens (H.target ∘ s)).2 := by
      rw [inter_eq_iInf, Prod.snd_iInf, inter_eq_iInf, Prod.snd_iInf] <;> rfl
    exact P.le_target.trans hcomposite.le
  have htarget : f x ∈ g ⁻¹ᵁ P.target := P.le_preimage hx
  obtain ⟨U, V, W, hUa, hVa, _, hxU, _, _, hU, hV, hW, hUV, hVW⟩ :=
    exists_common_affine_composite_neighborhoods f g
      (show x ∈ P.source ⊓ (inter F.opens (H.source.index ∘ s)).1 from ⟨hx, hsourceInter hx⟩)
      (show f x ∈ (inter F.opens (H.source.index ∘ s)).2 ⊓
        (inter G.opens (H.target ∘ s)).1 from ⟨hmiddleF, hmiddleG⟩)
      (show g (f x) ∈ P.target ⊓ (inter G.opens (H.target ∘ s)).2 from
        ⟨htarget, htargetInter htarget⟩)
  exact ⟨U, V, hxU, hUa, hVa, hU.trans inf_le_left, hU.trans inf_le_right,
    hV.trans inf_le_left, hV.trans inf_le_right, htargetInter,
    hUV, hVW.trans (g.preimage_mono (hW.trans inf_le_left))⟩

private def compositeChartApp
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    {K : X.OrderedAffineCover} {F : MorphismCover j K K} {A : LiftAtlas π f K}
    (e : A.Transitions) (m : LocalMaps j F A A) (i t : F.cover.ι)
    (U V W : X.Opens) (hU : U ≤ F.cover.U i) (hV : V ≤ K.U (F.target i))
    (hV' : V ≤ F.cover.U t) (hW : W ≤ K.U (F.target t))
    (hUV : U ≤ j ⁻¹ᵁ V) (hVW : V ≤ j ⁻¹ᵁ W) :
    A.ring (F.target t) hW ⟶ A.ring (F.source.index i) (hU.trans (F.source.le_open i)) :=
  m.app t V W hV' hW hVW ≫
    (e.app (F.target i) (F.source.index t) V hV (hV'.trans (F.source.le_open t))).hom ≫
    m.app i U V hU hV hUV

private theorem compositeChartApp_restrict
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    {K : X.OrderedAffineCover} {F : MorphismCover j K K} {A : LiftAtlas π f K}
    (e : A.Transitions) (m : LocalMaps j F A A) (i t : F.cover.ι)
    {U₁ U₂ V₁ V₂ W₁ W₂ : X.Opens} (s : U₁ ≤ U₂) (r : V₁ ≤ V₂) (q : W₁ ≤ W₂)
    (hU : U₂ ≤ F.cover.U i) (hV : V₂ ≤ K.U (F.target i))
    (hV' : V₂ ≤ F.cover.U t) (hW : W₂ ≤ K.U (F.target t))
    (hUV₁ : U₁ ≤ j ⁻¹ᵁ V₁) (hUV₂ : U₂ ≤ j ⁻¹ᵁ V₂)
    (hVW₁ : V₁ ≤ j ⁻¹ᵁ W₁) (hVW₂ : V₂ ≤ j ⁻¹ᵁ W₂) :
    compositeChartApp e m i t U₂ V₂ W₂ hU hV hV' hW hUV₂ hVW₂ ≫
        A.res (F.source.index i) s (hU.trans (F.source.le_open i)) =
      A.res (F.target t) q hW ≫ compositeChartApp e m i t U₁ V₁ W₁
        (s.trans hU) (r.trans hV) (r.trans hV') (q.trans hW) hUV₁ hVW₁ := by
  have ha := m.restrict i U₁ U₂ V₁ V₂ s r hU hV hUV₁ hUV₂
  have hb := m.restrict t V₁ V₂ W₁ W₂ r q hV' hW hVW₁ hVW₂
  have hc := e.restrict (F.target i) (F.source.index t) V₁ V₂ r hV
    (hV'.trans (F.source.le_open t))
  let a₁ := m.app i U₁ V₁ (s.trans hU) (r.trans hV) hUV₁
  have hc' := congrArg (· ≫ a₁) hc
  let c₁ := (e.app (F.target i) (F.source.index t) V₁ (r.trans hV)
    ((r.trans hV').trans (F.source.le_open t))).hom
  have hb' := congrArg (· ≫ c₁ ≫ a₁) hb
  simp only [a₁, c₁, Category.assoc] at hc' hb'
  simp only [compositeChartApp, Category.assoc, ha, hc', hb']

private def compositeMiddleOpen
    {X : Scheme.{u}} {j : X ⟶ X} {K : X.OrderedAffineCover}
    (F : MorphismCover j K K) (i t : F.cover.ι) (W : X.Opens) : X.Opens :=
  (K.U (F.target i) ⊓ F.cover.U t) ⊓ j ⁻¹ᵁ W

private theorem le_preimage_compositeMiddleOpen
    {X : Scheme.{u}} {j : X ⟶ X} {K : X.OrderedAffineCover}
    (F : MorphismCover j K K) (H : MorphismCover j F.cover F.cover)
    (i : H.cover.ι) {U W : X.Opens} (hU : U ≤ H.cover.U i) (hUW : U ≤ (j ≫ j) ⁻¹ᵁ W) :
    U ≤ j ⁻¹ᵁ compositeMiddleOpen F (H.source.index i) (H.target i) W := by
  intro x hx
  exact ⟨⟨F.le_preimage _ (H.source.le_open i (hU hx)), H.le_preimage _ (hU hx)⟩, hUW hx⟩

set_option maxHeartbeats 400000 in
private def compositeLocalMaps
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    {K : X.OrderedAffineCover} {F : MorphismCover j K K} {A : LiftAtlas π f K}
    (H : MorphismCover j F.cover F.cover) (e : A.Transitions) (m : LocalMaps j F A A) :
    LocalMaps (j ≫ j) (compositeMorphismCover F F H) A A where
  app i U W hU hW hUW :=
    compositeChartApp e m (H.source.index i) (H.target i)
      U (compositeMiddleOpen F (H.source.index i) (H.target i) W) W
      (hU.trans (H.source.le_open i)) (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)
      hW (le_preimage_compositeMiddleOpen F H i hU hUW) inf_le_right
  overBase i U W hU hW hUW := by
    let s := H.source.index i
    let t := H.target i
    let V := compositeMiddleOpen F s t W
    let u : U ≤ F.cover.U s := hU.trans (H.source.le_open i)
    let v : V ≤ K.U (F.target s) := inf_le_left.trans inf_le_left
    let v' : V ≤ F.cover.U t := inf_le_left.trans inf_le_right
    let uv : U ≤ j ⁻¹ᵁ V := le_preimage_compositeMiddleOpen F H i hU hUW
    let vw : V ≤ j ⁻¹ᵁ W := inf_le_right
    let vK := v'.trans (F.source.le_open t)
    let a := m.app s U V u v uv
    let b := m.app t V W v' hW vw
    let c := (e.app (F.target s) (F.source.index t) V v vK).hom
    let baseW := (A.chart (F.target t)).lift.g.appLE ⊤
      ((A.chart (F.target t)).liftOpen ⟨W, hW⟩) le_top
    change baseW ≫ b ≫ c ≫ a = _
    calc
      _ = ((baseW ≫ b) ≫ c) ≫ a := by simp only [Category.assoc]
      _ = _ :=
        (congrArg (fun p => (p ≫ c) ≫ a) (m.overBase t V W v' hW vw)).trans
          ((congrArg (· ≫ a) (e.overBase (F.target s) (F.source.index t) V v vK)).trans
            (m.overBase s U V u v uv))
  reduce i U W hU hW hUW := by
    let s := H.source.index i
    let t := H.target i
    let V := compositeMiddleOpen F s t W
    let u : U ≤ F.cover.U s := hU.trans (H.source.le_open i)
    let v : V ≤ K.U (F.target s) := inf_le_left.trans inf_le_left
    let v' : V ≤ F.cover.U t := inf_le_left.trans inf_le_right
    let uv : U ≤ j ⁻¹ᵁ V := le_preimage_compositeMiddleOpen F H i hU hUW
    let vw : V ≤ j ⁻¹ᵁ W := inf_le_right
    let vK := v'.trans (F.source.le_open t)
    let a := m.app s U V u v uv
    let b := m.app t V W v' hW vw
    let c := (e.app (F.target s) (F.source.index t) V v vK).hom
    let redU := (A.chart (F.source.index s)).reduce (u.trans (F.source.le_open s))
    let redV := (A.chart (F.target s)).reduce v
    let redV' := (A.chart (F.source.index t)).reduce vK
    let redW := (A.chart (F.target t)).reduce hW
    let pullUV := j.appLE V U uv
    let pullVW := j.appLE W V vw
    change (b ≫ c ≫ a) ≫ redU = redW ≫ (j ≫ j).appLE W U hUW
    calc
      _ = b ≫ c ≫ (a ≫ redU) := by simp only [Category.assoc]
      _ = b ≫ c ≫ (redV ≫ pullUV) := congrArg (fun p => b ≫ c ≫ p) (m.reduce s U V u v uv)
      _ = b ≫ (c ≫ redV) ≫ pullUV := by simp only [Category.assoc]
      _ = b ≫ redV' ≫ pullUV :=
        congrArg (fun p => b ≫ p ≫ pullUV) (e.reduce (F.target s) (F.source.index t) V v vK)
      _ = (b ≫ redV') ≫ pullUV := (Category.assoc b redV' pullUV).symm
      _ = (redW ≫ pullVW) ≫ pullUV := congrArg (· ≫ pullUV) (m.reduce t V W v' hW vw)
      _ = redW ≫ (pullVW ≫ pullUV) := Category.assoc redW pullVW pullUV
      _ = _ := congrArg (redW ≫ ·) (Scheme.Hom.appLE_comp_appLE j j W V U vw uv)
  restrict i U₁ U₂ W₁ W₂ s q hU hW hUW₁ hUW₂ :=
    compositeChartApp_restrict e m (H.source.index i) (H.target i) s
      (inf_le_inf le_rfl (j.preimage_mono q)) q (hU.trans (H.source.le_open i))
      (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) hW
      (le_preimage_compositeMiddleOpen F H i (s.trans hU) hUW₁)
      (le_preimage_compositeMiddleOpen F H i hU hUW₂) inf_le_right inf_le_right

-- An intermediate neighborhood gives the same map on the two fixed outer opens.
private theorem compositeLocalMaps_app_eq
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    {K : X.OrderedAffineCover} {F : MorphismCover j K K} {A : LiftAtlas π f K}
    (H : MorphismCover j F.cover F.cover) (e : A.Transitions) (m : LocalMaps j F A A)
    (i : H.cover.ι) (U V W : X.Opens) (hU : U ≤ H.cover.U i)
    (hV : V ≤ K.U (F.target (H.source.index i))) (hV' : V ≤ F.cover.U (H.target i))
    (hW : W ≤ K.U (F.target (H.target i))) (hUV : U ≤ j ⁻¹ᵁ V) (hVW : V ≤ j ⁻¹ᵁ W) :
    (compositeLocalMaps H e m).app i U W hU hW (hUV.trans (j.preimage_mono hVW)) =
      compositeChartApp e m (H.source.index i) (H.target i) U V W
        (hU.trans (H.source.le_open i)) hV hV' hW hUV hVW := by
  have hres (l : K.ι) (S : X.Opens) (hS : S ≤ K.U l) :
      A.res l (le_refl S) hS = 𝟙 (A.ring l hS) := by
    unfold LiftAtlas.res
    exact (A.chart l).lift.Y.presheaf.map_id _
  have h := compositeChartApp_restrict e m (H.source.index i) (H.target i)
    (le_refl U) (le_inf (le_inf hV hV') hVW) (le_refl W)
    (hU.trans (H.source.le_open i)) (inf_le_left.trans inf_le_left)
    (inf_le_left.trans inf_le_right) hW hUV
    (le_preimage_compositeMiddleOpen F H i hU (hUV.trans (j.preimage_mono hVW))) hVW
    (show compositeMiddleOpen F (H.source.index i) (H.target i) W ≤ j ⁻¹ᵁ W from inf_le_right)
  change compositeChartApp e m (H.source.index i) (H.target i)
    U (compositeMiddleOpen F (H.source.index i) (H.target i) W) W
    (hU.trans (H.source.le_open i)) (inf_le_left.trans inf_le_left)
    (inf_le_left.trans inf_le_right) hW
    (le_preimage_compositeMiddleOpen F H i hU (hUV.trans (j.preimage_mono hVW))) inf_le_right = _
  simpa only [compositeMiddleOpen, hres, Category.comp_id, Category.id_comp] using h

-- The transition changes the lifted chart, and the local map pulls back the reduced ring factor.
private theorem localMaps_transition_coefficient
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    (hj : j ≫ (f ≫ σ[π]) = f ≫ σ[π])
    {K : X.OrderedAffineCover} {F : MorphismCover j K K} {A : LiftAtlas π f K}
    (e : A.Transitions) (m : LocalMaps j F A A) (i : F.cover.ι) (l : K.ι)
    (U V : X.Opens) (hU : U ≤ F.cover.U i) (hV : V ≤ K.U (F.target i))
    (hl : V ≤ K.U l) (hUa : IsAffineOpen U) (hVa : IsAffineOpen V) (hUV : U ≤ j ⁻¹ᵁ V) :
    letI := sectionAlg (f ≫ σ[π]) U
    letI := sectionAlg (f ≫ σ[π]) V
    let hUK := hU.trans (F.source.le_open i)
    let φ := (e.app (F.target i) l V hV hl).hom ≫ m.app i U V hU hV hUV
    ∀ v : Γ(X, V) ⊗[R'] RingHom.ker π,
      φ.hom ((A.idealSections l V hl hVa).coeff v) =
        (A.idealSections (F.source.index i) U hUK hUa).coeff
          (TensorProduct.map (pullSections j hj hUV).toLinearMap LinearMap.id v) := by
  letI := sectionAlg (f ≫ σ[π]) U
  letI := sectionAlg (f ≫ σ[π]) V
  intro hUK φ v
  let source := A.chart (F.source.index i)
  let middle := A.chart l
  letI := sectionAlg source.lift.g (source.liftOpen ⟨U, hUK⟩)
  letI := sectionAlg middle.lift.g (middle.liftOpen ⟨V, hl⟩)
  have hbase : middle.lift.g.appLE ⊤ (middle.liftOpen ⟨V, hl⟩) le_top ≫ φ =
      source.lift.g.appLE ⊤ (source.liftOpen ⟨U, hUK⟩) le_top := by
    change _ ≫ (_ ≫ _) = _
    rw [← Category.assoc, e.overBase (F.target i) l V hV hl, m.overBase i U V hU hV hUV]
  have hred : φ ≫ source.reduce hUK = middle.reduce hl ≫ j.appLE V U hUV := by
    change (_ ≫ _) ≫ _ = _
    rw [Category.assoc, m.reduce i U V hU hV hUV, ← Category.assoc,
      e.reduce (F.target i) l V hV hl]
  let a := A.idealSections (F.source.index i) U hUK hUa
  let b := A.idealSections l V hl hVa
  change φ.hom (b.coeff v) = a.coeff (TensorProduct.map (pullSections j hj hUV).toLinearMap
    LinearMap.id v)
  induction v using TensorProduct.inductionOn with
  | tmul x t =>
    obtain ⟨y, rfl⟩ := b.surj x
    have hred' : (pullSections j hj hUV) ((middle.reduce hl).hom y) =
        (source.reduce hUK).hom (φ.hom y) := (ConcreteCategory.congr_hom hred y).symm
    have hbase' : φ.hom (algebraMap R' _ t.val) = algebraMap R' _ t.val :=
      ConcreteCategory.congr_hom hbase ((Scheme.ΓSpecIso (.of R')).inv.hom t.val)
    rw [b.coeff_tmul, map_mul, hbase', TensorProduct.map_tmul]
    change φ.hom y * algebraMap R' _ t.val =
      a.coeff ((pullSections j hj hUV) ((middle.reduce hl).hom y) ⊗ₜ[R'] t)
    rw [hred', a.coeff_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

set_option maxHeartbeats 400000 in
private theorem localMaps_composite_overlap_defect
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    {K : X.OrderedAffineCover} {F : MorphismCover j K K} {A : LiftAtlas π f K}
    (e : A.Transitions) (he : e.IsCocycle)
    {m : LocalMaps j F A A} {z : (CM[f; π; j; F]).X 1}
    (hz : m.RepresentsDefect e e z) (s t : Fin 2 → F.cover.ι)
    (U V W : X.Opens) (hU : U ≤ (inter F.opens s).1) (hV : V ≤ (inter F.opens s).2)
    (hV' : V ≤ (inter F.opens t).1) (hW : W ≤ (inter F.opens t).2)
    (hUa : IsAffineOpen U) (hVa : IsAffineOpen V) (hWa : IsAffineOpen W)
    (hUV : U ≤ j ⁻¹ᵁ V) (hVW : V ≤ j ⁻¹ᵁ W) :
    let P : AffinePair j (inter F.opens s) := ⟨U, V, hU, hV, hUa, hVa, hUV⟩
    let Q : AffinePair j (inter F.opens t) := ⟨V, W, hV', hW, hVa, hWa, hVW⟩
    let hi (i : Fin 2) := hU.trans (leOfHom (interπ F.opens s i)).1
    let hk (i : Fin 2) := hV.trans (leOfHom (interπ F.opens s i)).2
    let hl (i : Fin 2) := hV'.trans (leOfHom (interπ F.opens t i)).1
    let hn (i : Fin 2) := hW.trans (leOfHom (interπ F.opens t i)).2
    let hiK (i : Fin 2) := (hi i).trans (F.source.le_open (s i))
    let hlK (i : Fin 2) := (hl i).trans (F.source.le_open (t i))
    let a (i : Fin 2) := m.app (s i) U V (hi i) (hk i) hUV
    let b (i : Fin 2) := m.app (t i) V W (hl i) (hn i) hVW
    let c (i : Fin 2) := (e.app (F.target (s i)) (F.source.index (t i)) V (hk i) (hlK i)).hom
    let source := (e.app (F.source.index (s 0)) (F.source.index (s 1)) U (hiK 0) (hiK 1)).hom
    let target := (e.app (F.target (t 0)) (F.target (t 1)) W (hn 0) (hn 1)).hom
    let C := derivationsAlongPresheaf (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π)
    let δP := ((Stacks.CategoryTheory.CechComplex.π F.opens C 1 s).hom z).val P
    let δQ := ((Stacks.CategoryTheory.CechComplex.π F.opens C 1 t).hom z).val Q
    let coeffP := (A.idealSections (F.source.index (s 0)) U (hiK 0) hUa).coeff
    let coeffQ := (A.idealSections (F.source.index (t 0)) V (hlK 0) hVa).coeff
    ∀ x : A.ring (F.target (t 1)) (hn 1),
      let x₀ := ((A.chart (F.target (t 1))).reduce (hn 1)).hom x
      (target ≫ b 0 ≫ c 0 ≫ a 0).hom x - (b 1 ≫ c 1 ≫ a 1 ≫ source).hom x =
        (c 0 ≫ a 0).hom (coeffQ (δQ.val x₀)) +
          coeffP (δP.val ((j.appLE W V hVW).hom x₀)) := by
  intro P Q hi hk hl hn hiK hlK a b c source target C δP δQ coeffP coeffQ x x₀
  let midP := (e.app (F.target (s 0)) (F.target (s 1)) V (hk 0) (hk 1)).hom
  let midQ := (e.app (F.source.index (t 0)) (F.source.index (t 1)) V (hlK 0) (hlK 1)).hom
  have hmid : midQ ≫ c 0 = c 1 ≫ midP :=
    (he (F.target (s 0)) (F.source.index (t 0)) (F.source.index (t 1))
      V (hk 0) (hlK 0) (hlK 1)).trans
      (he (F.target (s 0)) (F.target (s 1)) (F.source.index (t 1))
        V (hk 0) (hk 1) (hlK 1)).symm
  let reduceP := (A.chart (F.target (s 1))).reduce (hk 1)
  let reduceQ := (A.chart (F.source.index (t 1))).reduce (hlK 1)
  have hreduce : c 1 ≫ reduceP = reduceQ := e.reduce _ _ V _ _
  have harg : reduceP.hom ((c 1).hom ((b 1).hom x)) = (j.appLE W V hVW).hom x₀ := by
    have h := congrArg (fun q : A.ring (F.target (t 1)) (hn 1) ⟶ Γ(X, V) => q.hom x)
      ((Category.assoc (b 1) (c 1) reduceP).trans
        ((congrArg (fun q => b 1 ≫ q) hreduce).trans
          (m.reduce (t 1) V W (hl 1) (hn 1) hVW)))
    exact h
  have hP := hz s P ((c 1).hom ((b 1).hom x))
  change (a 0).hom (midP.hom ((c 1).hom ((b 1).hom x))) -
    source.hom ((a 1).hom ((c 1).hom ((b 1).hom x))) =
    coeffP (δP.val (reduceP.hom ((c 1).hom ((b 1).hom x)))) at hP
  rw [harg] at hP
  have hQ := hz t Q x
  change (b 0).hom (target.hom x) - midQ.hom ((b 1).hom x) = coeffQ (δQ.val x₀) at hQ
  calc
    _ = (c 0 ≫ a 0).hom ((b 0).hom (target.hom x) - midQ.hom ((b 1).hom x)) +
        ((a 0).hom (midP.hom ((c 1).hom ((b 1).hom x))) -
          source.hom ((a 1).hom ((c 1).hom ((b 1).hom x)))) :=
      overlap_composition_sub (a 0).hom.toAddMonoidHom (a 1).hom.toAddMonoidHom
        (b 0).hom.toAddMonoidHom (b 1).hom.toAddMonoidHom
        (c 0).hom.toAddMonoidHom (c 1).hom.toAddMonoidHom source.hom.toAddMonoidHom
        midP.hom.toAddMonoidHom midQ.hom.toAddMonoidHom target.hom.toAddMonoidHom
        (fun y => congrArg (fun q => CommRingCat.Hom.hom q y) hmid) x
    _ = _ := by rw [hP, hQ]

set_option maxHeartbeats 400000 in
private theorem localMaps_composite_overlap_defect_pullback
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    (hj : j ≫ (f ≫ σ[π]) = f ≫ σ[π])
    {K : X.OrderedAffineCover} {F : MorphismCover j K K} {A : LiftAtlas π f K}
    (e : A.Transitions) (he : e.IsCocycle)
    {m : LocalMaps j F A A} {z : (CM[f; π; j; F]).X 1}
    (hz : m.RepresentsDefect e e z) (s t : Fin 2 → F.cover.ι)
    (U V W : X.Opens) (hU : U ≤ (inter F.opens s).1) (hV : V ≤ (inter F.opens s).2)
    (hV' : V ≤ (inter F.opens t).1) (hW : W ≤ (inter F.opens t).2)
    (hUa : IsAffineOpen U) (hVa : IsAffineOpen V) (hWa : IsAffineOpen W)
    (hUV : U ≤ j ⁻¹ᵁ V) (hVW : V ≤ j ⁻¹ᵁ W) :
    letI := sectionAlg (f ≫ σ[π]) U
    letI := sectionAlg (f ≫ σ[π]) V
    let P : AffinePair j (inter F.opens s) := ⟨U, V, hU, hV, hUa, hVa, hUV⟩
    let Q : AffinePair j (inter F.opens t) := ⟨V, W, hV', hW, hVa, hWa, hVW⟩
    let hi (i : Fin 2) := hU.trans (leOfHom (interπ F.opens s i)).1
    let hk (i : Fin 2) := hV.trans (leOfHom (interπ F.opens s i)).2
    let hl (i : Fin 2) := hV'.trans (leOfHom (interπ F.opens t i)).1
    let hn (i : Fin 2) := hW.trans (leOfHom (interπ F.opens t i)).2
    let hiK (i : Fin 2) := (hi i).trans (F.source.le_open (s i))
    let hlK (i : Fin 2) := (hl i).trans (F.source.le_open (t i))
    let lifted (i : Fin 2) := m.app (t i) V W (hl i) (hn i) hVW ≫
      (e.app (F.target (s i)) (F.source.index (t i)) V (hk i) (hlK i)).hom ≫
      m.app (s i) U V (hi i) (hk i) hUV
    let source := (e.app (F.source.index (s 0)) (F.source.index (s 1)) U (hiK 0) (hiK 1)).hom
    let target := (e.app (F.target (t 0)) (F.target (t 1)) W (hn 0) (hn 1)).hom
    let C := derivationsAlongPresheaf (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π)
    let δP := ((Stacks.CategoryTheory.CechComplex.π F.opens C 1 s).hom z).val P
    let δQ := ((Stacks.CategoryTheory.CechComplex.π F.opens C 1 t).hom z).val Q
    let coeffP := (A.idealSections (F.source.index (s 0)) U (hiK 0) hUa).coeff
    ∀ x : A.ring (F.target (t 1)) (hn 1),
      let x₀ := ((A.chart (F.target (t 1))).reduce (hn 1)).hom x
      (target ≫ lifted 0).hom x - (lifted 1 ≫ source).hom x =
        coeffP (TensorProduct.map (pullSections j hj hUV).toLinearMap LinearMap.id (δQ.val x₀) +
          δP.val ((j.appLE W V hVW).hom x₀)) := by
  letI := sectionAlg (f ≫ σ[π]) U
  letI := sectionAlg (f ≫ σ[π]) V
  intro P Q hi hk hl hn hiK hlK lifted source target C δP δQ coeffP x x₀
  have h := localMaps_composite_overlap_defect e he hz s t U V W hU hV hV' hW
    hUa hVa hWa hUV hVW x
  have hcoeff := localMaps_transition_coefficient hj e m (s 0) (F.source.index (t 0))
    U V (hi 0) (hk 0) (hlK 0) hUa hVa hUV (δQ.val x₀)
  rw [map_add]
  calc
    _ = _ := by simpa only [lifted, Category.assoc] using h
    _ = _ := congrArg (· + coeffP (δP.val ((j.appLE W V hVW).hom x₀))) hcoeff

-- Evaluate a composite defect representative through a common affine middle open.
set_option maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
private theorem exists_compositeDefect
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} [IsSeparated f] {j : X ⟶ X}
    (hj : j ≫ f = f)
    {K : X.OrderedAffineCover} {F : MorphismCover j K K} {A : LiftAtlas π f K}
    (H : MorphismCover j F.cover F.cover) (e : A.Transitions) (he : e.IsCocycle)
    (L : MarkedSmoothLift f π) (hL : e.Realizes L)
    (m : LocalMaps j F A A) :
    let M := CM[f; π; j ≫ j; compositeMorphismCover F F H]
    ∃ zz : M.cycles 1, (compositeLocalMaps H e m).RepresentsDefect e e ((M.iCycles 1).hom zz) := by
  have hjj : (j ≫ j) ≫ f = f := (Category.assoc j j f).trans (by rw [hj, hj])
  obtain ⟨_, _, hclass, _⟩ := morphism_lift_obstruction_eq_zero_iff π hπ hI f f (j ≫ j) hjj
    (compositeMorphismCover F F H) A A e e he he L L hL hL
  exact (hclass (compositeLocalMaps H e m)).1

private theorem chart_reduce_restriction
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {O W U : X.Opens}
    (C : ChartLift f π O) (hW : W ≤ O) (hU : U ≤ W) :
    C.lift.Y.presheaf.map (homOfLE (C.liftOpen.monotone hU)).op ≫ C.reduce (hU.trans hW) =
      C.reduce hW ≫ X.presheaf.map (homOfLE hU).op := by
  let W' := C.liftOpen ⟨W, hW⟩
  let U' := C.liftOpen ⟨U, hU.trans hW⟩
  let r : Γ(C.lift.Y, W') ⟶ Γ(C.lift.Y, U') :=
    C.lift.Y.presheaf.map (homOfLE (C.liftOpen.monotone hU)).op
  let a := X.homOfLE hW ≫ C.lift.reduction
  let b := X.homOfLE (hU.trans hW) ≫ C.lift.reduction
  let i := X.homOfLE hU
  have hpre (V : X.Opens) (hV : V ≤ O) :
      (⊤ : (V : Scheme).Opens) ≤ (X.homOfLE hV ≫ C.lift.reduction) ⁻¹ᵁ C.liftOpen ⟨V, hV⟩ := by
    rw [Scheme.Hom.comp_preimage, C.liftOpen_reduce, ← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
    simpa only [Scheme.Opens.opensRange_ι] using
      (le_of_eq V.ι.preimage_opensRange.symm : ⊤ ≤ V.ι ⁻¹ᵁ V.ι.opensRange)
  have hi : i ≫ a = b :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ C.lift.reduction) (Scheme.homOfLE_homOfLE X hU hW))
  have happ {p q : (U : Scheme) ⟶ C.lift.Y} (h : p = q)
      (hp : ⊤ ≤ p ⁻¹ᵁ W') (hq : ⊤ ≤ q ⁻¹ᵁ W') :
      p.appLE W' ⊤ hp = q.appLE W' ⊤ hq := by
    subst q
    rfl
  have hs : r ≫ b.appLE U' ⊤ (hpre U (hU.trans hW)) = a.appLE W' ⊤ (hpre W hW) ≫ i.appTop := by
    let inclusion : U' ⟶ W' := homOfLE (C.liftOpen.monotone hU)
    let htop : (⊤ : (U : Scheme).Opens) ≤ i ⁻¹ᵁ (⊤ : (W : Scheme).Opens) := le_rfl
    have hleft := b.map_appLE (hpre U (hU.trans hW)) inclusion.op
    have hright := Scheme.Hom.appLE_comp_appLE i a W' ⊤ ⊤ (hpre W hW) htop
    have hmiddle := happ hi.symm
      ((hpre U (hU.trans hW)).trans ((Opens.map b.base).map inclusion).le)
      (htop.trans ((Opens.map i.base).map (homOfLE (hpre W hW))).le)
    exact hleft.trans (hmiddle.trans (hright.symm.trans
      (congrArg (a.appLE W' ⊤ (hpre W hW) ≫ ·) (Scheme.Hom.app_eq_appLE i).symm)))
  have hnat := Scheme.restrictFunctorΓ.hom.naturality (homOfLE hU).op
  change i.appTop ≫ Scheme.restrictFunctorΓ.hom.app (Opposite.op U) =
    Scheme.restrictFunctorΓ.hom.app (Opposite.op W) ≫ X.presheaf.map (homOfLE hU).op at hnat
  calc
    _ = (r ≫ b.appLE U' ⊤ (hpre U (hU.trans hW))) ≫
        Scheme.restrictFunctorΓ.hom.app (Opposite.op U) := (Category.assoc _ _ _).symm
    _ = a.appLE W' ⊤ (hpre W hW) ≫
        (i.appTop ≫ Scheme.restrictFunctorΓ.hom.app (Opposite.op U)) :=
      (congrArg (· ≫ Scheme.restrictFunctorΓ.hom.app (Opposite.op U)) hs).trans (Category.assoc _ _ _)
    _ = _ := (congrArg (a.appLE W' ⊤ (hpre W hW) ≫ ·) hnat).trans (Category.assoc _ _ _).symm

private theorem idealCoefficient_restriction
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {O W U : X.Opens}
    (C : ChartLift f π O) (hW : W ≤ O) (hU : U ≤ W)
    (a : IdealSections C hW) (b : IdealSections C (hU.trans hW)) :
    letI := sectionAlg (f ≫ σ[π]) W
    ∀ x : Γ(X, W) ⊗[R'] RingHom.ker π,
      (C.lift.Y.presheaf.map (homOfLE (C.liftOpen.monotone hU)).op).hom (a.coeff x) =
        b.coeff (restrictIdealCoefficient (f ≫ σ[π]) (RingHom.ker π) hU x) := by
  letI := sectionAlg (f ≫ σ[π]) W
  letI := sectionAlg (f ≫ σ[π]) U
  let W' := C.liftOpen ⟨W, hW⟩
  let U' := C.liftOpen ⟨U, hU.trans hW⟩
  letI := sectionAlg C.lift.g W'
  letI := sectionAlg C.lift.g U'
  let r : Γ(C.lift.Y, W') ⟶ Γ(C.lift.Y, U') :=
    C.lift.Y.presheaf.map (homOfLE (C.liftOpen.monotone hU)).op
  have hbase (c : R') : r.hom (algebraMap R' _ c) = algebraMap R' _ c :=
    ConcreteCategory.congr_hom (C.lift.g.appLE_map le_top
      (homOfLE (C.liftOpen.monotone hU)).op) ((Scheme.ΓSpecIso (.of R')).inv.hom c)
  intro x
  change r.hom (a.coeff x) = _
  induction x using TensorProduct.inductionOn with
  | tmul x d =>
    obtain ⟨y, rfl⟩ := a.surj x
    have hr : Scheme.TwoAffineOpenCover.restrictAlgHom (f ≫ σ[π]) hU ((C.reduce hW).hom y) =
        (C.reduce (hU.trans hW)).hom (r.hom y) :=
      (ConcreteCategory.congr_hom (chart_reduce_restriction C hW hU) y).symm
    rw [a.coeff_tmul, map_mul, hbase]
    simp only [restrictIdealCoefficient, TensorProduct.map_tmul, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, hr, b.coeff_tmul]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem chartLift_cover
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {O W : X.Opens}
    (C : ChartLift f π O) [Surjective C.lift.reduction] (hW : W ≤ O)
    {J : Type u} (U : J → X.Opens) (hU : ∀ a, U a ≤ W)
    (hcover : ∀ x ∈ W, ∃ a, x ∈ U a) :
    C.liftOpen ⟨W, hW⟩ ≤ ⨆ a, C.liftOpen ⟨U a, (hU a).trans hW⟩ := by
  rintro y hy
  obtain ⟨t, rfl⟩ := C.lift.reduction.surjective y
  change t ∈ C.lift.reduction ⁻¹ᵁ C.liftOpen ⟨W, hW⟩ at hy
  rw [C.liftOpen_reduce] at hy
  obtain ⟨a, ha⟩ := hcover (O.ι t) hy
  refine Opens.mem_iSup.mpr ⟨a, ?_⟩
  change t ∈ C.lift.reduction ⁻¹ᵁ C.liftOpen ⟨U a, (hU a).trans hW⟩
  rw [C.liftOpen_reduce]
  exact ha

-- Affine restrictions detect a coefficient by way of sections on the lifted chart.
private theorem idealCoefficient_eq_of_locally_eq
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    (A : LiftAtlas π f K) (i : K.ι) [Surjective (A.chart i).lift.reduction]
    {W : X.Opens} (hW : W ≤ K.U i) (hWa : IsAffineOpen W) :
    letI := sectionAlg (f ≫ σ[π]) W
    ∀ v w : Γ(X, W) ⊗[R'] RingHom.ker π,
      (∀ x ∈ W, ∃ (U : X.Opens) (hU : U ≤ W), x ∈ U ∧ IsAffineOpen U ∧
        restrictIdealCoefficient (f ≫ σ[π]) (RingHom.ker π) hU v =
          restrictIdealCoefficient (f ≫ σ[π]) (RingHom.ker π) hU w) → v = w := by
  classical
  letI := sectionAlg (f ≫ σ[π]) W
  intro v w h
  let C := A.chart i
  let a := A.idealSections i W hW hWa
  let W' := C.liftOpen ⟨W, hW⟩
  choose U hU hxU ha heq using fun x : W => h x x.property
  let U' (x : W) := C.liftOpen ⟨U x, (hU x).trans hW⟩
  have hcover : W' ≤ ⨆ x : W, U' x :=
    chartLift_cover C hW U hU (fun x hx => ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  apply a.injective
  refine C.lift.Y.sheaf.eq_of_locally_eq' U' W'
    (fun x => homOfLE (C.liftOpen.monotone (hU x))) hcover _ _ (fun x => ?_)
  let b := A.idealSections i (U x) ((hU x).trans hW) (ha x)
  exact (idealCoefficient_restriction C hW (hU x) a b v).trans
    ((congrArg b.coeff (heq x)).trans (idealCoefficient_restriction C hW (hU x) a b w).symm)

private theorem chartLift_inf
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {O U V : X.Opens}
    (C : ChartLift f π O) [Surjective C.lift.reduction] (hU : U ≤ O) (hV : V ≤ O) :
    C.liftOpen ⟨U, hU⟩ ⊓ C.liftOpen ⟨V, hV⟩ = C.liftOpen ⟨U ⊓ V, inf_le_left.trans hU⟩ := by
  apply Opens.ext
  apply Set.ext
  intro y
  obtain ⟨t, rfl⟩ := C.lift.reduction.surjective y
  change (t ∈ C.lift.reduction ⁻¹ᵁ C.liftOpen ⟨U, hU⟩ ∧
    t ∈ C.lift.reduction ⁻¹ᵁ C.liftOpen ⟨V, hV⟩) ↔
      t ∈ C.lift.reduction ⁻¹ᵁ C.liftOpen ⟨U ⊓ V, inf_le_left.trans hU⟩
  simp only [C.liftOpen_reduce, Scheme.Hom.preimage_inf, Opens.mem_inf]

-- Local tensor coefficients glue by gluing their images in the kernel of chart reduction.
set_option maxHeartbeats 400000 in
private theorem idealCoefficient_exists_of_local_data
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    (A : LiftAtlas π f K) (i : K.ι) [Surjective (A.chart i).lift.reduction]
    {W : X.Opens} (hW : W ≤ K.U i) (hWa : IsAffineOpen W)
    {J : Type u} (U : J → X.Opens) (hU : ∀ a, U a ≤ W) (ha : ∀ a, IsAffineOpen (U a))
    (hcover : ∀ x ∈ W, ∃ a, x ∈ U a)
    (v : ∀ a,
      letI := sectionAlg (f ≫ σ[π]) (U a)
      Γ(X, U a) ⊗[R'] RingHom.ker π)
    (hnear : ∀ a b x, x ∈ U a → x ∈ U b →
      ∃ (V : X.Opens) (s : V ≤ U a) (t : V ≤ U b), x ∈ V ∧ IsAffineOpen V ∧
        restrictIdealCoefficient (f ≫ σ[π]) (RingHom.ker π) s (v a) =
          restrictIdealCoefficient (f ≫ σ[π]) (RingHom.ker π) t (v b)) :
    letI := sectionAlg (f ≫ σ[π]) W
    ∃ w : Γ(X, W) ⊗[R'] RingHom.ker π,
      ∀ a, restrictIdealCoefficient (f ≫ σ[π]) (RingHom.ker π) (hU a) w = v a := by
  classical
  letI := sectionAlg (f ≫ σ[π]) W
  let C := A.chart i
  let Y := C.lift.Y
  let W' := C.liftOpen ⟨W, hW⟩
  let U' (a : J) := C.liftOpen ⟨U a, (hU a).trans hW⟩
  let A₀ := A.idealSections i W hW hWa
  let A₁ (a : J) := A.idealSections i (U a) ((hU a).trans hW) (ha a)
  let sv (a : J) : Γ(Y, U' a) := (A₁ a).coeff (v a)
  have hcompat : TopCat.Presheaf.IsCompatible Y.presheaf U' sv := by
    intro a b
    let L := U a ⊓ U b
    let hL : L ≤ K.U i := inf_le_left.trans ((hU a).trans hW)
    choose V s t hxV hVa hv using fun x : L => hnear a b x x.property.1 x.property.2
    let hV (x : L) : V x ≤ L := le_inf (s x) (t x)
    let V' (x : L) := C.liftOpen ⟨V x, (hV x).trans hL⟩
    have hL' : U' a ⊓ U' b = C.liftOpen ⟨L, hL⟩ :=
      chartLift_inf C ((hU a).trans hW) ((hU b).trans hW)
    have hcover' : U' a ⊓ U' b ≤ ⨆ x : L, V' x :=
      hL'.le.trans (chartLift_cover C hL V hV (fun x hx => ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩))
    let e (x : L) : V' x ⟶ U' a ⊓ U' b := homOfLE ((C.liftOpen.monotone (hV x)).trans hL'.ge)
    refine Y.sheaf.eq_of_locally_eq' V' (U' a ⊓ U' b) e hcover' _ _ (fun x => ?_)
    let T := A.idealSections i (V x) ((hV x).trans hL) (hVa x)
    have h₁ := idealCoefficient_restriction C ((hU a).trans hW) (s x) (A₁ a) T (v a)
    have h₂ := idealCoefficient_restriction C ((hU b).trans hW) (t x) (A₁ b) T (v b)
    have hcomp (O : Y.Opens) (m : U' a ⊓ U' b ⟶ O) (z : Γ(Y, O)) :
        (Y.presheaf.map (e x).op).hom ((Y.presheaf.map m.op).hom z) =
          (Y.presheaf.map (m.op ≫ (e x).op)).hom z :=
      (ConcreteCategory.congr_hom (Y.presheaf.map_comp m.op (e x).op) z).symm
    exact (hcomp (U' a) _ (sv a)).trans (h₁.trans
      ((congrArg T.coeff (hv x)).trans (h₂.symm.trans (hcomp (U' b) _ (sv b)).symm)))
  obtain ⟨z, hz, _⟩ := Y.sheaf.existsUnique_gluing' U' W'
    (fun a => homOfLE (C.liftOpen.monotone (hU a))) (chartLift_cover C hW U hU hcover) sv hcompat
  have hzero : (C.reduce hW).hom z = 0 := by
    refine X.sheaf.eq_of_locally_eq' U W (fun a => homOfLE (hU a))
      (fun x hx => Opens.mem_iSup.mpr (hcover x hx)) _ _ (fun a => ?_)
    have he := ConcreteCategory.congr_hom (chart_reduce_restriction C hW (hU a)) z
    have hk : sv a ∈ Set.range (A₁ a).coeff := ⟨v a, rfl⟩
    rw [(A₁ a).range_eq_ker, SetLike.mem_coe, RingHom.mem_ker] at hk
    change (X.presheaf.map (homOfLE (hU a)).op).hom ((C.reduce hW).hom z) = _
    rw [map_zero]
    exact he.symm.trans ((congrArg (C.reduce ((hU a).trans hW)).hom (hz a)).trans hk)
  have hz' : z ∈ Set.range A₀.coeff := by
    rw [A₀.range_eq_ker, SetLike.mem_coe, RingHom.mem_ker]
    exact hzero
  obtain ⟨w, rfl⟩ := hz'
  refine ⟨w, fun a => (A₁ a).injective ?_⟩
  exact (idealCoefficient_restriction C hW (hU a) A₀ (A₁ a) w).symm.trans (hz a)

end

#print axioms compositeOverlap_affine_neighborhood
#print axioms compositeLocalMaps_app_eq
#print axioms localMaps_composite_overlap_defect
#print axioms localMaps_composite_overlap_defect_pullback
#print axioms exists_compositeDefect
#print axioms idealCoefficient_exists_of_local_data

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
