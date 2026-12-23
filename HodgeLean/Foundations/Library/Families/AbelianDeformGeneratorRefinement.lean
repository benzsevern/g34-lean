module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorComposition
public import HodgeLean.Foundations.Library.Families.AbelianDeformIdealCoefficientLocal
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorComposition
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorChartChange
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorLocalComposition
import all HodgeLean.Foundations.Library.Families.AbelianDeformMorphismProofs
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! The two composition summands have the same class under two paired chart assignments
on a common refinement, over an arbitrary base ring and coefficient ideal. -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open AbelianDeformGluing AbelianDeformMorphism
open Stacks.CategoryTheory.CechComplex (inter interπ interLift interMap lift_comp_π d_zero_comp_π)

attribute [local instance 1100] Preorder.smallCategory

universe u

local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

section Refinement

attribute [local instance] chartChangeModuleProducts

variable {S : Type u} [CommRing S] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of S)}

private theorem pairOpen_le_inter {ι : Type u} (V : ι → X.Opens × X.Opens) {n : ℕ}
    (t : Fin n → ι) {W : X.Opens × X.Opens} (h : ∀ k, W ≤ V (t k)) : W ≤ inter V t :=
  leOfHom (interLift V fun k => homOfLE (h k))

private theorem pairOpen_inter_le {ι : Type u} (V : ι → X.Opens × X.Opens) {n : ℕ}
    (t : Fin n → ι) (k : Fin n) : inter V t ≤ V (t k) :=
  leOfHom (interπ V t k)

private theorem mem_pairOpen_inter_fst {ι : Type u} (V : ι → X.Opens × X.Opens) {n : ℕ}
    (t : Fin n → ι) {y : X} (h : ∀ k, y ∈ (V (t k)).1) : y ∈ (inter V t).1 := by
  rw [Stacks.CategoryTheory.CechComplex.inter_eq_iInf, Prod.fst_iInf]
  change y ∈ ((⨅ k, (V (t k)).1 : X.Opens) : Set X)
  rw [Opens.coe_iInf]
  exact Set.mem_iInter.mpr h

private theorem mem_pairOpen_inter_snd {ι : Type u} (V : ι → X.Opens × X.Opens) {n : ℕ}
    (t : Fin n → ι) {y : X} (h : ∀ k, y ∈ (V (t k)).2) : y ∈ (inter V t).2 := by
  rw [Stacks.CategoryTheory.CechComplex.inter_eq_iInf, Prod.snd_iInf]
  change y ∈ ((⨅ k, (V (t k)).2 : X.Opens) : Set X)
  rw [Opens.coe_iInf]
  exact Set.mem_iInter.mpr h

-- An affine middle open between a point and its two images, inside prescribed opens.
private theorem exists_affine_middle_of_mem {j : X ⟶ X} {x : X} {Wsrc Wmid T : X.Opens}
    (hx : x ∈ Wsrc) (hjx : j x ∈ Wmid) (hjjx : j (j x) ∈ T) :
    ∃ U M : X.Opens, x ∈ U ∧ IsAffineOpen U ∧ IsAffineOpen M ∧ U ≤ Wsrc ∧ M ≤ Wmid ∧
      U ≤ j ⁻¹ᵁ M ∧ M ≤ j ⁻¹ᵁ T := by
  obtain ⟨M, hMa, hjxM, hM⟩ :=
    exists_isAffineOpen_mem_and_subset (show j x ∈ Wmid ⊓ j ⁻¹ᵁ T from ⟨hjx, hjjx⟩)
  obtain ⟨U, hUa, hxU, hU⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ Wsrc ⊓ j ⁻¹ᵁ M from ⟨hx, hjxM⟩)
  have hM' : M ≤ Wmid ⊓ j ⁻¹ᵁ T := hM
  have hU' : U ≤ Wsrc ⊓ j ⁻¹ᵁ M := hU
  exact ⟨U, M, hxU, hUa, hMa, hU'.trans inf_le_left, hM'.trans inf_le_left,
    hU'.trans inf_le_right, hM'.trans inf_le_right⟩

set_option maxHeartbeats 400000 in
private theorem derivationAlongAt_glue_of_affine (I : Ideal S)
    {m : X ⟶ X} {W V : X.Opens} (h : W ≤ m ⁻¹ᵁ V) (hWa : IsAffineOpen W)
    {J : Type u} (U : J → X.Opens) (hU : ∀ b, U b ≤ W) (ha : ∀ b, IsAffineOpen (U b))
    (hcover : ∀ x ∈ W, ∃ b, x ∈ U b)
    (d : ∀ b, derivationsAlongAt (p := p) (q := p) m I ((hU b).trans h))
    (hnear : ∀ (a : Γ(X, V)) b c x, x ∈ U b → x ∈ U c →
      ∃ (Z : X.Opens) (s : Z ≤ U b) (t : Z ≤ U c), x ∈ Z ∧ IsAffineOpen Z ∧
        restrictIdealCoefficient p I s ((d b).val a) =
          restrictIdealCoefficient p I t ((d c).val a)) :
    ∃ D : derivationsAlongAt (p := p) (q := p) m I h,
      ∀ b a, restrictIdealCoefficient p I (hU b) (D.val a) = (d b).val a := by
  letI := sectionAlg p W
  letI := sectionAlg p V
  choose v hv using fun (a : Γ(X, V)) =>
    AbelianDeformIdealCoefficientLocal.idealCoefficient_exists_of_local_data p I hWa U hU ha
      hcover (fun b => (d b).val a) (hnear a)
  have detect {v₁ v₂ : Γ(X, W) ⊗[S] I}
      (e : ∀ b, restrictIdealCoefficient p I (hU b) v₁ = restrictIdealCoefficient p I (hU b) v₂) :
      v₁ = v₂ :=
    AbelianDeformIdealCoefficientLocal.idealCoefficient_eq_of_locally_eq p I hWa v₁ v₂
      fun x hx => by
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
    let g := sectionRes p (hU c)
    have hp (a : Γ(X, V)) :
        g ((m.appLE V W h).hom a) = (m.appLE V (U c) ((hU c).trans h)).hom a :=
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
private theorem compositionDerivations_glue_of_nbhd {j : X ⟶ X} (hj : j ≫ p = p)
    (I : Ideal S) (O B C : X.Opens × X.Opens)
    (hnbhd : ∀ (P : AffinePair (j ≫ j) O) (x : X), x ∈ P.source →
      ∃ U M : X.Opens, x ∈ U ∧ IsAffineOpen U ∧ IsAffineOpen M ∧ U ≤ P.source ∧ U ≤ B.1 ∧
        M ≤ B.2 ∧ M ≤ C.1 ∧ U ≤ j ⁻¹ᵁ M ∧ M ≤ j ⁻¹ᵁ P.target)
    (hC : O.2 ≤ C.2)
    (D : derivationsAlongOn (p := p) (q := p) j I B)
    (E : derivationsAlongOn (p := p) (q := p) j I C) :
    ∃ v w : derivationsAlongOn (p := p) (q := p) (j ≫ j) I O,
      ∀ (P : AffinePair (j ≫ j) O) (U : X.Opens) (hU : U ≤ P.source)
        (Q : CompositeAffinePair j B C U P.target) (a : Γ(X, P.target)),
        restrictIdealCoefficient p I hU ((v.val P).val a) =
          (compositionPullback hj I Q E).val a ∧
        restrictIdealCoefficient p I hU ((w.val P).val a) =
          (compositionPrecompose hj I Q D).val a := by
  have glueAt (P : AffinePair (j ≫ j) O) :
      ∃ v w : derivationsAlongAt (p := p) (q := p) (j ≫ j) I P.le_preimage,
        ∀ (U : X.Opens) (hU : U ≤ P.source) (Q : CompositeAffinePair j B C U P.target)
          (a : Γ(X, P.target)),
          restrictIdealCoefficient p I hU (v.val a) = (compositionPullback hj I Q E).val a ∧
          restrictIdealCoefficient p I hU (w.val a) =
            (compositionPrecompose hj I Q D).val a := by
    let L := Σ U : {U : X.Opens // U ≤ P.source}, CompositeAffinePair j B C U.val P.target
    let U (b : L) : X.Opens := b.1.val
    have hcover (x : X) (hx : x ∈ P.source) : ∃ b : L, x ∈ U b := by
      obtain ⟨V, M, hxV, hVa, hMa, hVP, hVB, hMB, hMC, hVM, hMW⟩ := hnbhd P x hx
      exact ⟨⟨⟨V, hVP⟩, ⟨M, hVB, hMB, hMC, P.le_target.trans hC, hVa, hMa, P.affine_target,
        hVM, hMW⟩⟩, hxV⟩
    have hnear (b c : L) (x : X) (hb : x ∈ U b) (hc : x ∈ U c) :=
      compositionCoefficients_agree_near hj I b.2 c.2 D E hb hc
    obtain ⟨v, hv⟩ := derivationAlongAt_glue_of_affine I P.le_preimage P.affine_source U
      (fun b => b.1.property) (fun b => b.2.affine_source) hcover
      (fun b => compositionPullback hj I b.2 E) (by
        intro a b c x hb hc
        obtain ⟨V, l, r, hxV, hVa, h⟩ := hnear b c x hb hc
        exact ⟨V, l, r, hxV, hVa, (h a).1⟩)
    obtain ⟨w, hw⟩ := derivationAlongAt_glue_of_affine I P.le_preimage P.affine_source U
      (fun b => b.1.property) (fun b => b.2.affine_source) hcover
      (fun b => compositionPrecompose hj I b.2 D) (by
        intro a b c x hb hc
        obtain ⟨V, l, r, hxV, hVa, h⟩ := hnear b c x hb hc
        exact ⟨V, l, r, hxV, hVa, (h a).2⟩)
    exact ⟨v, w, fun V hV Q a => ⟨hv ⟨⟨V, hV⟩, Q⟩ a, hw ⟨⟨V, hV⟩, Q⟩ a⟩⟩
  choose v w hlocal using glueAt
  refine ⟨⟨v, ?_⟩, ⟨w, ?_⟩, hlocal⟩
  all_goals
    intro P Q hS hT a
    apply AbelianDeformIdealCoefficientLocal.idealCoefficient_eq_of_locally_eq p I P.affine_source
    intro x hx
    obtain ⟨U, M, hxU, hUa, hMa, hUP, hUB, hMB, hMC, hUM, hMW⟩ := hnbhd P x hx
    let L : CompositeAffinePair j B C U P.target :=
      ⟨M, hUB, hMB, hMC, P.le_target.trans hC, hUa, hMa, P.affine_target, hUM, hMW⟩
    let L' : CompositeAffinePair j B C U Q.target :=
      ⟨M, hUB, hMB, hMC, Q.le_target.trans hC, hUa, hMa, Q.affine_target, hUM,
        hMW.trans (j.preimage_mono hT)⟩
    have hsmall := hlocal P U hUP L (sectionRes p hT a)
    have hbig := hlocal Q U (hUP.trans hS) L' a
    have hmid := compositionCoefficients_restrict hj I L' L le_rfl le_rfl hT D E a
    letI := sectionAlg p U
    have hrefl : restrictIdealCoefficient p I (le_rfl : U ≤ U) = LinearMap.id := by
      unfold restrictIdealCoefficient
      have hr : (sectionRes p (le_rfl : U ≤ U)).toLinearMap = LinearMap.id :=
        LinearMap.ext fun b => ConcreteCategory.congr_hom (X.presheaf.map_id _) b
      rw [hr, TensorProduct.map_id]
    refine ⟨U, hUP, hxU, hUa, ?_⟩
    rw [restrictIdealCoefficient_trans]
  · exact hbig.1.trans ((LinearMap.congr_fun hrefl _).symm.trans (hmid.1.trans hsmall.1.symm))
  · exact hbig.2.trans ((LinearMap.congr_fun hrefl _).symm.trans (hmid.2.trans hsmall.2.symm))

set_option maxHeartbeats 400000 in
private theorem morphismCech_one_eq_of_locally_eq (I : Ideal S) {g : X ⟶ X}
    {K L : X.OrderedAffineCover} (Q : MorphismCover g K L)
    (v w : (morphismCech (p := p) (q := p) g I Q).X 1)
    (hloc : ∀ (s : Fin 2 → Q.cover.ι) (P : AffinePair g (inter Q.opens s))
        (a : Γ(X, P.target)) (x : X), x ∈ P.source →
        ∃ (U : X.Opens) (hU : U ≤ P.source), x ∈ U ∧ IsAffineOpen U ∧
          restrictIdealCoefficient p I hU ((((cechπ Q.opens
            (derivationsAlongPresheaf (p := p) (q := p) g I) 1 s).hom v).val P).val a) =
          restrictIdealCoefficient p I hU ((((cechπ Q.opens
            (derivationsAlongPresheaf (p := p) (q := p) g I) 1 s).hom w).val P).val a)) :
    v = w := by
  let B := derivationsAlongPresheaf (p := p) (q := p) g I
  apply (cochain_projections_bijective Q.opens B 1).1
  funext s
  apply Subtype.ext
  funext P
  letI := sectionAlg p P.source
  letI := sectionAlg p P.target
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  exact AbelianDeformIdealCoefficientLocal.idealCoefficient_eq_of_locally_eq p I P.affine_source
    _ _ (hloc s P a)

-- The cocycle identity for four charts, evaluated on one affine pair.
set_option maxHeartbeats 400000 in
private theorem cocycle_eval_chartChange {j : X ⟶ X} (I : Ideal S) {K : X.OrderedAffineCover}
    (F : MorphismCover j K K) (zc : (morphismCech (p := p) (q := p) j I F).X 1)
    (hzc : ((morphismCech (p := p) (q := p) j I F).d 1 2).hom zc = 0)
    (M W : X.Opens) (hMa : IsAffineOpen M) (hWa : IsAffineOpen W) (hMW : M ≤ j ⁻¹ᵁ W)
    (a b a' b' : F.cover.ι) (ha : (M, W) ≤ F.opens a) (hb : (M, W) ≤ F.opens b)
    (ha' : (M, W) ≤ F.opens a') (hb' : (M, W) ≤ F.opens b') (x : Γ(X, W)) :
    let Bj := derivationsAlongPresheaf (p := p) (q := p) j I
    let ev (c d : F.cover.ι) (hc : (M, W) ≤ F.opens c) (hd : (M, W) ≤ F.opens d) :=
      let hcd := pairOpen_le_inter F.opens ![c, d] (Fin.forall_fin_two.mpr ⟨hc, hd⟩)
      ((((cechπ F.opens Bj 1 ![c, d]).hom zc).val
        (⟨M, W, hcd.1, hcd.2, hMa, hWa, hMW⟩ : AffinePair j (inter F.opens ![c, d]))).val x)
    ev a' b' ha' hb' - ev a b ha hb = ev b b' hb hb' - ev a a' ha ha' := by
  intro Bj ev
  have h := chartChange_cocycleDifference F.opens Bj (W := (M, W)) a b a' b'
    (homOfLE ha) (homOfLE hb) (homOfLE ha') (homOfLE hb') zc hzc
  let Pm : AffinePair j (M, W) := ⟨M, W, le_rfl, le_rfl, hMa, hWa, hMW⟩
  exact congrArg (fun D : Bj.obj (Opposite.op (M, W)) => (D.val Pm).val x) h

private theorem cech_eval_tuple_congr {j : X ⟶ X} (I : Ideal S) {K : X.OrderedAffineCover}
    (F : MorphismCover j K K) (zc : (morphismCech (p := p) (q := p) j I F).X 1)
    {t t' : Fin 2 → F.cover.ι} (htt : t = t') (M W : X.Opens)
    (h₁ : M ≤ (inter F.opens t).1) (h₂ : W ≤ (inter F.opens t).2)
    (h₁' : M ≤ (inter F.opens t').1) (h₂' : W ≤ (inter F.opens t').2)
    (hMa : IsAffineOpen M) (hWa : IsAffineOpen W) (hMW : M ≤ j ⁻¹ᵁ W) (x : Γ(X, W)) :
    let Bj := derivationsAlongPresheaf (p := p) (q := p) j I
    ((((cechπ F.opens Bj 1 t).hom zc).val
        (⟨M, W, h₁, h₂, hMa, hWa, hMW⟩ : AffinePair j (inter F.opens t))).val x) =
      ((((cechπ F.opens Bj 1 t').hom zc).val
        (⟨M, W, h₁', h₂', hMa, hWa, hMW⟩ : AffinePair j (inter F.opens t'))).val x) := by
  subst htt
  rfl

private theorem chartRefinement_cechπ_apply {E Index RefinedIndex : Type u} [Preorder E]
    [Limits.HasFiniteProducts E] (U : Index → E) (P : Eᵒᵖ ⥤ ModuleCat.{u} S)
    (V : RefinedIndex → E) (r : RefinedIndex → Index) (hr : ∀ i, V i ⟶ U (r i))
    (s : Fin 2 → RefinedIndex) (y : ((cechComplexFunctor U).obj P).X 1) :
    (cechπ V P 1 s).hom (((chartRefinementCochainMap U P V r hr).f 1).hom y) =
      (P.map (interLift U fun i => interπ V s i ≫ hr (s i)).op).hom
        ((cechπ U P 1 (r ∘ s)).hom y) :=
  ConcreteCategory.congr_hom (lift_comp_π V P (fun t => cechπ U P 1 (r ∘ t) ≫
    P.map (interLift U fun i => interπ V t i ≫ hr (t i)).op) s) y

-- Evaluation of a chart refinement at a pair, by the restricted pair of the coarser chart.
private theorem chartRefinement_cechπ_val (I : Ideal S) {g : X ⟶ X} {Index RefinedIndex : Type u}
    (U : Index → X.Opens × X.Opens) (V : RefinedIndex → X.Opens × X.Opens)
    (r : RefinedIndex → Index) (hr : ∀ i, V i ≤ U (r i)) (s : Fin 2 → RefinedIndex)
    (hle : inter V s ≤ inter U (r ∘ s))
    (y : ((cechComplexFunctor U).obj (derivationsAlongPresheaf (p := p) (q := p) g I)).X 1)
    (P : AffinePair g (inter V s)) (a : Γ(X, P.target)) :
    (((cechπ V (derivationsAlongPresheaf (p := p) (q := p) g I) 1 s).hom
        (((chartRefinementCochainMap U (derivationsAlongPresheaf (p := p) (q := p) g I) V r
          (fun i => homOfLE (hr i))).f 1).hom y)).val P).val a =
      (((cechπ U (derivationsAlongPresheaf (p := p) (q := p) g I) 1 (r ∘ s)).hom y).val
        ⟨P.source, P.target, P.le_source.trans hle.1, P.le_target.trans hle.2,
          P.affine_source, P.affine_target, P.le_preimage⟩).val a := by
  let B := derivationsAlongPresheaf (p := p) (q := p) g I
  let ev (d : B.obj (Opposite.op (inter V s))) := (d.val P).val a
  exact congrArg ev (chartRefinement_cechπ_apply U B V r (fun i => homOfLE (hr i)) s y)

-- The degree-zero Čech differential on a pair, from the two degree-zero components.
private theorem cech_d_zero_π_apply {E Index : Type u} [Preorder E] [Limits.HasFiniteProducts E]
    (U : Index → E) (P : Eᵒᵖ ⥤ ModuleCat.{u} S) (s : Fin 2 → Index)
    (y : ((cechComplexFunctor U).obj P).X 0)
    {c₀ : P.obj (Opposite.op (inter U fun _ : Fin 1 => s 0))}
    {c₁ : P.obj (Opposite.op (inter U fun _ : Fin 1 => s 1))}
    (h₀ : (cechπ U P 0 (fun _ => s 0)).hom y = c₀)
    (h₁ : (cechπ U P 0 (fun _ => s 1)).hom y = c₁) :
    (cechπ U P 1 s).hom ((((cechComplexFunctor U).obj P).d 0 1).hom y) =
      (P.map (interMap U s fun _ => 1).op).hom c₁ -
        (P.map (interMap U s fun _ => 0).op).hom c₀ := by
  subst h₀ h₁
  have h := congrArg (fun f => ModuleCat.Hom.hom f y) (d_zero_comp_π U P s)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, LinearMap.comp_apply,
    LinearMap.sub_apply] at h
  exact h

-- An affine middle open between a point of a refined pair and its two images, inside every
-- chart open that the two summands use.
set_option maxHeartbeats 400000 in
private theorem refinedPair_affine_middle {j : X ⟶ X} {K L : X.OrderedAffineCover}
    {F : MorphismCover j K K} (H H' : MorphismCover j F.cover F.cover)
    (Q : MorphismCover (j ≫ j) K L)
    (l : Q.cover.ι → (compositeMorphismCover F F H).cover.ι)
    (r : Q.cover.ι → (compositeMorphismCover F F H').cover.ι)
    (hl : ∀ i, Q.opens i ≤ (compositeMorphismCover F F H).opens (l i))
    (hr : ∀ i, Q.opens i ≤ (compositeMorphismCover F F H').opens (r i))
    (s : Fin 2 → Q.cover.ι) (P : AffinePair (j ≫ j) (inter Q.opens s)) (x : X)
    (hx : x ∈ P.source) : ∃ U M : X.Opens, x ∈ U ∧ IsAffineOpen U ∧ IsAffineOpen M ∧
      U ≤ P.source ∧ U ≤ j ⁻¹ᵁ M ∧ M ≤ j ⁻¹ᵁ P.target ∧
      (∀ k, M ≤ F.cover.U (H.target (l (s k)))) ∧ (∀ k, M ≤ F.cover.U (H'.target (r (s k)))) ∧
      (∀ k, M ≤ K.U (F.target (H.source.index (l (s k))))) ∧
      (∀ k, M ≤ K.U (F.target (H'.source.index (r (s k))))) := by
  let T (i : Q.cover.ι) := H.target (l i)
  let T' (i : Q.cover.ι) := H'.target (r i)
  let σ (i : Q.cover.ι) := H.source.index (l i)
  let σ' (i : Q.cover.ι) := H'.source.index (r i)
  have hQσ (i : Q.cover.ι) : Q.cover.U i ≤ F.cover.U (σ i) :=
    (hl i).1.trans (H.source.le_open (l i))
  have hQσ' (i : Q.cover.ι) : Q.cover.U i ≤ F.cover.U (σ' i) :=
    (hr i).1.trans (H'.source.le_open (r i))
  have hQT (i : Q.cover.ι) : Q.cover.U i ≤ j ⁻¹ᵁ F.cover.U (T i) :=
    (hl i).1.trans (H.le_preimage (l i))
  have hQT' (i : Q.cover.ι) : Q.cover.U i ≤ j ⁻¹ᵁ F.cover.U (T' i) :=
    (hr i).1.trans (H'.le_preimage (r i))
  have hPQ (k : Fin 2) : P.source ≤ Q.cover.U (s k) :=
    P.le_source.trans (pairOpen_inter_le Q.opens s k).1
  let Wm : X.Opens :=
    ((F.cover.U (T (s 0)) ⊓ F.cover.U (T (s 1))) ⊓ (F.cover.U (T' (s 0)) ⊓ F.cover.U (T' (s 1)))) ⊓
      ((K.U (F.target (σ (s 0))) ⊓ K.U (F.target (σ (s 1)))) ⊓
        (K.U (F.target (σ' (s 0))) ⊓ K.U (F.target (σ' (s 1)))))
  have hmem : j x ∈ Wm :=
    ⟨⟨⟨hQT _ (hPQ 0 hx), hQT _ (hPQ 1 hx)⟩, ⟨hQT' _ (hPQ 0 hx), hQT' _ (hPQ 1 hx)⟩⟩,
      ⟨⟨F.le_preimage _ (hQσ _ (hPQ 0 hx)), F.le_preimage _ (hQσ _ (hPQ 1 hx))⟩,
        ⟨F.le_preimage _ (hQσ' _ (hPQ 0 hx)), F.le_preimage _ (hQσ' _ (hPQ 1 hx))⟩⟩⟩
  obtain ⟨U, M, hxU, hUa, hMa, hUP, hMW, hUM, hMT⟩ :=
    exists_affine_middle_of_mem (j := j) (T := P.target) hx hmem
      (show j (j x) ∈ P.target from P.le_preimage hx)
  have h₁ : M ≤ (F.cover.U (T (s 0)) ⊓ F.cover.U (T (s 1))) ⊓
      (F.cover.U (T' (s 0)) ⊓ F.cover.U (T' (s 1))) := hMW.trans inf_le_left
  have h₂ : M ≤ (K.U (F.target (σ (s 0))) ⊓ K.U (F.target (σ (s 1)))) ⊓
      (K.U (F.target (σ' (s 0))) ⊓ K.U (F.target (σ' (s 1)))) := hMW.trans inf_le_right
  exact ⟨U, M, hxU, hUa, hMa, hUP, hUM, hMT,
    Fin.forall_fin_two.mpr ⟨(h₁.trans inf_le_left).trans inf_le_left,
      (h₁.trans inf_le_left).trans inf_le_right⟩,
    Fin.forall_fin_two.mpr ⟨(h₁.trans inf_le_right).trans inf_le_left,
      (h₁.trans inf_le_right).trans inf_le_right⟩,
    Fin.forall_fin_two.mpr ⟨(h₂.trans inf_le_left).trans inf_le_left,
      (h₂.trans inf_le_left).trans inf_le_right⟩,
    Fin.forall_fin_two.mpr ⟨(h₂.trans inf_le_right).trans inf_le_left,
      (h₂.trans inf_le_right).trans inf_le_right⟩⟩

-- The pullback summands of two chart tuples differ as the summands of their two mixed pairs.
set_option maxHeartbeats 400000 in
private theorem compositionPullback_mixed_step {j : X ⟶ X} (hj : j ≫ p = p) (I : Ideal S)
    {K : X.OrderedAffineCover} (F : MorphismCover j K K)
    (zc : (morphismCech (p := p) (q := p) j I F).X 1)
    (hzc : ((morphismCech (p := p) (q := p) j I F).d 1 2).hom zc = 0)
    {U M W : X.Opens} (hUa : IsAffineOpen U) (hMa : IsAffineOpen M) (hWa : IsAffineOpen W)
    (hUM : U ≤ j ⁻¹ᵁ M) (hMW : M ≤ j ⁻¹ᵁ W) (A A' : Fin 2 → F.cover.ι)
    {B B' B₀ B₁ : X.Opens × X.Opens}
    (hB : U ≤ B.1) (hB' : U ≤ B'.1) (hB₀ : U ≤ B₀.1) (hB₁ : U ≤ B₁.1)
    (kB : M ≤ B.2) (kB' : M ≤ B'.2) (kB₀ : M ≤ B₀.2) (kB₁ : M ≤ B₁.2)
    (hA : M ≤ (inter F.opens A).1) (hA' : M ≤ (inter F.opens A').1)
    (h₀ : M ≤ (inter F.opens ![A 0, A' 0]).1) (h₁ : M ≤ (inter F.opens ![A 1, A' 1]).1)
    (kA : W ≤ (inter F.opens A).2) (kA' : W ≤ (inter F.opens A').2)
    (k₀ : W ≤ (inter F.opens ![A 0, A' 0]).2) (k₁ : W ≤ (inter F.opens ![A 1, A' 1]).2)
    (a : Γ(X, W)) :
    let Bj := derivationsAlongPresheaf (p := p) (q := p) j I
    (compositionPullback hj I (⟨M, hB', kB', hA', kA', hUa, hMa, hWa, hUM, hMW⟩ :
        CompositeAffinePair j B' (inter F.opens A') U W) ((cechπ F.opens Bj 1 A').hom zc)).val a -
      (compositionPullback hj I (⟨M, hB, kB, hA, kA, hUa, hMa, hWa, hUM, hMW⟩ :
        CompositeAffinePair j B (inter F.opens A) U W) ((cechπ F.opens Bj 1 A).hom zc)).val a =
    (compositionPullback hj I (⟨M, hB₁, kB₁, h₁, k₁, hUa, hMa, hWa, hUM, hMW⟩ :
        CompositeAffinePair j B₁ (inter F.opens ![A 1, A' 1]) U W)
          ((cechπ F.opens Bj 1 ![A 1, A' 1]).hom zc)).val a -
      (compositionPullback hj I (⟨M, hB₀, kB₀, h₀, k₀, hUa, hMa, hWa, hUM, hMW⟩ :
        CompositeAffinePair j B₀ (inter F.opens ![A 0, A' 0]) U W)
          ((cechπ F.opens Bj 1 ![A 0, A' 0]).hom zc)).val a := by
  intro Bj
  letI := sectionAlg p U
  letI := sectionAlg p M
  let ev (t : Fin 2 → F.cover.ι) (e₁ : M ≤ (inter F.opens t).1)
      (e₂ : W ≤ (inter F.opens t).2) : Γ(X, M) ⊗[S] I :=
    (((cechπ F.opens Bj 1 t).hom zc).val
      (⟨M, W, e₁, e₂, hMa, hWa, hMW⟩ : AffinePair j (inter F.opens t))).val a
  let g := pullCompositionCoefficient hj I hUM
  have e (t : Fin 2 → F.cover.ι) {C : X.Opens × X.Opens} (e₁ : U ≤ C.1) (e₂ : M ≤ C.2)
      (e₃ : M ≤ (inter F.opens t).1) (e₄ : W ≤ (inter F.opens t).2) :
      (compositionPullback hj I (⟨M, e₁, e₂, e₃, e₄, hUa, hMa, hWa, hUM, hMW⟩ :
        CompositeAffinePair j C (inter F.opens t) U W) ((cechπ F.opens Bj 1 t).hom zc)).val a =
        g (ev t e₃ e₄) := rfl
  rw [e A' hB' kB' hA' kA', e A hB kB hA kA, e _ hB₁ kB₁ h₁ k₁, e _ hB₀ kB₀ h₀ k₀,
    ← map_sub, ← map_sub]
  refine congrArg g ?_
  have hAA : A = ![A 0, A 1] := by
    funext k
    fin_cases k <;> rfl
  have hAA' : A' = ![A' 0, A' 1] := by
    funext k
    fin_cases k <;> rfl
  have hpair (t : Fin 2 → F.cover.ι) (k : Fin 2) (e₁ : M ≤ (inter F.opens t).1)
      (e₂ : W ≤ (inter F.opens t).2) : (M, W) ≤ F.opens (t k) :=
    ⟨e₁.trans (pairOpen_inter_le F.opens t k).1, e₂.trans (pairOpen_inter_le F.opens t k).2⟩
  have ha := hpair A 0 hA kA
  have hb := hpair A 1 hA kA
  have ha' := hpair A' 0 hA' kA'
  have hb' := hpair A' 1 hA' kA'
  have hab := pairOpen_le_inter F.opens ![A 0, A 1] (Fin.forall_fin_two.mpr ⟨ha, hb⟩)
  have hab' := pairOpen_le_inter F.opens ![A' 0, A' 1] (Fin.forall_fin_two.mpr ⟨ha', hb'⟩)
  refine (congrArg₂ (· - ·)
    (cech_eval_tuple_congr I F zc hAA' M W hA' kA' hab'.1 hab'.2 hMa hWa hMW a)
    (cech_eval_tuple_congr I F zc hAA M W hA kA hab.1 hab.2 hMa hWa hMW a)).trans ?_
  exact cocycle_eval_chartChange I F zc hzc M W hMa hWa hMW
    (A 0) (A 1) (A' 0) (A' 1) ha hb ha' hb' a

-- The precomposition summands of two chart tuples differ as the summands of their two mixed
-- pairs.
set_option maxHeartbeats 400000 in
private theorem compositionPrecompose_mixed_step {j : X ⟶ X} (hj : j ≫ p = p) (I : Ideal S)
    {K : X.OrderedAffineCover} (F : MorphismCover j K K)
    (zc : (morphismCech (p := p) (q := p) j I F).X 1)
    (hzc : ((morphismCech (p := p) (q := p) j I F).d 1 2).hom zc = 0)
    {U M W : X.Opens} (hUa : IsAffineOpen U) (hMa : IsAffineOpen M) (hWa : IsAffineOpen W)
    (hUM : U ≤ j ⁻¹ᵁ M) (hMW : M ≤ j ⁻¹ᵁ W) (A A' : Fin 2 → F.cover.ι)
    {C C' C₀ C₁ : X.Opens × X.Opens}
    (hA : U ≤ (inter F.opens A).1) (hA' : U ≤ (inter F.opens A').1)
    (h₀ : U ≤ (inter F.opens ![A 0, A' 0]).1) (h₁ : U ≤ (inter F.opens ![A 1, A' 1]).1)
    (kA : M ≤ (inter F.opens A).2) (kA' : M ≤ (inter F.opens A').2)
    (k₀ : M ≤ (inter F.opens ![A 0, A' 0]).2) (k₁ : M ≤ (inter F.opens ![A 1, A' 1]).2)
    (hC : M ≤ C.1) (hC' : M ≤ C'.1) (hC₀ : M ≤ C₀.1) (hC₁ : M ≤ C₁.1)
    (kC : W ≤ C.2) (kC' : W ≤ C'.2) (kC₀ : W ≤ C₀.2) (kC₁ : W ≤ C₁.2)
    (a : Γ(X, W)) :
    let Bj := derivationsAlongPresheaf (p := p) (q := p) j I
    (compositionPrecompose hj I (⟨M, hA', kA', hC', kC', hUa, hMa, hWa, hUM, hMW⟩ :
        CompositeAffinePair j (inter F.opens A') C' U W) ((cechπ F.opens Bj 1 A').hom zc)).val a -
      (compositionPrecompose hj I (⟨M, hA, kA, hC, kC, hUa, hMa, hWa, hUM, hMW⟩ :
        CompositeAffinePair j (inter F.opens A) C U W) ((cechπ F.opens Bj 1 A).hom zc)).val a =
    (compositionPrecompose hj I (⟨M, h₁, k₁, hC₁, kC₁, hUa, hMa, hWa, hUM, hMW⟩ :
        CompositeAffinePair j (inter F.opens ![A 1, A' 1]) C₁ U W)
          ((cechπ F.opens Bj 1 ![A 1, A' 1]).hom zc)).val a -
      (compositionPrecompose hj I (⟨M, h₀, k₀, hC₀, kC₀, hUa, hMa, hWa, hUM, hMW⟩ :
        CompositeAffinePair j (inter F.opens ![A 0, A' 0]) C₀ U W)
          ((cechπ F.opens Bj 1 ![A 0, A' 0]).hom zc)).val a := by
  intro Bj
  letI := sectionAlg p U
  letI := sectionAlg p M
  let ga := pullSections j hj hMW a
  let ev (t : Fin 2 → F.cover.ι) (e₁ : U ≤ (inter F.opens t).1)
      (e₂ : M ≤ (inter F.opens t).2) : Γ(X, U) ⊗[S] I :=
    (((cechπ F.opens Bj 1 t).hom zc).val
      (⟨U, M, e₁, e₂, hUa, hMa, hUM⟩ : AffinePair j (inter F.opens t))).val ga
  have e (t : Fin 2 → F.cover.ι) {D : X.Opens × X.Opens} (e₁ : U ≤ (inter F.opens t).1)
      (e₂ : M ≤ (inter F.opens t).2) (e₃ : M ≤ D.1) (e₄ : W ≤ D.2) :
      (compositionPrecompose hj I (⟨M, e₁, e₂, e₃, e₄, hUa, hMa, hWa, hUM, hMW⟩ :
        CompositeAffinePair j (inter F.opens t) D U W) ((cechπ F.opens Bj 1 t).hom zc)).val a =
        ev t e₁ e₂ := rfl
  rw [e A' hA' kA' hC' kC', e A hA kA hC kC, e _ h₁ k₁ hC₁ kC₁, e _ h₀ k₀ hC₀ kC₀]
  have hAA : A = ![A 0, A 1] := by
    funext k
    fin_cases k <;> rfl
  have hAA' : A' = ![A' 0, A' 1] := by
    funext k
    fin_cases k <;> rfl
  have hpair (t : Fin 2 → F.cover.ι) (k : Fin 2) (e₁ : U ≤ (inter F.opens t).1)
      (e₂ : M ≤ (inter F.opens t).2) : (U, M) ≤ F.opens (t k) :=
    ⟨e₁.trans (pairOpen_inter_le F.opens t k).1, e₂.trans (pairOpen_inter_le F.opens t k).2⟩
  have ha := hpair A 0 hA kA
  have hb := hpair A 1 hA kA
  have ha' := hpair A' 0 hA' kA'
  have hb' := hpair A' 1 hA' kA'
  have hab := pairOpen_le_inter F.opens ![A 0, A 1] (Fin.forall_fin_two.mpr ⟨ha, hb⟩)
  have hab' := pairOpen_le_inter F.opens ![A' 0, A' 1] (Fin.forall_fin_two.mpr ⟨ha', hb'⟩)
  refine (congrArg₂ (· - ·)
    (cech_eval_tuple_congr I F zc hAA' U M hA' kA' hab'.1 hab'.2 hUa hMa hUM ga)
    (cech_eval_tuple_congr I F zc hAA U M hA kA hab.1 hab.2 hUa hMa hUM ga)).trans ?_
  exact cocycle_eval_chartChange I F zc hzc U M hUa hMa hUM
    (A 0) (A 1) (A' 0) (A' 1) ha hb ha' hb' ga
-- Affine neighbourhoods for the mixed pair of one member of the common refinement.
set_option maxHeartbeats 400000 in
private theorem refinedMixedPair_nbhd {j : X ⟶ X} {K L : X.OrderedAffineCover}
    {F : MorphismCover j K K} (H H' : MorphismCover j F.cover F.cover)
    (Q : MorphismCover (j ≫ j) K L)
    (l : Q.cover.ι → (compositeMorphismCover F F H).cover.ι)
    (r : Q.cover.ι → (compositeMorphismCover F F H').cover.ι)
    (hl : ∀ i, Q.opens i ≤ (compositeMorphismCover F F H).opens (l i))
    (hr : ∀ i, Q.opens i ≤ (compositeMorphismCover F F H').opens (r i))
    (t : Fin 1 → Q.cover.ι) (P : AffinePair (j ≫ j) (inter Q.opens t)) (x : X)
    (hx : x ∈ P.source) : ∃ U M : X.Opens, x ∈ U ∧ IsAffineOpen U ∧ IsAffineOpen M ∧
      U ≤ P.source ∧
      U ≤ (inter F.opens ![H.source.index (l (t 0)), H'.source.index (r (t 0))]).1 ∧
      M ≤ (inter F.opens ![H.source.index (l (t 0)), H'.source.index (r (t 0))]).2 ∧
      M ≤ (inter F.opens ![H.target (l (t 0)), H'.target (r (t 0))]).1 ∧
      U ≤ j ⁻¹ᵁ M ∧ M ≤ j ⁻¹ᵁ P.target := by
  have hQσ : Q.cover.U (t 0) ≤ F.cover.U (H.source.index (l (t 0))) :=
    (hl (t 0)).1.trans (H.source.le_open (l (t 0)))
  have hQσ' : Q.cover.U (t 0) ≤ F.cover.U (H'.source.index (r (t 0))) :=
    (hr (t 0)).1.trans (H'.source.le_open (r (t 0)))
  have hQT : Q.cover.U (t 0) ≤ j ⁻¹ᵁ F.cover.U (H.target (l (t 0))) :=
    (hl (t 0)).1.trans (H.le_preimage (l (t 0)))
  have hQT' : Q.cover.U (t 0) ≤ j ⁻¹ᵁ F.cover.U (H'.target (r (t 0))) :=
    (hr (t 0)).1.trans (H'.le_preimage (r (t 0)))
  have hPQ : P.source ≤ Q.cover.U (t 0) := P.le_source.trans (pairOpen_inter_le Q.opens t 0).1
  obtain ⟨U, M, hxU, hUa, hMa, hUP, hMW, hUM, hMT⟩ := exists_affine_middle_of_mem (j := j)
    (Wmid := (inter F.opens ![H.source.index (l (t 0)), H'.source.index (r (t 0))]).2 ⊓
      (inter F.opens ![H.target (l (t 0)), H'.target (r (t 0))]).1)
    (T := P.target) hx ⟨mem_pairOpen_inter_snd F.opens _ (Fin.forall_fin_two.mpr
        ⟨F.le_preimage _ (hQσ (hPQ hx)), F.le_preimage _ (hQσ' (hPQ hx))⟩),
      mem_pairOpen_inter_fst F.opens _ (Fin.forall_fin_two.mpr
        ⟨hQT (hPQ hx), hQT' (hPQ hx)⟩)⟩
    (show j (j x) ∈ P.target from P.le_preimage hx)
  have hPB : P.source ≤
      (inter F.opens ![H.source.index (l (t 0)), H'.source.index (r (t 0))]).1 := fun y hy =>
    mem_pairOpen_inter_fst F.opens _ (Fin.forall_fin_two.mpr ⟨hQσ (hPQ hy), hQσ' (hPQ hy)⟩)
  exact ⟨U, M, hxU, hUa, hMa, hUP, hUP.trans hPB, hMW.trans inf_le_left,
    hMW.trans inf_le_right, hUM, hMT⟩

-- A degree-zero Čech cochain with prescribed components.
private theorem exists_cechZero_of_components (I : Ideal S) {g : X ⟶ X}
    {K L : X.OrderedAffineCover} (Q : MorphismCover g K L)
    (cv : ∀ t : Fin 1 → Q.cover.ι, derivationsAlongOn (p := p) (q := p) g I (inter Q.opens t)) :
    ∃ cV : (morphismCech (p := p) (q := p) g I Q).X 0, ∀ t,
      (cechπ Q.opens (derivationsAlongPresheaf (p := p) (q := p) g I) 0 t).hom cV = cv t := by
  obtain ⟨cV, hcV⟩ :=
    (cochain_projections_bijective Q.opens (derivationsAlongPresheaf (p := p) (q := p) g I) 0).2 cv
  exact ⟨cV, fun t => congrFun hcV t⟩

-- Two cochain maps give the same class on two cycles whose images differ by a coboundary.
private theorem homologyMap_eq_of_sub_d {C₁ C₂ D : CochainComplex (ModuleCat.{u} S) ℕ}
    (φ : C₁ ⟶ D) (ψ : C₂ ⟶ D) (x : C₁.cycles 1) (x' : C₂.cycles 1) (c : D.X 0)
    (hc : (ψ.f 1).hom ((C₂.iCycles 1).hom x') - (φ.f 1).hom ((C₁.iCycles 1).hom x) =
      (D.d 0 1).hom c) :
    (HomologicalComplex.homologyMap φ 1).hom ((C₁.homologyπ 1).hom x) =
      (HomologicalComplex.homologyMap ψ 1).hom ((C₂.homologyπ 1).hom x') := by
  have hl' := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ 1) x
  have hr' := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality ψ 1) x'
  refine hl'.trans ((AbelianDeformMorphism.homologyπ_eq_of_sub_d D c ?_).trans hr'.symm)
  have il := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ 1) x
  have ir := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i ψ 1) x'
  change (D.iCycles 1).hom ((HomologicalComplex.cyclesMap φ 1).hom x) =
    (D.iCycles 1).hom ((HomologicalComplex.cyclesMap ψ 1).hom x') - (D.d 0 1).hom c
  change (D.iCycles 1).hom ((HomologicalComplex.cyclesMap φ 1).hom x) =
    (φ.f 1).hom ((C₁.iCycles 1).hom x) at il
  change (D.iCycles 1).hom ((HomologicalComplex.cyclesMap ψ 1).hom x') =
    (ψ.f 1).hom ((C₂.iCycles 1).hom x') at ir
  rw [il, ir]
  linear_combination (norm := abel) -hc

-- The pullback summands of the two chart assignments differ on the common refinement
-- by the coboundary of the glued mixed-pair corrections.
set_option maxHeartbeats 400000 in
private theorem refinedPullbackSummand_eq_step {j : X ⟶ X} (hj : j ≫ p = p) (I : Ideal S)
    {K L : X.OrderedAffineCover} {F : MorphismCover j K K}
    (H H' : MorphismCover j F.cover F.cover) (Q : MorphismCover (j ≫ j) K L)
    (l : Q.cover.ι → (compositeMorphismCover F F H).cover.ι)
    (r : Q.cover.ι → (compositeMorphismCover F F H').cover.ι)
    (hl : ∀ i, Q.opens i ≤ (compositeMorphismCover F F H).opens (l i))
    (hr : ∀ i, Q.opens i ≤ (compositeMorphismCover F F H').opens (r i))
    (zc : (morphismCech (p := p) (q := p) j I F).X 1)
    (hzc : ((morphismCech (p := p) (q := p) j I F).d 1 2).hom zc = 0)
    (v w : (morphismCech (p := p) (q := p) (j ≫ j) I (compositeMorphismCover F F H)).X 1)
    (v' w' : (morphismCech (p := p) (q := p) (j ≫ j) I (compositeMorphismCover F F H')).X 1)
    (hv : CompositionCochainFormulas hj I H zc v w)
    (hv' : CompositionCochainFormulas hj I H' zc v' w')
    (cv : ∀ t : Fin 1 → Q.cover.ι,
      derivationsAlongOn (p := p) (q := p) (j ≫ j) I (inter Q.opens t))
    (hcvw : ∀ (t : Fin 1 → Q.cover.ι) (P : AffinePair (j ≫ j) (inter Q.opens t)) (U : X.Opens)
      (hU : U ≤ P.source) (R : CompositeAffinePair j
        (inter F.opens ![H.source.index (l (t 0)), H'.source.index (r (t 0))])
        (inter F.opens ![H.target (l (t 0)), H'.target (r (t 0))]) U P.target)
      (a : Γ(X, P.target)),
      restrictIdealCoefficient p I hU (((cv t).val P).val a) =
        (compositionPullback hj I R ((cechπ F.opens (derivationsAlongPresheaf (p := p) (q := p) j I) 1
          ![H.target (l (t 0)), H'.target (r (t 0))]).hom zc)).val a)
    (cV : (morphismCech (p := p) (q := p) (j ≫ j) I Q).X 0)
    (hcV : ∀ t, (cechπ Q.opens (derivationsAlongPresheaf (p := p) (q := p) (j ≫ j) I) 0 t).hom cV =
      cv t) :
    ((chartRefinementCochainMap (compositeMorphismCover F F H').opens
        (derivationsAlongPresheaf (p := p) (q := p) (j ≫ j) I) Q.opens r
          (fun i => homOfLE (hr i))).f 1).hom v' -
      ((chartRefinementCochainMap (compositeMorphismCover F F H).opens
        (derivationsAlongPresheaf (p := p) (q := p) (j ≫ j) I) Q.opens l
          (fun i => homOfLE (hl i))).f 1).hom v =
      ((morphismCech (p := p) (q := p) (j ≫ j) I Q).d 0 1).hom cV := by
  let Bj := derivationsAlongPresheaf (p := p) (q := p) j I
  let B := derivationsAlongPresheaf (p := p) (q := p) (j ≫ j) I
  let NQ := morphismCech (p := p) (q := p) (j ≫ j) I Q
  let J := compositeMorphismCover F F H
  let J' := compositeMorphismCover F F H'
  let T (i : Q.cover.ι) := H.target (l i)
  let T' (i : Q.cover.ι) := H'.target (r i)
  let σ (i : Q.cover.ι) := H.source.index (l i)
  let σ' (i : Q.cover.ι) := H'.source.index (r i)
  have hQσ (i : Q.cover.ι) : Q.cover.U i ≤ F.cover.U (σ i) :=
    (hl i).1.trans (H.source.le_open (l i))
  have hQσ' (i : Q.cover.ι) : Q.cover.U i ≤ F.cover.U (σ' i) :=
    (hr i).1.trans (H'.source.le_open (r i))
  have hQt (i : Q.cover.ι) : L.U (Q.target i) ≤ K.U (F.target (T i)) := (hl i).2
  have hQt' (i : Q.cover.ι) : L.U (Q.target i) ≤ K.U (F.target (T' i)) := (hr i).2
  let lφ := chartRefinementCochainMap (compositeMorphismCover F F H).opens B Q.opens l
    (fun i => homOfLE (hl i))
  let rφ := chartRefinementCochainMap (compositeMorphismCover F F H').opens B Q.opens r
    (fun i => homOfLE (hr i))
  apply morphismCech_one_eq_of_locally_eq (p := p) (g := j ≫ j) I Q
  intro s P a x hx
  obtain ⟨U, M, hxU, hUa, hMa, hUP, hUM, hMT, hMT0, hMT1, hMσ, hMσ'⟩ :=
    refinedPair_affine_middle H H' Q l r hl hr s P x hx
  refine ⟨U, hUP, hxU, hUa, ?_⟩
  letI := sectionAlg p U
  letI := sectionAlg p M
  have hPQ (k : Fin 2) : P.source ≤ Q.cover.U (s k) :=
    P.le_source.trans (pairOpen_inter_le Q.opens s k).1
  have hPt (k : Fin 2) : P.target ≤ L.U (Q.target (s k)) :=
    P.le_target.trans (pairOpen_inter_le Q.opens s k).2
  let Qv : CompositeAffinePair j (inter F.opens (H.source.index ∘ (l ∘ s)))
      (inter F.opens (H.target ∘ (l ∘ s))) U P.target :=
    ⟨M, fun y hy => mem_pairOpen_inter_fst F.opens _ fun k => hQσ (s k) (hPQ k (hUP hy)),
      fun y hy => mem_pairOpen_inter_snd F.opens _ fun k => hMσ k hy,
      fun y hy => mem_pairOpen_inter_fst F.opens _ fun k => hMT0 k hy,
      fun y hy => mem_pairOpen_inter_snd F.opens _ fun k => hQt (s k) (hPt k hy),
      hUa, hMa, P.affine_target, hUM, hMT⟩
  let Qv' : CompositeAffinePair j (inter F.opens (H'.source.index ∘ (r ∘ s)))
      (inter F.opens (H'.target ∘ (r ∘ s))) U P.target :=
    ⟨M, fun y hy => mem_pairOpen_inter_fst F.opens _ fun k => hQσ' (s k) (hPQ k (hUP hy)),
      fun y hy => mem_pairOpen_inter_snd F.opens _ fun k => hMσ' k hy,
      fun y hy => mem_pairOpen_inter_fst F.opens _ fun k => hMT1 k hy,
      fun y hy => mem_pairOpen_inter_snd F.opens _ fun k => hQt' (s k) (hPt k hy),
      hUa, hMa, P.affine_target, hUM, hMT⟩
  let Qc (k : Fin 2) : CompositeAffinePair j (inter F.opens ![σ (s k), σ' (s k)])
      (inter F.opens ![T (s k), T' (s k)]) U P.target :=
    ⟨M, fun y hy => mem_pairOpen_inter_fst F.opens _
        (Fin.forall_fin_two.mpr ⟨hQσ _ (hPQ k (hUP hy)), hQσ' _ (hPQ k (hUP hy))⟩),
      fun y hy => mem_pairOpen_inter_snd F.opens _
        (Fin.forall_fin_two.mpr ⟨hMσ k hy, hMσ' k hy⟩),
      fun y hy => mem_pairOpen_inter_fst F.opens _
        (Fin.forall_fin_two.mpr ⟨hMT0 k hy, hMT1 k hy⟩),
      fun y hy => mem_pairOpen_inter_snd F.opens _
        (Fin.forall_fin_two.mpr ⟨hQt _ (hPt k hy), hQt' _ (hPt k hy)⟩),
      hUa, hMa, P.affine_target, hUM, hMT⟩
  have incR : inter Q.opens s ≤ inter J'.opens (r ∘ s) := pairOpen_le_inter J'.opens (r ∘ s)
    fun i => (pairOpen_inter_le Q.opens s i).trans (hr (s i))
  have incL : inter Q.opens s ≤ inter J.opens (l ∘ s) := pairOpen_le_inter J.opens (l ∘ s)
    fun i => (pairOpen_inter_le Q.opens s i).trans (hl (s i))
  let Pr : AffinePair (j ≫ j) (inter J'.opens (r ∘ s)) :=
    ⟨P.source, P.target, P.le_source.trans incR.1,
      P.le_target.trans incR.2, P.affine_source, P.affine_target, P.le_preimage⟩
  let Pl : AffinePair (j ≫ j) (inter J.opens (l ∘ s)) :=
    ⟨P.source, P.target, P.le_source.trans incL.1,
      P.le_target.trans incL.2, P.affine_source, P.affine_target, P.le_preimage⟩
  let Pk (k : Fin 2) : AffinePair (j ≫ j) (inter Q.opens fun _ : Fin 1 => s k) :=
    ⟨P.source, P.target, P.le_source.trans (leOfHom (interMap Q.opens s fun _ => k)).1,
      P.le_target.trans (leOfHom (interMap Q.opens s fun _ => k)).2,
      P.affine_source, P.affine_target, P.le_preimage⟩
  have hR : restrictIdealCoefficient p I hUP ((((cechπ Q.opens B 1 s).hom
      ((rφ.f 1).hom v')).val P).val a) =
      (compositionPullback hj I Qv' ((cechπ F.opens Bj 1 (H'.target ∘ (r ∘ s))).hom zc)).val a :=
    (congrArg (restrictIdealCoefficient p I hUP)
      (chartRefinement_cechπ_val I J'.opens Q.opens r hr s incR
        v' P a)).trans (hv' (r ∘ s) Pr U hUP Qv' a).1
  have hL : restrictIdealCoefficient p I hUP ((((cechπ Q.opens B 1 s).hom
      ((lφ.f 1).hom v)).val P).val a) =
      (compositionPullback hj I Qv ((cechπ F.opens Bj 1 (H.target ∘ (l ∘ s))).hom zc)).val a :=
    (congrArg (restrictIdealCoefficient p I hUP)
      (chartRefinement_cechπ_val I J.opens Q.opens l hl s incL
        v P a)).trans (hv (l ∘ s) Pl U hUP Qv a).1
  have hc (k : Fin 2) : (cechπ Q.opens B 0 (fun _ => s k)).hom cV = cv (fun _ => s k) :=
    hcV _
  have hd := cech_d_zero_π_apply Q.opens B s cV (hc 0) (hc 1)
  have hcv (k : Fin 2) : restrictIdealCoefficient p I hUP (((cv fun _ => s k).val (Pk k)).val a) =
      (compositionPullback hj I (Qc k)
        ((cechπ F.opens Bj 1 ![T (s k), T' (s k)]).hom zc)).val a :=
    hcvw (fun _ => s k) (Pk k) U hUP (Qc k) a
  have hsub1 : (((cechπ Q.opens B 1 s).hom ((rφ.f 1).hom v' -
        (lφ.f 1).hom v)).val P).val a =
      (((cechπ Q.opens B 1 s).hom ((rφ.f 1).hom v')).val P).val a -
        (((cechπ Q.opens B 1 s).hom ((lφ.f 1).hom v)).val P).val a := by
    rw [map_sub]
    rfl
  have hsub2 : (((cechπ Q.opens B 1 s).hom ((NQ.d 0 1).hom cV)).val P).val a =
      ((cv fun _ => s 1).val (Pk 1)).val a - ((cv fun _ => s 0).val (Pk 0)).val a :=
    (congrArg (fun z : B.obj (Opposite.op (inter Q.opens s)) => (z.val P).val a) hd).trans rfl
  refine (congrArg (restrictIdealCoefficient p I hUP) hsub1).trans ((map_sub _ _ _).trans ?_)
  refine (congrArg₂ (· - ·) hR hL).trans (Eq.trans ?_
    ((congrArg₂ (· - ·) (hcv 1) (hcv 0)).symm.trans ((map_sub _ _ _).symm.trans
      (congrArg (restrictIdealCoefficient p I hUP) hsub2.symm))))
  exact compositionPullback_mixed_step hj I F zc hzc hUa hMa P.affine_target hUM hMT
    (H.target ∘ (l ∘ s)) (H'.target ∘ (r ∘ s))
    Qv.le_source Qv'.le_source (Qc 0).le_source (Qc 1).le_source
    Qv.le_firstTarget Qv'.le_firstTarget (Qc 0).le_firstTarget (Qc 1).le_firstTarget
    Qv.le_secondSource Qv'.le_secondSource (Qc 0).le_secondSource (Qc 1).le_secondSource
    Qv.le_target Qv'.le_target (Qc 0).le_target (Qc 1).le_target a

-- The precomposition summands of the two chart assignments differ on the common
-- refinement by the coboundary of the glued mixed-pair corrections.
set_option maxHeartbeats 400000 in
private theorem refinedPrecomposeSummand_eq_step {j : X ⟶ X} (hj : j ≫ p = p) (I : Ideal S)
    {K L : X.OrderedAffineCover} {F : MorphismCover j K K}
    (H H' : MorphismCover j F.cover F.cover) (Q : MorphismCover (j ≫ j) K L)
    (l : Q.cover.ι → (compositeMorphismCover F F H).cover.ι)
    (r : Q.cover.ι → (compositeMorphismCover F F H').cover.ι)
    (hl : ∀ i, Q.opens i ≤ (compositeMorphismCover F F H).opens (l i))
    (hr : ∀ i, Q.opens i ≤ (compositeMorphismCover F F H').opens (r i))
    (zc : (morphismCech (p := p) (q := p) j I F).X 1)
    (hzc : ((morphismCech (p := p) (q := p) j I F).d 1 2).hom zc = 0)
    (v w : (morphismCech (p := p) (q := p) (j ≫ j) I (compositeMorphismCover F F H)).X 1)
    (v' w' : (morphismCech (p := p) (q := p) (j ≫ j) I (compositeMorphismCover F F H')).X 1)
    (hv : CompositionCochainFormulas hj I H zc v w)
    (hv' : CompositionCochainFormulas hj I H' zc v' w')
    (cw : ∀ t : Fin 1 → Q.cover.ι,
      derivationsAlongOn (p := p) (q := p) (j ≫ j) I (inter Q.opens t))
    (hcvw : ∀ (t : Fin 1 → Q.cover.ι) (P : AffinePair (j ≫ j) (inter Q.opens t)) (U : X.Opens)
      (hU : U ≤ P.source) (R : CompositeAffinePair j
        (inter F.opens ![H.source.index (l (t 0)), H'.source.index (r (t 0))])
        (inter F.opens ![H.target (l (t 0)), H'.target (r (t 0))]) U P.target)
      (a : Γ(X, P.target)),
      restrictIdealCoefficient p I hU (((cw t).val P).val a) =
        (compositionPrecompose hj I R ((cechπ F.opens (derivationsAlongPresheaf (p := p) (q := p) j I) 1
          ![H.source.index (l (t 0)), H'.source.index (r (t 0))]).hom zc)).val a)
    (cW : (morphismCech (p := p) (q := p) (j ≫ j) I Q).X 0)
    (hcW : ∀ t, (cechπ Q.opens (derivationsAlongPresheaf (p := p) (q := p) (j ≫ j) I) 0 t).hom cW =
      cw t) :
    ((chartRefinementCochainMap (compositeMorphismCover F F H').opens
        (derivationsAlongPresheaf (p := p) (q := p) (j ≫ j) I) Q.opens r
          (fun i => homOfLE (hr i))).f 1).hom w' -
      ((chartRefinementCochainMap (compositeMorphismCover F F H).opens
        (derivationsAlongPresheaf (p := p) (q := p) (j ≫ j) I) Q.opens l
          (fun i => homOfLE (hl i))).f 1).hom w =
      ((morphismCech (p := p) (q := p) (j ≫ j) I Q).d 0 1).hom cW := by
  let Bj := derivationsAlongPresheaf (p := p) (q := p) j I
  let B := derivationsAlongPresheaf (p := p) (q := p) (j ≫ j) I
  let NQ := morphismCech (p := p) (q := p) (j ≫ j) I Q
  let J := compositeMorphismCover F F H
  let J' := compositeMorphismCover F F H'
  let T (i : Q.cover.ι) := H.target (l i)
  let T' (i : Q.cover.ι) := H'.target (r i)
  let σ (i : Q.cover.ι) := H.source.index (l i)
  let σ' (i : Q.cover.ι) := H'.source.index (r i)
  have hQσ (i : Q.cover.ι) : Q.cover.U i ≤ F.cover.U (σ i) :=
    (hl i).1.trans (H.source.le_open (l i))
  have hQσ' (i : Q.cover.ι) : Q.cover.U i ≤ F.cover.U (σ' i) :=
    (hr i).1.trans (H'.source.le_open (r i))
  have hQt (i : Q.cover.ι) : L.U (Q.target i) ≤ K.U (F.target (T i)) := (hl i).2
  have hQt' (i : Q.cover.ι) : L.U (Q.target i) ≤ K.U (F.target (T' i)) := (hr i).2
  let lφ := chartRefinementCochainMap (compositeMorphismCover F F H).opens B Q.opens l
    (fun i => homOfLE (hl i))
  let rφ := chartRefinementCochainMap (compositeMorphismCover F F H').opens B Q.opens r
    (fun i => homOfLE (hr i))
  apply morphismCech_one_eq_of_locally_eq (p := p) (g := j ≫ j) I Q
  intro s P a x hx
  obtain ⟨U, M, hxU, hUa, hMa, hUP, hUM, hMT, hMT0, hMT1, hMσ, hMσ'⟩ :=
    refinedPair_affine_middle H H' Q l r hl hr s P x hx
  refine ⟨U, hUP, hxU, hUa, ?_⟩
  letI := sectionAlg p U
  letI := sectionAlg p M
  have hPQ (k : Fin 2) : P.source ≤ Q.cover.U (s k) :=
    P.le_source.trans (pairOpen_inter_le Q.opens s k).1
  have hPt (k : Fin 2) : P.target ≤ L.U (Q.target (s k)) :=
    P.le_target.trans (pairOpen_inter_le Q.opens s k).2
  let Qv : CompositeAffinePair j (inter F.opens (H.source.index ∘ (l ∘ s)))
      (inter F.opens (H.target ∘ (l ∘ s))) U P.target :=
    ⟨M, fun y hy => mem_pairOpen_inter_fst F.opens _ fun k => hQσ (s k) (hPQ k (hUP hy)),
      fun y hy => mem_pairOpen_inter_snd F.opens _ fun k => hMσ k hy,
      fun y hy => mem_pairOpen_inter_fst F.opens _ fun k => hMT0 k hy,
      fun y hy => mem_pairOpen_inter_snd F.opens _ fun k => hQt (s k) (hPt k hy),
      hUa, hMa, P.affine_target, hUM, hMT⟩
  let Qv' : CompositeAffinePair j (inter F.opens (H'.source.index ∘ (r ∘ s)))
      (inter F.opens (H'.target ∘ (r ∘ s))) U P.target :=
    ⟨M, fun y hy => mem_pairOpen_inter_fst F.opens _ fun k => hQσ' (s k) (hPQ k (hUP hy)),
      fun y hy => mem_pairOpen_inter_snd F.opens _ fun k => hMσ' k hy,
      fun y hy => mem_pairOpen_inter_fst F.opens _ fun k => hMT1 k hy,
      fun y hy => mem_pairOpen_inter_snd F.opens _ fun k => hQt' (s k) (hPt k hy),
      hUa, hMa, P.affine_target, hUM, hMT⟩
  let Qc (k : Fin 2) : CompositeAffinePair j (inter F.opens ![σ (s k), σ' (s k)])
      (inter F.opens ![T (s k), T' (s k)]) U P.target :=
    ⟨M, fun y hy => mem_pairOpen_inter_fst F.opens _
        (Fin.forall_fin_two.mpr ⟨hQσ _ (hPQ k (hUP hy)), hQσ' _ (hPQ k (hUP hy))⟩),
      fun y hy => mem_pairOpen_inter_snd F.opens _
        (Fin.forall_fin_two.mpr ⟨hMσ k hy, hMσ' k hy⟩),
      fun y hy => mem_pairOpen_inter_fst F.opens _
        (Fin.forall_fin_two.mpr ⟨hMT0 k hy, hMT1 k hy⟩),
      fun y hy => mem_pairOpen_inter_snd F.opens _
        (Fin.forall_fin_two.mpr ⟨hQt _ (hPt k hy), hQt' _ (hPt k hy)⟩),
      hUa, hMa, P.affine_target, hUM, hMT⟩
  have incR : inter Q.opens s ≤ inter J'.opens (r ∘ s) := pairOpen_le_inter J'.opens (r ∘ s)
    fun i => (pairOpen_inter_le Q.opens s i).trans (hr (s i))
  have incL : inter Q.opens s ≤ inter J.opens (l ∘ s) := pairOpen_le_inter J.opens (l ∘ s)
    fun i => (pairOpen_inter_le Q.opens s i).trans (hl (s i))
  let Pr : AffinePair (j ≫ j) (inter J'.opens (r ∘ s)) :=
    ⟨P.source, P.target, P.le_source.trans incR.1,
      P.le_target.trans incR.2, P.affine_source, P.affine_target, P.le_preimage⟩
  let Pl : AffinePair (j ≫ j) (inter J.opens (l ∘ s)) :=
    ⟨P.source, P.target, P.le_source.trans incL.1,
      P.le_target.trans incL.2, P.affine_source, P.affine_target, P.le_preimage⟩
  let Pk (k : Fin 2) : AffinePair (j ≫ j) (inter Q.opens fun _ : Fin 1 => s k) :=
    ⟨P.source, P.target, P.le_source.trans (leOfHom (interMap Q.opens s fun _ => k)).1,
      P.le_target.trans (leOfHom (interMap Q.opens s fun _ => k)).2,
      P.affine_source, P.affine_target, P.le_preimage⟩
  have hR : restrictIdealCoefficient p I hUP ((((cechπ Q.opens B 1 s).hom
      ((rφ.f 1).hom w')).val P).val a) =
      (compositionPrecompose hj I Qv' ((cechπ F.opens Bj 1 (H'.source.index ∘ (r ∘ s))).hom zc)).val a :=
    (congrArg (restrictIdealCoefficient p I hUP)
      (chartRefinement_cechπ_val I J'.opens Q.opens r hr s incR
        w' P a)).trans (hv' (r ∘ s) Pr U hUP Qv' a).2
  have hL : restrictIdealCoefficient p I hUP ((((cechπ Q.opens B 1 s).hom
      ((lφ.f 1).hom w)).val P).val a) =
      (compositionPrecompose hj I Qv ((cechπ F.opens Bj 1 (H.source.index ∘ (l ∘ s))).hom zc)).val a :=
    (congrArg (restrictIdealCoefficient p I hUP)
      (chartRefinement_cechπ_val I J.opens Q.opens l hl s incL
        w P a)).trans (hv (l ∘ s) Pl U hUP Qv a).2
  have hc (k : Fin 2) : (cechπ Q.opens B 0 (fun _ => s k)).hom cW = cw (fun _ => s k) :=
    hcW _
  have hd := cech_d_zero_π_apply Q.opens B s cW (hc 0) (hc 1)
  have hcv (k : Fin 2) : restrictIdealCoefficient p I hUP (((cw fun _ => s k).val (Pk k)).val a) =
      (compositionPrecompose hj I (Qc k)
        ((cechπ F.opens Bj 1 ![σ (s k), σ' (s k)]).hom zc)).val a :=
    hcvw (fun _ => s k) (Pk k) U hUP (Qc k) a
  have hsub1 : (((cechπ Q.opens B 1 s).hom ((rφ.f 1).hom w' -
        (lφ.f 1).hom w)).val P).val a =
      (((cechπ Q.opens B 1 s).hom ((rφ.f 1).hom w')).val P).val a -
        (((cechπ Q.opens B 1 s).hom ((lφ.f 1).hom w)).val P).val a := by
    rw [map_sub]
    rfl
  have hsub2 : (((cechπ Q.opens B 1 s).hom ((NQ.d 0 1).hom cW)).val P).val a =
      ((cw fun _ => s 1).val (Pk 1)).val a - ((cw fun _ => s 0).val (Pk 0)).val a :=
    (congrArg (fun z : B.obj (Opposite.op (inter Q.opens s)) => (z.val P).val a) hd).trans rfl
  refine (congrArg (restrictIdealCoefficient p I hUP) hsub1).trans ((map_sub _ _ _).trans ?_)
  refine (congrArg₂ (· - ·) hR hL).trans (Eq.trans ?_
    ((congrArg₂ (· - ·) (hcv 1) (hcv 0)).symm.trans ((map_sub _ _ _).symm.trans
      (congrArg (restrictIdealCoefficient p I hUP) hsub2.symm))))
  exact compositionPrecompose_mixed_step hj I F zc hzc hUa hMa P.affine_target hUM hMT
    (H.source.index ∘ (l ∘ s)) (H'.source.index ∘ (r ∘ s))
    Qv.le_source Qv'.le_source (Qc 0).le_source (Qc 1).le_source
    Qv.le_firstTarget Qv'.le_firstTarget (Qc 0).le_firstTarget (Qc 1).le_firstTarget
    Qv.le_secondSource Qv'.le_secondSource (Qc 0).le_secondSource (Qc 1).le_secondSource
    Qv.le_target Qv'.le_target (Qc 0).le_target (Qc 1).le_target a

set_option maxHeartbeats 400000 in
/-- Each composition summand has the same class under two paired chart assignments on a
common source refinement, over an arbitrary base ring and coefficient ideal.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). The mixed-pair
coboundary uses the refinement homotopy in the opening paragraph of Stacks Project (2026),
§20.15, and the Čech differential in §20.9, Eq. (20.9.0.1), checked against source. -/
theorem compositionSummands_eq_on_common_refinement_aux :
    CompositionSummandsAgreeOnRefinement.{u} := by
  intro S _ X p j hj I K F H H' J J' C N N' B L Q l r hl hr z v w v' w' hv hv' left right
  let Bj := derivationsAlongPresheaf (p := p) (q := p) j I
  let T (i : Q.cover.ι) := H.target (l i)
  let T' (i : Q.cover.ι) := H'.target (r i)
  let σ (i : Q.cover.ι) := H.source.index (l i)
  let σ' (i : Q.cover.ι) := H'.source.index (r i)
  let zc := (C.iCycles 1).hom z
  have hzc : (C.d 1 2).hom zc = 0 := ConcreteCategory.congr_hom (C.iCycles_d 1 2) z
  have hQt (i : Q.cover.ι) : L.U (Q.target i) ≤ K.U (F.target (T i)) := (hl i).2
  have hQt' (i : Q.cover.ι) : L.U (Q.target i) ≤ K.U (F.target (T' i)) := (hr i).2
  -- The mixed-pair corrections on every member of the common refinement.
  have hnb (t : Fin 1 → Q.cover.ι) := refinedMixedPair_nbhd H H' Q l r hl hr t
  have hnC (t : Fin 1 → Q.cover.ι) :
      (inter Q.opens t).2 ≤ (inter F.opens ![T (t 0), T' (t 0)]).2 := fun y hy =>
    mem_pairOpen_inter_snd F.opens _ (Fin.forall_fin_two.mpr
      ⟨hQt _ ((pairOpen_inter_le Q.opens t 0).2 hy), hQt' _ ((pairOpen_inter_le Q.opens t 0).2 hy)⟩)
  have hglue (t : Fin 1 → Q.cover.ι) := compositionDerivations_glue_of_nbhd hj I
    (inter Q.opens t) (inter F.opens ![σ (t 0), σ' (t 0)]) (inter F.opens ![T (t 0), T' (t 0)])
    (hnb t) (hnC t) ((cechπ F.opens Bj 1 ![σ (t 0), σ' (t 0)]).hom zc)
    ((cechπ F.opens Bj 1 ![T (t 0), T' (t 0)]).hom zc)
  choose cv cw hcvw using hglue
  have e₁ := exists_cechZero_of_components I Q cv
  have e₂ := exists_cechZero_of_components I Q cw
  let cV := e₁.choose
  have hcV := e₁.choose_spec
  let cW := e₂.choose
  have hcW := e₂.choose_spec
  let lφ := chartRefinementCochainMap J.opens B Q.opens l (fun i => homOfLE (hl i))
  let rφ := chartRefinementCochainMap J'.opens B Q.opens r (fun i => homOfLE (hr i))
  have h₁ := refinedPullbackSummand_eq_step hj I H H' Q l r hl hr zc hzc ((N.iCycles 1).hom v)
    ((N.iCycles 1).hom w) ((N'.iCycles 1).hom v') ((N'.iCycles 1).hom w') hv hv' cv
    (fun t P U hU R a => (hcvw t P U hU R a).1) cV hcV
  have h₂ := refinedPrecomposeSummand_eq_step hj I H H' Q l r hl hr zc hzc ((N.iCycles 1).hom v)
    ((N.iCycles 1).hom w) ((N'.iCycles 1).hom v') ((N'.iCycles 1).hom w') hv hv' cw
    (fun t P U hU R a => (hcvw t P U hU R a).2) cW hcW
  have k₁ := homologyMap_eq_of_sub_d lφ rφ v v' cV h₁
  have k₂ := homologyMap_eq_of_sub_d lφ rφ w w' cW h₂
  exact ⟨k₁, k₂⟩

end Refinement

#print axioms compositionSummands_eq_on_common_refinement_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
