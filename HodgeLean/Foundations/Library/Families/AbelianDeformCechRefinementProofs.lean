module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomology
import all HodgeLean.Foundations.Library.Families.AbelianDeformCohomologySuppliersProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCupProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyRefinement
import HodgeLean.Foundations.Library.Families.AbelianDeformGluing
import HodgeLean.Foundations.Library.Families.AbelianDeformMorphism
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Hom_isAffineOpen_preimage_and_isPushout_of_isPullback
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_isClosedImmersion_and_surjective_and_isProper_of_isPullback_of_surjective
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Monoidal.CommGrp_
import Mathlib.RingTheory.Kaehler.TensorProduct
meta import Batteries.Tactic.OpenPrivate

/-! # Degree-two structure-sheaf Čech refinement -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformCechRefinementProofs

open AbelianDeformGluing AbelianDeformMorphism

universe u v

open Opposite AbelianDeformCohomology
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf interMap)

local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

section AffineRefinement

open Stacks.CategoryTheory.CechComplex (inter_eq_single)

open private sectionOfScalar sectionOfScalar_one cycle_d toCycles_val toCycles_class
  from HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCupProofs
open private structureCech_affine_exactAt
  from HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyRefinement

local notation "SC[" X "; " U "]" => Functor.obj (cechComplexFunctor U) (structureSections X)

private def affineCoverInf {V : Scheme.{u}} [V.IsSeparated]
    (L : V.OrderedAffineCover) {W : V.Opens} (hW : IsAffineOpen W) :
    V.OrderedAffineCoverOf W where
  «ι» := L.ι
  instFintype := L.instFintype
  instLinearOrder := L.instLinearOrder
  U := fun a => W ⊓ L.U a
  isAffineOpen := fun a => hW.inf (L.isAffineOpen a)
  le := fun _ => inf_le_left
  iSup_eq := by rw [← inf_iSup_eq, L.iSup_eq_top, inf_top_eq]

private theorem affineCoverInf_inter {V : Scheme.{u}} [V.IsSeparated]
    (L : V.OrderedAffineCover) {W : V.Opens} (hW : IsAffineOpen W)
    {n : ℕ} (s : Fin (n + 1) → L.ι) :
    inter (affineCoverInf L hW).U s = W ⊓ inter L.U s := by
  change inter (fun a : L.ι => W ⊓ L.U a) s = W ⊓ inter L.U s
  rw [inter_eq_iInf, inter_eq_iInf]
  apply le_antisymm
  · apply le_inf
    · exact (iInf_le (fun i => W ⊓ L.U (s i)) 0).trans inf_le_left
    · exact le_iInf fun i => (iInf_le (fun j => W ⊓ L.U (s j)) i).trans inf_le_right
  · exact le_iInf fun i => inf_le_inf_left W (iInf_le (fun j => L.U (s j)) i)

private abbrev structureRestrict {V : Scheme.{u}} {U W : V.Opens} (h : U ≤ W) :
    Γ(V, W) →+* Γ(V, U) :=
  (V.presheaf.map (homOfLE h).op).hom

private theorem structureRestrict_trans {V : Scheme.{u}} {U W Z : V.Opens}
    (h : U ≤ W) (g : W ≤ Z) (x : Γ(V, Z)) :
    structureRestrict h (structureRestrict g x) = structureRestrict (h.trans g) x := by
  change ((V.presheaf.map (homOfLE g).op ≫ V.presheaf.map (homOfLE h).op).hom x) =
    (V.presheaf.map (homOfLE (h.trans g)).op).hom x
  rw [← Functor.map_comp]
  rfl

private theorem structureSections_glueInf {V : Scheme.{u}}
    (L : V.OrderedAffineCover) (W : V.Opens) (s : ∀ a : L.ι, Γ(V, W ⊓ L.U a))
    (hs : TopCat.Presheaf.IsCompatible V.presheaf (fun a => W ⊓ L.U a) s) :
    ∃! x : Γ(V, W), ∀ a, structureRestrict (inf_le_left : W ⊓ L.U a ≤ W) x = s a := by
  let Q (a : L.ι) := W ⊓ L.U a
  have cover : (⨆ a, Q a) = W := by
    change (⨆ a, W ⊓ L.U a) = W
    rw [← inf_iSup_eq, L.iSup_eq_top, inf_top_eq]
  exact V.sheaf.existsUnique_gluing' Q W (fun _ => homOfLE inf_le_left) cover.ge s hs

private theorem structureCochain_ext
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    {J : Type u} (U : J → X.left.Opens) {n : ℕ} {x y : SC[X; U].X n}
    (h : ∀ s : Fin (n + 1) → J,
      (cechπ U (structureSections X) n s).hom x = (cechπ U (structureSections X) n s).hom y) :
    x = y := by
  let P := structureSections X
  let scalar (z : SC[X; U].X n) : ModuleCat.of k k ⟶ SC[X; U].X n :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k (↑(SC[X; U].X n)) z)
  have hscalar : scalar x = scalar y := by
    apply Stacks.CategoryTheory.CechComplex.hom_ext U P (n := n)
    intro s
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (cechπ U P n s).hom (r • x) = (cechπ U P n s).hom (r • y)
    rw [map_smul, map_smul, h s]
  have hone (z : SC[X; U].X n) : (scalar z).hom 1 = z := one_smul k z
  exact (hone x).symm.trans
    ((congrArg (fun f : ModuleCat.of k k ⟶ SC[X; U].X n => f.hom 1) hscalar).trans (hone y))

private noncomputable def structureCochainOfSections
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    {J : Type u} (U : J → X.left.Opens) {n : ℕ}
    (s : ∀ a : Fin (n + 1) → J, Γ(X.left, inter U a)) : SC[X; U].X n :=
  (Stacks.CategoryTheory.CechComplex.lift U (structureSections X)
    (fun a => sectionOfScalar (X := X) (s a))).hom 1

private theorem structureCochainOfSections_apply
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    {J : Type u} (U : J → X.left.Opens) {n : ℕ}
    (s : ∀ a : Fin (n + 1) → J, Γ(X.left, inter U a)) (a : Fin (n + 1) → J) :
    (cechπ U (structureSections X) n a).hom (structureCochainOfSections X U s) = s a := by
  let P := structureSections X
  have h := congrArg (fun f : ModuleCat.of k k ⟶ P.obj (op (inter U a)) => f.hom 1)
    (Stacks.CategoryTheory.CechComplex.lift_comp_π U P
      (fun t => sectionOfScalar (X := X) (s t)) a)
  exact h.trans (sectionOfScalar_one (X := X) (s a))

private theorem structureCech_d_apply
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    {J : Type u} (U : J → X.left.Opens) (n : ℕ) (z : SC[X; U].X n) (s : Fin (n + 2) → J) :
    (cechπ U (structureSections X) (n + 1) s).hom ((SC[X; U].d n (n + 1)).hom z) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        structureRestrict (interMap U s i.succAbove).le
          ((cechπ U (structureSections X) n (s ∘ i.succAbove)).hom z) := by
  let P := structureSections X
  have h := congrArg (fun f : SC[X; U].X n ⟶ P.obj (op (inter U s)) => f.hom z)
    (Stacks.CategoryTheory.CechComplex.d_comp_π U P n s)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply] at h
  exact h

private theorem structureCech_d_restrict
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    {J : Type u} (U : J → X.left.Opens) (n : ℕ) (z : SC[X; U].X n) (s : Fin (n + 2) → J)
    {W : X.left.Opens} (h : W ≤ inter U s) :
    structureRestrict h ((cechπ U (structureSections X) (n + 1) s).hom
      ((SC[X; U].d n (n + 1)).hom z)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        structureRestrict (h.trans (interMap U s i.succAbove).le)
          ((cechπ U (structureSections X) n (s ∘ i.succAbove)).hom z) := by
  rw [structureCech_d_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  let x : Γ(X.left, inter U (s ∘ i.succAbove)) :=
    (cechπ U (structureSections X) n (s ∘ i.succAbove)).hom z
  exact congrArg (fun y : Γ(X.left, W) => (-1 : ℤ) ^ (i : ℕ) • y)
    (structureRestrict_trans h (interMap U s i.succAbove).le x)

private theorem affineCech_degreeOne_primitive
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
    {W : X.left.Opens} (Q : X.left.OrderedAffineCoverOf W) (hW : IsAffineOpen W)
    (z : SC[X; Q.U].X 1) (hz : (SC[X; Q.U].d 1 2).hom z = 0) :
    ∃ b : SC[X; Q.U].X 0, (SC[X; Q.U].d 0 1).hom b = z := by
  let C := SC[X; Q.U]
  have h := structureCech_affine_exactAt X Q hW 0
  change C.ExactAt 1 at h
  have hprev : (ComplexShape.up ℕ).prev 1 = 0 :=
    (ComplexShape.up ℕ).prev_eq' (by rfl)
  have hnext : (ComplexShape.up ℕ).next 1 = 2 :=
    (ComplexShape.up ℕ).next_eq' (by rfl)
  rw [C.exactAt_iff' 0 1 2 hprev hnext, ShortComplex.moduleCat_exact_iff] at h
  exact h z hz

private theorem affineCech_degreeOne_sections_primitive
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
    {W : X.left.Opens} (Q : X.left.OrderedAffineCoverOf W) (hW : IsAffineOpen W)
    (z : ∀ s : Fin 2 → Q.ι, Γ(X.left, inter Q.U s))
    (hz : ∀ s : Fin 3 → Q.ι, (∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
      structureRestrict (interMap Q.U s i.succAbove).le (z (s ∘ i.succAbove))) = 0) :
    ∃ b : ∀ s : Fin 1 → Q.ι, Γ(X.left, inter Q.U s),
      ∀ s : Fin 2 → Q.ι, (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
        structureRestrict (interMap Q.U s i.succAbove).le (b (s ∘ i.succAbove))) = z s := by
  let x := structureCochainOfSections X Q.U z
  have hx : (SC[X; Q.U].d 1 2).hom x = 0 := by
    refine structureCochain_ext X Q.U fun s => ?_
    rw [structureCech_d_apply, map_zero]
    change (∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
      structureRestrict (interMap Q.U s i.succAbove).le
        ((cechπ Q.U (structureSections X) 1 (s ∘ i.succAbove)).hom x)) =
      (0 : Γ(X.left, inter Q.U s))
    simpa only [x, structureCochainOfSections_apply] using hz s
  obtain ⟨b, hb⟩ := affineCech_degreeOne_primitive X Q hW x hx
  refine ⟨fun s => (cechπ Q.U (structureSections X) 0 s).hom b, fun s => ?_⟩
  have he := congrArg (fun y : SC[X; Q.U].X 1 => (cechπ Q.U (structureSections X) 1 s).hom y) hb
  rw [structureCech_d_apply] at he
  exact he.trans (structureCochainOfSections_apply X Q.U z s)

private theorem structureInter_le {V : Scheme.{u}} {J : Type u}
    (U : J → V.Opens) {n : ℕ} (s : Fin n → J) (i : Fin n) :
    inter U s ≤ U (s i) := by
  rw [inter_eq_iInf]
  exact iInf_le _ i

private theorem le_structureInter_four {V : Scheme.{u}} {J : Type u}
    (U : J → V.Opens) {W : V.Opens} {a b c d : J}
    (ha : W ≤ U a) (hb : W ≤ U b) (hc : W ≤ U c) (hd : W ≤ U d) :
    W ≤ inter U ![a, b, c, d] := by
  rw [inter_eq_iInf]
  refine le_iInf fun i => ?_
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private theorem le_structureInter_three {V : Scheme.{u}} {J : Type u}
    (U : J → V.Opens) {W : V.Opens} {a b c : J}
    (ha : W ≤ U a) (hb : W ≤ U b) (hc : W ≤ U c) : W ≤ inter U ![a, b, c] := by
  rw [inter_eq_iInf]
  refine le_iInf fun i => ?_
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

private noncomputable def structureCechValue
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    {J : Type u} (U : J → X.left.Opens) {n : ℕ} (z : SC[X; U].X n) (s : Fin (n + 1) → J)
    {W : X.left.Opens} (h : W ≤ inter U s) : Γ(X.left, W) :=
  structureRestrict h ((cechπ U (structureSections X) n s).hom z)

private theorem structureCechValue_congr
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    {J : Type u} (U : J → X.left.Opens) {n : ℕ} (z : SC[X; U].X n)
    {s t : Fin (n + 1) → J} (e : s = t)
    {W : X.left.Opens} (hs : W ≤ inter U s) (ht : W ≤ inter U t) :
    structureCechValue X U z s hs = structureCechValue X U z t ht := by
  subst t
  rfl

private theorem structureCechValue_restrict
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    {J : Type u} (U : J → X.left.Opens) {n : ℕ} (z : SC[X; U].X n) (s : Fin (n + 1) → J)
    {W Z : X.left.Opens} (h : W ≤ Z) (g : Z ≤ inter U s) :
    structureRestrict h (structureCechValue X U z s g) =
      structureCechValue X U z s (h.trans g) :=
  structureRestrict_trans h g ((cechπ U (structureSections X) n s).hom z)

private theorem structureCech_d_two_on_four
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    {J : Type u} (U : J → X.left.Opens) (z : SC[X; U].X 2)
    {W : X.left.Opens} {a b c d : J}
    (ha : W ≤ U a) (hb : W ≤ U b) (hc : W ≤ U c) (hd : W ≤ U d) :
    structureCechValue X U ((SC[X; U].d 2 3).hom z) ![a, b, c, d]
        (le_structureInter_four U ha hb hc hd) =
      structureCechValue X U z ![b, c, d] (le_structureInter_three U hb hc hd) -
      structureCechValue X U z ![a, c, d] (le_structureInter_three U ha hc hd) +
      structureCechValue X U z ![a, b, d] (le_structureInter_three U ha hb hd) -
      structureCechValue X U z ![a, b, c] (le_structureInter_three U ha hb hc) := by
  let s : Fin 4 → J := ![a, b, c, d]
  let h : W ≤ inter U s := le_structureInter_four U ha hb hc hd
  let face (i : Fin 4) := structureCechValue X U z (s ∘ i.succAbove)
    (h.trans (interMap U s i.succAbove).le)
  have e := structureCech_d_restrict X U 2 z s h
  change structureCechValue X U ((SC[X; U].d 2 3).hom z) s h =
    ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • face i at e
  have e₀ : face 0 =
      structureCechValue X U z ![b, c, d] (le_structureInter_three U hb hc hd) :=
    structureCechValue_congr X U z (by funext i; fin_cases i <;> rfl) _ _
  have e₁ : face 1 =
      structureCechValue X U z ![a, c, d] (le_structureInter_three U ha hc hd) :=
    structureCechValue_congr X U z (by funext i; fin_cases i <;> rfl) _ _
  have e₂ : face 2 =
      structureCechValue X U z ![a, b, d] (le_structureInter_three U ha hb hd) :=
    structureCechValue_congr X U z (by funext i; fin_cases i <;> rfl) _ _
  have e₃ : face 3 =
      structureCechValue X U z ![a, b, c] (le_structureInter_three U ha hb hc) :=
    structureCechValue_congr X U z (by funext i; fin_cases i <;> rfl) _ _
  rw [Fin.sum_univ_four, e₀, e₁, e₂, e₃] at e
  norm_num at e
  simpa only [sub_eq_add_neg] using e

private theorem structureCechValue_zero
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    {J : Type u} (U : J → X.left.Opens) {n : ℕ} (s : Fin (n + 1) → J)
    {W : X.left.Opens} (h : W ≤ inter U s) : structureCechValue X U (0 : SC[X; U].X n) s h = 0 := by
  unfold structureCechValue
  rw [map_zero]
  exact map_zero (structureRestrict h)

private theorem structureCech_sum_three {M : Type*} [AddCommGroup M] (f : Fin 3 → M) :
    (∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • f i) = f 0 - f 1 + f 2 := by
  rw [Fin.sum_univ_three]
  change (1 : ℤ) • f 0 + (-1 : ℤ) • f 1 + (1 : ℤ) • f 2 = f 0 - f 1 + f 2
  rw [one_zsmul, neg_one_zsmul, one_zsmul, sub_eq_add_neg]

private theorem structureInter_le_of_chart {V : Scheme.{u}} {J I : Type u}
    (U : I → V.Opens) (L : J → V.Opens) (r : J → I) (hr : ∀ a, L a ≤ U (r a))
    {n : ℕ} (s : Fin n → J) : inter L s ≤ inter U (r ∘ s) := by
  rw [inter_eq_iInf U (r ∘ s)]
  exact le_iInf fun j => (structureInter_le L s j).trans (hr (s j))

private theorem affineCoverInf_le_left {V : Scheme.{u}} [V.IsSeparated]
    (L : V.OrderedAffineCover) {W : V.Opens} (hW : IsAffineOpen W)
    {n : ℕ} (s : Fin (n + 1) → L.ι) : inter (affineCoverInf L hW).U s ≤ W := by
  rw [affineCoverInf_inter]
  exact inf_le_left

private theorem affineCoverInf_le_cover {V : Scheme.{u}} [V.IsSeparated]
    (L : V.OrderedAffineCover) {W : V.Opens} (hW : IsAffineOpen W)
    {n : ℕ} (s : Fin (n + 1) → L.ι) : inter (affineCoverInf L hW).U s ≤ inter L.U s := by
  rw [affineCoverInf_inter]
  exact inf_le_right

private noncomputable def mixedRefinementCocycle
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [X.left.IsSeparated]
    (K L : X.left.OrderedAffineCover) (r : L.ι → K.ι) (hr : ∀ a, L.U a ≤ K.U (r a))
    (z : SC[X; K.U].X 2) (w : SC[X; L.U].X 1) (i : K.ι) (s : Fin 2 → L.ι) :
    Γ(X.left, inter (affineCoverInf L (K.isAffineOpen i)).U s) :=
  let h := affineCoverInf_le_cover L (K.isAffineOpen i) s
  structureCechValue X K.U z ![i, r (s 0), r (s 1)] (le_structureInter_three K.U
    (affineCoverInf_le_left L (K.isAffineOpen i) s)
    (h.trans ((structureInter_le L.U s 0).trans (hr (s 0))))
    (h.trans ((structureInter_le L.U s 1).trans (hr (s 1))))) -
    structureCechValue X L.U w s h

private theorem mixedRefinementCocycle_has_primitive
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
    [X.left.IsSeparated]
    (K L : X.left.OrderedAffineCover) (r : L.ι → K.ι) (hr : ∀ a, L.U a ≤ K.U (r a))
    (z : SC[X; K.U].X 2) (hz : (SC[X; K.U].d 2 3).hom z = 0) (w : SC[X; L.U].X 1)
    (hw : ∀ (s : Fin 3 → L.ι) {Z : X.left.Opens} (h : Z ≤ inter L.U s),
      structureCechValue X L.U ((SC[X; L.U].d 1 2).hom w) s h =
        structureCechValue X K.U z (r ∘ s) (h.trans (structureInter_le_of_chart K.U L.U r hr s)))
    (i : K.ι) :
    let Q := affineCoverInf L (K.isAffineOpen i)
    ∃ b : ∀ s : Fin 1 → Q.ι, Γ(X.left, inter Q.U s),
      ∀ s : Fin 2 → Q.ι, (∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) •
        structureRestrict (interMap Q.U s j.succAbove).le (b (s ∘ j.succAbove))) =
        mixedRefinementCocycle X K L r hr z w i s := by
  let Q := affineCoverInf L (K.isAffineOpen i)
  refine affineCech_degreeOne_sections_primitive X Q (K.isAffineOpen i)
    (mixedRefinementCocycle X K L r hr z w i) fun s => ?_
  let Z := inter Q.U s
  let h := affineCoverInf_le_cover L (K.isAffineOpen i) s
  let hi := affineCoverInf_le_left L (K.isAffineOpen i) s
  let hr' (j : Fin 3) := h.trans ((structureInter_le L.U s j).trans (hr (s j)))
  let B (j : Fin 3) : Γ(X.left, Z) :=
    structureCechValue X K.U z ![i, r (s (j.succAbove 0)), r (s (j.succAbove 1))]
      (le_structureInter_three K.U hi (hr' (j.succAbove 0)) (hr' (j.succAbove 1)))
  let v (j : Fin 3) : Γ(X.left, Z) := structureCechValue X L.U w (s ∘ j.succAbove)
    (h.trans (interMap L.U s j.succAbove).le)
  let c := structureCechValue X K.U z ![r (s 0), r (s 1), r (s 2)]
    (le_structureInter_three K.U (hr' 0) (hr' 1) (hr' 2))
  have eval (j : Fin 3) :
      structureRestrict (interMap Q.U s j.succAbove).le
        (mixedRefinementCocycle X K L r hr z w i (s ∘ j.succAbove)) = B j - v j := by
    unfold mixedRefinementCocycle
    rw [map_sub, structureCechValue_restrict, structureCechValue_restrict]
    rfl
  have hB := structureCech_d_two_on_four X K.U z hi (hr' 0) (hr' 1) (hr' 2)
  rw [hz, structureCechValue_zero] at hB
  change (0 : Γ(X.left, Z)) = c - B 0 + B 1 - B 2 at hB
  have hv := (structureCech_d_restrict X L.U 1 w s h).symm.trans (hw s h)
  change (∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • v j) =
    structureCechValue X K.U z (r ∘ s) (h.trans (structureInter_le_of_chart K.U L.U r hr s)) at hv
  have hc : structureCechValue X K.U z (r ∘ s)
      (h.trans (structureInter_le_of_chart K.U L.U r hr s)) = c :=
    structureCechValue_congr X K.U z (by funext j; fin_cases j <;> rfl) _ _
  rw [structureCech_sum_three, hc] at hv
  have hB' : B 0 - B 1 + B 2 = c := by
    calc
      _ = c - (c - B 0 + B 1 - B 2) := by abel
      _ = c := by rw [← hB, sub_zero]
  rw [structureCech_sum_three]
  let face (j : Fin 3) : Γ(X.left, Z) :=
    structureRestrict (interMap Q.U s j.succAbove).le
      (mixedRefinementCocycle X K L r hr z w i (s ∘ j.succAbove))
  change face 0 - face 1 + face 2 = 0
  calc
    _ = (B 0 - v 0) - (B 1 - v 1) + (B 2 - v 2) :=
      congrArg₂ (fun x y : Γ(X.left, Z) => x + y)
        (congrArg₂ (fun x y : Γ(X.left, Z) => x - y) (eval 0) (eval 1)) (eval 2)
    _ = (B 0 - B 1 + B 2) - (v 0 - v 1 + v 2) := by abel
    _ = 0 := by rw [hB', hv, sub_self]

private theorem le_structureInter_two {V : Scheme.{u}} {J : Type u}
    (U : J → V.Opens) {W : V.Opens} {a b : J}
    (ha : W ≤ U a) (hb : W ≤ U b) : W ≤ inter U ![a, b] := by
  rw [inter_eq_iInf]
  refine le_iInf fun i => ?_
  fin_cases i
  · exact ha
  · exact hb

private theorem mixedRefinementPrimitive_on_intersections
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
    [X.left.IsSeparated]
    (K L : X.left.OrderedAffineCover) (r : L.ι → K.ι) (hr : ∀ a, L.U a ≤ K.U (r a))
    (z : SC[X; K.U].X 2) (hz : (SC[X; K.U].d 2 3).hom z = 0) (w : SC[X; L.U].X 1)
    (hw : ∀ (s : Fin 3 → L.ι) {Z : X.left.Opens} (h : Z ≤ inter L.U s),
      structureCechValue X L.U ((SC[X; L.U].d 1 2).hom w) s h =
        structureCechValue X K.U z (r ∘ s) (h.trans (structureInter_le_of_chart K.U L.U r hr s)))
    (i : K.ι) :
    ∃ b : ∀ a : L.ι, Γ(X.left, K.U i ⊓ L.U a),
      ∀ (a c : L.ι) {Z : X.left.Opens} (hi : Z ≤ K.U i) (ha : Z ≤ L.U a) (hc : Z ≤ L.U c),
        structureRestrict (le_inf hi hc) (b c) - structureRestrict (le_inf hi ha) (b a) =
          structureCechValue X K.U z ![i, r a, r c]
            (le_structureInter_three K.U hi (ha.trans (hr a)) (hc.trans (hr c))) -
          structureCechValue X L.U w ![a, c] (le_structureInter_two L.U ha hc) := by
  let Q := affineCoverInf L (K.isAffineOpen i)
  obtain ⟨β, hβ⟩ := mixedRefinementCocycle_has_primitive X K L r hr z hz w hw i
  let b (a : L.ι) : Γ(X.left, K.U i ⊓ L.U a) :=
    structureRestrict (inter_eq_single Q.U ![a]).symm.le (β ![a])
  refine ⟨b, fun a c Z hi ha hc => ?_⟩
  let s : Fin 2 → L.ι := ![a, c]
  let h : Z ≤ inter Q.U s := le_structureInter_two Q.U (le_inf hi ha) (le_inf hi hc)
  let face (j : Fin 2) : Γ(X.left, Z) :=
    structureRestrict (h.trans (interMap Q.U s j.succAbove).le) (β (s ∘ j.succAbove))
  have e := congrArg (fun x : Γ(X.left, inter Q.U s) => structureRestrict h x) (hβ s)
  rw [map_sum] at e
  simp only [map_zsmul, structureRestrict_trans] at e
  change (∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) • face j) =
    structureRestrict h (mixedRefinementCocycle X K L r hr z w i s) at e
  rw [Fin.sum_univ_two] at e
  change (1 : ℤ) • face 0 + (-1 : ℤ) • face 1 = _ at e
  rw [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg] at e
  have ev (t : Fin 1 → L.ι) (v : L.ι) (ht : Z ≤ inter Q.U t)
      (hv : Z ≤ K.U i ⊓ L.U v) (hₜ : t = ![v]) :
      structureRestrict ht (β t) = structureRestrict hv (b v) := by
    subst t
    exact (structureRestrict_trans hv (inter_eq_single Q.U ![v]).symm.le (β ![v])).symm
  have face₀ : face 0 = structureRestrict (le_inf hi hc) (b c) := by
    exact ev (s ∘ (0 : Fin 2).succAbove) c _ _ (by funext j; fin_cases j; rfl)
  have face₁ : face 1 = structureRestrict (le_inf hi ha) (b a) := by
    exact ev (s ∘ (1 : Fin 2).succAbove) a _ _ (by funext j; fin_cases j; rfl)
  calc
    _ = face 0 - face 1 :=
      congrArg₂ (fun x y : Γ(X.left, Z) => x - y) face₀.symm face₁.symm
    _ = _ := e.trans (by
      unfold mixedRefinementCocycle
      rw [map_sub, structureCechValue_restrict, structureCechValue_restrict]
      rfl)

private noncomputable def mixedRefinementPairSection
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    (K L : X.left.OrderedAffineCover) (r : L.ι → K.ι) (hr : ∀ a, L.U a ≤ K.U (r a))
    (z : SC[X; K.U].X 2) (b : ∀ (i : K.ι) (a : L.ι), Γ(X.left, K.U i ⊓ L.U a))
    (s : Fin 2 → K.ι) (a : L.ι) {Z : X.left.Opens} (hs : Z ≤ inter K.U s) (ha : Z ≤ L.U a) :
    Γ(X.left, Z) :=
  let hi := hs.trans (structureInter_le K.U s 0)
  let hj := hs.trans (structureInter_le K.U s 1)
  structureCechValue X K.U z ![s 0, s 1, r a] (le_structureInter_three K.U hi hj (ha.trans (hr a))) +
    structureRestrict (le_inf hj ha) (b (s 1) a) - structureRestrict (le_inf hi ha) (b (s 0) a)

private theorem mixedRefinementPairSection_restrict
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    (K L : X.left.OrderedAffineCover) (r : L.ι → K.ι) (hr : ∀ a, L.U a ≤ K.U (r a))
    (z : SC[X; K.U].X 2) (b : ∀ (i : K.ι) (a : L.ι), Γ(X.left, K.U i ⊓ L.U a))
    (s : Fin 2 → K.ι) (a : L.ι) {W Z : X.left.Opens} (h : W ≤ Z)
    (hs : Z ≤ inter K.U s) (ha : Z ≤ L.U a) :
    structureRestrict h (mixedRefinementPairSection X K L r hr z b s a hs ha) =
      mixedRefinementPairSection X K L r hr z b s a (h.trans hs) (h.trans ha) := by
  simp only [mixedRefinementPairSection, map_sub, map_add, structureCechValue_restrict,
    structureRestrict_trans]

private theorem mixedRefinementPairs_glue
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
    [X.left.IsSeparated]
    (K L : X.left.OrderedAffineCover) (r : L.ι → K.ι) (hr : ∀ a, L.U a ≤ K.U (r a))
    (z : SC[X; K.U].X 2) (hz : (SC[X; K.U].d 2 3).hom z = 0) (w : SC[X; L.U].X 1)
    (hw : ∀ (s : Fin 3 → L.ι) {Z : X.left.Opens} (h : Z ≤ inter L.U s),
      structureCechValue X L.U ((SC[X; L.U].d 1 2).hom w) s h =
        structureCechValue X K.U z (r ∘ s)
          (h.trans (structureInter_le_of_chart K.U L.U r hr s))) :
    ∃ (b : ∀ (i : K.ι) (a : L.ι), Γ(X.left, K.U i ⊓ L.U a))
      (g : ∀ s : Fin 2 → K.ι, Γ(X.left, inter K.U s)), ∀ (s : Fin 2 → K.ι) (a : L.ι),
        structureRestrict (inf_le_left : inter K.U s ⊓ L.U a ≤ inter K.U s) (g s) =
          mixedRefinementPairSection X K L r hr z b s a inf_le_left inf_le_right := by
  choose b hb using mixedRefinementPrimitive_on_intersections X K L r hr z hz w hw
  have compatible (s : Fin 2 → K.ι) :
      TopCat.Presheaf.IsCompatible X.left.presheaf (fun a => inter K.U s ⊓ L.U a)
        (fun a => mixedRefinementPairSection X K L r hr z b s a inf_le_left inf_le_right) := by
    intro a c
    let W (d : L.ι) := inter K.U s ⊓ L.U d
    let Z := W a ⊓ W c
    let hs : Z ≤ inter K.U s := inf_le_left.trans inf_le_left
    let ha : Z ≤ L.U a := inf_le_left.trans inf_le_right
    let hc : Z ≤ L.U c := inf_le_right.trans inf_le_right
    let hi := hs.trans (structureInter_le K.U s 0)
    let hj := hs.trans (structureInter_le K.U s 1)
    let A (d : L.ι) (hd : Z ≤ L.U d) : Γ(X.left, Z) :=
      structureCechValue X K.U z ![s 0, s 1, r d]
        (le_structureInter_three K.U hi hj (hd.trans (hr d)))
    let B (i : K.ι) (hi' : Z ≤ K.U i) : Γ(X.left, Z) :=
      structureCechValue X K.U z ![i, r a, r c]
        (le_structureInter_three K.U hi' (ha.trans (hr a)) (hc.trans (hr c)))
    let bi (d : L.ι) (hd : Z ≤ L.U d) := structureRestrict (le_inf hi hd) (b (s 0) d)
    let bj (d : L.ι) (hd : Z ≤ L.U d) := structureRestrict (le_inf hj hd) (b (s 1) d)
    let v := structureCechValue X L.U w ![a, c] (le_structureInter_two L.U ha hc)
    have hB := structureCech_d_two_on_four X K.U z hi hj (ha.trans (hr a)) (hc.trans (hr c))
    rw [hz, structureCechValue_zero] at hB
    change (0 : Γ(X.left, Z)) = B (s 1) hj - B (s 0) hi + A c hc - A a ha at hB
    have hI : bi c hc - bi a ha = B (s 0) hi - v := hb (s 0) a c hi ha hc
    have hJ : bj c hc - bj a ha = B (s 1) hj - v := hb (s 1) a c hj ha hc
    have e : A a ha + bj a ha - bi a ha = A c hc + bj c hc - bi c hc := by
      apply sub_eq_zero.mp
      calc
        _ = -(B (s 1) hj - B (s 0) hi + A c hc - A a ha) +
            ((bi c hc - bi a ha) - (B (s 0) hi - v)) -
            ((bj c hc - bj a ha) - (B (s 1) hj - v)) := by abel
        _ = 0 := by simp only [← hB, hI, hJ, sub_self, neg_zero, zero_add]
    exact (mixedRefinementPairSection_restrict X K L r hr z b s a
      (inf_le_left : Z ≤ W a) inf_le_left inf_le_right).trans
      (e.trans (mixedRefinementPairSection_restrict X K L r hr z b s c
        (inf_le_right : Z ≤ W c) inf_le_left inf_le_right).symm)
  have glued (s : Fin 2 → K.ι) := structureSections_glueInf L (inter K.U s)
    (fun a => mixedRefinementPairSection X K L r hr z b s a inf_le_left inf_le_right)
    (compatible s)
  choose g hg using fun s => (glued s).exists
  exact ⟨b, g, hg⟩

private theorem mixedRefinementPairs_d_restrict
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    (K L : X.left.OrderedAffineCover) (r : L.ι → K.ι) (hr : ∀ a, L.U a ≤ K.U (r a))
    (z : SC[X; K.U].X 2) (hz : (SC[X; K.U].d 2 3).hom z = 0)
    (b : ∀ (i : K.ι) (a : L.ι), Γ(X.left, K.U i ⊓ L.U a))
    (g : ∀ s : Fin 2 → K.ι, Γ(X.left, inter K.U s))
    (hg : ∀ (s : Fin 2 → K.ι) (a : L.ι),
      structureRestrict (inf_le_left : inter K.U s ⊓ L.U a ≤ inter K.U s) (g s) =
        mixedRefinementPairSection X K L r hr z b s a inf_le_left inf_le_right)
    (s : Fin 3 → K.ι) (a : L.ι) :
    structureCechValue X K.U ((SC[X; K.U].d 1 2).hom (structureCochainOfSections X K.U g)) s
        (inf_le_left : inter K.U s ⊓ L.U a ≤ inter K.U s) =
      structureCechValue X K.U z s inf_le_left := by
  let Z := inter K.U s ⊓ L.U a
  let h : Z ≤ inter K.U s := inf_le_left
  let ha : Z ≤ L.U a := inf_le_right
  let ht (j : Fin 3) : Z ≤ K.U (s j) := h.trans (structureInter_le K.U s j)
  let face (j : Fin 3) : Z ≤ inter K.U (s ∘ j.succAbove) :=
    h.trans (interMap K.U s j.succAbove).le
  let B (j : Fin 3) : Γ(X.left, Z) := structureRestrict (le_inf (ht j) ha) (b (s j) a)
  let A (i j : Fin 3) : Γ(X.left, Z) :=
    structureCechValue X K.U z ![s i, s j, r a]
      (le_structureInter_three K.U (ht i) (ht j) (ha.trans (hr a)))
  have face_eq (j : Fin 3) : structureRestrict (face j) (g (s ∘ j.succAbove)) =
      mixedRefinementPairSection X K L r hr z b (s ∘ j.succAbove) a (face j) ha := by
    let q := s ∘ j.succAbove
    let hq : Z ≤ inter K.U q ⊓ L.U a := le_inf (face j) ha
    rw [← structureRestrict_trans hq inf_le_left (g q), hg q a]
    exact mixedRefinementPairSection_restrict X K L r hr z b q a hq inf_le_left inf_le_right
  have e := structureCech_d_restrict X K.U 1 (structureCochainOfSections X K.U g) s h
  simp only [structureCochainOfSections_apply] at e
  change structureCechValue X K.U _ s h =
    ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • structureRestrict (face j) (g (s ∘ j.succAbove)) at e
  rw [structureCech_sum_three, face_eq 0, face_eq 1, face_eq 2] at e
  change structureCechValue X K.U _ s h =
    (A 1 2 + B 2 - B 1) - (A 0 2 + B 2 - B 0) + (A 0 1 + B 1 - B 0) at e
  have hc := structureCech_d_two_on_four X K.U z (ht 0) (ht 1) (ht 2) (ha.trans (hr a))
  rw [hz, structureCechValue_zero] at hc
  have hs : s = ![s 0, s 1, s 2] := by funext j; fin_cases j <;> rfl
  have hv := structureCechValue_congr X K.U z hs h
    (le_structureInter_three K.U (ht 0) (ht 1) (ht 2))
  change (0 : Γ(X.left, Z)) = A 1 2 - A 0 2 + A 0 1 - _ at hc
  rw [← hv] at hc
  exact e.trans (calc
    _ = A 1 2 - A 0 2 + A 0 1 := by abel
    _ = structureCechValue X K.U z s h := sub_eq_zero.mp hc.symm)

private theorem structureCech_degreeTwo_primitive_of_refinement
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
    [X.left.IsSeparated]
    (K L : X.left.OrderedAffineCover) (r : L.ι → K.ι) (hr : ∀ a, L.U a ≤ K.U (r a))
    (z : SC[X; K.U].X 2) (hz : (SC[X; K.U].d 2 3).hom z = 0) (w : SC[X; L.U].X 1)
    (hw : ∀ (s : Fin 3 → L.ι) {Z : X.left.Opens} (h : Z ≤ inter L.U s),
      structureCechValue X L.U ((SC[X; L.U].d 1 2).hom w) s h =
        structureCechValue X K.U z (r ∘ s)
          (h.trans (structureInter_le_of_chart K.U L.U r hr s))) :
    ∃ v : SC[X; K.U].X 1, (SC[X; K.U].d 1 2).hom v = z := by
  obtain ⟨b, g, hg⟩ := mixedRefinementPairs_glue X K L r hr z hz w hw
  let v := structureCochainOfSections X K.U g
  refine ⟨v, structureCochain_ext X K.U fun s => ?_⟩
  let W := inter K.U s
  let x : Γ(X.left, W) := (cechπ K.U (structureSections X) 2 s).hom ((SC[X; K.U].d 1 2).hom v)
  let y : Γ(X.left, W) := (cechπ K.U (structureSections X) 2 s).hom z
  let sY (a : L.ι) := structureRestrict (inf_le_left : W ⊓ L.U a ≤ W) y
  have hY : TopCat.Presheaf.IsCompatible X.left.presheaf (fun a => W ⊓ L.U a) sY := by
    intro a c
    change structureRestrict (inf_le_left : (W ⊓ L.U a) ⊓ (W ⊓ L.U c) ≤ W ⊓ L.U a) (sY a) =
      structureRestrict (inf_le_right : (W ⊓ L.U a) ⊓ (W ⊓ L.U c) ≤ W ⊓ L.U c) (sY c)
    simp only [sY, structureRestrict_trans]
  change x = y
  exact (structureSections_glueInf L W sY hY).unique
    (mixedRefinementPairs_d_restrict X K L r hr z hz b g hg s) (fun _ => rfl)

private theorem structureCech_degreeTwo_class_eq_zero_iff
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    (K : X.left.OrderedAffineCover) (z : (structureCech X K).cycles 2) :
    let C := structureCech X K
    (C.homologyπ 2).hom z = 0 ↔ ∃ v : C.X 1, (C.d 1 2).hom v = (C.iCycles 2).hom z := by
  let C := structureCech X K
  let S := ShortComplex.mk (C.toCycles 1 2) (C.homologyπ 2) (C.toCycles_comp_homologyπ 1 2)
  have hprev : (ComplexShape.up ℕ).prev 2 = 1 := (ComplexShape.up ℕ).prev_eq' (by rfl)
  have hS : S.Exact := S.exact_of_g_is_cokernel (C.homologyIsCokernel 1 2 hprev)
  have hinj := (ModuleCat.mono_iff_injective (C.iCycles 2)).mp inferInstance
  constructor
  · intro hz
    obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS z hz
    change (C.toCycles 1 2).hom v = z at hv
    exact ⟨v, (toCycles_val (X := X) (K := K) v).symm.trans (congrArg (C.iCycles 2).hom hv)⟩
  · rintro ⟨v, hv⟩
    have he : (C.toCycles 1 2).hom v = z :=
      hinj ((toCycles_val (X := X) (K := K) v).trans hv)
    rw [← he]
    exact toCycles_class (X := X) (K := K) v

theorem structureCech_degreeTwo_refinement_injective
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
    [X.left.IsSeparated] (K L : X.left.OrderedAffineCover) (F : CechPullback (𝟙 X) K L) :
    Function.Injective (F.onH 2) := by
  let C := structureCech X K
  let D := structureCech X L
  let r := F.chart
  have hr (a : L.ι) : L.U a ≤ K.U (r a) := by
    have h := F.mapsTo a
    change L.U a ≤ (𝟙 X.left) ⁻¹ᵁ K.U (r a) at h
    rwa [Scheme.Hom.id_preimage] at h
  apply (injective_iff_map_eq_zero (F.onH 2)).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ 2)).mp inferInstance x
  let yL := (HomologicalComplex.cyclesMap F.cochain 2).hom y
  let z := (C.iCycles 2).hom y
  have hL : (D.homologyπ 2).hom yL = 0 :=
    (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality F.cochain 2) y).symm.trans hx
  obtain ⟨w, hw⟩ := (structureCech_degreeTwo_class_eq_zero_iff X L yL).mp hL
  have hw' : (D.d 1 2).hom w = (F.cochain.f 2).hom z :=
    hw.trans (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i F.cochain 2) y)
  have components (s : Fin 3 → L.ι) :
      (cechπ L.U (structureSections X) 2 s).hom ((D.d 1 2).hom w) =
        structureCechValue X K.U z (r ∘ s) (structureInter_le_of_chart K.U L.U r hr s) := by
    rw [hw']
    refine (F.component_apply 2 s z).trans ?_
    let U := inter K.U (r ∘ s)
    let V := inter L.U s
    let e : V ≤ U := structureInter_le_of_chart K.U L.U r hr s
    have he : Scheme.Hom.appLE (𝟙 X.left) U V (F.tupleMapsTo 2 s) =
        X.left.presheaf.map (homOfLE e).op := by
      unfold Scheme.Hom.appLE
      rw [Scheme.Hom.id_app]
      exact Category.id_comp (X.left.presheaf.map (homOfLE e).op)
    exact congrArg (fun f : Γ(X.left, U) ⟶ Γ(X.left, V) =>
      f.hom ((cechπ K.U (structureSections X) 2 (r ∘ s)).hom z)) he
  have components_restrict (s : Fin 3 → L.ι) {Z : X.left.Opens} (h : Z ≤ inter L.U s) :
      structureCechValue X L.U ((D.d 1 2).hom w) s h =
        structureCechValue X K.U z (r ∘ s) (h.trans (structureInter_le_of_chart K.U L.U r hr s)) :=
    (congrArg (structureRestrict h) (components s)).trans
      (structureCechValue_restrict X K.U z (r ∘ s) h (structureInter_le_of_chart K.U L.U r hr s))
  exact (structureCech_degreeTwo_class_eq_zero_iff X K y).mpr
    (structureCech_degreeTwo_primitive_of_refinement X K L r hr z
      (cycle_d (X := X) (K := K) y) w components_restrict)

#print axioms affineCoverInf
#print axioms affineCoverInf_inter
#print axioms structureRestrict
#print axioms structureRestrict_trans
#print axioms structureSections_glueInf
#print axioms structureCochain_ext
#print axioms structureCochainOfSections
#print axioms structureCochainOfSections_apply
#print axioms structureCech_d_apply
#print axioms structureCech_d_restrict
#print axioms affineCech_degreeOne_primitive
#print axioms affineCech_degreeOne_sections_primitive
#print axioms structureInter_le
#print axioms le_structureInter_four
#print axioms le_structureInter_three
#print axioms structureCechValue
#print axioms structureCechValue_congr
#print axioms structureCechValue_restrict
#print axioms structureCech_d_two_on_four
#print axioms structureCechValue_zero
#print axioms structureCech_sum_three
#print axioms structureInter_le_of_chart
#print axioms affineCoverInf_le_left
#print axioms affineCoverInf_le_cover
#print axioms mixedRefinementCocycle
#print axioms mixedRefinementCocycle_has_primitive
#print axioms le_structureInter_two
#print axioms mixedRefinementPrimitive_on_intersections
#print axioms mixedRefinementPairSection
#print axioms mixedRefinementPairSection_restrict
#print axioms mixedRefinementPairs_glue
#print axioms mixedRefinementPairs_d_restrict
#print axioms structureCech_degreeTwo_primitive_of_refinement
#print axioms structureCech_degreeTwo_class_eq_zero_iff
#print axioms structureCech_degreeTwo_refinement_injective

end AffineRefinement

section FibreDoublingComparison

attribute [local instance 1100] Preorder.smallCategory

private noncomputable def affineDerivationComponent
    {S : Type u} [CommRing S] {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of S))
    (I : Ideal S) (K : Y.OrderedAffineCover) {n : ℕ} (s : Fin (n + 1) → K.ι)
    (z : (derivationCech p I K).X n) {W : Y.Opens} (hW : IsAffineOpen W) (h : W ≤ inter K.U s) :
    derivationsAt p I W :=
  letI : HasProducts.{u} (ModuleCat.{u} S) := fun _ => ModuleCat.hasLimitsOfShape
  let P := derivationPresheaf p I
  let projection : (derivationCech p I K).X n ⟶ P.obj (op (inter K.U s)) := cechπ K.U P n s
  let D : derivationsOn p I (inter K.U s) := projection.hom z
  D.val ⟨W, h, hW⟩

private theorem affineDerivationComponent_d
    {S : Type u} [CommRing S] {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of S))
    (I : Ideal S) (K : Y.OrderedAffineCover) {n : ℕ} (s : Fin (n + 2) → K.ι)
    (z : (derivationCech p I K).X n) {W : Y.Opens} (hW : IsAffineOpen W) (h : W ≤ inter K.U s)
    {B : Type u} [AddCommGroup B] (e : derivationsAt p I W →+ B) :
    e (affineDerivationComponent p I K s (((derivationCech p I K).d n (n + 1)).hom z) hW h) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        e (affineDerivationComponent p I K (s ∘ i.succAbove) z hW
          (h.trans (interMap K.U s i.succAbove).le)) := by
  let P := derivationPresheaf p I
  let evaluate : P.obj (op (inter K.U s)) →+ B :=
    AddMonoidHom.mk' (fun D : derivationsOn p I (inter K.U s) => e (D.val ⟨W, h, hW⟩))
      (fun D E => e.map_add (D.val ⟨W, h, hW⟩) (E.val ⟨W, h, hW⟩))
  have hd := congrArg (fun f : (derivationCech p I K).X n ⟶ P.obj (op (inter K.U s)) => f.hom z)
    (Stacks.CategoryTheory.CechComplex.d_comp_π K.U P n s)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply] at hd
  change evaluate ((cechπ K.U P (n + 1) s).hom (((derivationCech p I K).d n (n + 1)).hom z)) = _
  rw [hd, map_sum evaluate]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact map_zsmul evaluate ((-1 : ℤ) ^ (i : ℕ)) _

#print axioms affineDerivationComponent
#print axioms affineDerivationComponent_d

private noncomputable def affineMorphismComponent
    {S : Type u} [CommRing S] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (q : Y ⟶ Spec (CommRingCat.of S))
    (m : X ⟶ Y) (I : Ideal S) {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover}
    (F : MorphismCover m K J) {n : ℕ} (s : Fin (n + 1) → F.cover.ι)
    (z : (morphismCech (p := p) (q := q) m I F).X n) (P : AffinePair m (inter F.opens s)) :
    derivationsAlongAt (p := p) (q := q) m I P.le_preimage :=
  letI : HasProducts.{u} (ModuleCat.{u} S) := fun _ => ModuleCat.hasLimitsOfShape
  let Q := derivationsAlongPresheaf (p := p) (q := q) m I
  let projection : (morphismCech (p := p) (q := q) m I F).X n ⟶ Q.obj (op (inter F.opens s)) :=
    cechπ F.opens Q n s
  let D : derivationsAlongOn (p := p) (q := q) m I (inter F.opens s) := projection.hom z
  D.val P

private theorem affineMorphismComponent_d
    {S : Type u} [CommRing S] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (q : Y ⟶ Spec (CommRingCat.of S))
    (m : X ⟶ Y) (I : Ideal S) {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover}
    (F : MorphismCover m K J) {n : ℕ} (s : Fin (n + 2) → F.cover.ι)
    (z : (morphismCech (p := p) (q := q) m I F).X n) (P : AffinePair m (inter F.opens s))
    {B : Type u} [AddCommGroup B] (e : derivationsAlongAt (p := p) (q := q) m I P.le_preimage →+ B) :
    e (affineMorphismComponent p q m I F s (((morphismCech (p := p) (q := q) m I F).d n (n + 1)).hom z) P) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        e (affineMorphismComponent p q m I F (s ∘ i.succAbove) z
          { P with
            le_source := P.le_source.trans (leOfHom (interMap F.opens s i.succAbove)).1
            le_target := P.le_target.trans (leOfHom (interMap F.opens s i.succAbove)).2 }) := by
  let Q := derivationsAlongPresheaf (p := p) (q := q) m I
  let evaluate : Q.obj (op (inter F.opens s)) →+ B :=
    AddMonoidHom.mk' (fun D : derivationsAlongOn (p := p) (q := q) m I (inter F.opens s) =>
      e (D.val P)) (fun D E => e.map_add (D.val P) (E.val P))
  have hd := congrArg (fun f : (morphismCech (p := p) (q := q) m I F).X n ⟶
      Q.obj (op (inter F.opens s)) => f.hom z)
    (Stacks.CategoryTheory.CechComplex.d_comp_π F.opens Q n s)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply] at hd
  change evaluate ((cechπ F.opens Q (n + 1) s).hom
    (((morphismCech (p := p) (q := q) m I F).d n (n + 1)).hom z)) = _
  rw [hd, map_sum evaluate]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact map_zsmul evaluate ((-1 : ℤ) ^ (i : ℕ)) _

#print axioms affineMorphismComponent
#print axioms affineMorphismComponent_d

end FibreDoublingComparison

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformCechRefinementProofs
