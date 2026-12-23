module

public import HodgeLean.Foundations.Library.Families.AbelianDeformMorphismDefs
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeLean.Foundations.Library.Families.AbelianDeformAtlas
import Mathlib.AlgebraicGeometry.Gluing
import HodgeLean.Ported.Hironaka.Scheme.IdealSheaf.Derivative.BaseChange
import HodgeLean.Ported.Hironaka.Scheme.Smooth.StandardChart
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Auxiliary statements for the Čech comparison along a morphism. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformMorphism

open AbelianDeformGluing

universe u

theorem nonempty_morphismCover_aux
    {X Y : Scheme.{u}} (m : X ⟶ Y)
    (K : X.OrderedAffineCover) (J : Y.OrderedAffineCover) :
    Nonempty (MorphismCover m K J) := by
  classical
  have neighborhoods (x : X) :
      ∃ (i : K.ι) (j : J.ι) (U : X.Opens),
        IsAffineOpen U ∧ x ∈ U ∧ U ≤ K.U i ∧ U ≤ m ⁻¹ᵁ J.U j := by
    have hx : x ∈ ⨆ i, K.U i := K.iSup_eq_top ▸ TopologicalSpace.Opens.mem_top x
    have hm : m x ∈ ⨆ j, J.U j := J.iSup_eq_top ▸ TopologicalSpace.Opens.mem_top (m x)
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hm
    obtain ⟨U, hU, hxU, hle⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
        (TopologicalSpace.Opens.mem_inf.mpr ⟨hi, m.mem_preimage.mpr hj⟩)
    exact ⟨i, j, U, hU, hxU, hle.trans inf_le_left, hle.trans inf_le_right⟩
  choose source target U hAffine hMem hSource hTarget using neighborhoods
  have hCompact : IsCompact (Set.univ : Set X) := by
    have h := isCompact_iUnion (fun i => (K.isAffineOpen i).isCompact)
    rwa [← TopologicalSpace.Opens.coe_iSup, K.iSup_eq_top, TopologicalSpace.Opens.coe_top] at h
  obtain ⟨s, hs⟩ := hCompact.elim_finite_subcover (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hMem x⟩)
  letI : LinearOrder (↥s) :=
    LinearOrder.lift' (Fintype.equivFin (↥s)) (Fintype.equivFin (↥s)).injective
  let L : X.OrderedAffineCover :=
    { ι := ↥s
      U := fun x => U x
      isAffineOpen := fun x => hAffine x
      iSup_eq_top := by
        refine le_antisymm le_top ?_
        intro x _
        obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
        obtain ⟨hys, hxy⟩ := Set.mem_iUnion.mp hy
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hys⟩, hxy⟩ }
  exact ⟨{ cover := L
           source := ⟨fun x => source x, fun x => hSource x⟩
           target := fun x => target x
           le_preimage := fun x => hTarget x }⟩

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)

attribute [local instance 1100] Preorder.smallCategory

open Stacks.CategoryTheory.CechComplex in
private theorem refinement_eval
    {S : Type u} [CommRing S] {X : Scheme.{u}} (p : X ⟶ Spec (.of S))
    (I : Type u) [AddCommGroup I] [Module S I]
    {L K : X.OrderedAffineCover} (r : Refinement L K) (n : ℕ) (s : Fin (n + 1) → L.ι)
    (z : (derivationCech p I K).X n) (W : X.Opens)
    (h : W ≤ inter L.U s) (hW : IsAffineOpen W) (x : Γ(X, W)) :
    ((π L.U (derivationPresheaf p I) n s).hom ((r.mapCochains p I n).hom z)).val
        ⟨W, h, hW⟩ x =
      ((π K.U (derivationPresheaf p I) n (r.index ∘ s)).hom z).val
        ⟨W, h.trans (leOfHom (r.tupleRestriction s)), hW⟩ x := by
  have hcomp := ConcreteCategory.congr_hom
    (lift_comp_π L.U (derivationPresheaf p I)
      (fun t => π K.U (derivationPresheaf p I) n (r.index ∘ t) ≫
        (derivationPresheaf p I).map (r.tupleRestriction t).op) s) z
  change (π L.U (derivationPresheaf p I) n s).hom ((r.mapCochains p I n).hom z) =
    ((derivationPresheaf p I).map (r.tupleRestriction s).op).hom
      ((π K.U (derivationPresheaf p I) n (r.index ∘ s)).hom z) at hcomp
  rw [hcomp]
  rfl

local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom
local notation "inter" => Stacks.CategoryTheory.CechComplex.inter
local notation "interπ" => Stacks.CategoryTheory.CechComplex.interπ
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

open CategoryTheory.Limits Stacks.CategoryTheory.CechComplex in
private noncomputable def cechComparison
    {S : Type u} [CommRing S]
    {E G : Type u} [Category E] [Category G] [HasFiniteProducts E] [HasFiniteProducts G]
    {ι κ : Type u} (U : ι → E) (V : κ → G) (r : κ → ι)
    (P : Eᵒᵖ ⥤ ModuleCat.{u} S) (Q : Gᵒᵖ ⥤ ModuleCat.{u} S)
    (c : ∀ {n : ℕ} (s : Fin n → κ), P.obj (op (inter U (r ∘ s))) ⟶ Q.obj (op (inter V s)))
    (hc : ∀ (n : ℕ) (s : Fin (n + 2) → κ) (i : Fin (n + 2)),
      P.map (interMap U (r ∘ s) i.succAbove).op ≫ c s =
        c (s ∘ i.succAbove) ≫ Q.map (interMap V s i.succAbove).op) :
    (cechComplexFunctor U).obj P ⟶ (cechComplexFunctor V).obj Q where
  f n := lift V Q (fun s => cechπ U P n (r ∘ s) ≫ c s)
  comm' n k h := by
    change n + 1 = k at h
    subst k
    apply Stacks.CategoryTheory.CechComplex.hom_ext V Q
    intro s
    rw [Category.assoc, d_comp_π, Preadditive.comp_sum, Category.assoc, lift_comp_π,
      ← Category.assoc, d_comp_π, Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc,
      lift_comp_π_assoc, hc] <;> rfl

section Comparison

variable {S : Type u} [CommRing S] {X Y : Scheme.{u}}
variable {p : X ⟶ Spec (.of S)} {q : Y ⟶ Spec (.of S)}
variable (m : X ⟶ Y) (hm : m ≫ q = p) (I : Type u) [AddCommGroup I] [Module S I]

private theorem pullSections_restrict
    {W W' : X.Opens} {V V' : Y.Opens} (s : W' ≤ W) (t : V' ≤ V)
    (h : W ≤ m ⁻¹ᵁ V) (h' : W' ≤ m ⁻¹ᵁ V') :
    m.appLE V W h ≫ X.presheaf.map (homOfLE s).op =
      Y.presheaf.map (homOfLE t).op ≫ m.appLE V' W' h' :=
  (m.appLE_map h (homOfLE s).op).trans (m.map_appLE h' (homOfLE t).op).symm

private noncomputable def sourceCoefficients {U : X.Opens × Y.Opens} {W : X.Opens}
    (e : U.1 ≤ W) : derivationsOn p I W →ₗ[S] derivationsAlongOn (q := q) m (p := p) I U where
  toFun D := ⟨fun P => by
    letI := sectionAlg p P.source
    letI := sectionAlg q P.target
    let d := D.val ⟨P.source, P.le_source.trans e, P.affine_source⟩
    let f := pullSections m hm P.le_preimage
    refine ⟨d.toLinearMap.comp f.toLinearMap, ?_⟩
    intro a b
    change d (f (a * b)) = f a • d (f b) + f b • d (f a)
    rw [map_mul, d.leibniz]
    , by
      intro P Q s t a
      let P' : {W' : X.Opens // W' ≤ W ∧ IsAffineOpen W'} :=
        ⟨P.source, P.le_source.trans e, P.affine_source⟩
      let Q' : {W' : X.Opens // W' ≤ W ∧ IsAffineOpen W'} :=
        ⟨Q.source, Q.le_source.trans e, Q.affine_source⟩
      change restrictIdealCoefficient p I s (D.val Q' ((m.appLE Q.target Q.source
        Q.le_preimage).hom a)) = D.val P' ((m.appLE P.target P.source P.le_preimage).hom
          (sectionRes q t a))
      rw [D.property P' Q' s]
      exact congrArg (D.val P') (ConcreteCategory.congr_hom
        (pullSections_restrict m s t Q.le_preimage P.le_preimage) a)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def pullCoefficient {W : X.Opens} {V : Y.Opens} (h : W ≤ m ⁻¹ᵁ V) :
    letI := sectionAlg p W
    letI := sectionAlg q V
    Γ(Y, V) ⊗[S] I →ₗ[S] Γ(X, W) ⊗[S] I :=
  letI := sectionAlg p W
  letI := sectionAlg q V
  TensorProduct.map (pullSections m hm h).toLinearMap LinearMap.id

private theorem pullCoefficient_smul {W : X.Opens} {V : Y.Opens} (h : W ≤ m ⁻¹ᵁ V)
    (a : Γ(Y, V)) :
    letI := sectionAlg p W
    letI := sectionAlg q V
    ∀ x : Γ(Y, V) ⊗[S] I, pullCoefficient m hm I h (a • x) =
      (m.appLE V W h).hom a • pullCoefficient m hm I h x := by
  letI := sectionAlg p W
  letI := sectionAlg q V
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b i =>
    simp only [pullCoefficient, TensorProduct.smul_tmul', TensorProduct.map_tmul,
      LinearMap.id_apply, smul_eq_mul, AlgHom.toLinearMap_apply, map_mul] <;> rfl
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

private theorem pullCoefficient_restrict {W W' : X.Opens} {V V' : Y.Opens}
    (s : W' ≤ W) (t : V' ≤ V) (h : W ≤ m ⁻¹ᵁ V) (h' : W' ≤ m ⁻¹ᵁ V') :
    letI := sectionAlg q V
    ∀ x : Γ(Y, V) ⊗[S] I,
      restrictIdealCoefficient p I s (pullCoefficient m hm I h x) =
        pullCoefficient m hm I h' (restrictIdealCoefficient q I t x) := by
  letI := sectionAlg p W
  letI := sectionAlg p W'
  letI := sectionAlg q V
  letI := sectionAlg q V'
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a i =>
    simp only [restrictIdealCoefficient, pullCoefficient, TensorProduct.map_tmul, LinearMap.id_apply,
      AlgHom.toLinearMap_apply]
    exact congrArg (· ⊗ₜ[S] i) (ConcreteCategory.congr_hom (pullSections_restrict m s t h h') a)
  | add x y hx hy => simp only [map_add, hx, hy]

private noncomputable def targetCoefficients {U : X.Opens × Y.Opens} {V : Y.Opens}
    (e : U.2 ≤ V) : derivationsOn q I V →ₗ[S] derivationsAlongOn (p := p) (q := q) m I U where
  toFun D := ⟨fun P => by
    letI := sectionAlg p P.source
    letI := sectionAlg q P.target
    let d := D.val ⟨P.target, P.le_target.trans e, P.affine_target⟩
    let f := pullCoefficient m hm I P.le_preimage
    refine ⟨f.comp d.toLinearMap, ?_⟩
    intro a b
    change f (d (a * b)) = _
    rw [d.leibniz, map_add, pullCoefficient_smul m hm I, pullCoefficient_smul m hm I]
    rfl
    , by
      intro P Q s t a
      let P' : {V' : Y.Opens // V' ≤ V ∧ IsAffineOpen V'} :=
        ⟨P.target, P.le_target.trans e, P.affine_target⟩
      let Q' : {V' : Y.Opens // V' ≤ V ∧ IsAffineOpen V'} :=
        ⟨Q.target, Q.le_target.trans e, Q.affine_target⟩
      change restrictIdealCoefficient p I s (pullCoefficient m hm I Q.le_preimage (D.val Q' a)) =
        pullCoefficient m hm I P.le_preimage (D.val P' (sectionRes q t a))
      rw [pullCoefficient_restrict m hm I s t Q.le_preimage P.le_preimage, D.property P' Q' t]⟩
  map_add' D E := by
    apply Subtype.ext
    funext P
    apply Subtype.ext
    letI := sectionAlg p P.source
    letI := sectionAlg q P.target
    exact LinearMap.ext fun a => map_add (pullCoefficient m hm I P.le_preimage) _ _
  map_smul' r D := by
    apply Subtype.ext
    funext P
    apply Subtype.ext
    letI := sectionAlg p P.source
    letI := sectionAlg q P.target
    exact LinearMap.ext fun a => map_smul (pullCoefficient m hm I P.le_preimage) _ _

open Stacks.CategoryTheory.CechComplex in
private noncomputable def comparisonMaps
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} (F : MorphismCover m K J) :
    ComparisonMaps m hm I F := by
  let P := derivationPresheaf p I
  let Q := derivationPresheaf q I
  let M := derivationsAlongPresheaf (p := p) (q := q) m I
  let c {n : ℕ} (s : Fin n → F.cover.ι) :
      P.obj (op (inter K.U (F.source.index ∘ s))) ⟶ M.obj (op (inter F.opens s)) :=
    ModuleCat.ofHom (sourceCoefficients m hm I
      ((F.refinedTupleLE s).trans (leOfHom (F.source.tupleRestriction s))))
  let d {n : ℕ} (s : Fin n → F.cover.ι) :
      Q.obj (op (inter J.U (F.target ∘ s))) ⟶ M.obj (op (inter F.opens s)) :=
    ModuleCat.ofHom (targetCoefficients m hm I (F.targetTupleLE s))
  let Tc := cechComparison K.U F.opens F.source.index P M @c (fun _ _ _ => rfl)
  let Td := cechComparison J.U F.opens F.target Q M @d (fun _ _ _ => rfl)
  refine ⟨Tc, Td, ?_, ?_⟩
  · intro n s A z a
    have h := ConcreteCategory.congr_hom (lift_comp_π F.opens M
      (fun t => cechπ K.U P n (F.source.index ∘ t) ≫ c t) s) z
    change (cechπ F.opens M n s).hom ((Tc.f n).hom z) = _ at h
    have he := congrArg (fun D : M.obj (op (inter F.opens s)) => (D.val A).val a) h
    exact he.trans (refinement_eval p I F.source n s z A.source
      (A.le_source.trans (F.refinedTupleLE s)) A.affine_source
      ((m.appLE A.target A.source A.le_preimage).hom a)).symm
  · intro n s A z a
    have h := ConcreteCategory.congr_hom (lift_comp_π F.opens M
      (fun t => cechπ J.U Q n (F.target ∘ t) ≫ d t) s) z
    change (cechπ F.opens M n s).hom ((Td.f n).hom z) = _ at h
    exact congrArg (fun D : M.obj (op (inter F.opens s)) => (D.val A).val a) h

end Comparison

private theorem appLE_of_eq {X Y : Scheme.{u}} {m n : X ⟶ Y} (h : m = n)
    {W : X.Opens} {V : Y.Opens} (hm : W ≤ m ⁻¹ᵁ V) (hn : W ≤ n ⁻¹ᵁ V) :
    m.appLE V W hm = n.appLE V W hn := by
  subst n
  rfl

private theorem appLE_of_openSquare
    {X Y : Scheme.{u}} {W : X.Opens} {V : Y.Opens}
    {m : X ⟶ Y} (h : W ≤ m ⁻¹ᵁ V) (a : (W : Scheme.{u}) ⟶ (V : Scheme.{u}))
    (ha : a ≫ V.ι = W.ι ≫ m) :
    V.topIso.inv ≫ a.appTop ≫ W.topIso.hom = m.appLE V W h := by
  have ht : a.appTop = a.appLE ⊤ ⊤ le_top := Scheme.Hom.app_eq_appLE a
  have hl := Scheme.Hom.appLE_comp_appLE a V.ι V ⊤ ⊤ V.ι_preimage_self.ge le_top
  have hr := Scheme.Hom.appLE_comp_appLE W.ι m V W ⊤ h W.ι_preimage_self.ge
  have htop : ⊤ ≤ (W.ι ≫ m) ⁻¹ᵁ V := by
    intro x _
    exact h x.property
  rw [ι_appLE_top_eq_topIso_inv] at hl hr
  rw [ht, ← Category.assoc, hl, appLE_of_eq ha _ htop, ← hr, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

section ChartReduction
variable {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
variable {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} {U W : X.Opens}
variable (A : ChartLift f π U) (hW : W ≤ U)

private noncomputable def reduceOpen : (W : Scheme.{u}) ⟶ (A.liftOpen ⟨W, hW⟩ : Scheme.{u}) :=
  IsOpenImmersion.lift (A.liftOpen ⟨W, hW⟩).ι (X.homOfLE hW ≫ A.lift.reduction) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.comp_apply]
    change X.homOfLE hW x ∈ A.lift.reduction ⁻¹ᵁ A.liftOpen ⟨W, hW⟩
    rw [A.liftOpen_reduce]
    change (X.homOfLE hW ≫ U.ι) x ∈ W
    rw [Scheme.homOfLE_ι]
    exact x.property)

private theorem reduceOpen_ι :
    reduceOpen A hW ≫ (A.liftOpen ⟨W, hW⟩).ι = X.homOfLE hW ≫ A.lift.reduction :=
  IsOpenImmersion.lift_fac _ _ _

private theorem reduceOpen_appTop :
    (reduceOpen A hW).appTop ≫ W.topIso.hom =
      (A.liftOpen ⟨W, hW⟩).topIso.hom ≫ A.reduce hW := by
  let V := A.liftOpen ⟨W, hW⟩
  have ht : (reduceOpen A hW).appTop = (reduceOpen A hW).appLE ⊤ ⊤ le_top :=
    Scheme.Hom.app_eq_appLE _
  have hc := Scheme.Hom.appLE_comp_appLE (reduceOpen A hW) V.ι V ⊤ ⊤
    V.ι_preimage_self.ge le_top
  rw [ι_appLE_top_eq_topIso_inv] at hc
  rw [← cancel_epi V.topIso.inv, ← Category.assoc, ht, hc,
    appLE_of_eq (reduceOpen_ι A hW) _ _, Iso.inv_hom_id_assoc]
  rfl

private theorem chart_reduce_base :
    A.lift.g.appLE ⊤ (A.liftOpen ⟨W, hW⟩) le_top ≫ A.reduce hW =
      (f ≫ σ[π]).appLE ⊤ W le_top := by
  let V := A.liftOpen ⟨W, hW⟩
  have hg : reduceOpen A hW ≫ V.ι ≫ A.lift.g = W.ι ≫ f ≫ σ[π] := by
    rw [← Category.assoc, reduceOpen_ι, Category.assoc, A.lift.pullback.w]
    simp only [Category.assoc, Scheme.homOfLE_ι_assoc]
  have hg' := congrArg (fun a : (W : Scheme.{u}) ⟶ Spec (.of R') => a.appTop) hg
  rw [← Scheme.Opens.ι_comp_appTop_topIso_hom, Category.assoc, ← reduceOpen_appTop,
    ← Category.assoc, ← Scheme.Hom.comp_appTop, hg', Scheme.Opens.ι_comp_appTop_topIso_hom]

end ChartReduction

private theorem coeff_mul_lift
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} {U W : X.Opens}
    {A : ChartLift f π U} {hW : W ≤ U} (a : IdealSections A hW)
    (t : Γ(A.lift.Y, A.liftOpen ⟨W, hW⟩)) :
    letI := sectionAlg (f ≫ σ[π]) W
    ∀ v : Γ(X, W) ⊗[R'] RingHom.ker π,
      a.coeff ((A.reduce hW).hom t • v) = t * a.coeff v := by
  letI := sectionAlg (f ≫ σ[π]) W
  letI := sectionAlg A.lift.g (A.liftOpen ⟨W, hW⟩)
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul x i =>
    obtain ⟨y, rfl⟩ := a.surj x
    rw [TensorProduct.smul_tmul', smul_eq_mul, ← map_mul, a.coeff_tmul, a.coeff_tmul,
      mul_assoc]
  | add x y hx hy => simp only [smul_add, map_add, mul_add, hx, hy]

private theorem reductionKer_nilpotent
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} {U W : X.Opens}
    {A : ChartLift f π U} {hW : W ≤ U} (a : IdealSections A hW) :
    IsNilpotent (RingHom.ker (A.reduce hW).hom) := by
  let I := RingHom.ker (A.reduce hW).hom
  refine ⟨2, ?_⟩
  change I ^ 2 = ⊥
  rw [pow_two]
  refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
  intro x hx y hy
  have hy' : y ∈ (RingHom.ker (A.reduce hW).hom : Set _) := hy
  rw [← a.range_eq_ker] at hy'
  obtain ⟨v, rfl⟩ := hy'
  have hx' : (A.reduce hW).hom x = 0 := RingHom.mem_ker.mp hx
  rw [← coeff_mul_lift a, hx', zero_smul, map_zero]
  exact Ideal.zero_mem _

private theorem appTop_ext_affine
    {X Y : Scheme.{u}} [IsAffine Y] {a b : X ⟶ Y} (h : a.appTop = b.appTop) : a = b := by
  rw [← cancel_mono Y.toSpecΓ, Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, h]

private noncomputable def mapBetweenOpens
    {X Y : Scheme.{u}} (m : X ⟶ Y) {W : X.Opens} {V : Y.Opens} (h : W ≤ m ⁻¹ᵁ V) :
    (W : Scheme.{u}) ⟶ (V : Scheme.{u}) :=
  IsOpenImmersion.lift V.ι (W.ι ≫ m) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.comp_apply]
    exact h x.property)

private theorem mapBetweenOpens_ι
    {X Y : Scheme.{u}} (m : X ⟶ Y) {W : X.Opens} {V : Y.Opens} (h : W ≤ m ⁻¹ᵁ V) :
    mapBetweenOpens m h ≫ V.ι = W.ι ≫ m :=
  IsOpenImmersion.lift_fac _ _ _

private theorem existsLiftedChartMap
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
    {m : X ⟶ Y} (hm : m ≫ (g ≫ σ[π]) = f ≫ σ[π])
    {U W : X.Opens} {V : Y.Opens} (A : ChartLift f π U) (B : ChartLift g π V)
    (hW : W ≤ U) (h : W ≤ m ⁻¹ᵁ V) (a : IdealSections A hW) :
    let S := A.liftOpen ⟨W, hW⟩
    let T := B.liftOpen ⟨V, le_rfl⟩
    ∃ α : (S : Scheme.{u}) ⟶ (T : Scheme.{u}),
      α ≫ T.ι ≫ B.lift.g = S.ι ≫ A.lift.g ∧
      reduceOpen A hW ≫ α = mapBetweenOpens m h ≫ reduceOpen B le_rfl := by
  let S := A.liftOpen ⟨W, hW⟩
  let T := B.liftOpen ⟨V, le_rfl⟩
  letI := sectionAlg (f ≫ σ[π]) W
  letI := sectionAlg (g ≫ σ[π]) V
  letI := sectionAlg A.lift.g S
  letI := sectionAlg B.lift.g T
  let rA : Γ(A.lift.Y, S) →ₐ[R'] Γ(X, W) :=
    { (A.reduce hW).hom with
      commutes' := fun x => ConcreteCategory.congr_hom (chart_reduce_base A hW)
        ((Scheme.ΓSpecIso (.of R')).inv.hom x) }
  let rB : Γ(B.lift.Y, T) →ₐ[R'] Γ(Y, V) :=
    { (B.reduce le_rfl).hom with
      commutes' := fun x => ConcreteCategory.congr_hom (chart_reduce_base B le_rfl)
        ((Scheme.ΓSpecIso (.of R')).inv.hom x) }
  let r := (pullSections m hm h).comp rB
  have hT : IsAffineOpen T := by
    letI := B.affine
    change IsAffineOpen (B.liftOpen ⟨V, le_rfl⟩)
    rw [B.liftOpen_top]
    exact isAffineOpen_top _
  letI : Algebra.Smooth R' Γ(B.lift.Y, T) := (RingHom.smooth_algebraMap).mp
    (RingHom.Smooth.respectsIso.2 _ (Scheme.ΓSpecIso (.of R')).symm.commRingCatIsoToRingEquiv
      (Smooth.smooth_appLE B.lift.g (isAffineOpen_top _) hT le_top))
  let φ := Algebra.FormallySmooth.liftOfSurjective r rA a.surj (reductionKer_nilpotent a)
  let φ' : Γ(B.lift.Y, T) ⟶ Γ(A.lift.Y, S) := CommRingCat.ofHom φ.toRingHom
  let α := S.toSpecΓ ≫ Spec.map φ' ≫ hT.isoSpec.inv
  have hφ : φ' ≫ A.reduce hW = B.reduce le_rfl ≫ m.appLE V W h := by
    apply CommRingCat.Hom.ext
    exact congrArg AlgHom.toRingHom
      (Algebra.FormallySmooth.comp_liftOfSurjective r rA a.surj (reductionKer_nilpotent a))
  have hφα : α.appTop ≫ S.topIso.hom = T.topIso.hom ≫ φ' := by
    simp only [α, Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_inv_appTop,
      Scheme.Opens.toSpecΓ_appTop, Category.assoc, Scheme.ΓSpecIso_naturality_assoc,
      Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
  refine ⟨α, ?_, ?_⟩
  · apply appTop_ext_affine
    rw [← cancel_mono S.topIso.hom, Scheme.Hom.comp_appTop, Category.assoc]
    have hbase : B.lift.g.appLE ⊤ T le_top ≫ φ' = A.lift.g.appLE ⊤ S le_top := by
      rw [← cancel_epi (Scheme.ΓSpecIso (.of R')).inv, ← Category.assoc]
      apply CommRingCat.Hom.ext
      exact RingHom.ext φ.commutes
    rw [hφα, ← Category.assoc,
      Scheme.Opens.ι_comp_appTop_topIso_hom, Scheme.Opens.ι_comp_appTop_topIso_hom, hbase]
  · letI : IsAffine (T : Scheme.{u}) := hT
    apply appTop_ext_affine
    rw [← cancel_mono W.topIso.hom, Scheme.Hom.comp_appTop, Category.assoc,
      reduceOpen_appTop, ← Category.assoc, hφα, Category.assoc, hφ,
      Scheme.Hom.comp_appTop, Category.assoc]
    have hmap : (mapBetweenOpens m h).appTop ≫ W.topIso.hom =
        V.topIso.hom ≫ m.appLE V W h := by
      rw [← appLE_of_openSquare h _ (mapBetweenOpens_ι m h), Iso.hom_inv_id_assoc]
    rw [hmap]
    simpa only [Category.assoc] using
      (congrArg (· ≫ m.appLE V W h) (reduceOpen_appTop B le_rfl)).symm

private theorem specMap_surjective_squareZero
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥) :
    Surjective σ[π] := by
  have hker : RingHom.ker π ≤ nilradical R' := by
    intro x hx
    refine ⟨2, ?_⟩
    rw [pow_two]
    exact Ideal.mem_bot.mp (hI ▸ Ideal.mul_mem_mul hx hx)
  exact ⟨(PrimeSpectrum.isHomeomorph_comap π
    (fun y => ⟨1, Nat.one_pos, by rw [pow_one]; exact RingHom.mem_range.mpr (hπ y)⟩)
    hker).surjective⟩

private theorem reduceOpen_surjective
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} {U W : X.Opens}
    (A : ChartLift f π U) (hW : W ≤ U) : Function.Surjective (reduceOpen A hW) := by
  haveI : Surjective σ[π] := specMap_surjective_squareZero hπ hI
  have sq := IsOpenImmersion.isPullback (reduceOpen A hW) (X.homOfLE hW)
    (A.liftOpen ⟨W, hW⟩).ι A.lift.reduction (reduceOpen_ι A hW).symm (by
      rw [Scheme.Opens.opensRange_ι, A.liftOpen_reduce, Scheme.opensRange_homOfLE])
  haveI : Surjective (reduceOpen A hW) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
      (sq.paste_vert A.lift.pullback).flip inferInstance
  exact (reduceOpen A hW).surjective

private noncomputable def openApp {X Y : Scheme.{u}} {W : X.Opens} {V : Y.Opens}
    (a : (W : Scheme.{u}) ⟶ (V : Scheme.{u})) : Γ(Y, V) ⟶ Γ(X, W) :=
  V.topIso.inv ≫ a.appTop ≫ W.topIso.hom

private theorem openApp_comp {X Y Z : Scheme.{u}}
    {U : X.Opens} {V : Y.Opens} {W : Z.Opens}
    (a : (U : Scheme.{u}) ⟶ (V : Scheme.{u})) (b : (V : Scheme.{u}) ⟶ (W : Scheme.{u})) :
    openApp b ≫ openApp a = openApp (a ≫ b) := by
  simp only [openApp, Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.comp_appTop]

private theorem openApp_homOfLE {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V) :
    openApp (X.homOfLE h) = X.presheaf.map (homOfLE h).op := by
  have h' : U ≤ (𝟙 X : X ⟶ X) ⁻¹ᵁ V := by simpa only [Scheme.Hom.id_preimage] using h
  rw [openApp, appLE_of_openSquare h' _ (by simp only [Scheme.homOfLE_ι, Category.comp_id]),
    Scheme.Hom.appLE, Scheme.Hom.id_app]
  erw [Category.id_comp]
  rfl

private theorem openApp_reduceOpen
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} {U W : X.Opens}
    (A : ChartLift f π U) (hW : W ≤ U) : openApp (reduceOpen A hW) = A.reduce hW := by
  simp only [openApp, reduceOpen_appTop, Iso.inv_hom_id_assoc]

private theorem reduceOpen_homOfLE
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} {U W S : X.Opens}
    (A : ChartLift f π U) (hW : W ≤ U) (hS : S ≤ W) :
    reduceOpen A (hS.trans hW) ≫ A.lift.Y.homOfLE (A.liftOpen.monotone hS) =
      X.homOfLE hS ≫ reduceOpen A hW := by
  rw [← cancel_mono (A.liftOpen ⟨W, hW⟩).ι, Category.assoc, Scheme.homOfLE_ι,
    reduceOpen_ι, Category.assoc, reduceOpen_ι, ← Category.assoc]
  congr 1
  rw [← cancel_mono U.ι]
  simp only [Category.assoc, Scheme.homOfLE_ι]

private theorem range_subset_of_surjective_square {L M N P : Scheme.{u}}
    {r : L ⟶ M} {a : M ⟶ P} {b : N ⟶ P} {c : L ⟶ N}
    (hsurj : Function.Surjective r) (h : r ≫ a = c ≫ b) :
    Set.range a ⊆ Set.range b := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := hsurj x
  exact ⟨c y, (congrArg (fun k : L ⟶ P => k y) h).symm⟩

section RestrictLiftedChartMap

variable {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
variable {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
variable {m : X ⟶ Y} {U W : X.Opens} {V : Y.Opens}
variable {A : ChartLift f π U} {B : ChartLift g π V} {hWU : W ≤ U} {hmWV : W ≤ m ⁻¹ᵁ V}
variable (α : (A.liftOpen ⟨W, hWU⟩ : Scheme.{u}) ⟶
    (B.liftOpen ⟨V, le_rfl⟩ : Scheme.{u}))
variable {S : X.Opens} {T : Y.Opens}
variable (hS : S ≤ W) (hT : T ≤ V) (hmST : S ≤ m ⁻¹ᵁ T)

private theorem mapBetweenOpens_homOfLE :
    X.homOfLE hS ≫ mapBetweenOpens m hmWV =
      mapBetweenOpens m hmST ≫ Y.homOfLE hT := by
  rw [← cancel_mono V.ι]
  simp only [Category.assoc, mapBetweenOpens_ι, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι]

private theorem restrictLiftedChartMap_square
    (hcomm : reduceOpen A hWU ≫ α = mapBetweenOpens m hmWV ≫ reduceOpen B le_rfl) :
    reduceOpen A (hS.trans hWU) ≫ A.lift.Y.homOfLE (A.liftOpen.monotone hS) ≫ α ≫
        (B.liftOpen ⟨V, le_rfl⟩).ι =
      mapBetweenOpens m hmST ≫ reduceOpen B hT ≫ (B.liftOpen ⟨T, hT⟩).ι := by
  calc
    _ = (reduceOpen A (hS.trans hWU) ≫
        A.lift.Y.homOfLE (A.liftOpen.monotone hS)) ≫ α ≫ (B.liftOpen ⟨V, le_rfl⟩).ι :=
      (Category.assoc _ _ _).symm
    _ = X.homOfLE hS ≫ (reduceOpen A hWU ≫ α) ≫ (B.liftOpen ⟨V, le_rfl⟩).ι := by
      simpa only [Category.assoc] using
        congrArg (fun k => k ≫ α ≫ (B.liftOpen ⟨V, le_rfl⟩).ι)
          (reduceOpen_homOfLE A hWU hS)
    _ = (X.homOfLE hS ≫ mapBetweenOpens m hmWV) ≫ reduceOpen B le_rfl ≫
        (B.liftOpen ⟨V, le_rfl⟩).ι := by
      rw [hcomm]
      simp only [Category.assoc]
    _ = mapBetweenOpens m hmST ≫ (Y.homOfLE hT ≫ reduceOpen B le_rfl) ≫
        (B.liftOpen ⟨V, le_rfl⟩).ι := by
      rw [mapBetweenOpens_homOfLE (hmWV := hmWV) hS hT hmST]
      simp only [Category.assoc]
    _ = _ := by
      rw [← reduceOpen_homOfLE B le_rfl hT]
      simp only [Category.assoc, Scheme.homOfLE_ι]

private theorem restrictLiftedChartMap_range
    (hmap : S ≤ m ⁻¹ᵁ T)
    (hcomm : reduceOpen A hWU ≫ α = mapBetweenOpens m hmWV ≫ reduceOpen B le_rfl)
    (hsurj : Function.Surjective (reduceOpen A (hS.trans hWU))) :
    Set.range (A.lift.Y.homOfLE (A.liftOpen.monotone
        (show (⟨S, hS.trans hWU⟩ : {O : X.Opens // O ≤ U}) ≤ ⟨W, hWU⟩ from hS)) ≫
        α ≫ (B.liftOpen ⟨V, le_rfl⟩).ι) ⊆ Set.range (B.liftOpen ⟨T, hT⟩).ι :=
  range_subset_of_surjective_square hsurj
    ((restrictLiftedChartMap_square α hS hT hmap hcomm).trans
      (Category.assoc (mapBetweenOpens m hmap) (reduceOpen B hT) _).symm)

private noncomputable def restrictLiftedChartMap
    (hmap : S ≤ m ⁻¹ᵁ T)
    (hcomm : reduceOpen A hWU ≫ α = mapBetweenOpens m hmWV ≫ reduceOpen B le_rfl)
    (hsurj : Function.Surjective (reduceOpen A (hS.trans hWU))) :
    (A.liftOpen ⟨S, hS.trans hWU⟩ : Scheme.{u}) ⟶ (B.liftOpen ⟨T, hT⟩ : Scheme.{u}) :=
  IsOpenImmersion.lift (B.liftOpen ⟨T, hT⟩).ι
    (A.lift.Y.homOfLE (A.liftOpen.monotone hS) ≫ α ≫ (B.liftOpen ⟨V, le_rfl⟩).ι)
    (restrictLiftedChartMap_range α hS hT hmap hcomm hsurj)

private theorem restrictLiftedChartMap_ι
    (hcomm : reduceOpen A hWU ≫ α = mapBetweenOpens m hmWV ≫ reduceOpen B le_rfl)
    (hsurj : Function.Surjective (reduceOpen A (hS.trans hWU))) :
    restrictLiftedChartMap (α := α) (hS := hS) (hT := hT) hmST hcomm hsurj ≫
        (B.liftOpen ⟨T, hT⟩).ι =
      A.lift.Y.homOfLE (A.liftOpen.monotone hS) ≫ α ≫ (B.liftOpen ⟨V, le_rfl⟩).ι :=
  IsOpenImmersion.lift_fac _ _ (restrictLiftedChartMap_range α hS hT hmST hcomm hsurj)

private theorem restrictLiftedChartMap_reduce
    (hcomm : reduceOpen A hWU ≫ α = mapBetweenOpens m hmWV ≫ reduceOpen B le_rfl)
    (hsurj : Function.Surjective (reduceOpen A (hS.trans hWU))) :
    reduceOpen A (hS.trans hWU) ≫
        restrictLiftedChartMap (α := α) (hS := hS) (hT := hT) hmST hcomm hsurj =
      mapBetweenOpens m hmST ≫ reduceOpen B hT := by
  rw [← cancel_mono (B.liftOpen ⟨T, hT⟩).ι]
  simpa only [Category.assoc, restrictLiftedChartMap_ι α hS hT hmST hcomm hsurj] using
    restrictLiftedChartMap_square α hS hT hmST hcomm

end RestrictLiftedChartMap

private noncomputable def localMapsOfLiftedChartMaps
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
    {m : X ⟶ Y}
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover}
    (F : MorphismCover m K J) (A : LiftAtlas π f K) (B : LiftAtlas π g J) :
    let AX := fun i => A.chart (F.source.index i)
    let BY := fun i => B.chart (F.target i)
    ∀ (α : ∀ i, ((AX i).liftOpen ⟨F.cover.U i, F.source.le_open i⟩ : Scheme.{u}) ⟶
          ((BY i).liftOpen ⟨J.U (F.target i), le_rfl⟩ : Scheme.{u})),
      (∀ i, α i ≫ ((BY i).liftOpen ⟨J.U (F.target i), le_rfl⟩).ι ≫ (BY i).lift.g =
          ((AX i).liftOpen ⟨F.cover.U i, F.source.le_open i⟩).ι ≫ (AX i).lift.g) →
      (∀ i, reduceOpen (AX i) (F.source.le_open i) ≫ α i =
          mapBetweenOpens m (F.le_preimage i) ≫ reduceOpen (BY i) le_rfl) →
      LocalMaps m F A B := by
  intro AX BY α hbase hred
  let β := fun i W V (hW : W ≤ F.cover.U i) (hV : V ≤ J.U (F.target i))
      (hmWV : W ≤ m ⁻¹ᵁ V) =>
    restrictLiftedChartMap (α := α i) (hS := hW) (hT := hV) hmWV (hred i)
      (reduceOpen_surjective hπ hI (AX i) (hW.trans (F.source.le_open i)))
  have hβ i W V hW hV hmWV :
      β i W V hW hV hmWV ≫ ((BY i).liftOpen ⟨V, hV⟩).ι =
        (AX i).lift.Y.homOfLE ((AX i).liftOpen.monotone hW) ≫ α i ≫
          ((BY i).liftOpen ⟨J.U (F.target i), le_rfl⟩).ι :=
    restrictLiftedChartMap_ι (α i) hW hV hmWV (hred i)
      (reduceOpen_surjective hπ hI (AX i) (hW.trans (F.source.le_open i)))
  refine { app := fun i W V hW hV h => openApp (β i W V hW hV h)
           overBase := ?_, reduce := ?_, restrict := ?_ }
  · intro i W V hW hV h
    let S := (AX i).liftOpen ⟨W, hW.trans (F.source.le_open i)⟩
    let T := (BY i).liftOpen ⟨V, hV⟩
    have hb : β i W V hW hV h ≫ T.ι ≫ (BY i).lift.g = S.ι ≫ (AX i).lift.g := by
      rw [← Category.assoc, hβ, Category.assoc, Category.assoc, hbase,
        Scheme.homOfLE_ι_assoc]
    change (BY i).lift.g.appLE ⊤ T le_top ≫ openApp (β i W V hW hV h) =
      (AX i).lift.g.appLE ⊤ S le_top
    rw [← Scheme.Opens.ι_comp_appTop_topIso_hom, openApp,
      Category.assoc, Iso.hom_inv_id_assoc, ← Scheme.Hom.comp_appTop_assoc,
      hb, Scheme.Opens.ι_comp_appTop_topIso_hom]
  · intro i W V hW hV h
    have hr : reduceOpen (AX i) (hW.trans (F.source.le_open i)) ≫ β i W V hW hV h =
        mapBetweenOpens m h ≫ reduceOpen (BY i) hV :=
      restrictLiftedChartMap_reduce (α i) hW hV h (hred i)
        (reduceOpen_surjective hπ hI (AX i) (hW.trans (F.source.le_open i)))
    change openApp (β i W V hW hV h) ≫ (AX i).reduce (hW.trans (F.source.le_open i)) =
      (BY i).reduce hV ≫ m.appLE V W h
    rw [← openApp_reduceOpen, openApp_comp, hr, ← openApp_comp, openApp_reduceOpen,
      openApp, appLE_of_openSquare h _ (mapBetweenOpens_ι m h)]
  · intro i W₁ W₂ V₁ V₂ s t hW hV hm₁ hm₂
    let SW := (AX i).liftOpen ⟨F.cover.U i, F.source.le_open i⟩
    let S₂ := (AX i).liftOpen ⟨W₂, hW.trans (F.source.le_open i)⟩
    let S₁ := (AX i).liftOpen ⟨W₁, (s.trans hW).trans (F.source.le_open i)⟩
    let T₂ := (BY i).liftOpen ⟨V₂, hV⟩
    let T₁ := (BY i).liftOpen ⟨V₁, t.trans hV⟩
    let ρX : (S₁ : Scheme.{u}) ⟶ (S₂ : Scheme.{u}) :=
      (AX i).lift.Y.homOfLE ((AX i).liftOpen.monotone s)
    let ρY : (T₁ : Scheme.{u}) ⟶ (T₂ : Scheme.{u}) :=
      (BY i).lift.Y.homOfLE ((BY i).liftOpen.monotone t)
    let j₂ : (S₂ : Scheme.{u}) ⟶ (SW : Scheme.{u}) :=
      (AX i).lift.Y.homOfLE ((AX i).liftOpen.monotone hW)
    let j₁ : (S₁ : Scheme.{u}) ⟶ (SW : Scheme.{u}) :=
      (AX i).lift.Y.homOfLE ((AX i).liftOpen.monotone (s.trans hW))
    have hj : ρX ≫ j₂ = j₁ := by
      rw [← cancel_mono SW.ι]
      simp only [ρX, j₂, j₁, Category.assoc, Scheme.homOfLE_ι]
    have hc : ρX ≫ β i W₂ V₂ hW hV hm₂ =
        β i W₁ V₁ (s.trans hW) (t.trans hV) hm₁ ≫ ρY := by
      rw [← cancel_mono T₂.ι]
      simp only [Category.assoc, ρY, Scheme.homOfLE_ι]
      change ρX ≫ (β i W₂ V₂ hW hV hm₂ ≫ ((BY i).liftOpen ⟨V₂, hV⟩).ι) =
        β i W₁ V₁ (s.trans hW) (t.trans hV) hm₁ ≫ ((BY i).liftOpen ⟨V₁, t.trans hV⟩).ι
      rw [hβ i W₂ V₂ hW hV hm₂, hβ i W₁ V₁ (s.trans hW) (t.trans hV) hm₁]
      exact (Category.assoc ρX j₂ _).symm.trans
        (congrArg (· ≫ α i ≫ ((BY i).liftOpen ⟨J.U (F.target i), le_rfl⟩).ι) hj)
    have hx : openApp ρX = A.res (F.source.index i) s (hW.trans (F.source.le_open i)) :=
      openApp_homOfLE _
    have hy : openApp ρY = B.res (F.target i) t hV := openApp_homOfLE _
    change openApp (β i W₂ V₂ hW hV hm₂) ≫ _ = _ ≫
      openApp (β i W₁ V₁ (s.trans hW) (t.trans hV) hm₁)
    rw [← hx, ← hy, openApp_comp, openApp_comp, hc]

private theorem localMaps_nonempty
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
    {m : X ⟶ Y} (hm : m ≫ (g ≫ σ[π]) = f ≫ σ[π])
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover}
    (F : MorphismCover m K J) (A : LiftAtlas π f K) (B : LiftAtlas π g J) :
    Nonempty (LocalMaps m F A B) := by
  classical
  let AX := fun i => A.chart (F.source.index i)
  let BY := fun i => B.chart (F.target i)
  have hex (i : F.cover.ι) :
      ∃ α : ((AX i).liftOpen ⟨F.cover.U i, F.source.le_open i⟩ : Scheme.{u}) ⟶
          ((BY i).liftOpen ⟨J.U (F.target i), le_rfl⟩ : Scheme.{u}),
        α ≫ ((BY i).liftOpen ⟨J.U (F.target i), le_rfl⟩).ι ≫ (BY i).lift.g =
          ((AX i).liftOpen ⟨F.cover.U i, F.source.le_open i⟩).ι ≫ (AX i).lift.g ∧
        reduceOpen (AX i) (F.source.le_open i) ≫ α =
          mapBetweenOpens m (F.le_preimage i) ≫ reduceOpen (BY i) le_rfl :=
    existsLiftedChartMap hm (AX i) (BY i) (F.source.le_open i) (F.le_preimage i)
      (A.idealSections (F.source.index i) (F.cover.U i) (F.source.le_open i)
        (F.cover.isAffineOpen i))
  choose α hbase hred using hex
  exact ⟨localMapsOfLiftedChartMaps hπ hI F A B α hbase hred⟩

-- A map of lifted section rings acts on the coefficient by its reduction.
private theorem coeff_natural
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
    {m : X ⟶ Y} (hm : m ≫ (g ≫ σ[π]) = f ≫ σ[π])
    {U W : X.Opens} {V Z : Y.Opens}
    {A : ChartLift f π U} {B : ChartLift g π V} {hW : W ≤ U} {hZ : Z ≤ V}
    (a : IdealSections A hW) (b : IdealSections B hZ) (h : W ≤ m ⁻¹ᵁ Z)
    (φ : Γ(B.lift.Y, B.liftOpen ⟨Z, hZ⟩) ⟶ Γ(A.lift.Y, A.liftOpen ⟨W, hW⟩))
    (hbase : B.lift.g.appLE ⊤ (B.liftOpen ⟨Z, hZ⟩) le_top ≫ φ =
      A.lift.g.appLE ⊤ (A.liftOpen ⟨W, hW⟩) le_top)
    (hred : φ ≫ A.reduce hW = B.reduce hZ ≫ m.appLE Z W h) :
    letI := sectionAlg (g ≫ σ[π]) Z
    letI := sectionAlg (f ≫ σ[π]) W
    ∀ v : Γ(Y, Z) ⊗[R'] RingHom.ker π,
      φ.hom (b.coeff v) =
        a.coeff (TensorProduct.map (pullSections m hm h).toLinearMap LinearMap.id v) := by
  letI := sectionAlg (g ≫ σ[π]) Z
  letI := sectionAlg (f ≫ σ[π]) W
  intro v
  letI := sectionAlg B.lift.g (B.liftOpen ⟨Z, hZ⟩)
  letI := sectionAlg A.lift.g (A.liftOpen ⟨W, hW⟩)
  induction v using TensorProduct.inductionOn with
  | tmul x t =>
    obtain ⟨y, rfl⟩ := b.surj x
    have hred' : (pullSections m hm h) ((B.reduce hZ).hom y) =
        (A.reduce hW).hom (φ.hom y) :=
      (ConcreteCategory.congr_hom hred y).symm
    have hbase' : φ.hom (algebraMap R' _ t.val) = algebraMap R' _ t.val :=
      ConcreteCategory.congr_hom hbase ((Scheme.ΓSpecIso (.of R')).inv.hom t.val)
    rw [b.coeff_tmul, map_mul, hbase', TensorProduct.map_tmul]
    change φ.hom y * algebraMap R' _ t.val =
      a.coeff ((pullSections m hm h) ((B.reduce hZ).hom y) ⊗ₜ[R'] t)
    rw [hred', a.coeff_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem exists_pairDerivation
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
    {m : X ⟶ Y} (hm : m ≫ (g ≫ σ[π]) = f ≫ σ[π])
    {U W : X.Opens} {V Z : Y.Opens}
    {A : ChartLift f π U} {B : ChartLift g π V} {hW : W ≤ U} {hZ : Z ≤ V}
    (a : IdealSections A hW) (b : IdealSections B hZ) (h : W ≤ m ⁻¹ᵁ Z)
    (φ ψ : Γ(B.lift.Y, B.liftOpen ⟨Z, hZ⟩) ⟶ Γ(A.lift.Y, A.liftOpen ⟨W, hW⟩))
    (hφ : B.lift.g.appLE ⊤ (B.liftOpen ⟨Z, hZ⟩) le_top ≫ φ =
      A.lift.g.appLE ⊤ (A.liftOpen ⟨W, hW⟩) le_top)
    (hψ : B.lift.g.appLE ⊤ (B.liftOpen ⟨Z, hZ⟩) le_top ≫ ψ =
      A.lift.g.appLE ⊤ (A.liftOpen ⟨W, hW⟩) le_top)
    (rφ : φ ≫ A.reduce hW = B.reduce hZ ≫ m.appLE Z W h)
    (rψ : ψ ≫ A.reduce hW = B.reduce hZ ≫ m.appLE Z W h) :
    ∃ D : derivationsAlongAt (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) h,
      ∀ x, a.coeff (D.val ((B.reduce hZ).hom x)) = φ.hom x - ψ.hom x := by
  letI := sectionAlg (g ≫ σ[π]) Z
  letI := sectionAlg (f ≫ σ[π]) W
  letI := sectionAlg B.lift.g (B.liftOpen ⟨Z, hZ⟩)
  letI := sectionAlg A.lift.g (A.liftOpen ⟨W, hW⟩)
  let s := (B.reduce hZ).hom
  let t := (A.reduce hW).hom
  let pull := (m.appLE Z W h).hom
  let δ := fun x => φ.hom x - ψ.hom x
  have hrφ (x) : t (φ.hom x) = pull (s x) := ConcreteCategory.congr_hom rφ x
  have hrψ (x) : t (ψ.hom x) = pull (s x) := ConcreteCategory.congr_hom rψ x
  have hδ (x) : δ x ∈ Set.range a.coeff := by
    rw [a.range_eq_ker, SetLike.mem_coe, RingHom.mem_ker]
    change t (φ.hom x - ψ.hom x) = 0
    rw [map_sub, hrφ, hrψ, sub_self]
  have hker (x) (hx : s x = 0) : δ x = 0 := by
    have hx' : x ∈ Set.range b.coeff := by
      rw [b.range_eq_ker, SetLike.mem_coe, RingHom.mem_ker]
      exact hx
    obtain ⟨v, rfl⟩ := hx'
    change φ.hom (b.coeff v) - ψ.hom (b.coeff v) = 0
    rw [coeff_natural hm a b h φ hφ rφ, coeff_natural hm a b h ψ hψ rψ, sub_self]
  have hex (y : Γ(Y, Z)) :
      ∃ v : Γ(X, W) ⊗[R'] RingHom.ker π, ∀ x, s x = y → a.coeff v = δ x := by
    obtain ⟨x, rfl⟩ := b.surj y
    obtain ⟨v, hv⟩ := hδ x
    refine ⟨v, fun z hz => hv.trans ?_⟩
    have he := hker (x - z) (by rw [map_sub, hz, sub_self])
    change φ.hom (x - z) - ψ.hom (x - z) = 0 at he
    change φ.hom x - ψ.hom x = φ.hom z - ψ.hom z
    rw [map_sub, map_sub] at he
    exact sub_eq_sub_iff_sub_eq_sub.mpr (sub_eq_zero.mp he)
  choose D hD using hex
  have heval (x) : a.coeff (D (s x)) = δ x := hD _ x rfl
  have hred (r : R') : s (algebraMap R' _ r) = algebraMap R' _ r :=
    ConcreteCategory.congr_hom (chart_reduce_base B hZ) ((Scheme.ΓSpecIso (.of R')).inv.hom r)
  have hφr (r : R') : φ.hom (algebraMap R' _ r) = algebraMap R' _ r :=
    ConcreteCategory.congr_hom hφ ((Scheme.ΓSpecIso (.of R')).inv.hom r)
  have hψr (r : R') : ψ.hom (algebraMap R' _ r) = algebraMap R' _ r :=
    ConcreteCategory.congr_hom hψ ((Scheme.ΓSpecIso (.of R')).inv.hom r)
  let L : Γ(Y, Z) →ₗ[R'] (Γ(X, W) ⊗[R'] RingHom.ker π) :=
    { toFun := D
      map_add' := by
        intro y z
        obtain ⟨x, rfl⟩ := b.surj y
        obtain ⟨w, rfl⟩ := b.surj z
        apply a.injective
        change a.coeff (D (s x + s w)) = a.coeff (D (s x) + D (s w))
        rw [← map_add s, map_add a.coeff, heval, heval, heval]
        simp only [δ, map_add]
        abel
      map_smul' := by
        intro r y
        obtain ⟨x, rfl⟩ := b.surj y
        apply a.injective
        change a.coeff (D (r • s x)) = a.coeff (r • D (s x))
        have he : r • s x = s (algebraMap R' _ r * x) := by
          rw [Algebra.smul_def, map_mul, hred]
        rw [he, map_smul, heval, heval]
        simp only [δ, map_mul, hφr, hψr, Algebra.smul_def, mul_sub] }
  refine ⟨⟨L, ?_⟩, heval⟩
  intro y z
  obtain ⟨x, rfl⟩ := b.surj y
  obtain ⟨w, rfl⟩ := b.surj z
  apply a.injective
  change a.coeff (D (s x * s w)) =
    a.coeff (pull (s x) • D (s w) + pull (s w) • D (s x))
  rw [← map_mul s, map_add, ← hrφ x, ← hrψ w, coeff_mul_lift a, coeff_mul_lift a,
    heval, heval, heval]
  simp only [δ, map_mul, mul_sub, mul_comm (ψ.hom w), sub_mul]
  ring

private theorem chartRestriction_reduce
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} {U W V : X.Opens}
    (A : ChartLift f π U) (hW : W ≤ U) (s : V ≤ W) :
    A.lift.Y.presheaf.map (homOfLE (A.liftOpen.monotone s)).op ≫ A.reduce (s.trans hW) =
      A.reduce hW ≫ X.presheaf.map (homOfLE s).op := by
  simpa only [← openApp_comp, openApp_homOfLE, openApp_reduceOpen] using
    congrArg (fun k => openApp k) (reduceOpen_homOfLE A hW s)

private theorem coeff_restrict
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} {U W V : X.Opens}
    {A : ChartLift f π U} {hW : W ≤ U} {s : V ≤ W}
    (a : IdealSections A hW) (b : IdealSections A (s.trans hW)) :
    letI := sectionAlg (f ≫ σ[π]) W
    ∀ v : Γ(X, W) ⊗[R'] RingHom.ker π,
      (A.lift.Y.presheaf.map (homOfLE (A.liftOpen.monotone s)).op).hom (a.coeff v) =
        b.coeff (restrictIdealCoefficient (f ≫ σ[π]) (RingHom.ker π) s v) := by
  letI := sectionAlg (f ≫ σ[π]) W
  letI := sectionAlg (f ≫ σ[π]) V
  let S := A.liftOpen ⟨W, hW⟩
  let T := A.liftOpen ⟨V, s.trans hW⟩
  let ρ : Γ(A.lift.Y, S) ⟶ Γ(A.lift.Y, T) :=
    A.lift.Y.presheaf.map (homOfLE (A.liftOpen.monotone s)).op
  letI := sectionAlg A.lift.g S
  letI := sectionAlg A.lift.g T
  have hbase (r : R') : ρ.hom (algebraMap R' _ r) = algebraMap R' _ r := by
    have hb : A.lift.g.appLE ⊤ S le_top ≫ ρ = A.lift.g.appLE ⊤ T le_top :=
      A.lift.g.appLE_map le_top (homOfLE (A.liftOpen.monotone s)).op
    exact ConcreteCategory.congr_hom hb ((Scheme.ΓSpecIso (.of R')).inv.hom r)
  intro v
  change ρ.hom (a.coeff v) = _
  induction v using TensorProduct.inductionOn with
  | tmul x i =>
    obtain ⟨y, rfl⟩ := a.surj x
    have hr : (sectionRes (f ≫ σ[π]) s) ((A.reduce hW).hom y) =
        (A.reduce (s.trans hW)).hom (ρ.hom y) :=
      (ConcreteCategory.congr_hom (chartRestriction_reduce A hW s) y).symm
    rw [a.coeff_tmul, map_mul, hbase]
    simp only [restrictIdealCoefficient, TensorProduct.map_tmul, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, hr, b.coeff_tmul]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

open Stacks.CategoryTheory.CechComplex in
private theorem exists_discrepancyCochain
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
    {m : X ⟶ Y} (hm : m ≫ (g ≫ σ[π]) = f ≫ σ[π])
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} {F : MorphismCover m K J}
    {A : LiftAtlas π f K} {B : LiftAtlas π g J}
    (a : LocalMaps m F A B) (e : A.Transitions) (d : B.Transitions) :
    ∃ b : (morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F).X 1,
      a.RepresentsDefect e d b := by
  let M := derivationsAlongPresheaf (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π)
  let Pair (s : Fin 2 → F.cover.ι) := AffinePair m (inter F.opens s)
  let hi {s} (P : Pair s) (i : Fin 2) := P.le_source.trans (leOfHom (interπ F.opens s i)).1
  let ki {s} (P : Pair s) (i : Fin 2) := P.le_target.trans (leOfHom (interπ F.opens s i)).2
  let wi {s} (P : Pair s) (i : Fin 2) := (hi P i).trans (F.source.le_open (s i))
  let AX (s : Fin 2 → F.cover.ι) (i : Fin 2) := A.chart (F.source.index (s i))
  let BY (s : Fin 2 → F.cover.ι) (i : Fin 2) := B.chart (F.target (s i))
  let cA {s} (P : Pair s) :=
    A.idealSections (F.source.index (s 0)) P.source (wi P 0) P.affine_source
  let cB {s} (P : Pair s) :=
    B.idealSections (F.target (s 1)) P.target (ki P 1) P.affine_target
  let α {s} (P : Pair s) (i : Fin 2) := a.app (s i) P.source P.target
    (hi P i) (ki P i) P.le_preimage
  let D {s} (P : Pair s) := (d.app (F.target (s 0)) (F.target (s 1)) P.target
    (ki P 0) (ki P 1)).hom
  let E {s} (P : Pair s) := (e.app (F.source.index (s 0)) (F.source.index (s 1)) P.source
    (wi P 0) (wi P 1)).hom
  let φ {s} (P : Pair s) := D P ≫ α P 0
  let ψ {s} (P : Pair s) := α P 1 ≫ E P
  have hex (s) (P : Pair s) :
      ∃ L : derivationsAlongAt (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π)
          P.le_preimage,
        ∀ x, (cA P).coeff (L.val (((BY s 1).reduce (ki P 1)).hom x)) =
          (φ P).hom x - (ψ P).hom x := by
    refine exists_pairDerivation hm (cA P) (cB P) P.le_preimage (φ P) (ψ P) ?_ ?_ ?_ ?_
    · change _ ≫ (D P ≫ α P 0) = _
      rw [← Category.assoc]
      exact (congrArg (· ≫ α P 0) (d.overBase _ _ _ _ _)).trans (a.overBase _ _ _ _ _ _)
    · change _ ≫ (α P 1 ≫ E P) = _
      rw [← Category.assoc]
      exact (congrArg (· ≫ E P) (a.overBase _ _ _ _ _ _)).trans (e.overBase _ _ _ _ _)
    · change (D P ≫ α P 0) ≫ _ = _
      rw [Category.assoc, a.reduce, ← Category.assoc, d.reduce]
    · change (α P 1 ≫ E P) ≫ _ = _
      rw [Category.assoc, e.reduce, a.reduce]
  choose L hL using hex
  have compat (s) (P Q : Pair s) (u : P.source ≤ Q.source) (v : P.target ≤ Q.target)
      (y : Γ(Y, Q.target)) :
      restrictIdealCoefficient (f ≫ σ[π]) (RingHom.ker π) u ((L s Q).val y) =
        (L s P).val (sectionRes (g ≫ σ[π]) v y) := by
    obtain ⟨x, rfl⟩ := (cB Q).surj y
    let rA i := A.res (F.source.index (s i)) u (wi Q i)
    let rB i := B.res (F.target (s i)) v (ki Q i)
    have hred : (sectionRes (g ≫ σ[π]) v) (((BY s 1).reduce (ki Q 1)).hom x) =
        ((BY s 1).reduce (ki P 1)).hom ((rB 1).hom x) :=
      (ConcreteCategory.congr_hom (chartRestriction_reduce (BY s 1) (ki Q 1) v) x).symm
    have hα (i : Fin 2) : α Q i ≫ rA i = rB i ≫ α P i :=
      a.restrict (s i) _ _ _ _ u v (hi Q i) (ki Q i) P.le_preimage Q.le_preimage
    have hD : D Q ≫ rB 0 = rB 1 ≫ D P :=
      d.restrict _ _ _ _ v (ki Q 0) (ki Q 1)
    have hE : E Q ≫ rA 0 = rA 1 ≫ E P :=
      e.restrict _ _ _ _ u (wi Q 0) (wi Q 1)
    have hφ : φ Q ≫ rA 0 = rB 1 ≫ φ P := by
      dsimp only [φ]
      rw [Category.assoc, hα, ← Category.assoc, hD, Category.assoc]
    have hψ : ψ Q ≫ rA 0 = rB 1 ≫ ψ P := by
      dsimp only [ψ]
      rw [Category.assoc, hE, ← Category.assoc, hα, Category.assoc]
    apply (cA P).injective
    change (cA P).coeff (restrictIdealCoefficient (f ≫ σ[π]) (RingHom.ker π) u
      ((L s Q).val (((BY s 1).reduce (ki Q 1)).hom x))) = _
    rw [← coeff_restrict (s := u) (cA Q) (cA P), hL, hred, hL, map_sub]
    exact congrArg₂ (· - ·) (ConcreteCategory.congr_hom hφ x)
      (ConcreteCategory.congr_hom hψ x)
  let component (s : Fin 2 → F.cover.ι) : M.obj (op (inter F.opens s)) :=
    ⟨L s, compat s⟩
  let componentHom (s : Fin 2 → F.cover.ι) : ModuleCat.of R' R' ⟶
      M.obj (op (inter F.opens s)) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R' _ (component s))
  let lift := Stacks.CategoryTheory.CechComplex.lift F.opens M componentHom
  refine ⟨lift.hom 1, ?_⟩
  intro s P x
  have hp : (cechπ F.opens M 1 s).hom (lift.hom 1) = component s := by
    have h := ConcreteCategory.congr_hom (lift_comp_π F.opens M componentHom s) (1 : R')
    exact h.trans (LinearMap.toSpanSingleton_apply_one R' _ (component s))
  change (φ P).hom x - (ψ P).hom x =
    (cA P).coeff ((((cechπ F.opens M 1 s).hom (lift.hom 1)).val P).val
      (((BY s 1).reduce (ki P 1)).hom x))
  rw [hp]
  exact (hL s P x).symm

private theorem coeff_transition
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} {K : X.OrderedAffineCover}
    {A : LiftAtlas π f K} (e : A.Transitions) (i j : K.ι)
    {W : X.Opens} (hi : W ≤ K.U i) (hj : W ≤ K.U j) (hW : IsAffineOpen W) :
    letI := sectionAlg (f ≫ σ[π]) W
    ∀ v : Γ(X, W) ⊗[R'] RingHom.ker π,
      (e.app i j W hi hj).hom.hom ((A.idealSections j W hj hW).coeff v) =
        (A.idealSections i W hi hW).coeff v := by
  letI := sectionAlg (f ≫ σ[π]) W
  letI := sectionAlg (A.chart j).lift.g ((A.chart j).liftOpen ⟨W, hj⟩)
  letI := sectionAlg (A.chart i).lift.g ((A.chart i).liftOpen ⟨W, hi⟩)
  let φ := (e.app i j W hi hj).hom
  let a := A.idealSections i W hi hW
  let b := A.idealSections j W hj hW
  intro v
  change φ.hom (b.coeff v) = a.coeff v
  induction v using TensorProduct.inductionOn with
  | tmul x t =>
    obtain ⟨y, rfl⟩ := b.surj x
    have hr : ((A.chart i).reduce hi).hom (φ.hom y) = ((A.chart j).reduce hj).hom y :=
      ConcreteCategory.congr_hom (e.reduce i j W hi hj) y
    have hs : φ.hom (algebraMap R' _ t.val) = algebraMap R' _ t.val :=
      ConcreteCategory.congr_hom (e.overBase i j W hi hj)
        ((Scheme.ΓSpecIso (.of R')).inv.hom t.val)
    rw [b.coeff_tmul, map_mul, hs, ← hr, a.coeff_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

open Stacks.CategoryTheory.CechComplex in
private theorem cochain_ext
    {S : Type u} [CommRing S]
    {E ι : Type u} [Category E] [CategoryTheory.Limits.HasFiniteProducts E]
    (U : ι → E) (M : Eᵒᵖ ⥤ ModuleCat.{u} S)
    {n : ℕ} {x y : ((cechComplexFunctor U).obj M).X n}
    (h : ∀ s, (cechπ U M n s).hom x = (cechπ U M n s).hom y) : x = y := by
  let fx := ModuleCat.ofHom (LinearMap.toSpanSingleton S _ x)
  let fy := ModuleCat.ofHom (LinearMap.toSpanSingleton S _ y)
  have he : fx = fy := by
    apply Stacks.CategoryTheory.CechComplex.hom_ext U M
    intro s
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (cechπ U M n s).hom (r • x) = (cechπ U M n s).hom (r • y)
    rw [map_smul, map_smul, h]
  exact (LinearMap.toSpanSingleton_apply_one S _ x).symm.trans
    ((ConcreteCategory.congr_hom he (1 : S)).trans (LinearMap.toSpanSingleton_apply_one S _ y))

open Stacks.CategoryTheory.CechComplex in
private def affinePair_face
    {X Y : Scheme.{u}} {m : X ⟶ Y} {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover}
    {F : MorphismCover m K J} {n : ℕ} {s : Fin (n + 2) → F.cover.ι}
    (P : AffinePair m (inter F.opens s)) (i : Fin (n + 2)) :
    AffinePair m (inter F.opens (s ∘ i.succAbove)) :=
  { P with
    le_source := P.le_source.trans (leOfHom (interMap F.opens s i.succAbove)).1
    le_target := P.le_target.trans (leOfHom (interMap F.opens s i.succAbove)).2 }

open Stacks.CategoryTheory.CechComplex in
private theorem along_d_one_eval
    {S : Type u} [CommRing S] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of S)} {q : Y ⟶ Spec (.of S)} {m : X ⟶ Y}
    (I : Type u) [AddCommGroup I] [Module S I]
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} (F : MorphismCover m K J)
    (s : Fin 3 → F.cover.ι) (P : AffinePair m (inter F.opens s))
    (b : (morphismCech (p := p) (q := q) m I F).X 1) (x : Γ(Y, P.target)) :
    let M := derivationsAlongPresheaf (p := p) (q := q) m I
    letI := sectionAlg p P.source
    let face (i : Fin 3) : Γ(X, P.source) ⊗[S] I :=
      (((cechπ F.opens M 1 (s ∘ i.succAbove)).hom b).val (affinePair_face P i)).val x
    (((cechπ F.opens M 2 s).hom (((morphismCech (p := p) (q := q) m I F).d 1 2).hom b)).val
      P).val x = face 0 - face 1 + face 2 := by
  dsimp only
  let M := derivationsAlongPresheaf (p := p) (q := q) m I
  let face (i : Fin 3) := cechπ F.opens M 1 (s ∘ i.succAbove) ≫
    M.map (@Quiver.Hom.op _ (Preorder.smallCategory (X.Opens × Y.Opens)).toQuiver _ _
      (interMap F.opens s i.succAbove))
  have h := d_comp_π F.opens M 1 s
  rw [Fin.sum_univ_three] at h
  change _ = (1 : ℤ) • face 0 + (-1 : ℤ) • face 1 + (1 : ℤ) • face 2 at h
  simp only [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg] at h
  have h' := ConcreteCategory.congr_hom h b
  exact congrArg (fun D : M.obj (op (inter F.opens s)) => (D.val P).val x) h'

private theorem signed_boundary_of_evaluations
    {G H : Type u} [AddCommGroup G] [AddCommGroup H] (c : G →+ H) (hc : Function.Injective c)
    (boundary target source r₀ r₁ r₂ : G) (u₀ u₁ u₂ u₃ u₄ : H)
    (hBoundary : boundary = r₀ - r₁ + r₂)
    (h₀ : u₀ - u₁ = c r₀) (h₁ : u₂ - u₃ = c r₁) (h₂ : u₄ - u₀ = c r₂)
    (hTarget : u₄ - u₂ = c target) (hSource : u₁ - u₃ = c source) :
    boundary = target - source := by
  apply hc
  rw [hBoundary, map_add, map_sub, map_sub, ← h₀, ← h₁, ← h₂, ← hTarget, ← hSource]
  abel

section TripleOverlap

open Stacks.CategoryTheory.CechComplex

variable {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
variable {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
variable {m : X ⟶ Y} (hm : m ≫ (g ≫ σ[π]) = f ≫ σ[π])
variable {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} {F : MorphismCover m K J}
variable {A : LiftAtlas π f K} {B : LiftAtlas π g J}
variable (a : LocalMaps m F A B) (e : A.Transitions) (d : B.Transitions)
variable (s : Fin 3 → F.cover.ι) (P : AffinePair m (inter F.opens s))

private abbrev tripleSourceBound (i : Fin 3) : P.source ≤ F.cover.U (s i) :=
  P.le_source.trans (leOfHom (interπ F.opens s i)).1

private abbrev tripleTargetBound (i : Fin 3) : P.target ≤ J.U (F.target (s i)) :=
  P.le_target.trans (leOfHom (interπ F.opens s i)).2

local notation "p₀" => f ≫ σ[π]
local notation "q₀" => g ≫ σ[π]
local notation "I" => RingHom.ker π
local notation "M" => derivationsAlongPresheaf (p := p₀) (q := q₀) m I
local notation "C" => morphismCech (p := p₀) (q := q₀) m I F
local notation "hi[" i "]" => tripleSourceBound s P i
local notation "ki[" i "]" => tripleTargetBound s P i
local notation "wi[" i "]" => le_trans (hi[i]) (F.source.le_open (s i))
local notation "α[" i "]" => a.app (s i) P.source P.target (hi[i]) (ki[i]) P.le_preimage
local notation "E[" i "," j "]" =>
  Iso.hom (e.app (F.source.index (s i)) (F.source.index (s j)) P.source (wi[i]) (wi[j]))
local notation "D[" i "," j "]" =>
  Iso.hom (d.app (F.target (s i)) (F.target (s j)) P.target (ki[i]) (ki[j]))
local notation "cA[" i "]" =>
  A.idealSections (F.source.index (s i)) P.source (wi[i]) P.affine_source
local notation "cB[" i "]" => B.idealSections (F.target (s i)) P.target (ki[i]) P.affine_target
local notation "rY[" i "]" => ChartLift.reduce (B.chart (F.target (s i))) (ki[i])
local notation "ev[" v "]" => Subtype.val (Subtype.val (ModuleCat.Hom.hom (cechπ F.opens M 2 s) v) P)
local notation "face[" b "," i "]" =>
  Subtype.val (Subtype.val (ModuleCat.Hom.hom (cechπ F.opens M 1
    (s ∘ Fin.succAbove (i : Fin 3))) b) (affinePair_face P i))

private theorem discrepancy_face_transport_at (b : (C).X 1) (hb : a.RepresentsDefect e d b)
    (x : B.ring (F.target (s 2)) (ki[2])) :
    let y := (rY[2]).hom x
    (E[0,1]).hom ((α[1]).hom ((D[1,2]).hom x)) -
        (E[0,1]).hom ((E[1,2]).hom ((α[2]).hom x)) = (cA[0]).coeff (face[b,0] y) ∧
      (α[0]).hom ((D[0,2]).hom x) - (E[0,2]).hom ((α[2]).hom x) =
        (cA[0]).coeff (face[b,1] y) ∧
      (α[0]).hom ((D[0,1]).hom ((D[1,2]).hom x)) -
        (E[0,1]).hom ((α[1]).hom ((D[1,2]).hom x)) = (cA[0]).coeff (face[b,2] y) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have h12 : (α[1]).hom ((D[1,2]).hom x) - (E[1,2]).hom ((α[2]).hom x) =
        (cA[1]).coeff (face[b,0] ((rY[2]).hom x)) :=
      hb (s ∘ (0 : Fin 3).succAbove) (affinePair_face P 0) x
    rw [← map_sub, h12]
    exact coeff_transition e (F.source.index (s 0)) (F.source.index (s 1))
      (wi[0]) (wi[1]) P.affine_source (face[b,0] ((rY[2]).hom x))
  · exact hb (s ∘ (1 : Fin 3).succAbove) (affinePair_face P 1) x
  · have h := hb (s ∘ (2 : Fin 3).succAbove) (affinePair_face P 2) ((D[1,2]).hom x)
    change _ = (cA[0]).coeff (face[b,2] ((rY[1]).hom ((D[1,2]).hom x))) at h
    have hr : (rY[1]).hom ((D[1,2]).hom x) = (rY[2]).hom x :=
      ConcreteCategory.congr_hom (d.reduce (F.target (s 1)) (F.target (s 2))
        P.target (ki[1]) (ki[2])) x
    rwa [hr] at h

private theorem target_triple_defect_after_map
    (zy : (derivationCech q₀ I J).cycles 2) (hy : d.RepresentsDefect zy)
    (T : ComparisonMaps m hm I F) (x : B.ring (F.target (s 2)) (ki[2])) :
    let by' := ((derivationCech q₀ I J).iCycles 2).hom zy
    (α[0]).hom ((D[0,1]).hom ((D[1,2]).hom x)) - (α[0]).hom ((D[0,2]).hom x) =
      (cA[0]).coeff (ev[(T.target.f 2).hom by'] ((rY[2]).hom x)) := by
  dsimp only
  have hd := hy (F.target ∘ s) P.target (P.le_target.trans (F.targetTupleLE s))
    P.affine_target (ki[0]) (ki[1]) (ki[2]) x
  change (D[0,1]).hom ((D[1,2]).hom x) - (D[0,2]).hom x = (cB[0]).coeff _ at hd
  rw [← map_sub, hd, coeff_natural hm (cA[0]) (cB[0]) P.le_preimage (α[0])
    (a.overBase (s 0) P.source P.target (hi[0]) (ki[0]) P.le_preimage)
    (a.reduce (s 0) P.source P.target (hi[0]) (ki[0]) P.le_preimage)]
  exact congrArg (cA[0]).coeff (T.target_apply 2 s P (((derivationCech q₀ I J).iCycles 2).hom zy) ((rY[2]).hom x)).symm

private theorem source_triple_defect_before_map
    (zx : (derivationCech p₀ I K).cycles 2) (hx : e.RepresentsDefect zx)
    (T : ComparisonMaps m hm I F) (x : B.ring (F.target (s 2)) (ki[2])) :
    let bx := ((derivationCech p₀ I K).iCycles 2).hom zx
    (E[0,1]).hom ((E[1,2]).hom ((α[2]).hom x)) - (E[0,2]).hom ((α[2]).hom x) =
      (cA[0]).coeff (ev[(T.source.f 2).hom bx] ((rY[2]).hom x)) := by
  dsimp only
  let y := (rY[2]).hom x
  let bx := ((derivationCech p₀ I K).iCycles 2).hom zx
  let rX := (A.chart (F.source.index (s 2))).reduce (wi[2])
  have hr : rX.hom ((α[2]).hom x) = (m.appLE P.target P.source P.le_preimage).hom y :=
    ConcreteCategory.congr_hom (a.reduce (s 2) P.source P.target
      (hi[2]) (ki[2]) P.le_preimage) x
  let hW := (P.le_source.trans (F.refinedTupleLE s)).trans
    (leOfHom (F.source.tupleRestriction s))
  have hd := hx (F.source.index ∘ s) P.source hW P.affine_source (wi[0]) (wi[1]) (wi[2])
    ((α[2]).hom x)
  have hc := T.source_apply 2 s P bx y
  change ev[(T.source.f 2).hom bx] y = _ at hc
  rw [refinement_eval p₀ I F.source 2 s bx P.source
    (P.le_source.trans (F.refinedTupleLE s)) P.affine_source] at hc
  change _ = (cA[0]).coeff (((cechπ K.U (derivationPresheaf p₀ I) 2
    (F.source.index ∘ s)).hom bx).val ⟨P.source, hW, P.affine_source⟩
    (rX.hom ((α[2]).hom x))) at hd
  rw [hr] at hd
  exact hd.trans (congrArg (cA[0]).coeff hc.symm)

private theorem discrepancy_boundary_liftedSection
    (zx : (derivationCech p₀ I K).cycles 2) (zy : (derivationCech q₀ I J).cycles 2)
    (hx : e.RepresentsDefect zx) (hy : d.RepresentsDefect zy)
    (T : ComparisonMaps m hm I F) (b : (C).X 1) (hb : a.RepresentsDefect e d b)
    (x : B.ring (F.target (s 2)) (ki[2])) :
    let bx := ((derivationCech p₀ I K).iCycles 2).hom zx
    let by' := ((derivationCech q₀ I J).iCycles 2).hom zy
    let y := (rY[2]).hom x
    ev[((C).d 1 2).hom b] y = ev[(T.target.f 2).hom by' - (T.source.f 2).hom bx] y := by
  dsimp only
  let bx := ((derivationCech p₀ I K).iCycles 2).hom zx
  let by' := ((derivationCech q₀ I J).iCycles 2).hom zy
  let y := (rY[2]).hom x
  have hSub : ev[(T.target.f 2).hom by' - (T.source.f 2).hom bx] y =
      ev[(T.target.f 2).hom by'] y - ev[(T.source.f 2).hom bx] y := by
    simp only [map_sub]
    rfl
  obtain ⟨h₀, h₁, h₂⟩ := discrepancy_face_transport_at a e d s P b hb x
  exact (signed_boundary_of_evaluations (cA[0]).coeff.toAddMonoidHom (cA[0]).injective
    (ev[((C).d 1 2).hom b] y) (ev[(T.target.f 2).hom by'] y) (ev[(T.source.f 2).hom bx] y)
    (face[b,0] y) (face[b,1] y) (face[b,2] y)
    ((E[0,1]).hom ((α[1]).hom ((D[1,2]).hom x)))
    ((E[0,1]).hom ((E[1,2]).hom ((α[2]).hom x)))
    ((α[0]).hom ((D[0,2]).hom x)) ((E[0,2]).hom ((α[2]).hom x))
    ((α[0]).hom ((D[0,1]).hom ((D[1,2]).hom x)))
    (along_d_one_eval I F s P b y) h₀ h₁ h₂
    (target_triple_defect_after_map hm a d s P zy hy T x)
    (source_triple_defect_before_map hm a e s P zx hx T x)).trans hSub.symm

end TripleOverlap

open Stacks.CategoryTheory.CechComplex in
private theorem discrepancy_boundary
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
    {m : X ⟶ Y} (hm : m ≫ (g ≫ σ[π]) = f ≫ σ[π])
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} {F : MorphismCover m K J}
    {A : LiftAtlas π f K} {B : LiftAtlas π g J}
    (a : LocalMaps m F A B) (e : A.Transitions) (d : B.Transitions)
    (zx : (derivationCech (f ≫ σ[π]) (RingHom.ker π) K).cycles 2)
    (zy : (derivationCech (g ≫ σ[π]) (RingHom.ker π) J).cycles 2)
    (hx : e.RepresentsDefect zx) (hy : d.RepresentsDefect zy)
    (T : ComparisonMaps m hm (RingHom.ker π) F)
    (b : (morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F).X 1)
    (hb : a.RepresentsDefect e d b) :
    let CX := derivationCech (f ≫ σ[π]) (RingHom.ker π) K
    let CY := derivationCech (g ≫ σ[π]) (RingHom.ker π) J
    let C := morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F
    (C.d 1 2).hom b = (T.target.f 2).hom ((CY.iCycles 2).hom zy) -
      (T.source.f 2).hom ((CX.iCycles 2).hom zx) := by
  dsimp only
  let p := f ≫ σ[π]
  let q := g ≫ σ[π]
  let M := derivationsAlongPresheaf (p := p) (q := q) m (RingHom.ker π)
  apply cochain_ext F.opens M
  intro s
  apply Subtype.ext
  funext P
  letI := sectionAlg p P.source
  letI := sectionAlg q P.target
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (B.idealSections (F.target (s 2)) P.target
    (tripleTargetBound s P 2) P.affine_target).surj y
  exact discrepancy_boundary_liftedSection hm a e d s P zx zy hx hy T b hb x

private theorem cycle_of_d_eq_zero
    {S : Type u} [CommRing S] (C : CochainComplex (ModuleCat.{u} S) ℕ)
    (n : ℕ) (x : C.X n) (hx : (C.d n (n + 1)).hom x = 0) :
    ∃ z : C.cycles n, (C.iCycles n).hom z = x := by
  let k := ModuleCat.ofHom (LinearMap.toSpanSingleton S (C.X n) x)
  have hk : k ≫ C.d n (n + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (C.d n (n + 1)).hom (r • x) = 0
    rw [map_smul, hx, smul_zero]
  have hn : (ComplexShape.up ℕ).next n = n + 1 :=
    (ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl)
  refine ⟨(C.liftCycles k (n + 1) hn hk).hom 1, ?_⟩
  exact (ConcreteCategory.congr_hom (C.liftCycles_i k (n + 1) hn hk) (1 : S)).trans
    (LinearMap.toSpanSingleton_apply_one S _ x)

private theorem cocycle_represents_zero
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} {K : X.OrderedAffineCover}
    {A : LiftAtlas π f K} (e : A.Transitions) (he : e.IsCocycle) :
    e.RepresentsDefect 0 := by
  intro s W h hW hi hj hk x
  dsimp only
  have hc := ConcreteCategory.congr_hom (he (s 0) (s 1) (s 2) W hi hj hk) x
  rw [show (e.app (s 0) (s 1) W hi hj).hom.hom ((e.app (s 1) (s 2) W hj hk).hom.hom x) =
    (e.app (s 0) (s 2) W hi hk).hom.hom x from hc, sub_self, map_zero, map_zero]
  change 0 = (A.idealSections (s 0) W hi hW).coeff
    ((0 : derivationsOn (f ≫ σ[π]) (RingHom.ker π) (inter K.U s)).val
      ⟨W, h, hW⟩ (((A.chart (s 2)).reduce hk).hom x))
  simp only [Submodule.coe_zero, Pi.zero_apply, zero_apply, map_zero]

private theorem exists_discrepancyCycle
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
    {m : X ⟶ Y} (hm : m ≫ (g ≫ σ[π]) = f ≫ σ[π])
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} {F : MorphismCover m K J}
    {A : LiftAtlas π f K} {B : LiftAtlas π g J}
    (a : LocalMaps m F A B) (e : A.Transitions) (d : B.Transitions)
    (he : e.IsCocycle) (hd : d.IsCocycle) :
    let C := morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F
    ∃ z : C.cycles 1, a.RepresentsDefect e d ((C.iCycles 1).hom z) := by
  dsimp only
  let C := morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F
  obtain ⟨b, hb⟩ := exists_discrepancyCochain hm a e d
  have hz : (C.d 1 2).hom b = 0 := by
    rw [discrepancy_boundary hm a e d 0 0 (cocycle_represents_zero e he)
      (cocycle_represents_zero d hd) (comparisonMaps m hm (RingHom.ker π) F) b hb]
    simp only [map_zero, sub_self]
  obtain ⟨z, hz⟩ := cycle_of_d_eq_zero C 1 b hz
  exact ⟨z, by rw [hz]; exact hb⟩

open Stacks.CategoryTheory.CechComplex in
private theorem discrepancyCochain_unique
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
    {m : X ⟶ Y} {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover}
    {F : MorphismCover m K J} {A : LiftAtlas π f K} {B : LiftAtlas π g J}
    (a : LocalMaps m F A B) (e : A.Transitions) (d : B.Transitions)
    {b b' : (morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F).X 1}
    (hb : a.RepresentsDefect e d b) (hb' : a.RepresentsDefect e d b') : b = b' := by
  let M := derivationsAlongPresheaf (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π)
  apply cochain_ext F.opens M
  intro s
  apply Subtype.ext
  funext P
  letI := sectionAlg (f ≫ σ[π]) P.source
  letI := sectionAlg (g ≫ σ[π]) P.target
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  let kj := P.le_target.trans (leOfHom (interπ F.opens s 1)).2
  let wi := (P.le_source.trans (leOfHom (interπ F.opens s 0)).1).trans (F.source.le_open (s 0))
  obtain ⟨x, rfl⟩ := (B.idealSections (F.target (s 1)) P.target kj P.affine_target).surj y
  exact (A.idealSections (F.source.index (s 0)) P.source wi P.affine_source).injective
    ((hb s P x).symm.trans (hb' s P x))

private def addDerivationToRingMap {S T : Type u} [CommRing S] [CommRing T]
    (φ : S →+* T) (δ : S →+ T) (hOne : δ 1 = 0)
    (hProduct : ∀ x y, δ (x * y) = φ x * δ y + φ y * δ x)
    (hSquare : ∀ x y, δ x * δ y = 0) : S →+* T where
  toFun x := φ x + δ x
  map_zero' := by simp only [map_zero, add_zero]
  map_one' := by simp only [map_one, hOne, add_zero]
  map_add' x y := by simp only [map_add, add_add_add_comm]
  map_mul' x y := by
    change φ (x * y) + δ (x * y) = (φ x + δ x) * (φ y + δ y)
    rw [map_mul, hProduct, add_mul, mul_add, mul_add, hSquare]
    ring

private theorem exists_corrected_affine_map
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
    {m : X ⟶ Y} {U W : X.Opens} {V Z : Y.Opens}
    {A : ChartLift f π U} {B : ChartLift g π V} {hW : W ≤ U} {hZ : Z ≤ V}
    (a : IdealSections A hW) (h : W ≤ m ⁻¹ᵁ Z)
    (D : derivationsAlongAt (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) h)
    (φ : Γ(B.lift.Y, B.liftOpen ⟨Z, hZ⟩) ⟶ Γ(A.lift.Y, A.liftOpen ⟨W, hW⟩))
    (hφ : B.lift.g.appLE ⊤ (B.liftOpen ⟨Z, hZ⟩) le_top ≫ φ =
      A.lift.g.appLE ⊤ (A.liftOpen ⟨W, hW⟩) le_top)
    (rφ : φ ≫ A.reduce hW = B.reduce hZ ≫ m.appLE Z W h) :
    ∃ ψ : Γ(B.lift.Y, B.liftOpen ⟨Z, hZ⟩) ⟶ Γ(A.lift.Y, A.liftOpen ⟨W, hW⟩),
      (∀ x, ψ.hom x = φ.hom x + a.coeff (D.val ((B.reduce hZ).hom x))) ∧
      B.lift.g.appLE ⊤ (B.liftOpen ⟨Z, hZ⟩) le_top ≫ ψ =
        A.lift.g.appLE ⊤ (A.liftOpen ⟨W, hW⟩) le_top ∧
      ψ ≫ A.reduce hW = B.reduce hZ ≫ m.appLE Z W h := by
  letI := sectionAlg (g ≫ σ[π]) Z
  letI := sectionAlg (f ≫ σ[π]) W
  letI := sectionAlg B.lift.g (B.liftOpen ⟨Z, hZ⟩)
  letI := sectionAlg A.lift.g (A.liftOpen ⟨W, hW⟩)
  let s := (B.reduce hZ).hom
  let t := (A.reduce hW).hom
  let pull := (m.appLE Z W h).hom
  let δ := a.coeff.toAddMonoidHom.comp (D.val.toAddMonoidHom.comp s.toAddMonoidHom)
  have hr (x) : t (φ.hom x) = pull (s x) := ConcreteCategory.congr_hom rφ x
  have hker (v : Γ(X, W) ⊗[R'] RingHom.ker π) : t (a.coeff v) = 0 := by
    have hv : a.coeff v ∈ Set.range a.coeff := ⟨v, rfl⟩
    rw [a.range_eq_ker] at hv
    exact RingHom.mem_ker.mp hv
  have hLeibniz (x y : Γ(Y, Z)) :
      D.val (x * y) = pull x • D.val y + pull y • D.val x := D.property x y
  have hDOne : D.val 1 = 0 := by
    have hh := hLeibniz 1 1
    simp only [one_mul, map_one, one_smul] at hh
    exact add_right_cancel (hh.symm.trans (zero_add _).symm)
  have hOne : δ 1 = 0 := by
    change a.coeff (D.val (s 1)) = 0
    rw [map_one, hDOne, map_zero]
  have hProduct (x y) : δ (x * y) = φ.hom x * δ y + φ.hom y * δ x := by
    change a.coeff (D.val (s (x * y))) =
      φ.hom x * a.coeff (D.val (s y)) + φ.hom y * a.coeff (D.val (s x))
    rw [map_mul, hLeibniz, map_add, ← hr x, ← hr y, coeff_mul_lift a, coeff_mul_lift a]
  have hSquare (x y) : δ x * δ y = 0 := by
    change a.coeff (D.val (s x)) * a.coeff (D.val (s y)) = 0
    rw [← coeff_mul_lift a, hker, zero_smul, map_zero]
  let ψ := CommRingCat.ofHom (addDerivationToRingMap φ.hom δ hOne hProduct hSquare)
  refine ⟨ψ, fun _ => rfl, ?_, ?_⟩
  · rw [← cancel_epi (Scheme.ΓSpecIso (.of R')).inv, ← Category.assoc]
    apply CommRingCat.Hom.ext
    apply RingHom.ext
    intro r
    have hBase : φ.hom (algebraMap R' _ r) = algebraMap R' _ r :=
      ConcreteCategory.congr_hom hφ ((Scheme.ΓSpecIso (.of R')).inv.hom r)
    have hReduce : s (algebraMap R' _ r) = algebraMap R' _ r :=
      ConcreteCategory.congr_hom (chart_reduce_base B hZ) ((Scheme.ΓSpecIso (.of R')).inv.hom r)
    have hD : D.val (algebraMap R' _ r) = 0 := by
      have hr : r • (1 : Γ(Y, Z)) = algebraMap R' _ r := by
        rw [Algebra.smul_def, mul_one]
      rw [← hr, map_smul, hDOne, smul_zero]
    change φ.hom (algebraMap R' _ r) + a.coeff (D.val (s (algebraMap R' _ r))) =
      algebraMap R' _ r
    rw [hBase, hReduce, hD, map_zero, add_zero]
  · apply CommRingCat.Hom.ext
    apply RingHom.ext
    intro x
    change t (φ.hom x + a.coeff (D.val (s x))) = pull (s x)
    rw [map_add, hker, add_zero, hr]

private noncomputable def mapFromSections
    {X Y : Scheme.{u}} {W : X.Opens} {V : Y.Opens} (hV : IsAffineOpen V)
    (φ : Γ(Y, V) ⟶ Γ(X, W)) : (W : Scheme.{u}) ⟶ (V : Scheme.{u}) :=
  W.toSpecΓ ≫ Spec.map φ ≫ hV.isoSpec.inv

private theorem openApp_mapFromSections
    {X Y : Scheme.{u}} {W : X.Opens} {V : Y.Opens} (hV : IsAffineOpen V)
    (φ : Γ(Y, V) ⟶ Γ(X, W)) : openApp (mapFromSections hV φ) = φ := by
  have h : (mapFromSections hV φ).appTop ≫ W.topIso.hom = V.topIso.hom ≫ φ := by
    simp only [mapFromSections, Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_inv_appTop,
      Scheme.Opens.toSpecΓ_appTop, Category.assoc, Scheme.ΓSpecIso_naturality_assoc,
      Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
  rw [openApp, h, Iso.inv_hom_id_assoc]

private theorem openApp_injective
    {X Y : Scheme.{u}} {W : X.Opens} {V : Y.Opens} (hV : IsAffineOpen V) :
    Function.Injective (openApp (W := W) (V := V)) := by
  intro a b hab
  letI : IsAffine (V : Scheme.{u}) := hV
  apply appTop_ext_affine
  rw [openApp, openApp, ← Category.assoc, ← Category.assoc, cancel_mono, cancel_epi] at hab
  exact hab

private theorem range_openChartEmbedding {X Z : Scheme.{u}} (j : X ⟶ Z)
    [IsOpenImmersion j] (U : X.Opens) :
    Set.range (U.ι ≫ j) = ((j ''ᵁ U : Z.Opens) : Set Z) := by
  change (((U.ι ≫ j).opensRange : Z.Opens) : Set Z) = _
  rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]

private noncomputable def openAppIso
    {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
    (α : (U : Scheme.{u}) ≅ (V : Scheme.{u})) : Γ(Y, V) ≅ Γ(X, U) where
  hom := openApp α.hom
  inv := openApp α.inv
  hom_inv_id := by
    rw [openApp_comp, α.inv_hom_id]
    simp only [openApp, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id]
  inv_hom_id := by
    rw [openApp_comp, α.hom_inv_id]
    simp only [openApp, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id]

private theorem exists_realized_overlap_iso
    {X Y Z : Scheme.{u}} (j : X ⟶ Z) (k : Y ⟶ Z)
    [IsOpenImmersion j] [IsOpenImmersion k] (U : X.Opens) (V : Y.Opens)
    (h : j ''ᵁ U = k ''ᵁ V) (E : Γ(Y, V) ⟶ Γ(X, U))
    (hE : k.appLE (j ''ᵁ U) V (by rw [h, k.preimage_image_eq]) ≫ E =
      j.appLE (j ''ᵁ U) U (by rw [j.preimage_image_eq])) :
    ∃ α : (U : Scheme.{u}) ≅ (V : Scheme.{u}),
      α.hom ≫ V.ι ≫ k = U.ι ≫ j ∧ openApp α.hom = E := by
  let W := j ''ᵁ U
  have hr : Set.range (U.ι ≫ j) = Set.range (V.ι ≫ k) := by
    rw [range_openChartEmbedding, range_openChartEmbedding, h]
  let α := IsOpenImmersion.isoOfRangeEq (U.ι ≫ j) (V.ι ≫ k) hr
  have hα : α.hom ≫ V.ι ≫ k = U.ι ≫ j := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr
  have ht : Set.range (V.ι ≫ k) = Set.range W.ι := by
    rw [← hr, range_openChartEmbedding, Scheme.Opens.range_ι]
  let τ := IsOpenImmersion.isoOfRangeEq (V.ι ≫ k) W.ι ht
  have hτ : τ.hom ≫ W.ι = V.ι ≫ k := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ ht
  have hατ : (α.hom ≫ τ.hom) ≫ W.ι = U.ι ≫ j := by
    rw [Category.assoc, hτ, hα]
  have hV : V ≤ k ⁻¹ᵁ W := by change V ≤ k ⁻¹ᵁ (j ''ᵁ U); rw [h, k.preimage_image_eq]
  have hU : U ≤ j ⁻¹ᵁ W := by change U ≤ j ⁻¹ᵁ (j ''ᵁ U); rw [j.preimage_image_eq]
  have hτapp : openApp τ.hom = k.appLE W V hV := by
    rw [openApp, appLE_of_openSquare hV _ hτ]
  have hατapp : openApp (α.hom ≫ τ.hom) = j.appLE W U hU := by
    rw [openApp, appLE_of_openSquare hU _ hατ]
  letI : IsIso (openApp τ.hom) := (openAppIso τ).isIso_hom
  refine ⟨α, hα, ?_⟩
  rw [← cancel_epi (openApp τ.hom), openApp_comp, hατapp, hτapp]
  exact hE.symm

private theorem openApp_mapBetweenOpens {X Y : Scheme.{u}} (m : X ⟶ Y)
    {W : X.Opens} {V : Y.Opens} (h : W ≤ m ⁻¹ᵁ V) :
    openApp (mapBetweenOpens m h) = m.appLE V W h := by
  rw [openApp, appLE_of_openSquare h _ (mapBetweenOpens_ι m h)]

private theorem reduceOpen_realization_comp
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} {U W : X.Opens}
    (A : ChartLift f π U) {L : MarkedSmoothLift f π}
    (j : A.lift.Y ⟶ L.Y)
    (hj : A.lift.reduction ≫ j = U.ι ≫ L.reduction) (hW : W ≤ U) :
    reduceOpen A hW ≫ (A.liftOpen ⟨W, hW⟩).ι ≫ j = W.ι ≫ L.reduction := by
  rw [← Category.assoc, reduceOpen_ι, Category.assoc, hj, Scheme.homOfLE_ι_assoc]

private theorem exists_chartMap_from_markedMorphism
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
    {m : X ⟶ Y} {U W : X.Opens} {V Z : Y.Opens}
    {A : ChartLift f π U} {B : ChartLift g π V}
    {LX : MarkedSmoothLift f π} {LY : MarkedSmoothLift g π}
    (φ : MarkedMorphism m LX LY)
    (jX : A.lift.Y ⟶ LX.Y) (jY : B.lift.Y ⟶ LY.Y) [IsOpenImmersion jY]
    (gX : jX ≫ LX.g = A.lift.g) (gY : jY ≫ LY.g = B.lift.g)
    (rX : A.lift.reduction ≫ jX = U.ι ≫ LX.reduction)
    (rY : B.lift.reduction ≫ jY = V.ι ≫ LY.reduction)
    (hW : W ≤ U) (hZ : Z ≤ V) (h : W ≤ m ⁻¹ᵁ Z) :
    let S := A.liftOpen ⟨W, hW⟩
    let T := B.liftOpen ⟨Z, hZ⟩
    ∃ α : (S : Scheme.{u}) ⟶ (T : Scheme.{u}),
      α ≫ T.ι ≫ jY = S.ι ≫ jX ≫ φ.hom ∧
      α ≫ T.ι ≫ B.lift.g = S.ι ≫ A.lift.g ∧
      reduceOpen A hW ≫ α = mapBetweenOpens m h ≫ reduceOpen B hZ := by
  let S := A.liftOpen ⟨W, hW⟩
  let T := B.liftOpen ⟨Z, hZ⟩
  let τ := T.ι ≫ jY
  let γ := S.ι ≫ jX ≫ φ.hom
  let β := mapBetweenOpens m h ≫ reduceOpen B hZ
  have hBaseX := reduceOpen_realization_comp A jX rX hW
  have hBaseY : reduceOpen B hZ ≫ τ = Z.ι ≫ LY.reduction :=
    reduceOpen_realization_comp B jY rY hZ
  have hred : reduceOpen A hW ≫ γ = β ≫ τ := by
    calc
      reduceOpen A hW ≫ γ = (reduceOpen A hW ≫ S.ι ≫ jX) ≫ φ.hom := by
        simp only [γ, Category.assoc]
      _ = W.ι ≫ m ≫ LY.reduction := by rw [hBaseX, Category.assoc, φ.reduce]
      _ = (mapBetweenOpens m h ≫ Z.ι) ≫ LY.reduction := by
        rw [mapBetweenOpens_ι, Category.assoc]
      _ = mapBetweenOpens m h ≫ (reduceOpen B hZ ≫ τ) :=
        (Category.assoc _ _ _).trans (congrArg (mapBetweenOpens m h ≫ ·) hBaseY.symm)
      _ = β ≫ τ := (Category.assoc _ _ _).symm
  have hr := range_subset_of_surjective_square (reduceOpen_surjective hπ hI A hW) hred
  let α := IsOpenImmersion.lift τ γ hr
  have hα : α ≫ τ = γ := IsOpenImmersion.lift_fac _ _ hr
  refine ⟨α, hα, ?_, ?_⟩
  · calc
      α ≫ T.ι ≫ B.lift.g = (α ≫ τ) ≫ LY.g := by
        simp only [τ, Category.assoc, gY]
      _ = S.ι ≫ A.lift.g := by
        rw [hα]
        change (S.ι ≫ jX ≫ φ.hom) ≫ LY.g = S.ι ≫ A.lift.g
        rw [Category.assoc, Category.assoc, φ.overBase, gX]
  · rw [← cancel_mono τ, Category.assoc, hα, hred]

private theorem markedReduction_bijective
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} (L : MarkedSmoothLift f π) :
    Function.Bijective L.reduction := by
  haveI : Surjective σ[π] := specMap_surjective_squareZero hπ hI
  haveI : IsClosedImmersion σ[π] := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom π) hπ
  haveI : Surjective L.reduction :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
      L.pullback.flip inferInstance
  haveI : IsClosedImmersion L.reduction :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
      L.pullback.flip inferInstance
  exact ⟨L.reduction.isClosedEmbedding.injective, L.reduction.surjective⟩

private theorem range_liftOpen_in_marked
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} {U W : X.Opens}
    (A : ChartLift f π U) {L : MarkedSmoothLift f π}
    (j : A.lift.Y ⟶ L.Y) (rj : A.lift.reduction ≫ j = U.ι ≫ L.reduction)
    (hW : W ≤ U) :
    Set.range ((A.liftOpen ⟨W, hW⟩).ι ≫ j) = L.reduction '' (W : Set X) := by
  have hc := reduceOpen_realization_comp A j rj hW
  let S := A.liftOpen ⟨W, hW⟩
  change Set.range (S.ι ≫ j) = _
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := reduceOpen_surjective hπ hI A hW z
    refine ⟨x.val, x.property, ?_⟩
    exact (congrArg (fun k : (W : Scheme.{u}) ⟶ L.Y => k x) hc).symm
  · rintro ⟨x, hx, rfl⟩
    refine ⟨reduceOpen A hW ⟨x, hx⟩, ?_⟩
    exact congrArg (fun k : (W : Scheme.{u}) ⟶ L.Y => k ⟨x, hx⟩) hc

private theorem exists_overlap_pullback_iso
    {X Y Z W : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g]
    (u : W ⟶ X) (v : W ⟶ Y) [IsOpenImmersion u]
    (huv : u ≫ f = v ≫ g)
    (hRange : Set.range (u ≫ f) = Set.range f ∩ Set.range g) :
    ∃ e : W ≅ pullback f g, e.hom ≫ pullback.fst f g = u ∧ e.hom ≫ pullback.snd f g = v := by
  have hr : Set.range (u ≫ f) = Set.range (pullback.fst f g ≫ f) :=
    hRange.trans (IsOpenImmersion.range_pullback_to_base_of_left f g).symm
  let e := IsOpenImmersion.isoOfRangeEq (u ≫ f) (pullback.fst f g ≫ f) hr
  have he : e.hom ≫ pullback.fst f g ≫ f = u ≫ f :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr
  refine ⟨e, ?_, ?_⟩
  · rw [← cancel_mono f, Category.assoc, he]
  · rw [← cancel_mono g, Category.assoc, ← pullback.condition, he, huv]

section ChangeOfLocalMaps

open Stacks.CategoryTheory.CechComplex

variable {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
variable {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
variable {m : X ⟶ Y}
variable {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} {F : MorphismCover m K J}
variable {A : LiftAtlas π f K} {B : LiftAtlas π g J}

local notation "p₀" => f ≫ σ[π]
local notation "q₀" => g ≫ σ[π]
local notation "I" => RingHom.ker π
local notation "M" => derivationsAlongPresheaf (p := p₀) (q := q₀) m I
local notation "C" => morphismCech (p := p₀) (q := q₀) m I F

private abbrev AffineSectionMaps (F : MorphismCover m K J)
    (A : LiftAtlas π f K) (B : LiftAtlas π g J) :=
  ∀ i (P : AffinePair m (F.opens i)),
    B.ring (F.target i) P.le_target ⟶
      A.ring (F.source.index i) (P.le_source.trans (F.source.le_open i))

private abbrev sectionMapsOnAffinePairs (a : LocalMaps m F A B) : AffineSectionMaps F A B :=
  fun i P => a.app i P.source P.target P.le_source P.le_target P.le_preimage

private abbrev chartPair {n : ℕ} (s : Fin n → F.cover.ι)
    (P : AffinePair m (inter F.opens s)) (i : Fin n) : AffinePair m (F.opens (s i)) :=
  { P with le_source := P.le_source.trans (leOfHom (interπ F.opens s i)).1
           le_target := P.le_target.trans (leOfHom (interπ F.opens s i)).2 }

private def affineMapsChange (a : LocalMaps m F A B) (a' : AffineSectionMaps F A B)
    (u : (C).X 0) : Prop :=
  ∀ (s : Fin 1 → F.cover.ι) (P : AffinePair m (inter F.opens s))
    (x : B.ring (F.target (s 0)) (chartPair s P 0).le_target),
    let Q := chartPair s P 0
    let wi := Q.le_source.trans (F.source.le_open (s 0))
    let cA := A.idealSections (F.source.index (s 0)) P.source wi P.affine_source
    let D := (cechπ F.opens M 0 s).hom u
    (a' (s 0) Q).hom x - (sectionMapsOnAffinePairs a (s 0) Q).hom x =
      cA.coeff ((D.val P).val (((B.chart (F.target (s 0))).reduce Q.le_target).hom x))

private abbrev localMapsChange (a a' : LocalMaps m F A B) (u : (C).X 0) : Prop :=
  affineMapsChange a (sectionMapsOnAffinePairs a') u

private def representsAffineDefect (a' : AffineSectionMaps F A B)
    (e : A.Transitions) (d : B.Transitions) (b : (C).X 1) : Prop :=
  ∀ (s : Fin 2 → F.cover.ι) (P : AffinePair m (inter F.opens s))
    (x : B.ring (F.target (s 1)) (chartPair s P 1).le_target),
    let Q i := chartPair s P i
    let wi i := (Q i).le_source.trans (F.source.le_open (s i))
    let E := (e.app (F.source.index (s 0)) (F.source.index (s 1)) P.source (wi 0) (wi 1)).hom
    let D := (d.app (F.target (s 0)) (F.target (s 1)) P.target
      (Q 0).le_target (Q 1).le_target).hom
    let cA := A.idealSections (F.source.index (s 0)) P.source (wi 0) P.affine_source
    let eval := (cechπ F.opens M 1 s).hom b
    (a' (s 0) (Q 0)).hom (D.hom x) - E.hom ((a' (s 1) (Q 1)).hom x) =
      cA.coeff ((eval.val P).val (((B.chart (F.target (s 1))).reduce (Q 1).le_target).hom x))

private theorem exists_localMapsChange (hm : m ≫ q₀ = p₀) (a a' : LocalMaps m F A B) :
    ∃ u : (C).X 0, localMapsChange a a' u := by
  let Pair (s : Fin 1 → F.cover.ι) := AffinePair m (inter F.opens s)
  let hi {s} (P : Pair s) := P.le_source.trans (leOfHom (interπ F.opens s 0)).1
  let ki {s} (P : Pair s) := P.le_target.trans (leOfHom (interπ F.opens s 0)).2
  let wi {s} (P : Pair s) := (hi P).trans (F.source.le_open (s 0))
  let cA {s} (P : Pair s) :=
    A.idealSections (F.source.index (s 0)) P.source (wi P) P.affine_source
  let cB {s} (P : Pair s) :=
    B.idealSections (F.target (s 0)) P.target (ki P) P.affine_target
  let rB {s} (P : Pair s) := (B.chart (F.target (s 0))).reduce (ki P)
  let map {s} (a : LocalMaps m F A B) (P : Pair s) :=
    a.app (s 0) P.source P.target (hi P) (ki P) P.le_preimage
  have hex (s) (P : Pair s) :
      ∃ D : derivationsAlongAt (p := p₀) (q := q₀) m I P.le_preimage,
        ∀ x, (cA P).coeff (D.val ((rB P).hom x)) = (map a' P).hom x - (map a P).hom x :=
    exists_pairDerivation hm (cA P) (cB P) P.le_preimage (map a' P) (map a P)
      (a'.overBase (s 0) P.source P.target (hi P) (ki P) P.le_preimage)
      (a.overBase (s 0) P.source P.target (hi P) (ki P) P.le_preimage)
      (a'.reduce (s 0) P.source P.target (hi P) (ki P) P.le_preimage)
      (a.reduce (s 0) P.source P.target (hi P) (ki P) P.le_preimage)
  choose D hD using hex
  have compat (s) (P Q : Pair s) (u : P.source ≤ Q.source) (v : P.target ≤ Q.target)
      (y : Γ(Y, Q.target)) :
      restrictIdealCoefficient p₀ I u ((D s Q).val y) =
        (D s P).val (sectionRes q₀ v y) := by
    obtain ⟨x, rfl⟩ := (cB Q).surj y
    let resA := A.res (F.source.index (s 0)) u (wi Q)
    let resB := B.res (F.target (s 0)) v (ki Q)
    have hred : sectionRes q₀ v ((rB Q).hom x) = (rB P).hom (resB.hom x) :=
      (ConcreteCategory.congr_hom (chartRestriction_reduce (B.chart (F.target (s 0)))
        (ki Q) v) x).symm
    have hmap (a : LocalMaps m F A B) : map a Q ≫ resA = resB ≫ map a P :=
      a.restrict (s 0) _ _ _ _ u v (hi Q) (ki Q) P.le_preimage Q.le_preimage
    apply (cA P).injective
    change (cA P).coeff (restrictIdealCoefficient p₀ I u ((D s Q).val ((rB Q).hom x))) =
      (cA P).coeff ((D s P).val (sectionRes q₀ v ((rB Q).hom x)))
    rw [← coeff_restrict (s := u) (cA Q) (cA P), hD, hred, hD, map_sub]
    exact congrArg₂ (· - ·) (ConcreteCategory.congr_hom (hmap a') x)
      (ConcreteCategory.congr_hom (hmap a) x)
  let component (s : Fin 1 → F.cover.ι) : (M).obj (op (inter F.opens s)) := ⟨D s, compat s⟩
  let componentHom (s : Fin 1 → F.cover.ι) : ModuleCat.of R' R' ⟶ (M).obj (op (inter F.opens s)) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R' _ (component s))
  let lift := Stacks.CategoryTheory.CechComplex.lift F.opens M componentHom
  refine ⟨lift.hom 1, ?_⟩
  intro s P x
  have h := ConcreteCategory.congr_hom (lift_comp_π F.opens M componentHom s) (1 : R')
  have hp : (cechπ F.opens M 0 s).hom (lift.hom 1) = component s :=
    h.trans (LinearMap.toSpanSingleton_apply_one R' _ (component s))
  change (map a' P).hom x - (map a P).hom x =
    (cA P).coeff ((((cechπ F.opens M 0 s).hom (lift.hom 1)).val P).val ((rB P).hom x))
  rw [hp]
  exact (hD s P x).symm

private theorem along_d_zero_eval
    (s : Fin 2 → F.cover.ι) (P : AffinePair m (inter F.opens s))
    (u : (C).X 0) (x : Γ(Y, P.target)) :
    letI := sectionAlg p₀ P.source
    let face (i : Fin 2) : Γ(X, P.source) ⊗[R'] I :=
      (((cechπ F.opens M 0 (s ∘ i.succAbove)).hom u).val (affinePair_face P i)).val x
    (((cechπ F.opens M 1 s).hom (((C).d 0 1).hom u)).val P).val x = face 0 - face 1 := by
  dsimp only
  let face (i : Fin 2) := cechπ F.opens M 0 (s ∘ i.succAbove) ≫
    (M).map (@Quiver.Hom.op _ (Preorder.smallCategory (X.Opens × Y.Opens)).toQuiver _ _
      (interMap F.opens s i.succAbove))
  have h := d_comp_π F.opens M 0 s
  rw [Fin.sum_univ_two] at h
  change _ = (1 : ℤ) • face 0 + (-1 : ℤ) • face 1 at h
  simp only [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg] at h
  have h' := ConcreteCategory.congr_hom h u
  exact congrArg (fun D : (M).obj (op (inter F.opens s)) => (D.val P).val x) h'

private theorem affineDefect_sub_d_of_change
    (a : LocalMaps m F A B) (a' : AffineSectionMaps F A B) (e : A.Transitions) (d : B.Transitions)
    (u : (C).X 0) (hu : affineMapsChange a a' u)
    (b : (C).X 1) (hb : a.RepresentsDefect e d b) :
    representsAffineDefect a' e d (b - ((C).d 0 1).hom u) := by
  intro s P x
  let hi (i : Fin 2) := P.le_source.trans (leOfHom (interπ F.opens s i)).1
  let ki (i : Fin 2) := P.le_target.trans (leOfHom (interπ F.opens s i)).2
  let wi (i : Fin 2) := (hi i).trans (F.source.le_open (s i))
  let cA (i : Fin 2) := A.idealSections (F.source.index (s i)) P.source (wi i) P.affine_source
  let rB (i : Fin 2) := (B.chart (F.target (s i))).reduce (ki i)
  let map (i : Fin 2) := sectionMapsOnAffinePairs a (s i) (chartPair s P i)
  let map' (i : Fin 2) := a' (s i) (chartPair s P i)
  let E := (e.app (F.source.index (s 0)) (F.source.index (s 1)) P.source (wi 0) (wi 1)).hom
  let D := (d.app (F.target (s 0)) (F.target (s 1)) P.target (ki 0) (ki 1)).hom
  let y := (rB 1).hom x
  let eval (v : (C).X 1) := (((cechπ F.opens M 1 s).hom v).val P).val y
  letI := sectionAlg p₀ P.source
  letI := sectionAlg q₀ P.target
  let face (i : Fin 2) : Γ(Y, P.target) →ₗ[R'] (Γ(X, P.source) ⊗[R'] I) :=
    (((cechπ F.opens M 0 (s ∘ i.succAbove)).hom u).val (affinePair_face P i)).val
  change (map' 0).hom (D.hom x) - E.hom ((map' 1).hom x) =
    (cA 0).coeff (eval (b - ((C).d 0 1).hom u))
  have hOld : (map 0).hom (D.hom x) - E.hom ((map 1).hom x) =
      (cA 0).coeff (eval b) := hb s P x
  have hLeft : (map' 0).hom (D.hom x) - (map 0).hom (D.hom x) =
      (cA 0).coeff (face 1 y) := by
    have hz := hu (s ∘ (1 : Fin 2).succAbove) (affinePair_face P 1) (D.hom x)
    have hr : (rB 0).hom (D.hom x) = y := ConcreteCategory.congr_hom
      (d.reduce (F.target (s 0)) (F.target (s 1)) P.target (ki 0) (ki 1)) x
    change _ = (cA 0).coeff (face 1 ((rB 0).hom (D.hom x))) at hz
    rwa [hr] at hz
  have hRight : E.hom ((map' 1).hom x) - E.hom ((map 1).hom x) =
      (cA 0).coeff (face 0 y) := by
    have hz : (map' 1).hom x - (map 1).hom x = (cA 1).coeff (face 0 y) :=
      hu (s ∘ (0 : Fin 2).succAbove) (affinePair_face P 0) x
    rw [← map_sub, hz]
    exact coeff_transition e (F.source.index (s 0)) (F.source.index (s 1))
      (wi 0) (wi 1) P.affine_source (face 0 y)
  have hSub : eval (b - ((C).d 0 1).hom u) = eval b - eval (((C).d 0 1).hom u) := by
    simp only [eval, map_sub]
    rfl
  have hFace : eval (((C).d 0 1).hom u) = face 0 y - face 1 y :=
    along_d_zero_eval s P u y
  rw [hSub, hFace, map_sub, map_sub, ← hOld, ← hRight, ← hLeft]
  abel

private theorem representsDefect_sub_d_of_change
    (a a' : LocalMaps m F A B) (e : A.Transitions) (d : B.Transitions)
    (u : (C).X 0) (hu : localMapsChange a a' u)
    (b : (C).X 1) (hb : a.RepresentsDefect e d b) :
    a'.RepresentsDefect e d (b - ((C).d 0 1).hom u) :=
  affineDefect_sub_d_of_change a (sectionMapsOnAffinePairs a') e d u hu b hb

private structure AffineLiftMapFamily (F : MorphismCover m K J)
    (A : LiftAtlas π f K) (B : LiftAtlas π g J) where
  app : AffineSectionMaps F A B
  overBase : ∀ i (P : AffinePair m (F.opens i)),
    let V := (B.chart (F.target i)).liftOpen ⟨P.target, P.le_target⟩
    let W := (A.chart (F.source.index i)).liftOpen
      ⟨P.source, P.le_source.trans (F.source.le_open i)⟩
    (B.chart (F.target i)).lift.g.appLE ⊤ V le_top ≫ app i P =
      (A.chart (F.source.index i)).lift.g.appLE ⊤ W le_top
  reduce : ∀ i (P : AffinePair m (F.opens i)),
    app i P ≫ (A.chart (F.source.index i)).reduce (P.le_source.trans (F.source.le_open i)) =
      (B.chart (F.target i)).reduce P.le_target ≫ m.appLE P.target P.source P.le_preimage
  restrict : ∀ i (P Q : AffinePair m (F.opens i))
      (v : P.source ≤ Q.source) (w : P.target ≤ Q.target),
    app i Q ≫ A.res (F.source.index i) v (Q.le_source.trans (F.source.le_open i)) =
      B.res (F.target i) w Q.le_target ≫ app i P

private abbrev singletonPair {i : F.cover.ι} (P : AffinePair m (F.opens i)) :
    AffinePair m (inter F.opens (fun _ : Fin 1 => i)) :=
  let h := leOfHom (interLift F.opens (fun _ : Fin 1 =>
    homOfLE (le_rfl : F.opens i ≤ F.opens i)))
  { P with le_source := P.le_source.trans h.1, le_target := P.le_target.trans h.2 }

private noncomputable abbrev affineCorrection (u : (C).X 0) (i : F.cover.ι)
    (P : AffinePair m (F.opens i)) (x : B.ring (F.target i) P.le_target) :
    A.ring (F.source.index i) (P.le_source.trans (F.source.le_open i)) :=
  let D := (cechπ F.opens M 0 (fun _ => i)).hom u
  let cA := A.idealSections (F.source.index i) P.source
    (P.le_source.trans (F.source.le_open i)) P.affine_source
  cA.coeff ((D.val (singletonPair P)).val (((B.chart (F.target i)).reduce P.le_target).hom x))

private theorem affineCorrection_restrict (u : (C).X 0) (i : F.cover.ι)
    (P Q : AffinePair m (F.opens i)) (v : P.source ≤ Q.source) (w : P.target ≤ Q.target)
    (x : B.ring (F.target i) Q.le_target) :
    (A.res (F.source.index i) v (Q.le_source.trans (F.source.le_open i))).hom
        (affineCorrection (A := A) u i Q x) =
      affineCorrection (A := A) u i P ((B.res (F.target i) w Q.le_target).hom x) := by
  let D := (cechπ F.opens M 0 (fun _ => i)).hom u
  let cQ := A.idealSections (F.source.index i) Q.source
    (Q.le_source.trans (F.source.le_open i)) Q.affine_source
  let cP := A.idealSections (F.source.index i) P.source
    (P.le_source.trans (F.source.le_open i)) P.affine_source
  let ρA := A.res (F.source.index i) v (Q.le_source.trans (F.source.le_open i))
  let ρB := B.res (F.target i) w Q.le_target
  let rB (S : AffinePair m (F.opens i)) := (B.chart (F.target i)).reduce S.le_target
  letI := sectionAlg p₀ P.source
  letI := sectionAlg p₀ Q.source
  letI := sectionAlg q₀ P.target
  letI := sectionAlg q₀ Q.target
  let δP : Γ(Y, P.target) →ₗ[R'] (Γ(X, P.source) ⊗[R'] I) := (D.val (singletonPair P)).val
  let δQ : Γ(Y, Q.target) →ₗ[R'] (Γ(X, Q.source) ⊗[R'] I) := (D.val (singletonPair Q)).val
  have hRed : sectionRes q₀ w ((rB Q).hom x) = (rB P).hom (ρB.hom x) :=
    (ConcreteCategory.congr_hom (chartRestriction_reduce (B.chart (F.target i))
      Q.le_target w) x).symm
  have hD : restrictIdealCoefficient p₀ I v (δQ ((rB Q).hom x)) =
      δP (sectionRes q₀ w ((rB Q).hom x)) :=
    D.property (singletonPair P) (singletonPair Q) v w ((rB Q).hom x)
  change ρA.hom (cQ.coeff (δQ ((rB Q).hom x))) = cP.coeff (δP ((rB P).hom (ρB.hom x)))
  exact (coeff_restrict (s := v) cQ cP (δQ ((rB Q).hom x))).trans
    (congrArg cP.coeff (hD.trans (congrArg δP hRed)))

private theorem exists_affine_correction (a : LocalMaps m F A B) (u : (C).X 0) :
    ∃ a' : AffineLiftMapFamily F A B, affineMapsChange a a'.app u := by
  let D (i : F.cover.ι) := (cechπ F.opens M 0 (fun _ => i)).hom u
  let cA {i} (P : AffinePair m (F.opens i)) :=
    A.idealSections (F.source.index i) P.source (P.le_source.trans (F.source.le_open i))
      P.affine_source
  let rB {i} (P : AffinePair m (F.opens i)) := (B.chart (F.target i)).reduce P.le_target
  have hex (i : F.cover.ι) (P : AffinePair m (F.opens i)) :=
    exists_corrected_affine_map (cA P) P.le_preimage ((D i).val (singletonPair P))
      (sectionMapsOnAffinePairs a i P)
      (a.overBase i P.source P.target P.le_source P.le_target P.le_preimage)
      (a.reduce i P.source P.target P.le_source P.le_target P.le_preimage)
  choose app happ hbase hreduce using hex
  have hrestrict (i) (P Q : AffinePair m (F.opens i))
      (v : P.source ≤ Q.source) (w : P.target ≤ Q.target) :
      app i Q ≫ A.res (F.source.index i) v (Q.le_source.trans (F.source.le_open i)) =
        B.res (F.target i) w Q.le_target ≫ app i P := by
    let ρA := A.res (F.source.index i) v (Q.le_source.trans (F.source.le_open i))
    let ρB := B.res (F.target i) w Q.le_target
    apply CommRingCat.Hom.ext
    apply RingHom.ext
    intro x
    change ρA.hom ((app i Q).hom x) = (app i P).hom (ρB.hom x)
    have ha : ρA.hom ((sectionMapsOnAffinePairs a i Q).hom x) =
        (sectionMapsOnAffinePairs a i P).hom (ρB.hom x) :=
      ConcreteCategory.congr_hom (a.restrict i P.source Q.source P.target Q.target
        v w Q.le_source Q.le_target P.le_preimage Q.le_preimage) x
    let old := sectionMapsOnAffinePairs a
    have hQ : (app i Q).hom x = (old i Q).hom x + affineCorrection (A := A) u i Q x :=
      happ i Q x
    have hP : (app i P).hom (ρB.hom x) =
        (old i P).hom (ρB.hom x) + affineCorrection (A := A) u i P (ρB.hom x) :=
      happ i P (ρB.hom x)
    calc
      ρA.hom ((app i Q).hom x) =
          ρA.hom ((old i Q).hom x) + ρA.hom (affineCorrection (A := A) u i Q x) :=
        (congrArg ρA.hom hQ).trans (map_add ρA.hom _ _)
      _ = (old i P).hom (ρB.hom x) + affineCorrection (A := A) u i P (ρB.hom x) :=
        congrArg₂ (· + ·) ha (affineCorrection_restrict (A := A) u i P Q v w x)
      _ = (app i P).hom (ρB.hom x) := hP.symm
  refine ⟨⟨app, hbase, hreduce, hrestrict⟩, ?_⟩
  intro s P x
  obtain ⟨i, rfl⟩ : ∃ i, s = fun _ => i :=
    ⟨s 0, funext fun j => congrArg s (Fin.eq_zero j)⟩
  let Q := chartPair (fun _ : Fin 1 => i) P 0
  change (app i Q).hom x - (sectionMapsOnAffinePairs a i Q).hom x =
    (cA Q).coeff (((D i).val P).val ((rB Q).hom x))
  exact (congrArg (· - (sectionMapsOnAffinePairs a i Q).hom x) (happ i Q x)).trans
    (add_sub_cancel_left _ _)

private theorem d_boundary_gives_compatible_affine_maps
    (a : LocalMaps m F A B) (e : A.Transitions) (d : B.Transitions)
    (b : (C).X 1) (hb : a.RepresentsDefect e d b)
    (u : (C).X 0) (hu : ((C).d 0 1).hom u = b) :
    ∃ a' : AffineLiftMapFamily F A B, representsAffineDefect a'.app e d 0 := by
  obtain ⟨a', ha'⟩ := exists_affine_correction a u
  refine ⟨a', ?_⟩
  have h := affineDefect_sub_d_of_change a a'.app e d u ha' b hb
  rwa [hu, sub_self] at h

private theorem affine_overlap_commutes
    {a : AffineSectionMaps F A B} (e : A.Transitions) (d : B.Transitions)
    (h : representsAffineDefect a e d 0) (s : Fin 2 → F.cover.ι)
    (P : AffinePair m (inter F.opens s)) :
    let Q i := chartPair s P i
    let wi i := (Q i).le_source.trans (F.source.le_open (s i))
    let E := (e.app (F.source.index (s 0)) (F.source.index (s 1)) P.source (wi 0) (wi 1)).hom
    let D := (d.app (F.target (s 0)) (F.target (s 1)) P.target
      (Q 0).le_target (Q 1).le_target).hom
    D ≫ a (s 0) (Q 0) = a (s 1) (Q 1) ≫ E := by
  dsimp only
  apply CommRingCat.Hom.ext
  apply RingHom.ext
  intro x
  have hx := h s P x
  dsimp only at hx
  rw [map_zero] at hx
  let Q := chartPair s P 0
  let cA := A.idealSections (F.source.index (s 0)) P.source
    (Q.le_source.trans (F.source.le_open (s 0))) P.affine_source
  change _ = cA.coeff (((0 : derivationsAlongOn (p := p₀) (q := q₀) m I (inter F.opens s)).val P).val (((B.chart (F.target (s 1))).reduce (chartPair s P 1).le_target).hom x)) at hx
  simp only [Submodule.coe_zero, Pi.zero_apply, LinearMap.zero_apply, map_zero] at hx
  exact sub_eq_zero.mp hx

private abbrev sourceLiftOpen (A : LiftAtlas π f K) (i : F.cover.ι)
    (P : AffinePair m (F.opens i)) : (A.chart (F.source.index i)).lift.Y.Opens :=
  (A.chart (F.source.index i)).liftOpen ⟨P.source, P.le_source.trans (F.source.le_open i)⟩

private abbrev targetLiftOpen (B : LiftAtlas π g J) (i : F.cover.ι)
    (P : AffinePair m (F.opens i)) : (B.chart (F.target i)).lift.Y.Opens :=
  (B.chart (F.target i)).liftOpen ⟨P.target, P.le_target⟩

private theorem targetLiftOpen_isAffine
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (i : F.cover.ι) (P : AffinePair m (F.opens i)) : IsAffineOpen (targetLiftOpen B i P) :=
  AbelianDeformAtlas.isAffineOpen_liftOpen_of_squareZero (B.chart (F.target i))
    P.le_target hπ hI P.affine_target

private noncomputable def schemeMapOnPair
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (a : AffineLiftMapFamily F A B) (i : F.cover.ι) (P : AffinePair m (F.opens i)) :
    (sourceLiftOpen A i P : Scheme.{u}) ⟶ (targetLiftOpen B i P : Scheme.{u}) :=
  mapFromSections (targetLiftOpen_isAffine (B := B) hπ hI i P) (a.app i P)

private theorem openApp_schemeMapOnPair
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (a : AffineLiftMapFamily F A B) (i : F.cover.ι) (P : AffinePair m (F.opens i)) :
    openApp (schemeMapOnPair hπ hI a i P) = a.app i P :=
  openApp_mapFromSections _ _

private theorem schemeMapOnPair_overBase
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (a : AffineLiftMapFamily F A B) (i : F.cover.ι) (P : AffinePair m (F.opens i)) :
    let S := sourceLiftOpen A i P
    let T := targetLiftOpen B i P
    schemeMapOnPair hπ hI a i P ≫ T.ι ≫ (B.chart (F.target i)).lift.g =
      S.ι ≫ (A.chart (F.source.index i)).lift.g := by
  dsimp only
  let S := sourceLiftOpen A i P
  let T := targetLiftOpen B i P
  let α := schemeMapOnPair hπ hI a i P
  have hα : α.appTop ≫ S.topIso.hom = T.topIso.hom ≫ a.app i P := by
    rw [← openApp_schemeMapOnPair hπ hI a i P, openApp, Iso.hom_inv_id_assoc]
  apply appTop_ext_affine
  rw [← cancel_mono S.topIso.hom, Scheme.Hom.comp_appTop, Category.assoc, hα,
    ← Category.assoc, Scheme.Opens.ι_comp_appTop_topIso_hom,
    Scheme.Opens.ι_comp_appTop_topIso_hom, a.overBase i P]

private theorem schemeMapOnPair_reduce
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (a : AffineLiftMapFamily F A B) (i : F.cover.ι) (P : AffinePair m (F.opens i)) :
    reduceOpen (A.chart (F.source.index i)) (P.le_source.trans (F.source.le_open i)) ≫
        schemeMapOnPair hπ hI a i P =
      mapBetweenOpens m P.le_preimage ≫ reduceOpen (B.chart (F.target i)) P.le_target := by
  apply openApp_injective (targetLiftOpen_isAffine (B := B) hπ hI i P)
  rw [← openApp_comp, ← openApp_comp, openApp_schemeMapOnPair, openApp_mapBetweenOpens,
    openApp_reduceOpen, openApp_reduceOpen, a.reduce]

private theorem schemeMapOnPair_restrict
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (a : AffineLiftMapFamily F A B) (i : F.cover.ι)
    (P Q : AffinePair m (F.opens i)) (v : P.source ≤ Q.source) (w : P.target ≤ Q.target) :
    (A.chart (F.source.index i)).lift.Y.homOfLE ((A.chart (F.source.index i)).liftOpen.monotone v) ≫
        schemeMapOnPair hπ hI a i Q =
      schemeMapOnPair hπ hI a i P ≫
        (B.chart (F.target i)).lift.Y.homOfLE ((B.chart (F.target i)).liftOpen.monotone w) := by
  apply openApp_injective (targetLiftOpen_isAffine (B := B) hπ hI i Q)
  rw [← openApp_comp, ← openApp_comp, openApp_schemeMapOnPair, openApp_schemeMapOnPair,
    openApp_homOfLE, openApp_homOfLE]
  exact a.restrict i P Q v w

private theorem schemeMapOnPair_overlap
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (a : AffineLiftMapFamily F A B) (e : A.Transitions) (d : B.Transitions)
    (ha : representsAffineDefect a.app e d 0)
    (s : Fin 2 → F.cover.ι) (P : AffinePair m (inter F.opens s))
    (α : (sourceLiftOpen A (s 0) (chartPair s P 0) : Scheme.{u}) ⟶
      (sourceLiftOpen A (s 1) (chartPair s P 1) : Scheme.{u}))
    (β : (targetLiftOpen B (s 0) (chartPair s P 0) : Scheme.{u}) ⟶
      (targetLiftOpen B (s 1) (chartPair s P 1) : Scheme.{u}))
    (hα : openApp α = (e.app (F.source.index (s 0)) (F.source.index (s 1)) P.source
      ((chartPair s P 0).le_source.trans (F.source.le_open (s 0)))
      ((chartPair s P 1).le_source.trans (F.source.le_open (s 1)))).hom)
    (hβ : openApp β = (d.app (F.target (s 0)) (F.target (s 1)) P.target
      (chartPair s P 0).le_target (chartPair s P 1).le_target).hom) :
    α ≫ schemeMapOnPair hπ hI a (s 1) (chartPair s P 1) =
      schemeMapOnPair hπ hI a (s 0) (chartPair s P 0) ≫ β := by
  apply openApp_injective (targetLiftOpen_isAffine (B := B) hπ hI (s 1) (chartPair s P 1))
  rw [← openApp_comp, ← openApp_comp, openApp_schemeMapOnPair, openApp_schemeMapOnPair, hα, hβ]
  exact (affine_overlap_commutes e d ha s P).symm

private abbrev maximalChartPair (F : MorphismCover m K J) (i : F.cover.ι) :
    AffinePair m (F.opens i) where
  source := F.cover.U i
  target := J.U (F.target i)
  le_source := le_rfl
  le_target := le_rfl
  affine_source := F.cover.isAffineOpen i
  affine_target := J.isAffineOpen (F.target i)
  le_preimage := F.le_preimage i

private def overlappingChartPair [IsSeparated f] [IsSeparated g] (i j : F.cover.ι) :
    AffinePair m (inter F.opens ![i, j]) := by
  let W := F.cover.U i ⊓ F.cover.U j
  let V := J.U (F.target i) ⊓ J.U (F.target j)
  have hπ (k : Fin 2) : (W, V) ≤ F.opens (![i, j] k) := by
    fin_cases k
    · exact ⟨inf_le_left, inf_le_left⟩
    · exact ⟨inf_le_right, inf_le_right⟩
  have h := leOfHom (interLift F.opens (fun k => homOfLE (hπ k)))
  refine ⟨W, V, h.1, h.2, ?_, ?_, ?_⟩
  · exact (isAffineHom_diagonal_iff (f := f)).mp (inferInstance : IsAffineHom (pullback.diagonal f))
      ⊤ (isAffineOpen_top _) (F.cover.U i) (by simp) (F.cover.U j) (by simp)
      (F.cover.isAffineOpen i) (F.cover.isAffineOpen j)
  · exact (isAffineHom_diagonal_iff (f := g)).mp (inferInstance : IsAffineHom (pullback.diagonal g))
      ⊤ (isAffineOpen_top _) (J.U (F.target i)) (by simp) (J.U (F.target j)) (by simp)
      (J.isAffineOpen (F.target i)) (J.isAffineOpen (F.target j))
  · change W ≤ m ⁻¹ᵁ (J.U (F.target i) ⊓ J.U (F.target j))
    rw [Scheme.Hom.preimage_inf]
    exact le_inf (inf_le_left.trans (F.le_preimage i)) (inf_le_right.trans (F.le_preimage j))

private theorem exists_markedMorphism_of_affineCompatibility
    [IsSeparated f] [IsSeparated g]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (a : AffineLiftMapFamily F A B) (e : A.Transitions) (d : B.Transitions)
    (ha : representsAffineDefect a.app e d 0)
    (LX : MarkedSmoothLift f π) (LY : MarkedSmoothLift g π)
    (hLX : e.Realizes LX) (hLY : d.Realizes LY) :
    Nonempty (MarkedMorphism m LX LY) := by
  obtain ⟨jX, jXi, jXg, jXr, jXapp⟩ := hLX
  obtain ⟨jY, jYi, jYg, jYr, jYapp⟩ := hLY
  letI (i : K.ι) : IsOpenImmersion (jX i) := jXi i
  letI (i : J.ι) : IsOpenImmersion (jY i) := jYi i
  let S (i : F.cover.ι) := sourceLiftOpen A i (maximalChartPair F i)
  let T (i : F.cover.ι) := targetLiftOpen B i (maximalChartPair F i)
  let k (i : F.cover.ι) : (S i : Scheme.{u}) ⟶ LX.Y := (S i).ι ≫ jX (F.source.index i)
  let l (i : F.cover.ι) : (T i : Scheme.{u}) ⟶ LY.Y := (T i).ι ≫ jY (F.target i)
  let z (i : F.cover.ι) := schemeMapOnPair hπ hI a i (maximalChartPair F i)
  let n (i : F.cover.ι) : (S i : Scheme.{u}) ⟶ LY.Y := z i ≫ l i
  have hBij := markedReduction_bijective hπ hI LX
  have hk (i : F.cover.ι) : Set.range (k i) = LX.reduction '' (F.cover.U i : Set X) :=
    range_liftOpen_in_marked hπ hI (A.chart (F.source.index i)) (jX (F.source.index i))
      (jXr (F.source.index i)) (F.source.le_open i)
  let cover : LX.Y.OpenCover :=
    { I₀ := F.cover.ι
      X i := S i
      f := k
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨?_, fun i => inferInstanceAs (IsOpenImmersion (k i))⟩
        intro y
        obtain ⟨x, rfl⟩ := hBij.2 y
        have hx : x ∈ ⨆ i, F.cover.U i := F.cover.iSup_eq_top ▸ TopologicalSpace.Opens.mem_top x
        obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
        have hy : LX.reduction x ∈ Set.range (k i) := by
          rw [hk i]
          exact ⟨x, hi, rfl⟩
        exact ⟨i, hy⟩ }
  have compat (i j : F.cover.ι) :
      pullback.fst (k i) (k j) ≫ n i = pullback.snd (k i) (k j) ≫ n j := by
    let s : Fin 2 → F.cover.ι := ![i, j]
    let P := overlappingChartPair (f := f) (g := g) (F := F) i j
    let P₀ := chartPair s P 0
    let P₁ := chartPair s P 1
    let S₀ := sourceLiftOpen A i P₀
    let S₁ := sourceLiftOpen A j P₁
    let T₀ := targetLiftOpen B i P₀
    let T₁ := targetLiftOpen B j P₁
    let v₀ := P₀.le_source
    let v₁ := P₁.le_source
    let w₀ := P₀.le_target
    let w₁ := P₁.le_target
    obtain ⟨hX, hXapp⟩ := jXapp (F.source.index i) (F.source.index j) P.source
      (v₀.trans (F.source.le_open i)) (v₁.trans (F.source.le_open j))
    obtain ⟨hY, hYapp⟩ := jYapp (F.target i) (F.target j) P.target w₀ w₁
    obtain ⟨α, hα, hαapp⟩ := exists_realized_overlap_iso
      (jX (F.source.index i)) (jX (F.source.index j)) S₀ S₁ hX _ hXapp
    obtain ⟨β, hβ, hβapp⟩ := exists_realized_overlap_iso
      (jY (F.target i)) (jY (F.target j)) T₀ T₁ hY _ hYapp
    let z₀ := schemeMapOnPair hπ hI a i P₀
    let z₁ := schemeMapOnPair hπ hI a j P₁
    let inc₀ : (S₀ : Scheme.{u}) ⟶ (S i : Scheme.{u}) :=
      (A.chart (F.source.index i)).lift.Y.homOfLE ((A.chart (F.source.index i)).liftOpen.monotone v₀)
    let inc₁ : (S₁ : Scheme.{u}) ⟶ (S j : Scheme.{u}) :=
      (A.chart (F.source.index j)).lift.Y.homOfLE ((A.chart (F.source.index j)).liftOpen.monotone v₁)
    let t₀ : (T₀ : Scheme.{u}) ⟶ (T i : Scheme.{u}) :=
      (B.chart (F.target i)).lift.Y.homOfLE ((B.chart (F.target i)).liftOpen.monotone w₀)
    let t₁ : (T₁ : Scheme.{u}) ⟶ (T j : Scheme.{u}) :=
      (B.chart (F.target j)).lift.Y.homOfLE ((B.chart (F.target j)).liftOpen.monotone w₁)
    have hz₀ : inc₀ ≫ z i = z₀ ≫ t₀ :=
      schemeMapOnPair_restrict hπ hI a i P₀ (maximalChartPair F i) v₀ w₀
    have hz₁ : inc₁ ≫ z j = z₁ ≫ t₁ :=
      schemeMapOnPair_restrict hπ hI a j P₁ (maximalChartPair F j) v₁ w₁
    have hz : α.hom ≫ z₁ = z₀ ≫ β.hom :=
      schemeMapOnPair_overlap hπ hI a e d ha s P α.hom β.hom hαapp hβapp
    have h₀ : inc₀ ≫ k i = S₀.ι ≫ jX (F.source.index i) := by
      simp only [inc₀, k, Scheme.homOfLE_ι_assoc]
    have h₁ : inc₁ ≫ k j = S₁.ι ≫ jX (F.source.index j) := by
      simp only [inc₁, k, Scheme.homOfLE_ι_assoc]
    have hι : inc₀ ≫ k i = (α.hom ≫ inc₁) ≫ k j := by
      rw [Category.assoc, h₁, hα, h₀]
    have hRange : Set.range (inc₀ ≫ k i) = Set.range (k i) ∩ Set.range (k j) := by
      rw [h₀, range_liftOpen_in_marked hπ hI (A.chart (F.source.index i))
        (jX (F.source.index i)) (jXr (F.source.index i)), hk i, hk j]
      exact Set.image_inter hBij.1
    obtain ⟨τ, hτ₀, hτ₁⟩ := exists_overlap_pullback_iso (k i) (k j) inc₀ (α.hom ≫ inc₁) hι hRange
    have ht₀ : t₀ ≫ l i = T₀.ι ≫ jY (F.target i) :=
      Scheme.homOfLE_ι_assoc (B.chart (F.target i)).lift.Y
        ((B.chart (F.target i)).liftOpen.monotone w₀) (jY (F.target i))
    have ht₁ : t₁ ≫ l j = T₁.ι ≫ jY (F.target j) :=
      Scheme.homOfLE_ι_assoc (B.chart (F.target j)).lift.Y
        ((B.chart (F.target j)).liftOpen.monotone w₁) (jY (F.target j))
    have hn₀ : inc₀ ≫ n i = z₀ ≫ T₀.ι ≫ jY (F.target i) := by
      calc
        inc₀ ≫ n i = (inc₀ ≫ z i) ≫ l i := (Category.assoc inc₀ (z i) (l i)).symm
        _ = (z₀ ≫ t₀) ≫ l i := congrArg (· ≫ l i) hz₀
        _ = z₀ ≫ t₀ ≫ l i := Category.assoc _ _ _
        _ = _ := congrArg (z₀ ≫ ·) ht₀
    have hn₁ : inc₁ ≫ n j = z₁ ≫ T₁.ι ≫ jY (F.target j) := by
      calc
        inc₁ ≫ n j = (inc₁ ≫ z j) ≫ l j := (Category.assoc inc₁ (z j) (l j)).symm
        _ = (z₁ ≫ t₁) ≫ l j := congrArg (· ≫ l j) hz₁
        _ = z₁ ≫ t₁ ≫ l j := Category.assoc _ _ _
        _ = _ := congrArg (z₁ ≫ ·) ht₁
    apply (cancel_epi τ.hom).mp
    calc
      τ.hom ≫ pullback.fst (k i) (k j) ≫ n i = (τ.hom ≫ pullback.fst (k i) (k j)) ≫ n i :=
        (Category.assoc _ _ _).symm
      _ = inc₀ ≫ n i := congrArg (· ≫ n i) hτ₀
      _ = z₀ ≫ T₀.ι ≫ jY (F.target i) := hn₀
      _ = z₀ ≫ β.hom ≫ T₁.ι ≫ jY (F.target j) := congrArg (z₀ ≫ ·) hβ.symm
      _ = (z₀ ≫ β.hom) ≫ T₁.ι ≫ jY (F.target j) := (Category.assoc _ _ _).symm
      _ = (α.hom ≫ z₁) ≫ T₁.ι ≫ jY (F.target j) :=
        congrArg (· ≫ (T₁.ι ≫ jY (F.target j))) hz.symm
      _ = α.hom ≫ z₁ ≫ T₁.ι ≫ jY (F.target j) := Category.assoc _ _ _
      _ = α.hom ≫ inc₁ ≫ n j := congrArg (α.hom ≫ ·) hn₁.symm
      _ = (α.hom ≫ inc₁) ≫ n j := (Category.assoc _ _ _).symm
      _ = (τ.hom ≫ pullback.snd (k i) (k j)) ≫ n j := congrArg (· ≫ n j) hτ₁.symm
      _ = τ.hom ≫ pullback.snd (k i) (k j) ≫ n j := Category.assoc _ _ _
  let glued := cover.glueMorphisms n compat
  have hM (i) : k i ≫ glued = n i := cover.ι_glueMorphisms n compat i
  refine ⟨⟨glued, ?_, ?_⟩⟩
  · apply cover.hom_ext
    intro i
    change k i ≫ glued ≫ LY.g = k i ≫ LX.g
    rw [← Category.assoc, hM]
    have he := schemeMapOnPair_overBase hπ hI a i (maximalChartPair F i)
    change z i ≫ (T i).ι ≫ (B.chart (F.target i)).lift.g =
      (S i).ι ≫ (A.chart (F.source.index i)).lift.g at he
    simp only [n, l, k, Category.assoc, jYg, jXg, he]
  · let reducedCover := X.openCoverOfIsOpenCover F.cover.U F.cover.iSup_eq_top
    apply reducedCover.hom_ext
    intro i
    change (F.cover.U i).ι ≫ LX.reduction ≫ glued =
      (F.cover.U i).ι ≫ m ≫ LY.reduction
    let r₀ := reduceOpen (A.chart (F.source.index i)) (F.source.le_open i)
    let r₁ := reduceOpen (B.chart (F.target i)) le_rfl
    let φ := mapBetweenOpens m (F.le_preimage i)
    have h₀ : r₀ ≫ k i = (F.cover.U i).ι ≫ LX.reduction :=
      reduceOpen_realization_comp (A.chart (F.source.index i))
        (jX (F.source.index i)) (jXr (F.source.index i)) (F.source.le_open i)
    have h₁ : r₁ ≫ l i = (J.U (F.target i)).ι ≫ LY.reduction :=
      reduceOpen_realization_comp (B.chart (F.target i)) (jY (F.target i)) (jYr (F.target i)) le_rfl
    have hz : r₀ ≫ z i = φ ≫ r₁ := schemeMapOnPair_reduce hπ hI a i (maximalChartPair F i)
    calc
      (F.cover.U i).ι ≫ LX.reduction ≫ glued = ((F.cover.U i).ι ≫ LX.reduction) ≫ glued :=
        (Category.assoc _ _ _).symm
      _ = (r₀ ≫ k i) ≫ glued := congrArg (· ≫ glued) h₀.symm
      _ = r₀ ≫ k i ≫ glued := Category.assoc _ _ _
      _ = r₀ ≫ n i := congrArg (r₀ ≫ ·) (hM i)
      _ = (r₀ ≫ z i) ≫ l i := (Category.assoc _ _ _).symm
      _ = (φ ≫ r₁) ≫ l i := congrArg (· ≫ l i) hz
      _ = φ ≫ r₁ ≫ l i := Category.assoc _ _ _
      _ = φ ≫ (J.U (F.target i)).ι ≫ LY.reduction := congrArg (φ ≫ ·) h₁
      _ = (φ ≫ (J.U (F.target i)).ι) ≫ LY.reduction := (Category.assoc _ _ _).symm
      _ = ((F.cover.U i).ι ≫ m) ≫ LY.reduction :=
        congrArg (· ≫ LY.reduction) (mapBetweenOpens_ι m (F.le_preimage i))
      _ = (F.cover.U i).ι ≫ m ≫ LY.reduction := Category.assoc _ _ _

private theorem exists_zeroDiscrepancy_of_markedMorphism
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (e : A.Transitions) (d : B.Transitions)
    (LX : MarkedSmoothLift f π) (LY : MarkedSmoothLift g π)
    (hLX : e.Realizes LX) (hLY : d.Realizes LY) (φ : MarkedMorphism m LX LY) :
    ∃ a : LocalMaps m F A B, a.RepresentsDefect e d 0 := by
  obtain ⟨jX, jXi, jXg, jXr, jXapp⟩ := hLX
  obtain ⟨jY, jYi, jYg, jYr, jYapp⟩ := hLY
  letI (i : K.ι) : IsOpenImmersion (jX i) := jXi i
  letI (i : J.ι) : IsOpenImmersion (jY i) := jYi i
  let AX (i : F.cover.ι) := A.chart (F.source.index i)
  let BY (i : F.cover.ι) := B.chart (F.target i)
  let S (i : F.cover.ι) (W : X.Opens) (hW : W ≤ F.cover.U i) :=
    (AX i).liftOpen ⟨W, hW.trans (F.source.le_open i)⟩
  let T (i : F.cover.ι) (V : Y.Opens) (hV : V ≤ J.U (F.target i)) :=
    (BY i).liftOpen ⟨V, hV⟩
  have hex (i : F.cover.ι) (W : X.Opens) (V : Y.Opens) (hW : W ≤ F.cover.U i)
      (hV : V ≤ J.U (F.target i)) (h : W ≤ m ⁻¹ᵁ V) :
      ∃ α : (S i W hW : Scheme.{u}) ⟶ (T i V hV : Scheme.{u}),
        α ≫ (T i V hV).ι ≫ jY (F.target i) = (S i W hW).ι ≫ jX (F.source.index i) ≫ φ.hom ∧
        α ≫ (T i V hV).ι ≫ (BY i).lift.g = (S i W hW).ι ≫ (AX i).lift.g ∧
        reduceOpen (AX i) (hW.trans (F.source.le_open i)) ≫ α =
          mapBetweenOpens m h ≫ reduceOpen (BY i) hV :=
    exists_chartMap_from_markedMorphism hπ hI φ (jX (F.source.index i)) (jY (F.target i))
      (jXg (F.source.index i)) (jYg (F.target i)) (jXr (F.source.index i)) (jYr (F.target i))
      (hW.trans (F.source.le_open i)) hV h
  choose α hα hbase hred using hex
  have hlocalBase i W V hW hV h :
      (BY i).lift.g.appLE ⊤ (T i V hV) le_top ≫ openApp (α i W V hW hV h) =
        (AX i).lift.g.appLE ⊤ (S i W hW) le_top := by
    rw [← Scheme.Opens.ι_comp_appTop_topIso_hom, openApp, Category.assoc,
      Iso.hom_inv_id_assoc, ← Scheme.Hom.comp_appTop_assoc, hbase,
      Scheme.Opens.ι_comp_appTop_topIso_hom]
  have hlocalReduce i W V hW hV h :
      openApp (α i W V hW hV h) ≫ (AX i).reduce (hW.trans (F.source.le_open i)) =
        (BY i).reduce hV ≫ m.appLE V W h := by
    rw [← openApp_reduceOpen, openApp_comp, hred, ← openApp_comp, openApp_reduceOpen,
      openApp_mapBetweenOpens]
  have hlocalRestrict i W₁ W₂ V₁ V₂ (s : W₁ ≤ W₂) (t : V₁ ≤ V₂) hW hV hm₁ hm₂ :
      openApp (α i W₂ V₂ hW hV hm₂) ≫ A.res (F.source.index i) s
        (hW.trans (F.source.le_open i)) =
        B.res (F.target i) t hV ≫ openApp (α i W₁ V₁ (s.trans hW) (t.trans hV) hm₁) := by
    let ρX : (S i W₁ (s.trans hW) : Scheme.{u}) ⟶ (S i W₂ hW : Scheme.{u}) :=
      (AX i).lift.Y.homOfLE ((AX i).liftOpen.monotone s)
    let ρY : (T i V₁ (t.trans hV) : Scheme.{u}) ⟶ (T i V₂ hV : Scheme.{u}) :=
      (BY i).lift.Y.homOfLE ((BY i).liftOpen.monotone t)
    let α₁ := α i W₁ V₁ (s.trans hW) (t.trans hV) hm₁
    let α₂ := α i W₂ V₂ hW hV hm₂
    have hs : ρX ≫ α₂ = α₁ ≫ ρY := by
      rw [← cancel_mono ((T i V₂ hV).ι ≫ jY (F.target i))]
      simp only [Category.assoc, ρY, Scheme.homOfLE_ι_assoc, α₁, α₂, hα]
      simp only [ρX, Scheme.homOfLE_ι_assoc]
    have hX : openApp ρX = A.res (F.source.index i) s (hW.trans (F.source.le_open i)) :=
      openApp_homOfLE _
    have hY : openApp ρY = B.res (F.target i) t hV := openApp_homOfLE _
    rw [← hX, ← hY, openApp_comp, openApp_comp, hs]
  let a : LocalMaps m F A B := ⟨fun i W V hW hV h => openApp (α i W V hW hV h),
    hlocalBase, hlocalReduce, hlocalRestrict⟩
  refine ⟨a, ?_⟩
  intro s P x
  let hi (i : Fin 2) := (chartPair s P i).le_source
  let ki (i : Fin 2) := (chartPair s P i).le_target
  let wi (i : Fin 2) := (hi i).trans (F.source.le_open (s i))
  let αP (i : Fin 2) := α (s i) P.source P.target (hi i) (ki i) P.le_preimage
  obtain ⟨hx, hxapp⟩ := jXapp (F.source.index (s 0)) (F.source.index (s 1)) P.source (wi 0) (wi 1)
  obtain ⟨hy, hyapp⟩ := jYapp (F.target (s 0)) (F.target (s 1)) P.target (ki 0) (ki 1)
  let S₀ := S (s 0) P.source (hi 0)
  let S₁ := S (s 1) P.source (hi 1)
  let T₀ := T (s 0) P.target (ki 0)
  let T₁ := T (s 1) P.target (ki 1)
  obtain ⟨δX, hδX, hδXapp⟩ := exists_realized_overlap_iso
    (jX (F.source.index (s 0))) (jX (F.source.index (s 1))) S₀ S₁ hx _ hxapp
  obtain ⟨δY, hδY, hδYapp⟩ := exists_realized_overlap_iso
    (jY (F.target (s 0))) (jY (F.target (s 1))) T₀ T₁ hy _ hyapp
  have heq : δX.hom ≫ αP 1 = αP 0 ≫ δY.hom := by
    let τ := T₁.ι ≫ jY (F.target (s 1))
    apply (cancel_mono τ).mp
    have h₀ : αP 0 ≫ T₀.ι ≫ jY (F.target (s 0)) = S₀.ι ≫ jX (F.source.index (s 0)) ≫ φ.hom :=
      hα (s 0) P.source P.target (hi 0) (ki 0) P.le_preimage
    have h₁ : αP 1 ≫ τ = S₁.ι ≫ jX (F.source.index (s 1)) ≫ φ.hom :=
      hα (s 1) P.source P.target (hi 1) (ki 1) P.le_preimage
    calc
      (δX.hom ≫ αP 1) ≫ τ = δX.hom ≫ αP 1 ≫ τ := Category.assoc _ _ _
      _ = δX.hom ≫ S₁.ι ≫ jX (F.source.index (s 1)) ≫ φ.hom := congrArg (δX.hom ≫ ·) h₁
      _ = (δX.hom ≫ S₁.ι ≫ jX (F.source.index (s 1))) ≫ φ.hom := by
        simp only [Category.assoc]
      _ = (S₀.ι ≫ jX (F.source.index (s 0))) ≫ φ.hom := congrArg (· ≫ φ.hom) hδX
      _ = S₀.ι ≫ jX (F.source.index (s 0)) ≫ φ.hom := Category.assoc _ _ _
      _ = αP 0 ≫ T₀.ι ≫ jY (F.target (s 0)) := h₀.symm
      _ = αP 0 ≫ δY.hom ≫ τ := congrArg (αP 0 ≫ ·) hδY.symm
      _ = (αP 0 ≫ δY.hom) ≫ τ := (Category.assoc _ _ _).symm
  have heq' := congrArg (openApp (W := S₀) (V := T₁)) heq
  rw [← openApp_comp, ← openApp_comp, hδXapp, hδYapp] at heq'
  have heval := ConcreteCategory.congr_hom heq'.symm x
  let E := (e.app (F.source.index (s 0)) (F.source.index (s 1)) P.source (wi 0) (wi 1)).hom
  let D := (d.app (F.target (s 0)) (F.target (s 1)) P.target (ki 0) (ki 1)).hom
  let cA := A.idealSections (F.source.index (s 0)) P.source (wi 0) P.affine_source
  let y := ((BY (s 1)).reduce (ki 1)).hom x
  change (openApp (αP 0)).hom (D.hom x) - E.hom ((openApp (αP 1)).hom x) =
    cA.coeff ((((cechπ F.opens M 1 s).hom (0 : (C).X 1)).val P).val y)
  rw [show (openApp (αP 0)).hom (D.hom x) = E.hom ((openApp (αP 1)).hom x) from heval,
    sub_self, map_zero]
  change 0 = cA.coeff (((0 : derivationsAlongOn (p := p₀) (q := q₀) m I
    (inter F.opens s)).val P).val y)
  simp only [Submodule.coe_zero, Pi.zero_apply, LinearMap.zero_apply, map_zero]

end ChangeOfLocalMaps

private theorem homologyπ_eq_of_sub_d
    {S : Type u} [CommRing S] (C : CochainComplex (ModuleCat.{u} S) ℕ)
    {z z' : C.cycles 1} (u : C.X 0)
    (h : (C.iCycles 1).hom z' = (C.iCycles 1).hom z - (C.d 0 1).hom u) :
    (C.homologyπ 1).hom z' = (C.homologyπ 1).hom z := by
  have hz : z' = z - (C.toCycles 0 1).hom u := by
    apply (ModuleCat.mono_iff_injective (C.iCycles 1)).mp inferInstance
    have he : (C.iCycles 1).hom ((C.toCycles 0 1).hom u) = (C.d 0 1).hom u :=
      ConcreteCategory.congr_hom (C.toCycles_i 0 1) u
    rw [map_sub, h, he]
  have hu : (C.homologyπ 1).hom ((C.toCycles 0 1).hom u) = 0 :=
    ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ (i := 0) (j := 1)) u
  rw [hz, map_sub, hu, sub_zero]

private theorem d_eq_of_homologyπ_eq_zero
    {S : Type u} [CommRing S] (C : CochainComplex (ModuleCat.{u} S) ℕ) (z : C.cycles 1)
    (h : (C.homologyπ 1).hom z = 0) :
    ∃ u : C.X 0, (C.d 0 1).hom u = (C.iCycles 1).hom z := by
  let Q := ShortComplex.mk (C.toCycles 0 1) (C.homologyπ 1)
    (C.toCycles_comp_homologyπ (i := 0) (j := 1))
  have hp : (ComplexShape.up ℕ).prev 1 = 0 :=
    (ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl)
  have hExact : Q.Exact := Q.exact_of_g_is_cokernel (C.homologyIsCokernel (i := 0) (j := 1) hp)
  have hz : z ∈ LinearMap.ker Q.g.hom := LinearMap.mem_ker.mpr h
  have hz' : z ∈ LinearMap.range Q.f.hom := by
    rw [hExact.moduleCat_range_eq_ker]
    exact hz
  obtain ⟨u, hu⟩ := hz'
  exact ⟨u, (ConcreteCategory.congr_hom (C.toCycles_i 0 1) u).symm.trans
    (congrArg ((C.iCycles 1).hom) hu)⟩

private theorem discrepancy_homology_independent
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
    {m : X ⟶ Y} (hm : m ≫ (g ≫ σ[π]) = f ≫ σ[π])
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} {F : MorphismCover m K J}
    {A : LiftAtlas π f K} {B : LiftAtlas π g J}
    (a a' : LocalMaps m F A B) (e : A.Transitions) (d : B.Transitions)
    (z z' : (morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F).cycles 1)
    (hz : a.RepresentsDefect e d (((morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π])
        m (RingHom.ker π) F).iCycles 1).hom z))
    (hz' : a'.RepresentsDefect e d (((morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π])
        m (RingHom.ker π) F).iCycles 1).hom z')) :
    let C := morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F
    (C.homologyπ 1).hom z' = (C.homologyπ 1).hom z := by
  dsimp only
  let C := morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F
  obtain ⟨u, hu⟩ := exists_localMapsChange hm a a'
  have h := representsDefect_sub_d_of_change a a' e d u hu ((C.iCycles 1).hom z) hz
  exact homologyπ_eq_of_sub_d C u (discrepancyCochain_unique a' e d hz' h)

private theorem exists_common_discrepancy_class
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
    {m : X ⟶ Y} (hm : m ≫ (g ≫ σ[π]) = f ≫ σ[π])
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} {F : MorphismCover m K J}
    {A : LiftAtlas π f K} {B : LiftAtlas π g J}
    (a₀ : LocalMaps m F A B) (e : A.Transitions) (d : B.Transitions)
    (he : e.IsCocycle) (hd : d.IsCocycle) :
    let C := morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F
    ∃ z₀ : C.cycles 1, a₀.RepresentsDefect e d ((C.iCycles 1).hom z₀) ∧
      ∀ a : LocalMaps m F A B,
        (∃ z : C.cycles 1, a.RepresentsDefect e d ((C.iCycles 1).hom z)) ∧
        ∀ z : C.cycles 1, a.RepresentsDefect e d ((C.iCycles 1).hom z) →
          (C.homologyπ 1).hom z = (C.homologyπ 1).hom z₀ := by
  obtain ⟨z₀, hz₀⟩ := exists_discrepancyCycle hm a₀ e d he hd
  refine ⟨z₀, hz₀, fun a => ⟨exists_discrepancyCycle hm a e d he hd, ?_⟩⟩
  exact fun z hz => discrepancy_homology_independent hm a₀ a e d z₀ z hz₀ hz

theorem morphism_lift_obstruction_eq_zero_iff_aux
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    [IsSeparated f] [IsSeparated g]
    (m : X ⟶ Y) (hm : m ≫ g = f)
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} (F : MorphismCover m K J)
    (A : LiftAtlas π f K) (B : LiftAtlas π g J)
    (e : A.Transitions) (d : B.Transitions)
    (he : e.IsCocycle) (hd : d.IsCocycle)
    (LX : MarkedSmoothLift f π) (LY : MarkedSmoothLift g π)
    (hLX : e.Realizes LX) (hLY : d.Realizes LY) :
    let C := morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F
    Nonempty (LocalMaps m F A B) ∧
      ∃ o : C.homology 1,
        (∀ a : LocalMaps m F A B,
          (∃ z : C.cycles 1, a.RepresentsDefect e d ((C.iCycles 1).hom z)) ∧
          ∀ z : C.cycles 1, a.RepresentsDefect e d ((C.iCycles 1).hom z) →
            (C.homologyπ 1).hom z = o) ∧
        (o = 0 ↔ Nonempty (MarkedMorphism m LX LY)) := by
  dsimp only
  let hbase : m ≫ (g ≫ σ[π]) = f ≫ σ[π] :=
    (Category.assoc m g σ[π]).symm.trans (congrArg (· ≫ σ[π]) hm)
  let C := morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F
  obtain ⟨a₀⟩ := localMaps_nonempty hπ hI hbase F A B
  obtain ⟨z₀, hz₀, hClass⟩ := exists_common_discrepancy_class hbase a₀ e d he hd
  refine ⟨⟨a₀⟩, (C.homologyπ 1).hom z₀, hClass, ?_⟩
  constructor
  · intro hz
    obtain ⟨u, hu⟩ := d_eq_of_homologyπ_eq_zero C z₀ hz
    obtain ⟨a, ha⟩ := d_boundary_gives_compatible_affine_maps a₀ e d
      ((C.iCycles 1).hom z₀) hz₀ u hu
    exact exists_markedMorphism_of_affineCompatibility hπ hI a e d ha LX LY hLX hLY
  · rintro ⟨φ⟩
    obtain ⟨a, ha⟩ := exists_zeroDiscrepancy_of_markedMorphism hπ hI e d LX LY hLX hLY φ
    have hCycle : a.RepresentsDefect e d ((C.iCycles 1).hom (0 : C.cycles 1)) := by
      rw [map_zero]
      exact ha
    simpa only [map_zero] using ((hClass a).2 0 hCycle).symm

private theorem cyclesMap_cochain
    {S : Type u} [CommRing S] {C D : CochainComplex (ModuleCat.{u} S) ℕ}
    (T : C ⟶ D) (n : ℕ) (z : C.cycles n) :
    (D.iCycles n).hom ((HomologicalComplex.cyclesMap T n).hom z) =
      (T.f n).hom ((C.iCycles n).hom z) :=
  ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i T n) z

private theorem cyclesMap_class
    {S : Type u} [CommRing S] {C D : CochainComplex (ModuleCat.{u} S) ℕ}
    (T : C ⟶ D) (n : ℕ) (z : C.cycles n) :
    (D.homologyπ n).hom ((HomologicalComplex.cyclesMap T n).hom z) =
      (HomologicalComplex.homologyMap T n).hom ((C.homologyπ n).hom z) :=
  (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality T n) z).symm

theorem scheme_obstruction_natural_for_morphism_aux
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    [IsSeparated f] [IsSeparated g]
    (m : X ⟶ Y) (hm : m ≫ g = f)
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} (F : MorphismCover m K J)
    (A : LiftAtlas π f K) (B : LiftAtlas π g J)
    (e : A.Transitions) (d : B.Transitions)
    (zx : (derivationCech (f ≫ σ[π]) (RingHom.ker π) K).cycles 2)
    (zy : (derivationCech (g ≫ σ[π]) (RingHom.ker π) J).cycles 2)
    (hx : e.RepresentsDefect zx) (hy : d.RepresentsDefect zy) :
    let hbase : m ≫ (g ≫ σ[π]) = f ≫ σ[π] :=
      (Category.assoc m g σ[π]).symm.trans (congrArg (· ≫ σ[π]) hm)
    let CX := derivationCech (f ≫ σ[π]) (RingHom.ker π) K
    let CY := derivationCech (g ≫ σ[π]) (RingHom.ker π) J
    let C := morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F
    ∃ (T : ComparisonMaps m hbase (RingHom.ker π) F)
      (a : LocalMaps m F A B) (b : C.X 1),
      a.RepresentsDefect e d b ∧
      (C.d 1 2).hom b =
        (T.target.f 2).hom ((CY.iCycles 2).hom zy) -
          (T.source.f 2).hom ((CX.iCycles 2).hom zx) ∧
      (HomologicalComplex.homologyMap T.target 2).hom ((CY.homologyπ 2).hom zy) =
        (HomologicalComplex.homologyMap T.source 2).hom ((CX.homologyπ 2).hom zx) := by
  dsimp only
  let hbase : m ≫ (g ≫ σ[π]) = f ≫ σ[π] :=
    (Category.assoc m g σ[π]).symm.trans (congrArg (· ≫ σ[π]) hm)
  let C := morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F
  let T := comparisonMaps m hbase (RingHom.ker π) F
  obtain ⟨a⟩ := localMaps_nonempty hπ hI hbase F A B
  obtain ⟨b, hb⟩ := exists_discrepancyCochain hbase a e d
  have hd := discrepancy_boundary hbase a e d zx zy hx hy T b hb
  refine ⟨T, a, b, hb, hd, ?_⟩
  let z : C.cycles 2 := (HomologicalComplex.cyclesMap T.target 2).hom zy -
    (HomologicalComplex.cyclesMap T.source 2).hom zx
  have hz : (C.iCycles 2).hom z = (C.d 1 2).hom b := by
    rw [hd]
    simp only [z, map_sub, cyclesMap_cochain]
  have hCycle : z = (C.toCycles 1 2).hom b := by
    apply (ModuleCat.mono_iff_injective (C.iCycles 2)).mp inferInstance
    exact hz.trans (ConcreteCategory.congr_hom (C.toCycles_i 1 2) b).symm
  have hClass : (C.homologyπ 2).hom z = 0 := by
    rw [hCycle]
    exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ (i := 1) (j := 2)) b
  simp only [z, map_sub, cyclesMap_class] at hClass
  exact sub_eq_zero.mp hClass

theorem morphism_lift_obstruction_twist_aux
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    [IsSeparated f] [IsSeparated g]
    (m : X ⟶ Y) (hm : m ≫ g = f)
    {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover} (F : MorphismCover m K J)
    (A : LiftAtlas π f K) (B : LiftAtlas π g J)
    {e e' : A.Transitions} {d d' : B.Transitions}
    (he : e.IsCocycle) (hd : d.IsCocycle)
    (a : LocalMaps m F A B)
    (zx : (derivationCech (f ≫ σ[π]) (RingHom.ker π) K).cycles 1)
    (zy : (derivationCech (g ≫ σ[π]) (RingHom.ker π) J).cycles 1)
    (hx : e.ChangesBy e' zx) (hy : d.ChangesBy d' zy)
    (z : (morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F).cycles 1)
    (hz : a.RepresentsDefect e d
      (((morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F).iCycles 1).hom z)) :
    let hbase : m ≫ (g ≫ σ[π]) = f ≫ σ[π] :=
      (Category.assoc m g σ[π]).symm.trans (congrArg (· ≫ σ[π]) hm)
    let CX := derivationCech (f ≫ σ[π]) (RingHom.ker π) K
    let CY := derivationCech (g ≫ σ[π]) (RingHom.ker π) J
    let C := morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F
    ∀ T : ComparisonMaps m hbase (RingHom.ker π) F,
      ∃ z' : C.cycles 1,
        a.RepresentsDefect e' d' ((C.iCycles 1).hom z') ∧
        (C.iCycles 1).hom z' = (C.iCycles 1).hom z +
          ((T.target.f 1).hom ((CY.iCycles 1).hom zy) -
            (T.source.f 1).hom ((CX.iCycles 1).hom zx)) ∧
        (C.homologyπ 1).hom z' = (C.homologyπ 1).hom z +
          ((HomologicalComplex.homologyMap T.target 1).hom ((CY.homologyπ 1).hom zy) -
            (HomologicalComplex.homologyMap T.source 1).hom ((CX.homologyπ 1).hom zx)) := by
  dsimp only
  intro T
  let C := morphismCech (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F
  let bx := ((derivationCech (f ≫ σ[π]) (RingHom.ker π) K).iCycles 1).hom zx
  let by' := ((derivationCech (g ≫ σ[π]) (RingHom.ker π) J).iCycles 1).hom zy
  let z' : C.cycles 1 := z +
    ((HomologicalComplex.cyclesMap T.target 1).hom zy -
      (HomologicalComplex.cyclesMap T.source 1).hom zx)
  have hcochain : (C.iCycles 1).hom z' = (C.iCycles 1).hom z +
      ((T.target.f 1).hom by' - (T.source.f 1).hom bx) := by
    simp only [z', bx, by', map_add, map_sub, cyclesMap_cochain]
  refine ⟨z', ?_, hcochain, ?_⟩
  · intro s P x
    rw [hcochain]
    let hi := P.le_source.trans (leOfHom (interπ F.opens s 0)).1
    let hj := P.le_source.trans (leOfHom (interπ F.opens s 1)).1
    let ki := P.le_target.trans (leOfHom (interπ F.opens s 0)).2
    let kj := P.le_target.trans (leOfHom (interπ F.opens s 1)).2
    let wi := hi.trans (F.source.le_open (s 0))
    let wj := hj.trans (F.source.le_open (s 1))
    let φ := a.app (s 0) P.source P.target hi ki P.le_preimage
    let ψ := a.app (s 1) P.source P.target hj kj P.le_preimage
    let coeffA := A.idealSections (F.source.index (s 0)) P.source wi P.affine_source
    let coeffB := B.idealSections (F.target (s 0)) P.target ki P.affine_target
    let y := ((B.chart (F.target (s 1))).reduce kj).hom x
    let eval := fun b : C.X 1 =>
      (((cechπ F.opens (derivationsAlongPresheaf (p := f ≫ σ[π]) (q := g ≫ σ[π])
        m (RingHom.ker π)) 1 s).hom b).val P).val y
    let E := (e.app (F.source.index (s 0)) (F.source.index (s 1)) P.source wi wj).hom
    let E' := (e'.app (F.source.index (s 0)) (F.source.index (s 1)) P.source wi wj).hom
    let D := (d.app (F.target (s 0)) (F.target (s 1)) P.target ki kj).hom
    let D' := (d'.app (F.target (s 0)) (F.target (s 1)) P.target ki kj).hom
    change φ.hom (D'.hom x) - E'.hom (ψ.hom x) =
      coeffA.coeff (eval ((C.iCycles 1).hom z + ((T.target.f 1).hom by' - (T.source.f 1).hom bx)))
    have hEval (b c t : C.X 1) :
        eval (b + (c - t)) = eval b + (eval c - eval t) := by
      simp only [eval, map_add, map_sub]
      rfl
    have hSource : E'.hom (ψ.hom x) - E.hom (ψ.hom x) =
        coeffA.coeff (eval ((T.source.f 1).hom bx)) := by
      have hred : ((A.chart (F.source.index (s 1))).reduce wj).hom (ψ.hom x) =
          (m.appLE P.target P.source P.le_preimage).hom y :=
        ConcreteCategory.congr_hom (a.reduce (s 1) P.source P.target hj kj P.le_preimage) x
      let hW := (P.le_source.trans (F.refinedTupleLE s)).trans
        (leOfHom (F.source.tupleRestriction s))
      have hchange := hx (F.source.index ∘ s) P.source hW P.affine_source wi wj (ψ.hom x)
      have hcompare := T.source_apply 1 s P bx y
      change eval ((T.source.f 1).hom bx) = _ at hcompare
      rw [refinement_eval _ _ F.source 1 s bx P.source
        (P.le_source.trans (F.refinedTupleLE s)) P.affine_source] at hcompare
      change E'.hom (ψ.hom x) - E.hom (ψ.hom x) =
        coeffA.coeff (((cechπ K.U (derivationPresheaf (f ≫ σ[π]) (RingHom.ker π)) 1
          (F.source.index ∘ s)).hom bx).val ⟨P.source, hW, P.affine_source⟩
            (((A.chart (F.source.index (s 1))).reduce wj).hom (ψ.hom x))) at hchange
      rw [hred] at hchange
      exact hchange.trans (congrArg coeffA.coeff hcompare.symm)
    have hTarget : φ.hom (D'.hom x) - φ.hom (D.hom x) =
        coeffA.coeff (eval ((T.target.f 1).hom by')) := by
      have hchange := hy (F.target ∘ s) P.target (P.le_target.trans (F.targetTupleLE s))
        P.affine_target ki kj x
      change D'.hom x - D.hom x = coeffB.coeff _ at hchange
      have hbase : m ≫ (g ≫ σ[π]) = f ≫ σ[π] :=
        (Category.assoc m g σ[π]).symm.trans (congrArg (· ≫ σ[π]) hm)
      rw [← map_sub, hchange, coeff_natural hbase coeffA coeffB P.le_preimage φ
        (a.overBase (s 0) P.source P.target hi ki P.le_preimage)
        (a.reduce (s 0) P.source P.target hi ki P.le_preimage)]
      exact congrArg coeffA.coeff (T.target_apply 1 s P by' y).symm
    have hOld : φ.hom (D.hom x) - E.hom (ψ.hom x) =
        coeffA.coeff (eval ((C.iCycles 1).hom z)) := hz s P x
    rw [hEval, map_add, map_sub, ← hOld, ← hSource, ← hTarget]
    abel
  · simp only [z', map_add, map_sub, cyclesMap_class]

#print axioms scheme_obstruction_natural_for_morphism_aux
#print axioms morphism_lift_obstruction_eq_zero_iff_aux
#print axioms morphism_lift_obstruction_twist_aux
#print axioms exists_markedMorphism_of_affineCompatibility
#print axioms exists_zeroDiscrepancy_of_markedMorphism
#print axioms cechComparison
#print axioms pullSections_restrict
#print axioms sourceCoefficients
#print axioms pullCoefficient
#print axioms pullCoefficient_smul
#print axioms pullCoefficient_restrict
#print axioms targetCoefficients
#print axioms comparisonMaps
#print axioms appLE_of_eq
#print axioms appLE_of_openSquare
#print axioms reduceOpen
#print axioms reduceOpen_ι
#print axioms reduceOpen_appTop
#print axioms chart_reduce_base
#print axioms coeff_mul_lift
#print axioms reductionKer_nilpotent
#print axioms appTop_ext_affine
#print axioms mapBetweenOpens
#print axioms mapBetweenOpens_ι
#print axioms existsLiftedChartMap
#print axioms specMap_surjective_squareZero
#print axioms reduceOpen_surjective
#print axioms openApp
#print axioms openApp_comp
#print axioms openApp_homOfLE
#print axioms openApp_reduceOpen
#print axioms reduceOpen_homOfLE
#print axioms range_subset_of_surjective_square
#print axioms mapBetweenOpens_homOfLE
#print axioms restrictLiftedChartMap_square
#print axioms restrictLiftedChartMap_range
#print axioms restrictLiftedChartMap
#print axioms restrictLiftedChartMap_ι
#print axioms restrictLiftedChartMap_reduce
#print axioms localMaps_nonempty
#print axioms exists_pairDerivation
#print axioms chartRestriction_reduce
#print axioms coeff_restrict
#print axioms exists_discrepancyCochain
#print axioms coeff_transition
#print axioms cochain_ext
#print axioms affinePair_face
#print axioms along_d_one_eval
#print axioms signed_boundary_of_evaluations
#print axioms tripleSourceBound
#print axioms tripleTargetBound
#print axioms discrepancy_face_transport_at
#print axioms target_triple_defect_after_map
#print axioms source_triple_defect_before_map
#print axioms discrepancy_boundary_liftedSection
#print axioms discrepancy_boundary
#print axioms cycle_of_d_eq_zero
#print axioms cocycle_represents_zero
#print axioms exists_discrepancyCycle
#print axioms discrepancyCochain_unique
#print axioms addDerivationToRingMap
#print axioms exists_corrected_affine_map
#print axioms mapFromSections
#print axioms openApp_mapFromSections
#print axioms openApp_injective
#print axioms range_openChartEmbedding
#print axioms openAppIso
#print axioms exists_realized_overlap_iso
#print axioms openApp_mapBetweenOpens
#print axioms reduceOpen_realization_comp
#print axioms exists_chartMap_from_markedMorphism
#print axioms markedReduction_bijective
#print axioms range_liftOpen_in_marked
#print axioms exists_overlap_pullback_iso
#print axioms sourceLiftOpen
#print axioms targetLiftOpen
#print axioms targetLiftOpen_isAffine
#print axioms schemeMapOnPair
#print axioms openApp_schemeMapOnPair
#print axioms schemeMapOnPair_overBase
#print axioms schemeMapOnPair_reduce
#print axioms schemeMapOnPair_restrict
#print axioms schemeMapOnPair_overlap
#print axioms maximalChartPair
#print axioms overlappingChartPair
#print axioms AffineSectionMaps
#print axioms sectionMapsOnAffinePairs
#print axioms chartPair
#print axioms affineMapsChange
#print axioms localMapsChange
#print axioms representsAffineDefect
#print axioms exists_localMapsChange
#print axioms along_d_zero_eval
#print axioms affineDefect_sub_d_of_change
#print axioms representsDefect_sub_d_of_change
#print axioms AffineLiftMapFamily
#print axioms singletonPair
#print axioms affineCorrection
#print axioms affineCorrection_restrict
#print axioms exists_affine_correction
#print axioms d_boundary_gives_compatible_affine_maps
#print axioms affine_overlap_commutes
#print axioms homologyπ_eq_of_sub_d
#print axioms d_eq_of_homologyπ_eq_zero
#print axioms discrepancy_homology_independent
#print axioms exists_common_discrepancy_class
#print axioms nonempty_morphismCover_aux
#print axioms refinement_eval
#print axioms coeff_natural
#print axioms cyclesMap_cochain
#print axioms cyclesMap_class

end HodgeLean.Foundations.Library.Families.AbelianDeformMorphism
