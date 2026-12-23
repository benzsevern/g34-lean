module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackAnalyticMaps
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! # Holomorphic evaluations on an affine algebraic product

The affine pullback gives a pushout of rings. Evaluating the two components in the
ring of holomorphic functions therefore gives holomorphic evaluations of all regular
functions on the product.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Opposite
open HodgeLean.Foundations.Analytic
open AlgebraicGeometry.SingularCycles
open scoped MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas

variable {N : Type} [TopologicalSpace N]

/-- Holomorphicity into an affine scheme can be tested on evaluations of global
regular functions. Principal opens supply the quotient expressions for local functions.
Source: SGA 1 (1971), Exposé XII, §1.1 (checked against source). -/
theorem affine_isHom_of_evaluate (S : an_ReducedSpace N)
    {Z : Over (Spec ↧ℂ)} [IsAffine Z.left]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (f : N → ComplexPoint Z) (hf : Continuous f)
    (h : ∀ a : Γ(Z.left, ⊤), S.IsHolFun (fun x : (univ : Set N) ↦ Point.evaluate ⊤ a (f x))) :
    an_IsHom S (f4_analytification Z) f := by
  rw [an_isHom_iff_chart]
  refine ⟨hf, fun k ↦ ?_⟩
  have hcoords : ∀ j : Fin k.val.n, S.IsHolFun
      (fun x : f ⁻¹' k.val.dom ↦ Point.evaluate k.val.U.val (k.val.coord j) (f x)) := by
    intro j
    apply holFun_of_local S
    intro x
    obtain ⟨a, ha, hxa⟩ := (isAffineOpen_top Z.left).exists_basicOpen_le
      (V := k.val.U.val) ⟨(f x).underlying, x.2⟩ (by trivial)
    let s : Γ(Z.left, Z.left.basicOpen a) :=
      Z.left.presheaf.map (homOfLE ha).op (k.val.coord j)
    obtain ⟨m, c, hc⟩ := Point.exists_evaluate_basicOpen_eq_div (X := Z) (isAffineOpen_top Z.left) a s
    let W : Set N := f ⁻¹' Point.overOpen (Z.left.basicOpen a)
    have hsub : W ⊆ f ⁻¹' k.val.dom := fun _ hw ↦ ha hw
    refine ⟨W, hsub, (Point.isOpen_overOpen _).preimage hf, hxa, ?_⟩
    have hA : S.IsHolFun (fun x : W ↦ Point.evaluate ⊤ a (f x)) :=
      anrem_isHolFun_restrict S (subset_univ W) (h a)
    have hC : S.IsHolFun (fun x : W ↦ Point.evaluate ⊤ c (f x)) :=
      anrem_isHolFun_restrict S (subset_univ W) (h c)
    have hn (x : W) : Point.evaluate ⊤ a (f x) ^ m ≠ 0 :=
      pow_ne_zero _ ((Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero a (f x) trivial).mp x.2)
    have hpow := (S.atlas.holSubring W).pow_mem hA m
    have hinv := holFun_inv S _ hpow hn
    have hdiv := anrem_isHolFun_mul S hC hinv
    convert hdiv using 2 with y
    rw [Point.evaluate_res ha (k.val.coord j) (f y) y.2]
    exact (hc (f y) y.2).trans (div_eq_mul_inv _ _)
  intro i x hx
  let c := S.atlas.chart i
  choose W hW hxW G hG heq using fun j ↦ hcoords j ⟨x, hx.1⟩ i hx.2
  obtain ⟨O, hO, htrace⟩ := anb_exists_open_trace c (isOpen_iInter_of_finite hW)
  let F : (Fin c.n → ℂ) → (Fin k.val.n → ℂ) := fun y j ↦ G j y
  have hF : AnalyticAt ℂ F (c.toFun x) := analyticAt_pi_iff.2 hG
  refine ⟨O ∩ {y | AnalyticAt ℂ F y}, hO.inter (isOpen_analyticAt ℂ F),
    ⟨(htrace x hx.2).2 (mem_iInter.2 hxW), hF⟩, F, fun _ hy ↦ hy.2, ?_⟩
  intro y hy hyO
  funext j
  exact heq j ⟨y, hy.1⟩ ⟨mem_iInter.1 ((htrace y hy.2).1 hyO.1) j, hy.2⟩

private def evaluationMap {Z : Over (Spec ↧ℂ)} (f : N → ComplexPoint Z) :
    Γ(Z.left, ⊤) ⟶ CommRingCat.of (↥(univ : Set N) → ℂ) :=
  CommRingCat.ofHom (RingHom.pi fun x : (univ : Set N) ↦
    (Point.evaluationHom ⊤ ⟨f x, trivial⟩).hom)

private theorem evaluationMap_apply {Z : Over (Spec ↧ℂ)} (f : N → ComplexPoint Z)
    (s : Γ(Z.left, ⊤)) (x : (univ : Set N)) :
    evaluationMap f s x = Point.evaluate ⊤ s (f x) :=
  Point.evaluationHom_apply ⊤ ⟨f x, trivial⟩ s

private theorem evaluationMap_appTop {A Z : Over (Spec ↧ℂ)} (a : Z ⟶ A)
    (f : N → ComplexPoint Z) :
    a.left.appTop ≫ evaluationMap f = evaluationMap (Point.map a ∘ f) := by
  ext s x
  change Point.evaluationHom ⊤ ⟨f x, trivial⟩ (a.left.appTop s) =
    Point.evaluationHom ⊤ ⟨Point.map a (f x), trivial⟩ s
  rw [Point.evaluationHom_apply, Point.evaluationHom_apply]
  rw [ComplexPoint.evaluate_top_eq_appTop, ComplexPoint.evaluate_top_eq_appTop]
  change _ = (Scheme.ΓSpecIso ↧ℂ).hom (((f x).left ≫ a.left).appTop s)
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- Holomorphic maps to the factors of an affine product give a holomorphic map into
that product. The ring map of evaluations factors through the ring of holomorphic functions.
Source: SGA 1 (1971), Exposé XII, §1.1(b) (checked against source). -/
theorem affine_product_isHom (S : an_ReducedSpace N)
    {A B : Over (Spec ↧ℂ)} [IsAffine A.left] [IsAffine B.left]
    [LocallyOfFiniteType A.hom] [QuasiCompact A.hom] [IsSeparated A.hom]
    [LocallyOfFiniteType B.hom] [QuasiCompact B.hom] [IsSeparated B.hom]
    [LocallyOfFiniteType (A ⊗ B).hom] [QuasiCompact (A ⊗ B).hom] [IsSeparated (A ⊗ B).hom]
    (f : N → ComplexPoint (A ⊗ B)) (hf : Continuous f)
    (ha : an_IsHom S (f4_analytification A)
      (Point.map (CartesianMonoidalCategory.fst A B) ∘ f))
    (hb : an_IsHom S (f4_analytification B)
      (Point.map (CartesianMonoidalCategory.snd A B) ∘ f)) :
    an_IsHom S (f4_analytification (A ⊗ B)) f := by
  let a := CartesianMonoidalCategory.fst A B
  let b := CartesianMonoidalCategory.snd A B
  let T := S.atlas.holSubring (univ : Set N)
  let k : CommRingCat.of T ⟶ CommRingCat.of (↥(univ : Set N) → ℂ) :=
    CommRingCat.ofHom T.subtype
  have hka (s : Γ(A.left, ⊤)) :
      evaluationMap (Point.map a ∘ f) s ∈ T := by
    have hh := ha.2 _ (Point.isOpen_overOpen (⊤ : A.left.Opens)) _
      (f4_isHolFun_evaluate A ⊤ s)
    have hsub : (univ : Set N) ⊆ (Point.map a ∘ f) ⁻¹' Point.overOpen (⊤ : A.left.Opens) :=
      fun _ _ ↦ trivial
    change S.IsHolFun (evaluationMap _ s)
    convert anrem_isHolFun_restrict S hsub hh using 2 with x
    exact evaluationMap_apply _ _ x
  have hkb (s : Γ(B.left, ⊤)) :
      evaluationMap (Point.map b ∘ f) s ∈ T := by
    have hh := hb.2 _ (Point.isOpen_overOpen (⊤ : B.left.Opens)) _
      (f4_isHolFun_evaluate B ⊤ s)
    have hsub : (univ : Set N) ⊆ (Point.map b ∘ f) ⁻¹' Point.overOpen (⊤ : B.left.Opens) :=
      fun _ _ ↦ trivial
    change S.IsHolFun (evaluationMap _ s)
    convert anrem_isHolFun_restrict S hsub hh using 2 with x
    exact evaluationMap_apply _ _ x
  let ea : Γ(A.left, ⊤) ⟶ CommRingCat.of T :=
    CommRingCat.ofHom ((evaluationMap (Point.map a ∘ f)).hom.codRestrict T hka)
  let eb : Γ(B.left, ⊤) ⟶ CommRingCat.of T :=
    CommRingCat.ofHom ((evaluationMap (Point.map b ∘ f)).hom.codRestrict T hkb)
  have ha' : ea ≫ k = a.left.appTop ≫ evaluationMap f := (evaluationMap_appTop a f).symm
  have hb' : eb ≫ k = b.left.appTop ≫ evaluationMap f := (evaluationMap_appTop b f).symm
  have hP : IsPushout A.hom.appTop B.hom.appTop a.left.appTop b.left.appTop :=
    isPushout_appTop_of_isPullback (IsPullback.of_hasPullback A.hom B.hom)
  have hcompat : A.hom.appTop ≫ ea = B.hom.appTop ≫ eb := by
    have h : (A.hom.appTop ≫ ea) ≫ k = (B.hom.appTop ≫ eb) ≫ k := by
      rw [Category.assoc, Category.assoc, ha', hb', ← Category.assoc, ← Category.assoc, hP.w]
    apply CommRingCat.hom_ext
    apply DFunLike.ext
    intro z
    apply Subtype.ext
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) z
  let H := hP.desc ea eb hcompat
  have hH : H ≫ k = evaluationMap f := by
    apply hP.hom_ext
    · rw [← Category.assoc, hP.inl_desc, ha']
    · rw [← Category.assoc, hP.inr_desc, hb']
  letI : IsAffine (A ⊗ B).left := inferInstanceAs (IsAffine (pullback A.hom B.hom))
  apply affine_isHom_of_evaluate S f hf
  intro s
  have hh : S.IsHolFun ((H s).val) := (H s).property
  have heq := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hH) s
  change (H s).val = evaluationMap f s at heq
  rw [heq] at hh
  convert hh using 2 with x
  exact (evaluationMap_apply f s x).symm

#print axioms affine_isHom_of_evaluate
#print axioms affine_product_isHom

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas
