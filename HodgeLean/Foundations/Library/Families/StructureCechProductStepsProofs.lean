module

public import HodgeLean.Foundations.Library.Families.StructureCechProductStepsDefs
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace HodgeLean.Foundations.Library.Families.StructureCechProduct

open WeilModuliSmallLiftAxisH1
open WeilModuliSmallLiftRosatiRigid (OneCochain restrictSection)

private noncomputable def relativeAppLE {S X P : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (p : P ⟶ X) (k : P ⟶ S) (hk : p ≫ f = k)
    (U : X.Opens) (V : P.Opens) (h : V ≤ p ⁻¹ᵁ U) :
    RelativeSections f U →ₗ[Γ(S, ⊤)] RelativeSections k V := by
  let R := Γ(S, ⊤)
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ S.isoSpec.hom) U
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (k ≫ S.isoSpec.hom) V
  have hcomp : (f ≫ S.isoSpec.hom).appLE ⊤ U le_top ≫ p.appLE U V h =
      (k ≫ S.isoSpec.hom).appLE ⊤ V le_top := by
    calc
      _ = (p ≫ (f ≫ S.isoSpec.hom)).appLE ⊤ V le_top :=
        Scheme.Hom.appLE_comp_appLE p (f ≫ S.isoSpec.hom) ⊤ U V le_top h
      _ = _ := congrArg (fun d : P ⟶ Spec (.of R) => d.appLE ⊤ V le_top)
        ((Category.assoc p f S.isoSpec.hom).symm.trans (congrArg (· ≫ S.isoSpec.hom) hk))
  let pull : Γ(X, U) →ₐ[R] Γ(P, V) :=
    { (p.appLE U V h).hom with
      commutes' := fun r => by
        let base := (Scheme.ΓSpecIso (.of R)).inv
        have eq := (Category.assoc base ((f ≫ S.isoSpec.hom).appLE ⊤ U le_top)
          (p.appLE U V h)).trans (congrArg (base ≫ ·) hcomp)
        exact congrArg (fun m : CommRingCat.of R ⟶ Γ(P, V) => m.hom r) eq }
  exact pull.toLinearMap

private def cochainEvaluation {S X : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (K : X.OrderedAffineCover) (a b : K.ι) :
    RelativeOneCochain f K →ₗ[Γ(S, ⊤)] RelativeSections f (K.U a ⊓ K.U b) where
  toFun x := x a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def relativeMul {S P : Scheme.{u}} [IsAffine S]
    (k : P ⟶ S) (W : P.Opens) :
    RelativeSections k W →ₗ[Γ(S, ⊤)] RelativeSections k W →ₗ[Γ(S, ⊤)] RelativeSections k W :=
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (k ≫ S.isoSpec.hom) W
  LinearMap.mul Γ(S, ⊤) Γ(P, W)

private noncomputable def externalCup {S P : Scheme.{u}} [IsAffine S] (k : P ⟶ S)
    (M : P.OrderedAffineCover) {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    [Module Γ(S, ⊤) A] [Module Γ(S, ⊤) B]
    (l : ∀ a b, A →ₗ[Γ(S, ⊤)] RelativeSections k (M.U a ⊓ M.U b))
    (r : ∀ a b, B →ₗ[Γ(S, ⊤)] RelativeSections k (M.U a ⊓ M.U b)) :
    A ⊗[Γ(S, ⊤)] B →ₗ[Γ(S, ⊤)] RelativeOneCochain k M :=
  LinearMap.pi fun a => LinearMap.pi fun b =>
    TensorProduct.lift ((relativeMul k _).compl₁₂ (l a b) (r a b))

private theorem externalCup_tmul {S P : Scheme.{u}} [IsAffine S] (k : P ⟶ S)
    (M : P.OrderedAffineCover) {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    [Module Γ(S, ⊤) A] [Module Γ(S, ⊤) B]
    (l : ∀ a b, A →ₗ[Γ(S, ⊤)] RelativeSections k (M.U a ⊓ M.U b))
    (r : ∀ a b, B →ₗ[Γ(S, ⊤)] RelativeSections k (M.U a ⊓ M.U b))
    (x : A) (y : B) (a b : M.ι) :
    externalCup k M l r (x ⊗ₜ y) a b = relativeMul k (M.U a ⊓ M.U b) (l a b x) (r a b y) :=
  TensorProduct.lift.tmul (f' := (relativeMul k _).compl₁₂ (l a b) (r a b)) x y

private theorem restrict_appLE_apply {X P : Scheme.{u}} (p : P ⟶ X)
    {U : X.Opens} {V W : P.Opens} (e : V ≤ p ⁻¹ᵁ U) (h : W ≤ V) (x : Γ(X, U)) :
    restrictSection h ((p.appLE U V e).hom x) = (p.appLE U W (h.trans e)).hom x :=
  congrArg (fun m : Γ(X, U) ⟶ Γ(P, W) => m.hom x) (p.appLE_map e (homOfLE h).op)

private theorem appLE_restrict_apply {X P : Scheme.{u}} (p : P ⟶ X)
    {U V : X.Opens} {W : P.Opens} (e : W ≤ p ⁻¹ᵁ V) (h : V ≤ U) (x : Γ(X, U)) :
    (p.appLE V W e).hom (restrictSection h x) =
      (p.appLE U W (e.trans ((Opens.map p.base).monotone h))).hom x :=
  congrArg (fun m : Γ(X, U) ⟶ Γ(P, W) => m.hom x) (p.map_appLE e (homOfLE h).op)

private theorem weightedPullback_cocycle {X Y P : Scheme.{u}} (p : P ⟶ X) (q : P ⟶ Y)
    (K : X.OrderedAffineCover) (M : P.OrderedAffineCover) (index : M.ι → K.ι)
    (h : ∀ a, M.U a ≤ p ⁻¹ᵁ K.U (index a)) (x : OneCochain K.U) (s : Γ(Y, ⊤))
    (hx : IsStructureCechCocycle K.U x) :
    IsStructureCechCocycle M.U (fun a b =>
      refinedPullbackOneCochain p K M index h x a b *
        (q.appLE ⊤ (M.U a ⊓ M.U b) le_top).hom s) := by
  intro a b c
  let V := K.U (index a) ⊓ K.U (index b) ⊓ K.U (index c)
  let W := M.U a ⊓ M.U b ⊓ M.U c
  have hW : W ≤ p ⁻¹ᵁ V := inf_le_inf (inf_le_inf (h a) (h b)) (h c)
  have eq := congrArg
    (fun t : Γ(X, V) => (p.appLE V W hW).hom t * (q.appLE ⊤ W le_top).hom s)
    (hx (index a) (index b) (index c))
  have hres (i j : M.ι) (hij : W ≤ M.U i ⊓ M.U j) :
      restrictSection hij (refinedPullbackOneCochain p K M index h x i j *
          (q.appLE ⊤ (M.U i ⊓ M.U j) le_top).hom s) =
        (p.appLE (K.U (index i) ⊓ K.U (index j)) W
          (hij.trans (inf_le_inf (h i) (h j)))).hom (x (index i) (index j)) *
          (q.appLE ⊤ W le_top).hom s :=
    (map_mul (restrictSection hij) _ _).trans
      (congrArg₂ (· * ·) (restrict_appLE_apply p (inf_le_inf (h i) (h j)) hij _)
        (restrict_appLE_apply q le_top hij s))
  refine (congrArg₂ (· + ·) (hres a b inf_le_left)
    (hres b c (le_inf (inf_le_left.trans inf_le_right) inf_le_right))).trans ?_
  refine Eq.trans ?_ (hres a c (le_inf (inf_le_left.trans inf_le_left) inf_le_right)).symm
  simpa only [map_add, appLE_restrict_apply, add_mul] using eq

private theorem weightedPullback_coboundary {X Y P : Scheme.{u}} (p : P ⟶ X) (q : P ⟶ Y)
    (K : X.OrderedAffineCover) (M : P.OrderedAffineCover) (index : M.ι → K.ι)
    (h : ∀ a, M.U a ≤ p ⁻¹ᵁ K.U (index a)) (x : OneCochain K.U) (s : Γ(Y, ⊤))
    (hx : IsStructureCechCoboundary K.U x) :
    IsStructureCechCoboundary M.U (fun a b =>
      refinedPullbackOneCochain p K M index h x a b *
        (q.appLE ⊤ (M.U a ⊓ M.U b) le_top).hom s) := by
  obtain ⟨t, ht⟩ := hx
  refine ⟨fun a => (p.appLE (K.U (index a)) (M.U a) (h a)).hom (t (index a)) *
    (q.appLE ⊤ (M.U a) le_top).hom s, ?_⟩
  intro a b
  let V := K.U (index a) ⊓ K.U (index b)
  let W := M.U a ⊓ M.U b
  have hWV : W ≤ p ⁻¹ᵁ V := inf_le_inf (h a) (h b)
  have hres (i : M.ι) (hi : W ≤ M.U i) (ki : V ≤ K.U (index i)) :
      (p.appLE V W hWV).hom (restrictSection ki (t (index i))) *
          (q.appLE ⊤ W le_top).hom s =
        restrictSection hi ((p.appLE (K.U (index i)) (M.U i) (h i)).hom (t (index i)) *
          (q.appLE ⊤ (M.U i) le_top).hom s) := by
    have left := appLE_restrict_apply p hWV ki (t (index i))
    have right := restrict_appLE_apply p (h i) hi (t (index i))
    exact (congrArg₂ (· * ·) (left.trans right.symm)
      (restrict_appLE_apply q le_top hi s).symm).trans (map_mul (restrictSection hi) _ _).symm
  simp only [refinedPullbackOneCochain, ht, map_sub, sub_mul]
  exact congrArg₂ (· - ·) (hres b inf_le_right inf_le_right) (hres a inf_le_left inf_le_left)

theorem structureCechProduct_externalCups_aux {S X Y P : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (g : Y ⟶ S) (p : P ⟶ X) (q : P ⟶ Y) (hbase : p ≫ f = q ≫ g)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (M : P.OrderedAffineCover)
    (left : M.ι → K.ι) (right : M.ι → L.ι)
    (hleft : ∀ a, M.U a ≤ p ⁻¹ᵁ K.U (left a))
    (hright : ∀ a, M.U a ≤ q ⁻¹ᵁ L.U (right a)) :
    StructureCechExternalCups f g p q K L M left right hleft hright := by
  let pullLeft a b :=
    (relativeAppLE f p (p ≫ f) rfl (K.U (left a) ⊓ K.U (left b))
      (M.U a ⊓ M.U b) (inf_le_inf (hleft a) (hleft b))).comp
      (cochainEvaluation f K (left a) (left b))
  let pullRight a b :=
    (relativeAppLE g q (p ≫ f) hbase.symm (L.U (right a) ⊓ L.U (right b)) (M.U a ⊓ M.U b)
      (inf_le_inf (hright a) (hright b))).comp (cochainEvaluation g L (right a) (right b))
  let globalLeft a b := relativeAppLE f p (p ≫ f) rfl ⊤ (M.U a ⊓ M.U b) le_top
  let globalRight a b := relativeAppLE g q (p ≫ f) hbase.symm ⊤ (M.U a ⊓ M.U b) le_top
  let cupLeft := externalCup (p ≫ f) M pullLeft globalRight
  let cupRight := externalCup (p ≫ f) M globalLeft pullRight
  have hL (x : RelativeOneCochain f K) (s : RelativeSections g ⊤) (a b : M.ι) :
      cupLeft (x ⊗ₜ s) a b = refinedPullbackOneCochain p K M left hleft x a b *
        (q.appLE ⊤ (M.U a ⊓ M.U b) le_top).hom s :=
    externalCup_tmul (p ≫ f) M pullLeft globalRight x s a b
  have hR (s : RelativeSections f ⊤) (y : RelativeOneCochain g L) (a b : M.ι) :
      cupRight (s ⊗ₜ y) a b = (p.appLE ⊤ (M.U a ⊓ M.U b) le_top).hom s *
        refinedPullbackOneCochain q L M right hright y a b :=
    externalCup_tmul (p ≫ f) M globalLeft pullRight s y a b
  have hR' (s : RelativeSections f ⊤) (y : RelativeOneCochain g L) :
      cupRight (s ⊗ₜ y) = fun a b =>
        refinedPullbackOneCochain q L M right hright y a b *
          (p.appLE ⊤ (M.U a ⊓ M.U b) le_top).hom s := by
    funext a b
    exact (hR s y a b).trans (mul_comm ((p.appLE ⊤ (M.U a ⊓ M.U b) le_top).hom s)
      (refinedPullbackOneCochain q L M right hright y a b))
  refine ⟨cupLeft, cupRight, hL, hR, ?_, ?_, ?_, ?_⟩
  · intro x s hx
    rw [funext (fun a => funext (hL x s a))]
    exact weightedPullback_cocycle p q K M left hleft x s hx
  · intro s y hy
    rw [hR' s y]
    exact weightedPullback_cocycle q p L M right hright y s hy
  · intro x s hx
    rw [funext (fun a => funext (hL x s a))]
    exact weightedPullback_coboundary p q K M left hleft x s hx
  · intro s y hy
    rw [hR' s y]
    exact weightedPullback_coboundary q p L M right hright y s hy

private noncomputable abbrev relativeRestrict {S X : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    {U U' : X.Opens} (h : U' ≤ U) :
    RelativeSections f U →ₗ[Γ(S, ⊤)] RelativeSections f U' :=
  (OModulePresheaf.unit (f ≫ S.isoSpec.hom)).res h

private noncomputable def sectionTensor {S X Y P : Scheme.{u}} [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} {p : P ⟶ X} {q : P ⟶ Y} (h : p ≫ f = q ≫ g)
    {U : X.Opens} {V : Y.Opens} {W : P.Opens} (hp : W ≤ p ⁻¹ᵁ U) (hq : W ≤ q ⁻¹ᵁ V) :
    RelativeSections f U ⊗[Γ(S, ⊤)] RelativeSections g V →ₗ[Γ(S, ⊤)]
      RelativeSections (p ≫ f) W :=
  TensorProduct.lift ((relativeMul (p ≫ f) W).compl₁₂
    (relativeAppLE f p (p ≫ f) rfl U W hp) (relativeAppLE g q (p ≫ f) h.symm V W hq))

private theorem sectionTensor_tmul {S X Y P : Scheme.{u}} [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} {p : P ⟶ X} {q : P ⟶ Y} (h : p ≫ f = q ≫ g)
    {U : X.Opens} {V : Y.Opens} {W : P.Opens} (hp : W ≤ p ⁻¹ᵁ U) (hq : W ≤ q ⁻¹ᵁ V)
    (a : RelativeSections f U) (b : RelativeSections g V) :
    sectionTensor h hp hq (a ⊗ₜ b) = (p.appLE U W hp).hom a * (q.appLE V W hq).hom b := by
  rw [sectionTensor, TensorProduct.lift.tmul]
  rfl

private theorem sectionTensor_restrict {S X Y P : Scheme.{u}} [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} {p : P ⟶ X} {q : P ⟶ Y} (h : p ≫ f = q ≫ g)
    {U U' : X.Opens} {V V' : Y.Opens} {W W' : P.Opens}
    (hp : W ≤ p ⁻¹ᵁ U) (hq : W ≤ q ⁻¹ᵁ V)
    (hp' : W' ≤ p ⁻¹ᵁ U') (hq' : W' ≤ q ⁻¹ᵁ V')
    (hU : U' ≤ U) (hV : V' ≤ V) (hW : W' ≤ W)
    (z : RelativeSections f U ⊗[Γ(S, ⊤)] RelativeSections g V) :
    relativeRestrict (p ≫ f) hW (sectionTensor h hp hq z) =
      sectionTensor h hp' hq' (TensorProduct.map (relativeRestrict f hU) (relativeRestrict g hV) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [sectionTensor_tmul, TensorProduct.map_tmul, sectionTensor_tmul]
    change restrictSection hW ((p.appLE _ _ hp).hom a * (q.appLE _ _ hq).hom b) =
      (p.appLE _ _ hp').hom (restrictSection hU a) * (q.appLE _ _ hq').hom (restrictSection hV b)
    change (P.presheaf.map (homOfLE hW).op).hom (_ * _) = _
    rw [map_mul]
    exact congrArg₂ (· * ·)
      ((restrict_appLE_apply p hp hW a).trans (appLE_restrict_apply p hp' hU a).symm)
      ((restrict_appLE_apply q hq hW b).trans (appLE_restrict_apply q hq' hV b).symm)
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem relative_algebraMap {S X : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    (U : X.Opens) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ S.isoSpec.hom) U
    CommRingCat.ofHom (algebraMap Γ(S, ⊤) Γ(X, U)) = f.appLE ⊤ U le_top := by
  have e : S.isoSpec.hom.appLE ⊤ ⊤ le_top = S.isoSpec.hom.appTop :=
    (S.isoSpec.hom.app_eq_appLE (U := ⊤)).symm
  change (Scheme.ΓSpecIso Γ(S, ⊤)).inv ≫ (f ≫ S.isoSpec.hom).appLE ⊤ U le_top = _
  rw [← Scheme.Hom.appLE_comp_appLE f S.isoSpec.hom ⊤ ⊤ U le_top le_top, ← Category.assoc, e,
    Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.id_comp]

private theorem sectionTensor_bijective_of_isPushout {S X Y P : Scheme.{u}} [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} {p : P ⟶ X} {q : P ⟶ Y} (h : p ≫ f = q ≫ g)
    {U : X.Opens} {V : Y.Opens} {W : P.Opens} (hp : W ≤ p ⁻¹ᵁ U) (hq : W ≤ q ⁻¹ᵁ V)
    (hs : IsPushout (f.appLE ⊤ U le_top) (g.appLE ⊤ V le_top) (p.appLE U W hp) (q.appLE V W hq)) :
    Function.Bijective (sectionTensor h hp hq) := by
  let R := Γ(S, ⊤)
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ S.isoSpec.hom) U
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (g ≫ S.isoSpec.hom) V
  have hs' : IsPushout (CommRingCat.ofHom (algebraMap R Γ(X, U)))
      (CommRingCat.ofHom (algebraMap R Γ(Y, V))) (p.appLE U W hp) (q.appLE V W hq) := by
    rw [relative_algebraMap f, relative_algebraMap g]
    exact hs
  let ht := CommRingCat.isPushout_tensorProduct R Γ(X, U) Γ(Y, V)
  let iso := ht.isoIsPushout _ _ hs'
  let e : Γ(X, U) ⊗[R] Γ(Y, V) ≃+* Γ(P, W) := iso.commRingCatIsoToRingEquiv
  have hleft (a : Γ(X, U)) : e (a ⊗ₜ[R] (1 : Γ(Y, V))) = (p.appLE U W hp).hom a :=
    congrArg (fun m : Γ(X, U) ⟶ Γ(P, W) => m.hom a) (ht.inl_isoIsPushout_hom _ _ hs')
  have hright (b : Γ(Y, V)) : e ((1 : Γ(X, U)) ⊗ₜ[R] b) = (q.appLE V W hq).hom b :=
    congrArg (fun m : Γ(Y, V) ⟶ Γ(P, W) => m.hom b) (ht.inr_isoIsPushout_hom _ _ hs')
  have hm (a : Γ(X, U)) (b : Γ(Y, V)) :
      (a ⊗ₜ[R] (1 : Γ(Y, V))) * ((1 : Γ(X, U)) ⊗ₜ[R] b) = a ⊗ₜ[R] b := by
    simpa only [mul_one, one_mul] using
      Algebra.TensorProduct.tmul_mul_tmul (R := R) (A := Γ(X, U)) (B := Γ(Y, V)) a 1 1 b
  have he (z : RelativeSections f U ⊗[R] RelativeSections g V) : sectionTensor h hp hq z = e z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      exact (sectionTensor_tmul h hp hq a b).trans <|
        (congrArg₂ (· * ·) (hleft a).symm (hright b).symm).trans <|
        (map_mul e _ _).symm.trans (congrArg e (hm a b))
    | add x y hx hy =>
      exact (map_add (sectionTensor h hp hq) x y).trans <|
        (congrArg₂ (· + ·) hx hy).trans (map_add e x y).symm
  rw [show ⇑(sectionTensor h hp hq) = ⇑e from funext he]
  exact e.bijective

private theorem sectionTensor_bijective_of_isAffineOpen {S X Y P : Scheme.{u}} [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} {p : P ⟶ X} {q : P ⟶ Y} (sq : IsPullback p q f g)
    {U : X.Opens} {V : Y.Opens} {W : P.Opens} (hW : W = p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    Function.Bijective (sectionTensor sq.w (hW.le.trans inf_le_left) (hW.le.trans inf_le_right)) :=
  sectionTensor_bijective_of_isPushout sq.w _ _ <|
    (isIso_pushoutSection_iff sq (le_top : V ≤ g ⁻¹ᵁ (⊤ : S.Opens))
      (le_top : U ≤ f ⁻¹ᵁ (⊤ : S.Opens)) hW).mp <|
    isIso_pushoutSection_of_isAffineOpen sq le_top le_top hW (isAffineOpen_top S) hV hU

#print axioms relativeRestrict
#print axioms sectionTensor
#print axioms sectionTensor_tmul
#print axioms sectionTensor_restrict
#print axioms relative_algebraMap
#print axioms sectionTensor_bijective_of_isPushout
#print axioms sectionTensor_bijective_of_isAffineOpen

private noncomputable abbrev RelativeZeroCochain {S X : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    (K : X.OrderedAffineCover) :=
  ∀ a, RelativeSections f (K.U a)

private noncomputable def relativeUnit {S X : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    (K : X.OrderedAffineCover) : Γ(S, ⊤) →ₗ[Γ(S, ⊤)] RelativeZeroCochain f K :=
  LinearMap.pi fun a =>
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ S.isoSpec.hom) (K.U a)
    Algebra.linearMap Γ(S, ⊤) Γ(X, K.U a)

private theorem relativeUnit_apply {S X : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    (K : X.OrderedAffineCover) (a : K.ι) (r : Γ(S, ⊤)) :
    relativeUnit f K r a = (f.appLE ⊤ (K.U a) le_top).hom r := by
  have e := relative_algebraMap f (K.U a)
  exact congrArg (fun m : Γ(S, ⊤) ⟶ Γ(X, K.U a) => m.hom r) e

private noncomputable def relativeBoundaryZero {S X : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    (K : X.OrderedAffineCover) : RelativeZeroCochain f K →ₗ[Γ(S, ⊤)] RelativeOneCochain f K :=
  LinearMap.pi fun a => LinearMap.pi fun b =>
    (relativeRestrict f (inf_le_right : K.U a ⊓ K.U b ≤ K.U b)).comp (LinearMap.proj b) -
      (relativeRestrict f (inf_le_left : K.U a ⊓ K.U b ≤ K.U a)).comp (LinearMap.proj a)

private theorem relativeBoundaryZero_unit {S X : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    (K : X.OrderedAffineCover) : (relativeBoundaryZero f K).comp (relativeUnit f K) = 0 := by
  apply LinearMap.ext
  intro r
  funext a b
  change restrictSection inf_le_right (relativeUnit f K r b) -
    restrictSection inf_le_left (relativeUnit f K r a) = 0
  have hres (i : K.ι) (hi : K.U a ⊓ K.U b ≤ K.U i) :
      restrictSection hi (relativeUnit f K r i) =
        (f.appLE ⊤ (K.U a ⊓ K.U b) le_top).hom r :=
    (congrArg (restrictSection hi) (relativeUnit_apply f K i r)).trans
      (restrict_appLE_apply f (show K.U i ≤ f ⁻¹ᵁ (⊤ : S.Opens) from le_top) hi r)
  exact sub_eq_zero.mpr ((hres b inf_le_right).trans (hres a inf_le_left).symm)

private theorem tensorPiLeft_apply {R B : Type u} {ι : Type u} {A : ι → Type u}
    [CommRing R] [AddCommGroup B] [Module R B] [∀ i, AddCommGroup (A i)]
    [∀ i, Module R (A i)] [Fintype ι] [DecidableEq ι] (z : (∀ i, A i) ⊗[R] B) (i : ι) :
    TensorProduct.piLeft R B A z i = (LinearMap.proj i).rTensor B z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.piLeft, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
      TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply,
      LinearMap.rTensor_tmul, LinearMap.proj_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

private noncomputable def baseChangeSection {S X Y P : Scheme.{u}} [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} {p : P ⟶ X} {q : P ⟶ Y} (h : p ≫ f = q ≫ g)
    (U : X.Opens) :
    RelativeSections f U ⊗[Γ(S, ⊤)] RelativeSections g ⊤ →ₗ[Γ(S, ⊤)]
      RelativeSections (p ≫ f) (p ⁻¹ᵁ U) :=
  sectionTensor h le_rfl le_top

private theorem baseChangeSection_bijective {S X Y P : Scheme.{u}} [IsAffine S] [IsAffine Y]
    {f : X ⟶ S} {g : Y ⟶ S} {p : P ⟶ X} {q : P ⟶ Y} (sq : IsPullback p q f g)
    {U : X.Opens} (hU : IsAffineOpen U) : Function.Bijective (baseChangeSection sq.w U) :=
  sectionTensor_bijective_of_isAffineOpen sq (by rw [Scheme.Hom.preimage_top, inf_top_eq])
    hU (isAffineOpen_top Y)

private theorem baseChangeSection_restrict {S X Y P : Scheme.{u}} [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} {p : P ⟶ X} {q : P ⟶ Y} (h : p ≫ f = q ≫ g)
    {U V : X.Opens} {W : P.Opens} (e : V ≤ U) (hW : W ≤ p ⁻¹ᵁ V)
    (z : RelativeSections f U ⊗[Γ(S, ⊤)] RelativeSections g ⊤) :
    relativeRestrict (p ≫ f) (hW.trans (p.preimage_mono e)) (baseChangeSection h U z) =
      sectionTensor h hW le_top ((relativeRestrict f e).rTensor (RelativeSections g ⊤) z) := by
  have he : relativeRestrict g (le_rfl : (⊤ : Y.Opens) ≤ ⊤) = LinearMap.id :=
    (OModulePresheaf.unit (g ≫ S.isoSpec.hom)).res_refl ⊤
  rw [baseChangeSection, LinearMap.rTensor_def, ← he]
  exact sectionTensor_restrict h le_rfl le_top hW le_top e le_rfl (hW.trans (p.preimage_mono e)) z

private theorem baseChangeSection_unit {S X Y P : Scheme.{u}} [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} {p : P ⟶ X} {q : P ⟶ Y} (h : p ≫ f = q ≫ g)
    (K : X.OrderedAffineCover) (a : K.ι) (z : Γ(S, ⊤) ⊗[Γ(S, ⊤)] RelativeSections g ⊤) :
    baseChangeSection h (K.U a)
      ((LinearMap.proj a).rTensor (RelativeSections g ⊤)
        ((relativeUnit f K).rTensor (RelativeSections g ⊤) z)) =
      (q.appLE ⊤ (p ⁻¹ᵁ K.U a) le_top).hom
        (TensorProduct.lid Γ(S, ⊤) (RelativeSections g ⊤) z) := by
  let R := Γ(S, ⊤)
  let T := RelativeSections g ⊤
  let U := K.U a
  let W := p ⁻¹ᵁ U
  let hp : W ≤ p ⁻¹ᵁ U := le_rfl
  let hq : W ≤ q ⁻¹ᵁ (⊤ : Y.Opens) := le_top
  let qPull := (q.appLE ⊤ W hq).hom
  let left := (baseChangeSection h U).comp
    (((LinearMap.proj a).rTensor T).comp ((relativeUnit f K).rTensor T))
  let right : R ⊗[R] T →+ Γ(P, W) :=
    qPull.toAddMonoidHom.comp (TensorProduct.lid R T).toLinearMap.toAddMonoidHom
  change left z = right z
  induction z using TensorProduct.inductionOn with
  | tmul r b =>
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (g ≫ S.isoSpec.hom) (⊤ : Y.Opens)
    have eq :
        f.appLE ⊤ U le_top ≫ p.appLE U W hp =
          CommRingCat.ofHom (algebraMap R Γ(Y, ⊤)) ≫ q.appLE ⊤ W hq :=
      (Scheme.Hom.appLE_comp_appLE p f ⊤ U W le_top hp).trans <|
        (congrArg (fun k : P ⟶ S => k.appLE ⊤ W le_top) h).trans <|
        (Scheme.Hom.appLE_comp_appLE q g ⊤ ⊤ W le_top hq).symm.trans <|
        congrArg (· ≫ q.appLE ⊤ W hq) (relative_algebraMap g ⊤).symm
    have hunit : (p.appLE U W hp).hom (relativeUnit f K r a) = qPull (algebraMap R Γ(Y, ⊤) r) :=
      (congrArg (p.appLE U W hp).hom (relativeUnit_apply f K a r)).trans
        (congrArg (fun m : R ⟶ Γ(P, W) => m.hom r) eq)
    have hmul : (left (r ⊗ₜ[R] b) : Γ(P, W)) =
        (p.appLE U W hp).hom (relativeUnit f K r a) * qPull b :=
      sectionTensor_tmul h hp hq (relativeUnit f K r a) b
    have hright : qPull (algebraMap R Γ(Y, ⊤) r) * qPull b = right (r ⊗ₜ[R] b) :=
      (map_mul qPull _ _).symm
    exact hmul.trans ((congrArg (· * qPull b) hunit).trans hright)
  | add x y hx hy =>
    exact (map_add left x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add right x y).symm)

private theorem relativeUnit_exact_after_affineBaseChange {S X Y : Scheme.{u}} [IsAffine S]
    [IsAffine Y] (f : X ⟶ S) (g : Y ⟶ S) (K : X.OrderedAffineCover)
    (h : Function.Bijective (pullback.snd f g).appTop) :
    Function.Injective ((relativeUnit f K).rTensor (RelativeSections g ⊤)) ∧
      Function.Exact ((relativeUnit f K).rTensor (RelativeSections g ⊤))
        ((relativeBoundaryZero f K).rTensor (RelativeSections g ⊤)) := by
  classical
  let p := pullback.fst f g
  let q := pullback.snd f g
  let P := pullback f g
  let V (a : K.ι) := p ⁻¹ᵁ K.U a
  let T := RelativeSections g ⊤
  let sq : IsPullback p q f g := IsPullback.of_hasPullback f g
  have hcover : (⊤ : P.Opens) ≤ iSup V := (p.iSup_preimage_eq_top K.iSup_eq_top).ge
  have htop (a : K.ι) (s : Γ(Y, ⊤)) :
      restrictSection (le_top : V a ≤ ⊤) (q.appTop.hom s) =
        (q.appLE ⊤ (V a) le_top).hom s := by
    have e : q.appTop = q.appLE ⊤ ⊤ le_top := q.app_eq_appLE (U := ⊤)
    exact (congrArg (fun m : Γ(Y, ⊤) ⟶ Γ(P, ⊤) =>
      restrictSection (le_top : V a ≤ ⊤) (m.hom s)) e).trans
        (restrict_appLE_apply q (show (⊤ : P.Opens) ≤ q ⁻¹ᵁ (⊤ : Y.Opens) from le_top) le_top s)
  have hchart (a : K.ι) (z : Γ(S, ⊤) ⊗[Γ(S, ⊤)] T) :
      restrictSection (le_top : V a ≤ ⊤) (q.appTop.hom (TensorProduct.lid Γ(S, ⊤) T z)) =
        baseChangeSection sq.w (K.U a) ((LinearMap.proj a).rTensor T ((relativeUnit f K).rTensor T z)) :=
    (htop a _).trans (baseChangeSection_unit sq.w K a z).symm
  constructor
  · intro x y eq
    apply (TensorProduct.lid Γ(S, ⊤) T).injective
    apply h.1
    apply P.sheaf.eq_of_locally_eq' V ⊤ (fun _ => homOfLE le_top) hcover
    intro a
    exact (hchart a x).trans <|
      (congrArg (fun t => baseChangeSection sq.w (K.U a) ((LinearMap.proj a).rTensor T t)) eq).trans
        (hchart a y).symm
  · intro z
    constructor
    · intro hz
      let sections (a : K.ι) : ToType (P.sheaf.obj.obj (op (V a))) :=
        baseChangeSection sq.w (K.U a) ((LinearMap.proj a).rTensor T z)
      have hcompat : TopCat.Presheaf.IsCompatible P.sheaf.obj V sections := by
        intro a b
        have hv : V a ⊓ V b = p ⁻¹ᵁ (K.U a ⊓ K.U b) :=
          (p.preimage_inf (U := K.U a) (V := K.U b)).symm
        have hd := congrArg (fun t => (LinearMap.proj b).rTensor T ((LinearMap.proj a).rTensor T t)) hz
        rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply, map_zero, map_zero] at hd
        have he : ((LinearMap.proj b).comp (LinearMap.proj a)).comp (relativeBoundaryZero f K) =
            (relativeRestrict f (inf_le_right : K.U a ⊓ K.U b ≤ K.U b)).comp (LinearMap.proj b) -
              (relativeRestrict f (inf_le_left : K.U a ⊓ K.U b ≤ K.U a)).comp (LinearMap.proj a) := rfl
        rw [he, LinearMap.rTensor_sub, LinearMap.sub_apply, sub_eq_zero,
          LinearMap.rTensor_comp_apply, LinearMap.rTensor_comp_apply] at hd
        have ha := baseChangeSection_restrict sq.w (inf_le_left : K.U a ⊓ K.U b ≤ K.U a)
          hv.le ((LinearMap.proj a).rTensor T z)
        have hb := baseChangeSection_restrict sq.w (inf_le_right : K.U a ⊓ K.U b ≤ K.U b)
          hv.le ((LinearMap.proj b).rTensor T z)
        change restrictSection inf_le_left (sections a) = restrictSection inf_le_right (sections b)
        exact ha.trans ((congrArg (sectionTensor sq.w hv.le le_top) hd.symm).trans hb.symm)
      obtain ⟨s, hs, _⟩ := P.sheaf.existsUnique_gluing' V ⊤ (fun _ => homOfLE le_top)
        hcover sections hcompat
      obtain ⟨b, hb⟩ := h.2 s
      let w := (TensorProduct.lid Γ(S, ⊤) T).symm b
      refine ⟨w, (TensorProduct.piLeft _ _ _).injective ?_⟩
      funext a
      rw [tensorPiLeft_apply, tensorPiLeft_apply]
      apply (baseChangeSection_bijective sq (K.isAffineOpen a)).1
      have hw : q.appTop.hom (TensorProduct.lid Γ(S, ⊤) T w) = s :=
        (congrArg q.appTop.hom ((TensorProduct.lid Γ(S, ⊤) T).apply_symm_apply b)).trans hb
      exact (hchart a w).symm.trans ((congrArg (restrictSection (le_top : V a ≤ ⊤)) hw).trans (hs a))
    · rintro ⟨w, rfl⟩
      rw [← LinearMap.rTensor_comp_apply, relativeBoundaryZero_unit, LinearMap.rTensor_zero,
        LinearMap.zero_apply]

#print axioms RelativeZeroCochain
#print axioms relativeUnit
#print axioms relativeUnit_apply
#print axioms relativeBoundaryZero
#print axioms relativeBoundaryZero_unit
#print axioms tensorPiLeft_apply
#print axioms baseChangeSection
#print axioms baseChangeSection_bijective
#print axioms baseChangeSection_restrict
#print axioms baseChangeSection_unit
#print axioms relativeUnit_exact_after_affineBaseChange

private noncomputable def relativeSpecTopEquiv {S : Scheme.{u}} [IsAffine S]
    (A : Type u) [CommRing A] [Algebra Γ(S, ⊤) A] :
    RelativeSections (Scheme.TwoAffineOpenCover.specMap Γ(S, ⊤) A ≫ S.isoSpec.inv) ⊤
      ≃ₗ[Γ(S, ⊤)] A := by
  let R := Γ(S, ⊤)
  let t := Scheme.TwoAffineOpenCover.specMap R A
  let Y := Spec (.of A)
  let g := t ≫ S.isoSpec.inv
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (g ≫ S.isoSpec.hom) (⊤ : Y.Opens)
  let e := Scheme.ΓSpecIso (.of A)
  have hcomp : g ≫ S.isoSpec.hom = t := by
    simp only [g, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have ht : (g ≫ S.isoSpec.hom).appLE ⊤ ⊤ le_top = t.appTop :=
    (congrArg (fun k : Y ⟶ Spec R => k.appLE ⊤ ⊤ le_top) hcomp).trans (t.app_eq_appLE (U := ⊤)).symm
  have happ : CommRingCat.ofHom (algebraMap R Γ(Y, ⊤)) ≫ e.hom =
      CommRingCat.ofHom (algebraMap R A) := by
    change ((Scheme.ΓSpecIso R).inv ≫ (g ≫ S.isoSpec.hom).appLE ⊤ ⊤ le_top) ≫ e.hom = _
    have hn : (Scheme.ΓSpecIso R).inv ≫ t.appTop =
        CommRingCat.ofHom (algebraMap R A) ≫ e.inv :=
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A))).symm
    have hcancel : (CommRingCat.ofHom (algebraMap R A) ≫ e.inv) ≫ e.hom =
        CommRingCat.ofHom (algebraMap R A) := by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (congrArg (fun m => ((Scheme.ΓSpecIso R).inv ≫ m) ≫ e.hom) ht).trans
      ((congrArg (· ≫ e.hom) hn).trans hcancel)
  let equiv : Γ(Y, ⊤) ≃ₐ[R] A := AlgEquiv.ofRingEquiv (f := e.commRingCatIsoToRingEquiv)
    (fun r => congrArg (fun m : R ⟶ CommRingCat.of A => m.hom r) happ)
  exact equiv.toLinearEquiv

private theorem tensorExact_of_retract {R U V W M N : Type u} [CommRing R]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module R U] [Module R V] [Module R W]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (i : U →ₗ[R] V) (d : V →ₗ[R] W) (e : M →ₗ[R] N) (r : N →ₗ[R] M)
    (hr : r.comp e = LinearMap.id)
    (hi : Function.Injective (i.rTensor N)) (hd : Function.Exact (i.rTensor N) (d.rTensor N)) :
    Function.Injective (i.rTensor M) ∧ Function.Exact (i.rTensor M) (d.rTensor M) := by
  have hre {B : Type u} [AddCommGroup B] [Module R B] (x : B ⊗[R] M) :
      r.lTensor B (e.lTensor B x) = x := by
    rw [← LinearMap.lTensor_comp_apply, hr, LinearMap.lTensor_id, LinearMap.id_apply]
  have left {B C : Type u} [AddCommGroup B] [AddCommGroup C] [Module R B] [Module R C]
      (f : B →ₗ[R] C) (x : B ⊗[R] M) :
      f.rTensor N (e.lTensor B x) = e.lTensor C (f.rTensor M x) := by
    change ((f.rTensor N).comp (e.lTensor B)) x = ((e.lTensor C).comp (f.rTensor M)) x
    rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  have right {B C : Type u} [AddCommGroup B] [AddCommGroup C] [Module R B] [Module R C]
      (f : B →ₗ[R] C) (x : B ⊗[R] N) :
      f.rTensor M (r.lTensor B x) = r.lTensor C (f.rTensor N x) := by
    change ((f.rTensor M).comp (r.lTensor B)) x = ((r.lTensor C).comp (f.rTensor N)) x
    rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  constructor
  · intro x y hxy
    have he := hi ((left i x).trans ((congrArg (e.lTensor V) hxy).trans (left i y).symm))
    exact (hre x).symm.trans ((congrArg (r.lTensor U) he).trans (hre y))
  · intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (hd (e.lTensor V x)).mp (by rw [left, hx, map_zero])
      exact ⟨r.lTensor U y, (right i y).trans ((congrArg (r.lTensor V) hy).trans (hre x))⟩
    · rintro ⟨y, rfl⟩
      have eq := (hd (i.rTensor N (e.lTensor U y))).mpr ⟨_, rfl⟩
      rw [left, left] at eq
      have eq' := congrArg (r.lTensor W) eq
      rwa [hre, map_zero] at eq'

private theorem relativeUnit_universally_exact {S X : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (K : X.OrderedAffineCover)
    (hf : ∀ {T : Scheme.{u}} (t : T ⟶ S), Function.Bijective (pullback.snd f t).appTop)
    (M : Type u) [AddCommGroup M] [Module Γ(S, ⊤) M] :
    Function.Injective ((relativeUnit f K).rTensor M) ∧
      Function.Exact ((relativeUnit f K).rTensor M) ((relativeBoundaryZero f K).rTensor M) := by
  let R := Γ(S, ⊤)
  let unop : Rᵐᵒᵖ →+* R :=
    { toFun := MulOpposite.unop
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun x y => mul_comm y.unop x.unop }
  letI : Module Rᵐᵒᵖ M := Module.compHom M unop
  letI : IsCentralScalar R M := ⟨fun _ _ => rfl⟩
  letI : SMulCommClass R Rᵐᵒᵖ M := ⟨fun r s x => by
    change r • (s.unop • x) = s.unop • (r • x)
    rw [← mul_smul, ← mul_smul, mul_comm]⟩
  letI : IsScalarTower R Rᵐᵒᵖ M := ⟨fun r s x => by
    change (r * s.unop) • x = r • (s.unop • x)
    exact mul_smul r s.unop x⟩
  let A := TrivSqZeroExt R M
  letI : CommRing A := TrivSqZeroExt.commRing
  letI : Algebra R A := inferInstanceAs (Algebra R (TrivSqZeroExt R M))
  let g := Scheme.TwoAffineOpenCover.specMap R A ≫ S.isoSpec.inv
  let E : RelativeSections g ⊤ ≃ₗ[R] A := relativeSpecTopEquiv A
  obtain ⟨hi, hd⟩ := relativeUnit_exact_after_affineBaseChange f g K (hf g)
  refine tensorExact_of_retract (relativeUnit f K) (relativeBoundaryZero f K)
    (E.symm.toLinearMap.comp (TrivSqZeroExt.inrHom R M))
    ((TrivSqZeroExt.sndHom R M).comp E.toLinearMap) ?_ hi hd
  apply LinearMap.ext
  intro x
  exact congrArg (TrivSqZeroExt.sndHom R M) (E.apply_symm_apply (TrivSqZeroExt.inrHom R M x))

#print axioms relativeSpecTopEquiv
#print axioms tensorExact_of_retract
#print axioms relativeUnit_universally_exact

private theorem relativeUnit_universally_exact_left {S X : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (K : X.OrderedAffineCover)
    (hf : ∀ {T : Scheme.{u}} (t : T ⟶ S), Function.Bijective (pullback.snd f t).appTop)
    (M : Type u) [AddCommGroup M] [Module Γ(S, ⊤) M] :
    Function.Injective ((relativeUnit f K).lTensor M) ∧
      Function.Exact ((relativeUnit f K).lTensor M) ((relativeBoundaryZero f K).lTensor M) := by
  let R := Γ(S, ⊤)
  let e₀ := TensorProduct.comm R M R
  let e₁ := TensorProduct.comm R M (RelativeZeroCochain f K)
  let e₂ := TensorProduct.comm R M (RelativeOneCochain f K)
  obtain ⟨hi, he⟩ := relativeUnit_universally_exact f K hf M
  have hunit (z : M ⊗[R] R) :
      (relativeUnit f K).rTensor M (e₀ z) = e₁ ((relativeUnit f K).lTensor M z) :=
    LinearMap.rTensor_comm _ z
  have hboundary (z : M ⊗[R] RelativeZeroCochain f K) :
      (relativeBoundaryZero f K).rTensor M (e₁ z) =
        e₂ ((relativeBoundaryZero f K).lTensor M z) :=
    LinearMap.rTensor_comm _ z
  refine ⟨fun x y h => e₀.injective (hi ?_), fun z => ?_⟩
  · rw [hunit, hunit, h]
  · constructor
    · intro hz
      have hz' : (relativeBoundaryZero f K).rTensor M (e₁ z) = 0 := by
        rw [hboundary, hz, map_zero]
      obtain ⟨w, hw⟩ := (he (e₁ z)).mp hz'
      refine ⟨e₀.symm w, e₁.injective ?_⟩
      rw [← hunit, LinearEquiv.apply_symm_apply, hw]
    · rintro ⟨w, rfl⟩
      apply e₂.injective
      rw [← hboundary, ← hunit, map_zero]
      exact (he _).mpr ⟨_, rfl⟩

#print axioms relativeUnit_universally_exact_left

private noncomputable def tensorPiGrid {R ι κ : Type u} [CommRing R]
    (A : ι → Type u) (B : κ → Type u)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    ((∀ i, A i) ⊗[R] (∀ j, B j)) ≃ₗ[R] (∀ i j, A i ⊗[R] B j) :=
  TensorProduct.piLeft R (∀ j, B j) A ≪≫ₗ
    LinearEquiv.piCongrRight (fun i => TensorProduct.piRight R R (A i) B)

private theorem tensorPiGrid_apply {R ι κ : Type u} [CommRing R]
    (A : ι → Type u) (B : κ → Type u)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (z : (∀ i, A i) ⊗[R] (∀ j, B j)) (i : ι) (j : κ) :
    tensorPiGrid A B z i j = TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [tensorPiGrid, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
      tensorPiLeft_apply, LinearMap.rTensor_tmul, LinearMap.proj_apply,
      TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, TensorProduct.map_tmul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

private theorem tensorPiGrid_ext {R ι κ A B : Type u} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {As : ι → Type u} {Bs : κ → Type u}
    [∀ i, AddCommGroup (As i)] [∀ i, Module R (As i)]
    [∀ j, AddCommGroup (Bs j)] [∀ j, Module R (Bs j)]
    [Fintype ι] [Fintype κ]
    (e : A ≃ₗ[R] (∀ i, As i)) (d : B ≃ₗ[R] (∀ j, Bs j))
    {s t : A ⊗[R] B}
    (h : ∀ i j,
      TensorProduct.map ((LinearMap.proj i).comp e.toLinearMap) ((LinearMap.proj j).comp d.toLinearMap) s =
      TensorProduct.map ((LinearMap.proj i).comp e.toLinearMap) ((LinearMap.proj j).comp d.toLinearMap) t) :
    s = t := by
  classical
  apply (TensorProduct.congr e d).injective
  apply (tensorPiGrid As Bs).injective
  funext i j
  rw [tensorPiGrid_apply, tensorPiGrid_apply]
  change TensorProduct.map (LinearMap.proj i) (LinearMap.proj j)
      (TensorProduct.map e.toLinearMap d.toLinearMap s) =
    TensorProduct.map (LinearMap.proj i) (LinearMap.proj j)
      (TensorProduct.map e.toLinearMap d.toLinearMap t)
  simpa only [TensorProduct.map_comp, LinearMap.comp_apply] using h i j

#print axioms tensorPiGrid_ext

private theorem sectionTensor_grid_surjective {S X Y P : Scheme.{u}} [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} {p : P ⟶ X} {q : P ⟶ Y} (sq : IsPullback p q f g)
    {ι κ : Type u} [Fintype ι] [Fintype κ] (U : ι → X.Opens) (V : κ → Y.Opens)
    (W : ι → κ → P.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hV : ∀ j, IsAffineOpen (V j))
    (hW : ∀ i j, W i j = p ⁻¹ᵁ U i ⊓ q ⁻¹ᵁ V j)
    (z : ∀ i j, RelativeSections (p ≫ f) (W i j)) :
    ∃ t : (∀ i, RelativeSections f (U i)) ⊗[Γ(S, ⊤)] (∀ j, RelativeSections g (V j)),
      ∀ i j, sectionTensor sq.w ((hW i j).le.trans inf_le_left)
        ((hW i j).le.trans inf_le_right)
        (TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) t) = z i j := by
  classical
  choose w hw using fun i j =>
    (sectionTensor_bijective_of_isAffineOpen sq (hW i j) (hU i) (hV j)).surjective (z i j)
  obtain ⟨t, ht⟩ := (tensorPiGrid (fun i => RelativeSections f (U i))
    (fun j => RelativeSections g (V j))).surjective w
  refine ⟨t, fun i j => ?_⟩
  have eq := congrFun (congrFun ht i) j
  rw [tensorPiGrid_apply] at eq
  rw [eq, hw]

private theorem isAffineOpen_relative_inf {S X : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) [IsSeparated f] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) : IsAffineOpen (U ⊓ V) :=
  (isAffineHom_diagonal_iff (f := f)).mp inferInstance ⊤ (isAffineOpen_top S)
    U le_top V le_top hU hV

private def pairCochainEquiv {S X : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    (K : X.OrderedAffineCover) : RelativeOneCochain f K ≃ₗ[Γ(S, ⊤)]
      (∀ i : K.ι × K.ι, RelativeSections f (K.U i.1 ⊓ K.U i.2)) where
  toFun x i := x i.1 i.2
  invFun x a b := x (a, b)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem horizontalEdges_lift {S X Y P : Scheme.{u}} [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} [IsSeparated f]
    {p : P ⟶ X} {q : P ⟶ Y} (sq : IsPullback p q f g)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (N : P.OrderedAffineCover)
    (chart : K.ι → L.ι → N.ι)
    (hchart : ∀ i j, N.U (chart i j) = p ⁻¹ᵁ K.U i ⊓ q ⁻¹ᵁ L.U j)
    (z : RelativeOneCochain (p ≫ f) N) :
    ∃ x : RelativeOneCochain f K ⊗[Γ(S, ⊤)] RelativeZeroCochain g L, ∀ i k j,
      ∃ (hp : N.U (chart i j) ⊓ N.U (chart k j) ≤ p ⁻¹ᵁ (K.U i ⊓ K.U k))
        (hq : N.U (chart i j) ⊓ N.U (chart k j) ≤ q ⁻¹ᵁ L.U j),
        sectionTensor sq.w hp hq
          (TensorProduct.map (cochainEvaluation f K i k) (LinearMap.proj j) x) =
        z (chart i j) (chart k j) := by
  let U (i : K.ι × K.ι) := K.U i.1 ⊓ K.U i.2
  let W (i : K.ι × K.ι) (j : L.ι) := N.U (chart i.1 j) ⊓ N.U (chart i.2 j)
  have hW (i : K.ι × K.ι) (j : L.ι) : W i j = p ⁻¹ᵁ U i ⊓ q ⁻¹ᵁ L.U j := by
    dsimp only [W, U]
    rw [hchart, hchart, Scheme.Hom.preimage_inf, inf_inf_inf_comm, inf_idem]
  obtain ⟨t, ht⟩ := sectionTensor_grid_surjective sq U L.U W
    (fun i => isAffineOpen_relative_inf f (K.isAffineOpen i.1) (K.isAffineOpen i.2))
    L.isAffineOpen hW (fun i j => z (chart i.1 j) (chart i.2 j))
  let x := TensorProduct.map (pairCochainEquiv f K).symm.toLinearMap LinearMap.id t
  refine ⟨x, fun i k j => ⟨(hW (i, k) j).le.trans inf_le_left,
    (hW (i, k) j).le.trans inf_le_right, ?_⟩⟩
  have eq : TensorProduct.map (cochainEvaluation f K i k) (LinearMap.proj j) x =
      TensorProduct.map (LinearMap.proj (i, k)) (LinearMap.proj j) t := by
    dsimp only [x]
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    rfl
  rw [eq]
  exact ht (i, k) j

private theorem verticalEdges_lift {S X Y P : Scheme.{u}} [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} [IsSeparated g]
    {p : P ⟶ X} {q : P ⟶ Y} (sq : IsPullback p q f g)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (N : P.OrderedAffineCover)
    (chart : K.ι → L.ι → N.ι)
    (hchart : ∀ i j, N.U (chart i j) = p ⁻¹ᵁ K.U i ⊓ q ⁻¹ᵁ L.U j)
    (z : RelativeOneCochain (p ≫ f) N) :
    ∃ y : RelativeZeroCochain f K ⊗[Γ(S, ⊤)] RelativeOneCochain g L, ∀ i j l,
      ∃ (hp : N.U (chart i j) ⊓ N.U (chart i l) ≤ p ⁻¹ᵁ K.U i)
        (hq : N.U (chart i j) ⊓ N.U (chart i l) ≤ q ⁻¹ᵁ (L.U j ⊓ L.U l)),
        sectionTensor sq.w hp hq
          (TensorProduct.map (LinearMap.proj i) (cochainEvaluation g L j l) y) =
        z (chart i j) (chart i l) := by
  let V (j : L.ι × L.ι) := L.U j.1 ⊓ L.U j.2
  let W (i : K.ι) (j : L.ι × L.ι) := N.U (chart i j.1) ⊓ N.U (chart i j.2)
  have hW (i : K.ι) (j : L.ι × L.ι) : W i j = p ⁻¹ᵁ K.U i ⊓ q ⁻¹ᵁ V j := by
    dsimp only [W, V]
    rw [hchart, hchart, Scheme.Hom.preimage_inf, inf_inf_inf_comm, inf_idem]
  obtain ⟨t, ht⟩ := sectionTensor_grid_surjective sq K.U V W K.isAffineOpen
    (fun j => isAffineOpen_relative_inf g (L.isAffineOpen j.1) (L.isAffineOpen j.2))
    hW (fun i j => z (chart i j.1) (chart i j.2))
  let y := TensorProduct.map LinearMap.id (pairCochainEquiv g L).symm.toLinearMap t
  refine ⟨y, fun i j l => ⟨(hW i (j, l)).le.trans inf_le_left,
    (hW i (j, l)).le.trans inf_le_right, ?_⟩⟩
  have eq : TensorProduct.map (LinearMap.proj i) (cochainEvaluation g L j l) y =
      TensorProduct.map (LinearMap.proj i) (LinearMap.proj (j, l)) t := by
    dsimp only [y]
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    rfl
  rw [eq]
  exact ht i (j, l)

#print axioms tensorPiGrid
#print axioms tensorPiGrid_apply
#print axioms sectionTensor_grid_surjective
#print axioms isAffineOpen_relative_inf
#print axioms pairCochainEquiv
#print axioms horizontalEdges_lift
#print axioms verticalEdges_lift

private theorem restrictSection_compose {X : Scheme.{u}} {U V W : X.Opens}
    (h : W ≤ V) (k : V ≤ U) (s : Γ(X, U)) :
    restrictSection h (restrictSection k s) = restrictSection (h.trans k) s := by
  change (X.presheaf.map (homOfLE h).op) ((X.presheaf.map (homOfLE k).op) s) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem cocycle_triangle_on {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens}
    {z : OneCochain U} (hz : IsStructureCechCocycle U z) {W : X.Opens} {a b c : ι}
    (ha : W ≤ U a) (hb : W ≤ U b) (hc : W ≤ U c) :
    restrictSection (le_inf ha hb) (z a b) + restrictSection (le_inf hb hc) (z b c) =
      restrictSection (le_inf ha hc) (z a c) := by
  have eq := congrArg (restrictSection (le_inf (le_inf ha hb) hc)) (hz a b c)
  simpa only [map_add, restrictSection_compose] using eq

private theorem cocycle_square_on {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens}
    {z : OneCochain U} (hz : IsStructureCechCocycle U z) {W : X.Opens} {a b c d : ι}
    (ha : W ≤ U a) (hb : W ≤ U b) (hc : W ≤ U c) (hd : W ≤ U d) :
    restrictSection (le_inf hc hd) (z c d) - restrictSection (le_inf ha hb) (z a b) =
      restrictSection (le_inf hb hd) (z b d) - restrictSection (le_inf ha hc) (z a c) := by
  have habd := cocycle_triangle_on hz ha hb hd
  have hacd := cocycle_triangle_on hz ha hc hd
  exact (sub_eq_sub_iff_add_eq_add).mpr
    (by
      calc
        _ = restrictSection (le_inf ha hc) (z a c) + restrictSection (le_inf hc hd) (z c d) :=
          add_comm _ _
        _ = _ := hacd.trans (habd.symm.trans (add_comm _ _)))

private theorem rectangular_cocycle_ext {X Y P : Scheme.{u}} (p : P ⟶ X) (q : P ⟶ Y)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (N : P.OrderedAffineCover)
    (chart : K.ι → L.ι → N.ι) (hcover : Function.Surjective (fun ab : K.ι × L.ι => chart ab.1 ab.2))
    (hchart : ∀ i j, N.U (chart i j) = p ⁻¹ᵁ K.U i ⊓ q ⁻¹ᵁ L.U j)
    {x y : OneCochain N.U} (hx : IsStructureCechCocycle N.U x) (hy : IsStructureCechCocycle N.U y)
    (horizontal : ∀ i k j, x (chart i j) (chart k j) = y (chart i j) (chart k j))
    (vertical : ∀ i j l, x (chart i j) (chart i l) = y (chart i j) (chart i l)) : x = y := by
  funext a b
  obtain ⟨⟨i, j⟩, rfl⟩ := hcover a
  obtain ⟨⟨k, l⟩, rfl⟩ := hcover b
  let W := N.U (chart i j) ⊓ N.U (chart k l)
  have hm : W ≤ N.U (chart k j) := by
    dsimp only [W]
    rw [hchart i j, hchart k l, hchart k j]
    exact le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right)
  have hr (s : Γ(P, W)) : restrictSection (le_rfl : W ≤ W) s = s :=
    congrArg (fun m : Γ(P, W) ⟶ Γ(P, W) => m.hom s) (P.presheaf.map_id (op W))
  have ex := cocycle_triangle_on hx (W := W) inf_le_left hm inf_le_right
  have ey := cocycle_triangle_on hy (W := W) inf_le_left hm inf_le_right
  rw [horizontal, vertical] at ex
  exact (hr _).symm.trans (ex.symm.trans (ey.trans (hr _)))

#print axioms restrictSection_compose
#print axioms cocycle_triangle_on
#print axioms cocycle_square_on
#print axioms rectangular_cocycle_ext

private abbrev RelativeTwoCochain {S X : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    (K : X.OrderedAffineCover) :=
  ∀ a b c, RelativeSections f (K.U a ⊓ K.U b ⊓ K.U c)

private noncomputable def relativeBoundaryOne {S X : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    (K : X.OrderedAffineCover) : RelativeOneCochain f K →ₗ[Γ(S, ⊤)] RelativeTwoCochain f K :=
  LinearMap.pi fun a => LinearMap.pi fun b => LinearMap.pi fun c =>
    let W := K.U a ⊓ K.U b ⊓ K.U c
    let hab : W ≤ K.U a ⊓ K.U b := inf_le_left
    let hbc : W ≤ K.U b ⊓ K.U c := le_inf (inf_le_left.trans inf_le_right) inf_le_right
    let hac : W ≤ K.U a ⊓ K.U c := le_inf (inf_le_left.trans inf_le_left) inf_le_right
    (relativeRestrict f hab).comp (cochainEvaluation f K a b) +
      (relativeRestrict f hbc).comp (cochainEvaluation f K b c) -
      (relativeRestrict f hac).comp (cochainEvaluation f K a c)

private theorem relativeBoundaryOne_apply {S X : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    (K : X.OrderedAffineCover) (x : RelativeOneCochain f K) (a b c : K.ι) :
    relativeBoundaryOne f K x a b c =
      restrictSection (V := K.U a ⊓ K.U b ⊓ K.U c) inf_le_left (x a b) +
        restrictSection (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (x b c) -
        restrictSection (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (x a c) := rfl

private theorem relativeBoundaryOne_zero_iff {S X : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    (K : X.OrderedAffineCover) (x : RelativeOneCochain f K) :
    relativeBoundaryOne f K x = 0 ↔ IsStructureCechCocycle K.U x := by
  constructor
  · intro hx a b c
    have eq := congrFun (congrFun (congrFun hx a) b) c
    rw [relativeBoundaryOne_apply] at eq
    exact sub_eq_zero.mp eq
  · intro hx
    funext a b c
    rw [relativeBoundaryOne_apply]
    exact sub_eq_zero.mpr (hx a b c)

private theorem relativeBoundaryOne_comp_zero {S X : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    (K : X.OrderedAffineCover) : (relativeBoundaryOne f K).comp (relativeBoundaryZero f K) = 0 := by
  apply LinearMap.ext
  intro x
  change relativeBoundaryOne f K (relativeBoundaryZero f K x) = 0
  apply (relativeBoundaryOne_zero_iff f K _).mpr
  intro a b c
  let W := K.U a ⊓ K.U b ⊓ K.U c
  have hab : W ≤ K.U a ⊓ K.U b := inf_le_left
  have hbc : W ≤ K.U b ⊓ K.U c := le_inf (inf_le_left.trans inf_le_right) inf_le_right
  have hac : W ≤ K.U a ⊓ K.U c := le_inf (inf_le_left.trans inf_le_left) inf_le_right
  change restrictSection hab (restrictSection inf_le_right (x b) - restrictSection inf_le_left (x a)) +
      restrictSection hbc (restrictSection inf_le_right (x c) - restrictSection inf_le_left (x b)) =
    restrictSection hac (restrictSection inf_le_right (x c) - restrictSection inf_le_left (x a))
  have edge (i j : K.ι) (h : W ≤ K.U i ⊓ K.U j) :
      restrictSection h (restrictSection inf_le_right (x j) - restrictSection inf_le_left (x i)) =
        restrictSection (h.trans inf_le_right) (x j) -
          restrictSection (h.trans inf_le_left) (x i) :=
    (map_sub (restrictSection h) _ _).trans
      (congrArg₂ (· - ·)
        (restrictSection_compose h inf_le_right (x j))
        (restrictSection_compose h inf_le_left (x i)))
  rw [edge a b hab, edge b c hbc, edge a c hac]
  exact sub_add_sub_cancel' _ _ _

#print axioms RelativeTwoCochain
#print axioms relativeBoundaryOne
#print axioms relativeBoundaryOne_apply
#print axioms relativeBoundaryOne_zero_iff
#print axioms relativeBoundaryOne_comp_zero

private def tripleCochainEquiv {S X : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    (K : X.OrderedAffineCover) : RelativeTwoCochain f K ≃ₗ[Γ(S, ⊤)]
      (∀ i : K.ι × K.ι × K.ι, RelativeSections f (K.U i.1 ⊓ K.U i.2.1 ⊓ K.U i.2.2)) where
  toFun x i := x i.1 i.2.1 i.2.2
  invFun x a b c := x (a, b, c)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem relativeRestrict_refl {S X : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    (U : X.Opens) : relativeRestrict f (le_rfl : U ≤ U) = LinearMap.id := by
  apply LinearMap.ext
  intro s
  exact congrArg (fun m : Γ(X, U) ⟶ Γ(X, U) => m.hom s) (X.presheaf.map_id (op U))

private theorem sectionTensor_restrict_map {S X Y P : Scheme.{u}} [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} {p : P ⟶ X} {q : P ⟶ Y} (h : p ≫ f = q ≫ g)
    {U U' : X.Opens} {V V' : Y.Opens} {W W' : P.Opens}
    (hp : W ≤ p ⁻¹ᵁ U) (hq : W ≤ q ⁻¹ᵁ V)
    (hp' : W' ≤ p ⁻¹ᵁ U') (hq' : W' ≤ q ⁻¹ᵁ V')
    (hU : U' ≤ U) (hV : V' ≤ V) (hW : W' ≤ W)
    {A B : Type u} [AddCommGroup A] [Module Γ(S, ⊤) A] [AddCommGroup B] [Module Γ(S, ⊤) B]
    (a : A →ₗ[Γ(S, ⊤)] RelativeSections f U) (b : B →ₗ[Γ(S, ⊤)] RelativeSections g V)
    (z : A ⊗[Γ(S, ⊤)] B) :
    sectionTensor h hp' hq'
      (TensorProduct.map ((relativeRestrict f hU).comp a) ((relativeRestrict g hV).comp b) z) =
      restrictSection hW (sectionTensor h hp hq (TensorProduct.map a b z)) := by
  simp only [TensorProduct.map_comp, LinearMap.comp_apply]
  exact (sectionTensor_restrict h hp hq hp' hq' hU hV hW _).symm

private theorem tensorMap_sub_left {R A B C D : Type u} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (a b : A →ₗ[R] C) (c : B →ₗ[R] D) :
    TensorProduct.map (a - b) c = TensorProduct.map a c - TensorProduct.map b c := by
  simpa only [TensorProduct.mapBilinear_apply, LinearMap.sub_apply] using
    congrArg (fun m : (B →ₗ[R] D) →ₗ[R] A ⊗[R] B →ₗ[R] C ⊗[R] D => m c)
      (map_sub (TensorProduct.mapBilinear (RingHom.id R) A B C D) a b)

private theorem tensorMap_sub_right {R A B C D : Type u} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (a : A →ₗ[R] C) (b c : B →ₗ[R] D) :
    TensorProduct.map a (b - c) = TensorProduct.map a b - TensorProduct.map a c := by
  simpa only [TensorProduct.mapBilinear_apply] using
    map_sub (TensorProduct.mapBilinear (RingHom.id R) A B C D a) b c

private theorem horizontalEdges_closed {S X Y P : Scheme.{u}} [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} [IsSeparated f]
    {p : P ⟶ X} {q : P ⟶ Y} (sq : IsPullback p q f g)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (N : P.OrderedAffineCover)
    (chart : K.ι → L.ι → N.ι)
    (hchart : ∀ i j, N.U (chart i j) = p ⁻¹ᵁ K.U i ⊓ q ⁻¹ᵁ L.U j)
    {z : RelativeOneCochain (p ≫ f) N} (hz : IsStructureCechCocycle N.U z)
    (x : RelativeOneCochain f K ⊗[Γ(S, ⊤)] RelativeZeroCochain g L)
    (hx : ∀ i k j,
      ∃ (hp : N.U (chart i j) ⊓ N.U (chart k j) ≤ p ⁻¹ᵁ (K.U i ⊓ K.U k))
        (hq : N.U (chart i j) ⊓ N.U (chart k j) ≤ q ⁻¹ᵁ L.U j),
        sectionTensor sq.w hp hq
          (TensorProduct.map (cochainEvaluation f K i k) (LinearMap.proj j) x) =
        z (chart i j) (chart k j)) :
    (relativeBoundaryOne f K).rTensor (RelativeZeroCochain g L) x = 0 := by
  apply tensorPiGrid_ext (tripleCochainEquiv f K) (LinearEquiv.refl _ _)
  rintro ⟨a, b, c⟩ j
  let U := K.U a ⊓ K.U b ⊓ K.U c
  let W := p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ L.U j
  have hU : IsAffineOpen U := isAffineOpen_relative_inf f
    (isAffineOpen_relative_inf f (K.isAffineOpen a) (K.isAffineOpen b)) (K.isAffineOpen c)
  let ev := (LinearMap.proj (a, b, c)).comp (tripleCochainEquiv f K).toLinearMap
  let proj : RelativeZeroCochain g L →ₗ[Γ(S, ⊤)] RelativeSections g (L.U j) := LinearMap.proj j
  change TensorProduct.map ev proj (TensorProduct.map (relativeBoundaryOne f K) LinearMap.id x) =
    TensorProduct.map ev proj 0
  rw [map_zero, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
  let toChart (i : K.ι) (hi : U ≤ K.U i) : W ≤ N.U (chart i j) :=
    (le_inf (inf_le_left.trans (p.preimage_mono hi)) inf_le_right).trans (hchart i j).ge
  have ha : U ≤ K.U a := inf_le_left.trans inf_le_left
  have hb : U ≤ K.U b := inf_le_left.trans inf_le_right
  have hc : U ≤ K.U c := inf_le_right
  let res (i k : K.ι) (hi : U ≤ K.U i) (hk : U ≤ K.U k) :=
    (relativeRestrict f (le_inf hi hk)).comp (cochainEvaluation f K i k)
  have diff : ev.comp (relativeBoundaryOne f K) = res a b ha hb + res b c hb hc - res a c ha hc :=
    rfl
  rw [diff, tensorMap_sub_left, TensorProduct.map_add_left,
    LinearMap.sub_apply, LinearMap.add_apply]
  apply (sectionTensor_bijective_of_isAffineOpen sq (W := W) rfl hU (L.isAffineOpen j)).injective
  have edge (i k : K.ι) (hi : U ≤ K.U i) (hk : U ≤ K.U k) :
      sectionTensor sq.w (W := W) inf_le_left inf_le_right
        (TensorProduct.map (res i k hi hk) proj x) =
      restrictSection (le_inf (toChart i hi) (toChart k hk)) (z (chart i j) (chart k j)) := by
    obtain ⟨hp, hq, he⟩ := hx i k j
    have eq := sectionTensor_restrict_map sq.w hp hq
      (inf_le_left : W ≤ p ⁻¹ᵁ U) (inf_le_right : W ≤ q ⁻¹ᵁ L.U j)
      (le_inf hi hk) le_rfl (le_inf (toChart i hi) (toChart k hk))
      (cochainEvaluation f K i k) proj x
    simp only [relativeRestrict_refl, LinearMap.id_comp] at eq
    exact eq.trans (congrArg (restrictSection _) he)
  rw [map_sub, map_add, map_zero, edge a b ha hb, edge b c hb hc, edge a c ha hc]
  exact sub_eq_zero.mpr (cocycle_triangle_on hz (toChart a ha) (toChart b hb) (toChart c hc))

#print axioms tripleCochainEquiv
#print axioms relativeRestrict_refl
#print axioms sectionTensor_restrict_map
#print axioms tensorMap_sub_left
#print axioms tensorMap_sub_right
#print axioms horizontalEdges_closed

private theorem verticalEdges_closed {S X Y P : Scheme.{u}} [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} [IsSeparated g]
    {p : P ⟶ X} {q : P ⟶ Y} (sq : IsPullback p q f g)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (N : P.OrderedAffineCover)
    (chart : K.ι → L.ι → N.ι)
    (hchart : ∀ i j, N.U (chart i j) = p ⁻¹ᵁ K.U i ⊓ q ⁻¹ᵁ L.U j)
    {z : RelativeOneCochain (p ≫ f) N} (hz : IsStructureCechCocycle N.U z)
    (y : RelativeZeroCochain f K ⊗[Γ(S, ⊤)] RelativeOneCochain g L)
    (hy : ∀ i j l,
      ∃ (hp : N.U (chart i j) ⊓ N.U (chart i l) ≤ p ⁻¹ᵁ K.U i)
        (hq : N.U (chart i j) ⊓ N.U (chart i l) ≤ q ⁻¹ᵁ (L.U j ⊓ L.U l)),
        sectionTensor sq.w hp hq
          (TensorProduct.map (LinearMap.proj i) (cochainEvaluation g L j l) y) =
        z (chart i j) (chart i l)) :
    (relativeBoundaryOne g L).lTensor (RelativeZeroCochain f K) y = 0 := by
  apply tensorPiGrid_ext (LinearEquiv.refl _ _) (tripleCochainEquiv g L)
  rintro i ⟨a, b, c⟩
  let V := L.U a ⊓ L.U b ⊓ L.U c
  let W := p ⁻¹ᵁ K.U i ⊓ q ⁻¹ᵁ V
  have hV : IsAffineOpen V := isAffineOpen_relative_inf g
    (isAffineOpen_relative_inf g (L.isAffineOpen a) (L.isAffineOpen b)) (L.isAffineOpen c)
  let ev := (LinearMap.proj (a, b, c)).comp (tripleCochainEquiv g L).toLinearMap
  let proj : RelativeZeroCochain f K →ₗ[Γ(S, ⊤)] RelativeSections f (K.U i) := LinearMap.proj i
  change TensorProduct.map proj ev (TensorProduct.map LinearMap.id (relativeBoundaryOne g L) y) =
    TensorProduct.map proj ev 0
  rw [map_zero, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
  let toChart (j : L.ι) (hj : V ≤ L.U j) : W ≤ N.U (chart i j) :=
    (le_inf inf_le_left (inf_le_right.trans (q.preimage_mono hj))).trans (hchart i j).ge
  have ha : V ≤ L.U a := inf_le_left.trans inf_le_left
  have hb : V ≤ L.U b := inf_le_left.trans inf_le_right
  have hc : V ≤ L.U c := inf_le_right
  let res (j l : L.ι) (hj : V ≤ L.U j) (hl : V ≤ L.U l) :=
    (relativeRestrict g (le_inf hj hl)).comp (cochainEvaluation g L j l)
  have diff : ev.comp (relativeBoundaryOne g L) = res a b ha hb + res b c hb hc - res a c ha hc :=
    rfl
  rw [diff, tensorMap_sub_right, TensorProduct.map_add_right,
    LinearMap.sub_apply, LinearMap.add_apply]
  apply (sectionTensor_bijective_of_isAffineOpen sq (W := W) rfl (K.isAffineOpen i) hV).injective
  have edge (j l : L.ι) (hj : V ≤ L.U j) (hl : V ≤ L.U l) :
      sectionTensor sq.w (W := W) inf_le_left inf_le_right
        (TensorProduct.map proj (res j l hj hl) y) =
      restrictSection (le_inf (toChart j hj) (toChart l hl)) (z (chart i j) (chart i l)) := by
    obtain ⟨hp, hq, he⟩ := hy i j l
    have eq := sectionTensor_restrict_map sq.w hp hq
      (inf_le_left : W ≤ p ⁻¹ᵁ K.U i) (inf_le_right : W ≤ q ⁻¹ᵁ V)
      le_rfl (le_inf hj hl) (le_inf (toChart j hj) (toChart l hl))
      proj (cochainEvaluation g L j l) y
    simp only [relativeRestrict_refl, LinearMap.id_comp] at eq
    exact eq.trans (congrArg (restrictSection _) he)
  rw [map_sub, map_add, map_zero, edge a b ha hb, edge b c hb hc, edge a c ha hc]
  exact sub_eq_zero.mpr (cocycle_triangle_on hz (toChart a ha) (toChart b hb) (toChart c hc))

#print axioms verticalEdges_closed

private theorem rectangularEdges_compatible {S X Y P : Scheme.{u}} [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} [IsSeparated f] [IsSeparated g]
    {p : P ⟶ X} {q : P ⟶ Y} (sq : IsPullback p q f g)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (N : P.OrderedAffineCover)
    (chart : K.ι → L.ι → N.ι)
    (hchart : ∀ i j, N.U (chart i j) = p ⁻¹ᵁ K.U i ⊓ q ⁻¹ᵁ L.U j)
    {z : RelativeOneCochain (p ≫ f) N} (hz : IsStructureCechCocycle N.U z)
    (x : RelativeOneCochain f K ⊗[Γ(S, ⊤)] RelativeZeroCochain g L)
    (y : RelativeZeroCochain f K ⊗[Γ(S, ⊤)] RelativeOneCochain g L)
    (hx : ∀ i k j,
      ∃ (hp : N.U (chart i j) ⊓ N.U (chart k j) ≤ p ⁻¹ᵁ (K.U i ⊓ K.U k))
        (hq : N.U (chart i j) ⊓ N.U (chart k j) ≤ q ⁻¹ᵁ L.U j),
        sectionTensor sq.w hp hq
          (TensorProduct.map (cochainEvaluation f K i k) (LinearMap.proj j) x) =
        z (chart i j) (chart k j))
    (hy : ∀ i j l,
      ∃ (hp : N.U (chart i j) ⊓ N.U (chart i l) ≤ p ⁻¹ᵁ K.U i)
        (hq : N.U (chart i j) ⊓ N.U (chart i l) ≤ q ⁻¹ᵁ (L.U j ⊓ L.U l)),
        sectionTensor sq.w hp hq
          (TensorProduct.map (LinearMap.proj i) (cochainEvaluation g L j l) y) =
        z (chart i j) (chart i l)) :
    (relativeBoundaryZero g L).lTensor (RelativeOneCochain f K) x =
      (relativeBoundaryZero f K).rTensor (RelativeOneCochain g L) y := by
  apply tensorPiGrid_ext (pairCochainEquiv f K) (pairCochainEquiv g L)
  rintro ⟨i, k⟩ ⟨j, l⟩
  let U := K.U i ⊓ K.U k
  let V := L.U j ⊓ L.U l
  let W := p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V
  let e := cochainEvaluation f K i k
  let d := cochainEvaluation g L j l
  change TensorProduct.map e d (TensorProduct.map LinearMap.id (relativeBoundaryZero g L) x) =
    TensorProduct.map e d (TensorProduct.map (relativeBoundaryZero f K) LinearMap.id y)
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id,
    ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
  let resX (a : K.ι) (ha : U ≤ K.U a) :
      RelativeZeroCochain f K →ₗ[Γ(S, ⊤)] RelativeSections f U :=
    (relativeRestrict f ha).comp (LinearMap.proj a)
  let resY (b : L.ι) (hb : V ≤ L.U b) :
      RelativeZeroCochain g L →ₗ[Γ(S, ⊤)] RelativeSections g V :=
    (relativeRestrict g hb).comp (LinearMap.proj b)
  have diffX : e.comp (relativeBoundaryZero f K) = resX k inf_le_right - resX i inf_le_left := rfl
  have diffY : d.comp (relativeBoundaryZero g L) = resY l inf_le_right - resY j inf_le_left := rfl
  rw [diffX, diffY, tensorMap_sub_left, tensorMap_sub_right, LinearMap.sub_apply, LinearMap.sub_apply]
  have hU := isAffineOpen_relative_inf f (K.isAffineOpen i) (K.isAffineOpen k)
  have hV := isAffineOpen_relative_inf g (L.isAffineOpen j) (L.isAffineOpen l)
  apply (sectionTensor_bijective_of_isAffineOpen sq (W := W) rfl hU hV).injective
  let toChart (a : K.ι) (b : L.ι) (ha : U ≤ K.U a) (hb : V ≤ L.U b) : W ≤ N.U (chart a b) :=
    (le_inf (inf_le_left.trans (p.preimage_mono ha))
      (inf_le_right.trans (q.preimage_mono hb))).trans (hchart a b).ge
  have horizontal (b : L.ι) (hb : V ≤ L.U b) :
      sectionTensor sq.w (W := W) inf_le_left inf_le_right
        (TensorProduct.map e (resY b hb) x) =
      restrictSection (le_inf (toChart i b inf_le_left hb) (toChart k b inf_le_right hb))
        (z (chart i b) (chart k b)) := by
    obtain ⟨hp, hq, he⟩ := hx i k b
    have eq := sectionTensor_restrict_map sq.w hp hq
      (inf_le_left : W ≤ p ⁻¹ᵁ U) (inf_le_right : W ≤ q ⁻¹ᵁ V) le_rfl hb
      (le_inf (toChart i b inf_le_left hb) (toChart k b inf_le_right hb))
      e (LinearMap.proj b) x
    simp only [relativeRestrict_refl, LinearMap.id_comp] at eq
    exact eq.trans (congrArg (restrictSection _) he)
  have vertical (a : K.ι) (ha : U ≤ K.U a) :
      sectionTensor sq.w (W := W) inf_le_left inf_le_right
        (TensorProduct.map (resX a ha) d y) =
      restrictSection (le_inf (toChart a j ha inf_le_left) (toChart a l ha inf_le_right))
        (z (chart a j) (chart a l)) := by
    obtain ⟨hp, hq, he⟩ := hy a j l
    have eq := sectionTensor_restrict_map sq.w hp hq
      (inf_le_left : W ≤ p ⁻¹ᵁ U) (inf_le_right : W ≤ q ⁻¹ᵁ V) ha le_rfl
      (le_inf (toChart a j ha inf_le_left) (toChart a l ha inf_le_right))
      (LinearMap.proj a) d y
    simp only [relativeRestrict_refl, LinearMap.id_comp] at eq
    exact eq.trans (congrArg (restrictSection _) he)
  rw [map_sub, map_sub, horizontal l inf_le_right, horizontal j inf_le_left,
    vertical k inf_le_right, vertical i inf_le_left]
  exact cocycle_square_on hz (toChart i j inf_le_left inf_le_left)
    (toChart k j inf_le_right inf_le_left) (toChart i l inf_le_left inf_le_right)
    (toChart k l inf_le_right inf_le_right)

#print axioms rectangularEdges_compatible

private theorem tensor_maps_commute {R M M' N N' : Type u} [CommRing R]
    [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N] [AddCommGroup N']
    [Module R M] [Module R M'] [Module R N] [Module R N']
    (a : M →ₗ[R] M') (b : N →ₗ[R] N') (z : M ⊗[R] N) :
    b.lTensor M' (a.rTensor N z) = a.rTensor N' (b.lTensor M z) := by
  change ((b.lTensor M').comp (a.rTensor N)) z = ((a.rTensor N').comp (b.lTensor M)) z
  rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

/-- A degree-one cocycle in the tensor of two augmented complexes is a sum of the two
unit insertions modulo a boundary when the augmented degree-zero sequences are universally
exact and the units stay injective. -/
private theorem tensor_degreeOne_decomposition {R A₀ A₁ A₂ B₀ B₁ B₂ : Type u}
    [CommRing R] [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup A₂]
    [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup B₂]
    [Module R A₀] [Module R A₁] [Module R A₂]
    [Module R B₀] [Module R B₁] [Module R B₂]
    (i : R →ₗ[R] A₀) (j : R →ₗ[R] B₀)
    (a : A₀ →ₗ[R] A₁) (a' : A₁ →ₗ[R] A₂)
    (b : B₀ →ₗ[R] B₁) (b' : B₁ →ₗ[R] B₂)
    (ha : a'.comp a = 0) (hb : b'.comp b = 0)
    (hi : ∀ (T : Type u) [AddCommGroup T] [Module R T],
      Function.Exact (i.rTensor T) (a.rTensor T))
    (hj : ∀ (T : Type u) [AddCommGroup T] [Module R T],
      Function.Exact (j.lTensor T) (b.lTensor T))
    (hi₂ : Function.Injective (i.rTensor B₂)) (hj₂ : Function.Injective (j.lTensor A₂))
    (x : A₁ ⊗[R] B₀) (y : A₀ ⊗[R] B₁)
    (hx : a'.rTensor B₀ x = 0) (hy : b'.lTensor A₀ y = 0)
    (hxy : b.lTensor A₁ x = a.rTensor B₁ y) :
    ∃ (x₀ : A₁ ⊗[R] R) (y₀ : R ⊗[R] B₁) (s : A₀ ⊗[R] B₀),
      a'.rTensor R x₀ = 0 ∧ b'.lTensor R y₀ = 0 ∧
      x = a.rTensor B₀ s + j.lTensor A₁ x₀ ∧
      y = b.lTensor A₀ s + i.rTensor B₁ y₀ := by
  let Q := A₁ ⧸ LinearMap.range a
  let c : A₁ →ₗ[R] Q := (LinearMap.range a).mkQ
  have hc : Function.Exact a c := LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)
  have hcSurj : Function.Surjective c := Submodule.mkQ_surjective _
  have hcx : b.lTensor Q (c.rTensor B₀ x) = 0 := by
    rw [tensor_maps_commute, hxy, ← LinearMap.rTensor_comp_apply,
      hc.linearMap_comp_eq_zero, LinearMap.rTensor_zero, LinearMap.zero_apply]
  obtain ⟨w, hw⟩ := (hj Q (c.rTensor B₀ x)).mp hcx
  obtain ⟨x₀, rfl⟩ := LinearMap.rTensor_surjective R hcSurj w
  have hker : c.rTensor B₀ (x - j.lTensor A₁ x₀) = 0 := by
    rw [map_sub, ← tensor_maps_commute, hw, sub_self]
  obtain ⟨s, hs⟩ := (rTensor_exact B₀ hc hcSurj _).mp hker
  have hxs : x = a.rTensor B₀ s + j.lTensor A₁ x₀ := by
    rw [hs, sub_add_cancel]
  have hbj : (b.lTensor A₁).comp (j.lTensor A₁) = 0 :=
    (hj A₁).linearMap_comp_eq_zero
  have hys : a.rTensor B₁ (y - b.lTensor A₀ s) = 0 := by
    rw [map_sub, ← hxy, hxs, map_add, tensor_maps_commute a b]
    change _ + ((b.lTensor A₁).comp (j.lTensor A₁)) x₀ - _ = 0
    rw [hbj, LinearMap.zero_apply, add_zero, sub_self]
  obtain ⟨y₀, hy₀⟩ := (hi B₁ _).mp hys
  have hyEq : y = b.lTensor A₀ s + i.rTensor B₁ y₀ := by
    rw [hy₀, add_comm, sub_add_cancel]
  have hx₀ : j.lTensor A₁ x₀ = x - a.rTensor B₀ s := by
    rw [hxs, add_sub_cancel_left]
  refine ⟨x₀, y₀, s, hj₂ ?_, hi₂ ?_, hxs, hyEq⟩
  · rw [map_zero, tensor_maps_commute, hx₀, map_sub, hx,
      ← LinearMap.rTensor_comp_apply, ha, LinearMap.rTensor_zero, LinearMap.zero_apply, sub_zero]
  · rw [map_zero, ← tensor_maps_commute, hy₀, map_sub, hy,
      ← LinearMap.lTensor_comp_apply, hb, LinearMap.lTensor_zero, LinearMap.zero_apply, sub_zero]

#print axioms tensor_maps_commute
#print axioms tensor_degreeOne_decomposition

private theorem refinedPullback_cocycle {X P : Scheme.{u}} (p : P ⟶ X)
    (K : X.OrderedAffineCover) (M : P.OrderedAffineCover) (index : M.ι → K.ι)
    (h : ∀ a, M.U a ≤ p ⁻¹ᵁ K.U (index a)) (x : structureCechCocycles K.U) :
    IsStructureCechCocycle M.U (refinedPullbackOneCochain p K M index h x.1) := by
  simpa only [map_one, mul_one] using
    weightedPullback_cocycle p (𝟙 P) K M index h x.1 1 x.2

private theorem cocycle_diagonal_zero {X : Scheme.{u}} {I : Type u} {U : I → X.Opens}
    {z : OneCochain U} (hz : IsStructureCechCocycle U z) (a : I) : z a a = 0 := by
  let W := U a ⊓ U a
  have inc : W ≤ U a := inf_le_left
  have hr : restrictSection (le_inf inc inc) (z a a) = z a a :=
    congrArg (fun m : Γ(X, W) ⟶ Γ(X, W) => m.hom (z a a)) (X.presheaf.map_id (op W))
  have eq := cocycle_triangle_on hz inc inc inc
  rw [hr] at eq
  exact add_left_cancel (eq.trans (add_zero _).symm)

private theorem refinedPullback_apply_of_eq {X P : Scheme.{u}} (p : P ⟶ X)
    (K : X.OrderedAffineCover) (N : P.OrderedAffineCover) (index : N.ι → K.ι)
    (h : ∀ a, N.U a ≤ p ⁻¹ᵁ K.U (index a)) (x : OneCochain K.U)
    (a b : N.ι) (i k : K.ι) (hi : index a = i) (hk : index b = k)
    (hab : N.U a ⊓ N.U b ≤ p ⁻¹ᵁ (K.U i ⊓ K.U k)) :
    refinedPullbackOneCochain p K N index h x a b =
      (p.appLE (K.U i ⊓ K.U k) (N.U a ⊓ N.U b) hab).hom (x i k) := by
  subst i
  subst k
  rfl

#print axioms cocycle_diagonal_zero
#print axioms refinedPullback_apply_of_eq

theorem structureCechProduct_rectangular_decomposition_aux {S X Y P : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (g : Y ⟶ S) [Flat f] [Flat g] [IsSeparated f] [IsSeparated g]
    (p : P ⟶ X) (q : P ⟶ Y) (sq : IsPullback p q f g)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (N : P.OrderedAffineCover)
    (index : N.ι ≃ K.ι × L.ι)
    (hchart : ∀ a, N.U a = p ⁻¹ᵁ K.U (index a).1 ⊓ q ⁻¹ᵁ L.U (index a).2)
    (hf : ∀ {T : Scheme.{u}} (t : T ⟶ S), Function.Bijective (pullback.snd f t).appTop)
    (hg : ∀ {T : Scheme.{u}} (t : T ⟶ S), Function.Bijective (pullback.snd g t).appTop) :
    StructureCechProjectionGeneration p q K L N (fun a => (index a).1) (fun a => (index a).2)
      (fun a => (hchart a).le.trans inf_le_left) (fun a => (hchart a).le.trans inf_le_right) := by
  intro z
  let R := Γ(S, ⊤)
  let chart (i : K.ι) (j : L.ι) := index.symm (i, j)
  have index_chart (i : K.ι) (j : L.ι) : index (chart i j) = (i, j) :=
    index.apply_symm_apply (i, j)
  have chart_eq (i : K.ι) (j : L.ι) :
      N.U (chart i j) = p ⁻¹ᵁ K.U i ⊓ q ⁻¹ᵁ L.U j := by
    rw [hchart, index_chart]
  obtain ⟨x, hx⟩ := horizontalEdges_lift sq K L N chart chart_eq z.1
  obtain ⟨y, hy⟩ := verticalEdges_lift sq K L N chart chart_eq z.1
  obtain ⟨x₀, y₀, s, hx₀, hy₀, hxs, hys⟩ := tensor_degreeOne_decomposition
    (relativeUnit f K) (relativeUnit g L) (relativeBoundaryZero f K) (relativeBoundaryOne f K)
    (relativeBoundaryZero g L) (relativeBoundaryOne g L)
    (relativeBoundaryOne_comp_zero f K) (relativeBoundaryOne_comp_zero g L)
    (fun T _ _ => (relativeUnit_universally_exact f K hf T).2)
    (fun T _ _ => (relativeUnit_universally_exact_left g L hg T).2)
    (relativeUnit_universally_exact f K hf (RelativeTwoCochain g L)).1
    (relativeUnit_universally_exact_left g L hg (RelativeTwoCochain f K)).1 x y
    (horizontalEdges_closed sq K L N chart chart_eq z.2 x hx)
    (verticalEdges_closed sq K L N chart chart_eq z.2 y hy)
    (rectangularEdges_compatible sq K L N chart chart_eq z.2 x y hx hy)
  let a := TensorProduct.rid R (RelativeOneCochain f K) x₀
  let b := TensorProduct.lid R (RelativeOneCochain g L) y₀
  have ha : x₀ = a ⊗ₜ[R] (1 : R) := by
    rw [← TensorProduct.rid_symm_apply]
    exact ((TensorProduct.rid R (RelativeOneCochain f K)).symm_apply_apply x₀).symm
  have hb : y₀ = (1 : R) ⊗ₜ[R] b := by
    rw [← TensorProduct.lid_symm_apply]
    exact ((TensorProduct.lid R (RelativeOneCochain g L)).symm_apply_apply y₀).symm
  have hac : IsStructureCechCocycle K.U a := by
    rw [ha, LinearMap.rTensor_tmul] at hx₀
    apply (relativeBoundaryOne_zero_iff f K a).mp
    apply (TensorProduct.rid (Γ(S, ⊤)) (RelativeTwoCochain f K)).symm.injective
    rw [map_zero, TensorProduct.rid_symm_apply]
    exact hx₀
  have hbc : IsStructureCechCocycle L.U b := by
    rw [hb, LinearMap.lTensor_tmul] at hy₀
    apply (relativeBoundaryOne_zero_iff g L b).mp
    apply (TensorProduct.lid (Γ(S, ⊤)) (RelativeTwoCochain g L)).symm.injective
    rw [map_zero, TensorProduct.lid_symm_apply]
    exact hy₀
  let left (v : N.ι) := (index v).1
  let right (v : N.ι) := (index v).2
  let hl (v : N.ι) : N.U v ≤ p ⁻¹ᵁ K.U (left v) := (hchart v).le.trans inf_le_left
  let hr (v : N.ι) : N.U v ≤ q ⁻¹ᵁ L.U (right v) := (hchart v).le.trans inf_le_right
  let t : RelativeZeroCochain (p ≫ f) N := fun v =>
    sectionTensor sq.w (hl v) (hr v) (TensorProduct.map (LinearMap.proj (left v))
      (LinearMap.proj (right v)) s)
  have t_apply (v : N.ι) (i : K.ι) (j : L.ι)
      (hi : left v = i) (hj : right v = j) (hp : N.U v ≤ p ⁻¹ᵁ K.U i)
      (hq : N.U v ≤ q ⁻¹ᵁ L.U j) :
      t v = sectionTensor sq.w hp hq (TensorProduct.map (LinearMap.proj i) (LinearMap.proj j) s) := by
    subst i
    subst j
    rfl
  let xp := refinedPullbackOneCochain p K N left hl a
  let yq := refinedPullbackOneCochain q L N right hr b
  let d : OneCochain N.U := relativeBoundaryZero (p ≫ f) N t
  have hdc : IsStructureCechCocycle N.U d :=
    (relativeBoundaryOne_zero_iff (p ≫ f) N d).mp
      (LinearMap.congr_fun (relativeBoundaryOne_comp_zero (p ≫ f) N) t)
  have hxc := refinedPullback_cocycle p K N left hl ⟨a, hac⟩
  have hyc := refinedPullback_cocycle q L N right hr ⟨b, hbc⟩
  have hc : IsStructureCechCocycle N.U (d + (xp + yq)) :=
    (structureCechCocycles N.U).add_mem hdc ((structureCechCocycles N.U).add_mem hxc hyc)
  have htotal := rectangular_cocycle_ext p q K L N chart index.symm.surjective chart_eq z.2 hc
    (horizontal := by
      intro i k j
      obtain ⟨hp, hq, edge⟩ := hx i k j
      let e := cochainEvaluation f K i k
      let proj : RelativeZeroCochain g L →ₗ[R] RelativeSections g (L.U j) := LinearMap.proj j
      change sectionTensor sq.w hp hq (TensorProduct.map e proj x) = _ at edge
      rw [hxs, map_add, map_add] at edge
      have hres (v : K.ι) (hv : K.U i ⊓ K.U k ≤ K.U v)
          (inc : N.U (chart i j) ⊓ N.U (chart k j) ≤ N.U (chart v j)) :
          sectionTensor sq.w hp hq
            (TensorProduct.map ((relativeRestrict f hv).comp (LinearMap.proj v)) proj s) =
          restrictSection inc (t (chart v j)) := by
        have hp' := (chart_eq v j).le.trans inf_le_left
        have hq' := (chart_eq v j).le.trans inf_le_right
        have eq := sectionTensor_restrict_map sq.w hp' hq' hp hq hv le_rfl inc
          (LinearMap.proj v) proj s
        rw [t_apply _ v j (congrArg Prod.fst (index_chart v j))
          (congrArg Prod.snd (index_chart v j)) hp' hq']
        simpa only [relativeRestrict_refl, LinearMap.id_comp] using eq
      have hd : sectionTensor sq.w hp hq
          (TensorProduct.map e proj ((relativeBoundaryZero f K).rTensor (RelativeZeroCochain g L) s)) =
          d (chart i j) (chart k j) := by
        have eq : TensorProduct.map e proj ((relativeBoundaryZero f K).rTensor (RelativeZeroCochain g L) s) =
            TensorProduct.map (e.comp (relativeBoundaryZero f K)) proj s := by
          change TensorProduct.map e proj (TensorProduct.map (relativeBoundaryZero f K) LinearMap.id s) = _
          rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
        have diff : e.comp (relativeBoundaryZero f K) =
            (relativeRestrict f inf_le_right).comp (LinearMap.proj k) -
            (relativeRestrict f inf_le_left).comp (LinearMap.proj i) := rfl
        rw [eq, diff, tensorMap_sub_left, LinearMap.sub_apply, map_sub,
          hres k inf_le_right inf_le_right, hres i inf_le_left inf_le_left]
        rfl
      have hxp : sectionTensor sq.w hp hq
          (TensorProduct.map e proj ((relativeUnit g L).lTensor (RelativeOneCochain f K) x₀)) =
          xp (chart i j) (chart k j) := by
        change _ = refinedPullbackOneCochain p K N left hl a (chart i j) (chart k j)
        rw [ha, LinearMap.lTensor_tmul, TensorProduct.map_tmul, sectionTensor_tmul,
          refinedPullback_apply_of_eq p K N left hl a _ _ i k
            (congrArg Prod.fst (index_chart i j)) (congrArg Prod.fst (index_chart k j)) hp]
        let pull := (p.appLE _ _ hp).hom (a i k)
        change pull * (q.appLE _ _ hq).hom (relativeUnit g L 1 j) = pull
        rw [relativeUnit_apply, map_one, map_one, mul_one]
      have hyq : yq (chart i j) (chart k j) = 0 := by
        change refinedPullbackOneCochain q L N right hr b (chart i j) (chart k j) = 0
        rw [refinedPullback_apply_of_eq q L N right hr b _ _ j j
          (congrArg Prod.snd (index_chart i j)) (congrArg Prod.snd (index_chart k j))
          (le_inf hq hq), cocycle_diagonal_zero hbc j, map_zero]
      change _ = d (chart i j) (chart k j) + (xp (chart i j) (chart k j) + yq (chart i j) (chart k j))
      rw [hd, hxp] at edge
      rw [hyq, add_zero]
      exact edge.symm)
    (vertical := by
      intro i j l
      obtain ⟨hp, hq, edge⟩ := hy i j l
      let proj : RelativeZeroCochain f K →ₗ[R] RelativeSections f (K.U i) := LinearMap.proj i
      let e := cochainEvaluation g L j l
      change sectionTensor sq.w hp hq (TensorProduct.map proj e y) = _ at edge
      rw [hys, map_add, map_add] at edge
      have hres (v : L.ι) (hv : L.U j ⊓ L.U l ≤ L.U v)
          (inc : N.U (chart i j) ⊓ N.U (chart i l) ≤ N.U (chart i v)) :
          sectionTensor sq.w hp hq
            (TensorProduct.map proj ((relativeRestrict g hv).comp (LinearMap.proj v)) s) =
          restrictSection inc (t (chart i v)) := by
        have hp' := (chart_eq i v).le.trans inf_le_left
        have hq' := (chart_eq i v).le.trans inf_le_right
        have eq := sectionTensor_restrict_map sq.w hp' hq' hp hq le_rfl hv inc
          proj (LinearMap.proj v) s
        rw [t_apply _ i v (congrArg Prod.fst (index_chart i v))
          (congrArg Prod.snd (index_chart i v)) hp' hq']
        simpa only [relativeRestrict_refl, LinearMap.id_comp] using eq
      have hd : sectionTensor sq.w hp hq
          (TensorProduct.map proj e ((relativeBoundaryZero g L).lTensor (RelativeZeroCochain f K) s)) =
          d (chart i j) (chart i l) := by
        have eq : TensorProduct.map proj e ((relativeBoundaryZero g L).lTensor (RelativeZeroCochain f K) s) =
            TensorProduct.map proj (e.comp (relativeBoundaryZero g L)) s := by
          change TensorProduct.map proj e (TensorProduct.map LinearMap.id (relativeBoundaryZero g L) s) = _
          rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
        have diff : e.comp (relativeBoundaryZero g L) =
            (relativeRestrict g inf_le_right).comp (LinearMap.proj l) -
            (relativeRestrict g inf_le_left).comp (LinearMap.proj j) := rfl
        rw [eq, diff, tensorMap_sub_right, LinearMap.sub_apply, map_sub,
          hres l inf_le_right inf_le_right, hres j inf_le_left inf_le_left]
        rfl
      have hyq : sectionTensor sq.w hp hq
          (TensorProduct.map proj e ((relativeUnit f K).rTensor (RelativeOneCochain g L) y₀)) =
          yq (chart i j) (chart i l) := by
        change _ = refinedPullbackOneCochain q L N right hr b (chart i j) (chart i l)
        rw [hb, LinearMap.rTensor_tmul, TensorProduct.map_tmul, sectionTensor_tmul,
          refinedPullback_apply_of_eq q L N right hr b _ _ j l
            (congrArg Prod.snd (index_chart i j)) (congrArg Prod.snd (index_chart i l)) hq]
        let pull := (q.appLE _ _ hq).hom (b j l)
        change (p.appLE _ _ hp).hom (relativeUnit f K 1 i) * pull = pull
        rw [relativeUnit_apply, map_one, map_one, one_mul]
      have hxp : xp (chart i j) (chart i l) = 0 := by
        change refinedPullbackOneCochain p K N left hl a (chart i j) (chart i l) = 0
        rw [refinedPullback_apply_of_eq p K N left hl a _ _ i i
          (congrArg Prod.fst (index_chart i j)) (congrArg Prod.fst (index_chart i l))
          (le_inf hp hp), cocycle_diagonal_zero hac i, map_zero]
      change _ = d (chart i j) (chart i l) + (xp (chart i j) (chart i l) + yq (chart i j) (chart i l))
      rw [hd, hyq] at edge
      rw [hxp, zero_add]
      exact edge.symm)
  refine ⟨⟨a, hac⟩, ⟨b, hbc⟩, t, ?_⟩
  intro v w
  change (z.1 - (xp + yq)) v w = d v w
  rw [htotal, add_sub_cancel_right]

theorem structureCechProjectionGeneration_transfer_aux {X Y P : Scheme.{u}} (p : P ⟶ X) (q : P ⟶ Y)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (N M : P.OrderedAffineCover)
    (leftN : N.ι → K.ι) (rightN : N.ι → L.ι)
    (hleftN : ∀ a, N.U a ≤ p ⁻¹ᵁ K.U (leftN a))
    (hrightN : ∀ a, N.U a ≤ q ⁻¹ᵁ L.U (rightN a))
    (leftM : M.ι → K.ι) (rightM : M.ι → L.ι)
    (hleftM : ∀ a, M.U a ≤ p ⁻¹ᵁ K.U (leftM a))
    (hrightM : ∀ a, M.U a ≤ q ⁻¹ᵁ L.U (rightM a))
    (comparison : StructureCechAffineH1Comparison.{u})
    (generation : StructureCechProjectionGeneration p q K L N leftN rightN hleftN hrightN) :
    StructureCechProjectionGeneration p q K L M leftM rightM hleftM hrightM := by
  obtain ⟨compare, surj, kernel, natural⟩ := comparison
  intro z
  obtain ⟨w, hw⟩ := surj P N (compare P M z)
  obtain ⟨x, y, hboundary⟩ := generation w
  let xN : structureCechCocycles N.U := ⟨_, refinedPullback_cocycle p K N leftN hleftN x⟩
  let yN : structureCechCocycles N.U := ⟨_, refinedPullback_cocycle q L N rightN hrightN y⟩
  let xM : structureCechCocycles M.U := ⟨_, refinedPullback_cocycle p K M leftM hleftM x⟩
  let yM : structureCechCocycles M.U := ⟨_, refinedPullback_cocycle q L M rightM hrightM y⟩
  have hzero := (kernel P N (w - (xN + yN))).mpr hboundary
  have hsum : compare P N w = compare P N xN + compare P N yN := by
    rw [map_sub, map_add] at hzero
    exact sub_eq_zero.mp hzero
  have hx : compare P N xN = compare P M xM :=
    (natural p K N leftN hleftN x xN.2).trans (natural p K M leftM hleftM x xM.2).symm
  have hy : compare P N yN = compare P M yM :=
    (natural q L N rightN hrightN y yN.2).trans (natural q L M rightM hrightM y yM.2).symm
  refine ⟨x, y, (kernel P M (z - (xM + yM))).mp ?_⟩
  rw [map_sub, map_add, ← hx, ← hy, ← hsum, hw, sub_self]

#print axioms relativeAppLE
#print axioms cochainEvaluation
#print axioms relativeMul
#print axioms externalCup
#print axioms externalCup_tmul
#print axioms restrict_appLE_apply
#print axioms appLE_restrict_apply
#print axioms weightedPullback_cocycle
#print axioms weightedPullback_coboundary
#print axioms structureCechProduct_externalCups_aux
#print axioms structureCechProduct_rectangular_decomposition_aux
#print axioms refinedPullback_cocycle
#print axioms structureCechProjectionGeneration_transfer_aux

end HodgeLean.Foundations.Library.Families.StructureCechProduct
