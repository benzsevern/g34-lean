module

public import HodgeLean.Foundations.Library.Cosimplicial.EilenbergZilberDefs
import all HodgeLean.Foundations.Library.Cosimplicial.EilenbergZilberModels
import all HodgeLean.Foundations.Library.Cosimplicial.EilenbergZilberModelEquations
import all HodgeLean.Foundations.Library.Cosimplicial.EilenbergZilberEvaluation
import HodgeLean.Foundations.Port.AlgebraicTopology.Singular.Cap.Simplicial

/-! The Alexander–Whitney cochain map, its chain on the simplex models, and the
evaluation of the model comparison maps and homotopies on two cosimplicial
modules. -/

noncomputable section

open AlgebraicTopology.AlternatingCofaceMapComplex (obj)
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory Simplicial TensorProduct

namespace HodgeLean.Foundations.Library.Cosimplicial

universe u

private theorem simplexModelTensorMap_comp {k : Type u} [Field k]
    {P Q P' Q' S T : Type} [PartialOrder P] [PartialOrder Q]
    [PartialOrder P'] [PartialOrder Q'] [PartialOrder S] [PartialOrder T]
    (s : P →o P') (t : Q →o Q') (f : P' →o S) (g : Q' →o T) :
    simplexModelTensorMap (k := k) s t ≫ simplexModelTensorMap f g =
      simplexModelTensorMap (f.comp s) (g.comp t) := by
  have chainMapComp {X Y Z : Type} [PartialOrder X] [PartialOrder Y] [PartialOrder Z]
      (v : X →o Y) (w : Y →o Z) :
      simplexModelChainMap (k := k) v ≫ simplexModelChainMap w =
        simplexModelChainMap (w.comp v) := by
    ext n : 1
    apply ModuleCat.hom_ext
    change (simplexModelPushforward w n).comp (simplexModelPushforward v n) =
      simplexModelPushforward (w.comp v) n
    apply Finsupp.lhom_ext
    intro x r
    simp only [LinearMap.comp_apply, simplexModelPushforward_single]
    rfl
  unfold simplexModelTensorMap
  rw [← chainMapComp s f, ← chainMapComp t g]
  exact MonoidalCategory.tensorHom_comp_tensorHom
    (simplexModelChainMap s) (simplexModelChainMap t)
    (simplexModelChainMap f) (simplexModelChainMap g)

open AlgebraicTopology.Simplicial in
/-- The overlap face occurs with opposite signs in the two adjacent bidegrees. -/
private theorem alexanderWhitney_face_sum {k : Type u} [Field k] {M : Type*}
    [AddCommGroup M] [Module k M] (p q : ℕ)
    (term : (⦋p⦌ ⟶ ⦋p + q + 1⦌) → (⦋q⦌ ⟶ ⦋p + q + 1⦌) → M) :
    (∑ i : Fin (p + q + 2), (-1 : k) ^ i.val •
      term (frontInclusion p q ≫ SimplexCategory.δ i)
        (backInclusion p q ≫ SimplexCategory.δ i)) =
    (∑ i : Fin (p + 2), (-1 : k) ^ i.val •
      term (SimplexCategory.δ i ≫ nextFrontInclusion p q) (nextBackInclusion p q)) +
      (-1 : k) ^ p • ∑ j : Fin (q + 2), (-1 : k) ^ j.val •
        term (frontInclusion p (q + 1)) (SimplexCategory.δ j ≫ backInclusion p (q + 1)) := by
  rw [sum_early_add_late p q, Fin.sum_univ_castSucc (n := p + 1),
    Fin.sum_univ_succ (n := q + 1)]
  simp only [frontInclusion_comp_earlyFace, backInclusion_comp_earlyFace,
    frontInclusion_comp_lateFace, backInclusion_comp_lateFace,
    lastFace_comp_nextFrontInclusion, firstFace_comp_backInclusion]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, pow_zero, one_smul,
    earlyFaceIndex, lateFaceIndex, smul_add, Finset.smul_sum, smul_smul]
  have sign (j : ℕ) : (-1 : k) ^ p * (-1 : k) ^ (j + 1) = (-1 : k) ^ (p + 1 + j) := by
    rw [← pow_add, show p + (j + 1) = p + 1 + j by omega]
  simp only [sign]
  rw [pow_succ, mul_neg, mul_one, neg_smul]
  abel

open CategoryTheory.MonoidalCategory in
private noncomputable def alexanderWhitneyCochainDegree {k : Type u} [Field k]
    (F G : CosimplicialObject (ModuleCat.{u} k)) (n : ℕ) :
    (HomologicalComplex.tensorObj (obj F) (obj G)).X n ⟶ (obj (F ⊗ G)).X n :=
  mapBifunctorDesc (K₁ := obj F) (K₂ := obj G) (F := curriedTensor (ModuleCat k))
    (c := ComplexShape.up ℕ) fun a b h =>
      F.map (frontSimplexMap a b ≫ eqToHom (congrArg SimplexCategory.mk h)) ⊗ₘ
        G.map (backSimplexMap a b ≫ eqToHom (congrArg SimplexCategory.mk h))

private theorem alexanderWhitneyCochainDegree_ι {k : Type u} [Field k]
    (F G : CosimplicialObject (ModuleCat.{u} k)) (a b n : ℕ) (h : a + b = n) :
    ιTensorObj (obj F) (obj G) a b n h ≫ alexanderWhitneyCochainDegree F G n =
      F.map (frontSimplexMap a b ≫ eqToHom (congrArg SimplexCategory.mk h)) ⊗ₘ
        G.map (backSimplexMap a b ≫ eqToHom (congrArg SimplexCategory.mk h)) :=
  ι_mapBifunctorDesc _ _ _ h

open AlgebraicTopology.Simplicial in
private theorem frontSimplexMap_eq_inclusion (a b : ℕ) :
    frontSimplexMap a b = frontInclusion a b := by
  ext i
  rfl

open AlgebraicTopology.Simplicial in
private theorem backSimplexMap_eq_inclusion (a b : ℕ) :
    backSimplexMap a b = backInclusion a b := by
  ext i
  rfl

open AlgebraicTopology.Simplicial in
private theorem alexanderWhitney_next_inclusions (p q : ℕ)
    (h : p + 1 + q = p + q + 1) :
    (frontSimplexMap (p + 1) q ≫ eqToHom (congrArg SimplexCategory.mk h)) =
        nextFrontInclusion p q ∧
    (backSimplexMap (p + 1) q ≫ eqToHom (congrArg SimplexCategory.mk h)) =
        nextBackInclusion p q := by
  constructor <;> ext i <;>
    simp only [frontSimplexMap_eq_inclusion, backSimplexMap_eq_inclusion,
      SimplexCategory.comp_toOrderHom, SimplexCategory.eqToHom_toOrderHom,
      OrderHom.comp_coe, Function.comp_apply, OrderEmbedding.toOrderHom_coe,
      OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply,
      Fin.val_cast, frontInclusion_apply, backInclusion_apply] <;> rfl

open AlgebraicTopology.AlternatingCofaceMapComplex (objD) in
open AlgebraicTopology.Simplicial CategoryTheory.MonoidalCategory in
private theorem alexanderWhitneyCochainDegree_comm {k : Type u} [Field k]
    (F G : CosimplicialObject (ModuleCat.{u} k)) (n : ℕ) :
    alexanderWhitneyCochainDegree F G n ≫ (obj (F ⊗ G)).d n (n + 1) =
      (HomologicalComplex.tensorObj (obj F) (obj G)).d n (n + 1) ≫
        alexanderWhitneyCochainDegree F G (n + 1) := by
  apply mapBifunctor.hom_ext
  intro p q hpq
  change p + q = n at hpq
  subst n
  let B := curriedTensor (ModuleCat k)
  let c := ComplexShape.up ℕ
  let h : p + 1 + q = p + q + 1 := by omega
  let h' : p + (q + 1) = p + q + 1 := (Nat.add_assoc p q 1).symm
  change ιTensorObj (obj F) (obj G) p q (p + q) rfl ≫ _ = _
  rw [← Category.assoc, alexanderWhitneyCochainDegree_ι, mapBifunctor.d_eq,
    Preadditive.add_comp, Preadditive.comp_add, mapBifunctor.ι_D₁_assoc, mapBifunctor.ι_D₂_assoc,
    mapBifunctor.d₁_eq (obj F) (obj G) B c (show c.Rel p (p + 1) from rfl) q (p + q + 1) h,
    mapBifunctor.d₂_eq (obj F) (obj G) B c p (show c.Rel q (q + 1) from rfl) (p + q + 1) h']
  have hD (X : CosimplicialObject (ModuleCat.{u} k)) (i : ℕ) :
      (obj X).d i (i + 1) = objD X i := by
    simp only [obj, CochainComplex.of_d]
  have hSign₁ : (ComplexShape.up ℕ).ε₁ (ComplexShape.up ℕ) c (p, q) = 1 := rfl
  have hSign₂ : (ComplexShape.up ℕ).ε₂ (ComplexShape.up ℕ) c (p, q) = (-1 : ℤˣ) ^ p := rfl
  simp only [hD, hSign₁, hSign₂, one_smul, Linear.units_smul_comp, Category.assoc]
  rw [alexanderWhitneyCochainDegree_ι F G (p + 1) q (p + q + 1) h,
    alexanderWhitneyCochainDegree_ι F G p (q + 1) (p + q + 1) h']
  let e : ⦋p + 1 + q⦌ ⟶ ⦋p + q + 1⦌ := eqToHom (congrArg SimplexCategory.mk h)
  change (F.map (frontSimplexMap p q) ⊗ₘ G.map (backSimplexMap p q)) ≫ objD (F ⊗ G) (p + q) =
    (objD F p ⊗ₘ 𝟙 (G.obj ⦋q⦌)) ≫
      (F.map (frontSimplexMap (p + 1) q ≫ e) ⊗ₘ G.map (backSimplexMap (p + 1) q ≫ e)) +
    ((-1 : ℤˣ) ^ p) • ((𝟙 (F.obj ⦋p⦌) ⊗ₘ objD G q) ≫
      (F.map (frontSimplexMap p (q + 1)) ⊗ₘ G.map (backSimplexMap p (q + 1))))
  obtain ⟨hFront, hBack⟩ := alexanderWhitney_next_inclusions p q h
  rw [show frontSimplexMap (p + 1) q ≫ e = nextFrontInclusion p q from hFront,
    show backSimplexMap (p + 1) q ≫ e = nextBackInclusion p q from hBack]
  simp only [frontSimplexMap_eq_inclusion, backSimplexMap_eq_inclusion]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  -- Evaluate the alternating sums on a pure tensor.
  let eval (f : ⦋p⦌ ⟶ ⦋p + q + 1⦌) (g : ⦋q⦌ ⟶ ⦋p + q + 1⦌) :=
    (F.map f).hom x ⊗ₜ[k] (G.map g).hom y
  have hSum := alexanderWhitney_face_sum (k := k) p q eval
  have dApply (X : CosimplicialObject (ModuleCat.{u} k)) (n : ℕ) (z : X.obj ⦋n⦌) :
      (objD X n).hom z =
        ∑ i : Fin (n + 2), (-1 : k) ^ i.val • (X.map (SimplexCategory.δ i)).hom z := by
    rw [objD, ModuleCat.hom_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change (((-1 : ℤ) ^ i.val) • (X.map (SimplexCategory.δ i)).hom) z = _
    rw [LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one]
  let z : (F ⊗ G).obj ⦋p + q⦌ :=
    (F.map (frontInclusion p q)).hom x ⊗ₜ[k] (G.map (backInclusion p q)).hom y
  change (objD (F ⊗ G) (p + q)).hom z =
    (F.map (nextFrontInclusion p q)).hom ((objD F p).hom x) ⊗ₜ[k]
        (G.map (nextBackInclusion p q)).hom y +
      ((-1 : ℤ) ^ p) • ((F.map (frontInclusion p (q + 1))).hom x ⊗ₜ[k]
        (G.map (backInclusion p (q + 1))).hom ((objD G q).hom y))
  have hsign (w : F.obj ⦋p + q + 1⦌ ⊗[k] G.obj ⦋p + q + 1⦌) :
      ((-1 : ℤ) ^ p) • w = ((-1 : k) ^ p) • w := by
    rcases Nat.even_or_odd p with hp | hp
    · simp only [hp.neg_one_pow, one_smul]
    · simp only [hp.neg_one_pow, neg_smul, one_smul]
  rw [hsign]
  refine (dApply (F ⊗ G) (p + q) z).trans ?_
  have hFace (i : Fin (p + q + 2)) :
      ((F ⊗ G).map (SimplexCategory.δ i)).hom z =
        (F.map (SimplexCategory.δ i)).hom ((F.map (frontInclusion p q)).hom x) ⊗ₜ[k]
          (G.map (SimplexCategory.δ i)).hom ((G.map (backInclusion p q)).hom y) := by
    exact ModuleCat.MonoidalCategory.tensorHom_tmul _ _ _ _
  simp only [hFace]
  simp only [dApply,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, map_sum, map_smul]
  simp only [eval, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at hSum
  refine Eq.trans ?_ (hSum.trans ?_)
  · exact Finset.sum_congr rfl fun i _ => rfl
  · congr 1

private noncomputable def alexanderWhitneyCochainMap {k : Type u} [Field k]
    (F G : CosimplicialObject (ModuleCat.{u} k)) :
    tensorObj (obj F) (obj G) ⟶ obj (F ⊗ G) where
  f := alexanderWhitneyCochainDegree F G
  comm' n m h := by
    change n + 1 = m at h
    subst m
    exact alexanderWhitneyCochainDegree_comm F G n

#print axioms alexanderWhitneyCochainMap

variable {k : Type u} [Field k]

section ModelAlexanderWhitney

open AlgebraicTopology.Simplicial

/-- The boundary of one simplex of the simplex models. -/
private theorem simplexModelBoundary_single {S : Type} [PartialOrder S] (n : ℕ)
    (x : Fin (n + 1 + 1) →o S) (a : k) :
    simplexModelBoundary n (Finsupp.single x a) =
      ∑ i : Fin (n + 2), (-1 : k) ^ i.val • Finsupp.single (simplexModelFace i x) a := by
  simp only [simplexModelBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Two monotone maps into a subsingleton agree. -/
private theorem orderHom_eq_of_subsingleton {X Y : Type} [Preorder X] [Preorder Y]
    [Subsingleton Y] (f g : X →o Y) : f = g :=
  OrderHom.ext _ _ (funext fun _ => Subsingleton.elim _ _)

/-- The sum over the bidegrees of total degree `n` of the generators given by two
families of simplices. -/
private def generatorSum {P Q : Type} [PartialOrder P] [PartialOrder Q] {n : ℕ}
    (s : ∀ a b : ℕ, a + b = n → (Fin (a + 1) →o P))
    (t : ∀ a b : ℕ, a + b = n → (Fin (b + 1) →o Q)) :
    (tensorObj (simplexModelComplex k P) (simplexModelComplex k Q)).X n :=
  ∑ x ∈ (Finset.antidiagonal n).attach,
    simplexModelTensorGenerator (Finset.mem_antidiagonal.mp x.2)
      (s x.1.1 x.1.2 (Finset.mem_antidiagonal.mp x.2))
      (t x.1.1 x.1.2 (Finset.mem_antidiagonal.mp x.2))

private theorem tensorMap_generatorSum {P Q P' Q' : Type} [PartialOrder P] [PartialOrder Q]
    [PartialOrder P'] [PartialOrder Q'] {n : ℕ} (f : P →o P') (g : Q →o Q')
    (s : ∀ a b : ℕ, a + b = n → (Fin (a + 1) →o P))
    (t : ∀ a b : ℕ, a + b = n → (Fin (b + 1) →o Q)) :
    ((simplexModelTensorMap (k := k) f g).f n).hom (generatorSum s t) =
      generatorSum (fun a b h => f.comp (s a b h)) (fun a b h => g.comp (t a b h)) := by
  simp only [generatorSum, map_sum, simplexModelTensorMap_generator]

private theorem generatorSum_zero {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (s : ∀ a b : ℕ, a + b = 0 → (Fin (a + 1) →o P))
    (t : ∀ a b : ℕ, a + b = 0 → (Fin (b + 1) →o Q)) :
    generatorSum (k := k) s t =
      simplexModelTensorGenerator (rfl : 0 + 0 = 0) (s 0 0 rfl) (t 0 0 rfl) := by
  rw [generatorSum, Finset.sum_eq_single ⟨(0, 0), Finset.mem_antidiagonal.mpr rfl⟩]
  · rintro ⟨⟨a, b⟩, hx⟩ _ hne
    exfalso
    apply hne
    have hab : a + b = 0 := Finset.mem_antidiagonal.mp hx
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
    rfl
  · intro hn
    exact absurd (Finset.mem_attach _ _) hn

private theorem mProj_generator {p q a b n : ℕ} (h : a + b = n) (s : Fin (a + 1) →o Fin (p + 1))
    (t : Fin (b + 1) →o Fin (q + 1)) :
    mProj (k := k) p q a b n (simplexModelTensorGenerator h s t) =
      Finsupp.single s 1 ⊗ₜ[k] Finsupp.single t 1 :=
  congrArg (fun φ => ModuleCat.Hom.hom φ (Finsupp.single s (1 : k) ⊗ₜ[k] Finsupp.single t (1 : k)))
    (ι_tensorProj (simplexModelComplex k (Fin (p + 1))) (simplexModelComplex k (Fin (q + 1))) h)

private theorem mProj_generator_of_ne {p q a b a' b' n : ℕ} (h : a' + b' = n)
    (hne : ¬(a' = a ∧ b' = b)) (s : Fin (a' + 1) →o Fin (p + 1))
    (t : Fin (b' + 1) →o Fin (q + 1)) :
    mProj (k := k) p q a b n (simplexModelTensorGenerator h s t) = 0 :=
  congrArg (fun φ => ModuleCat.Hom.hom φ (Finsupp.single s (1 : k) ⊗ₜ[k] Finsupp.single t (1 : k)))
    (ι_tensorProj_of_ne (simplexModelComplex k (Fin (p + 1)))
      (simplexModelComplex k (Fin (q + 1))) h hne)

private theorem mProj_generatorSum {p q a b n : ℕ} (h : a + b = n)
    (s : ∀ a b : ℕ, a + b = n → (Fin (a + 1) →o Fin (p + 1)))
    (t : ∀ a b : ℕ, a + b = n → (Fin (b + 1) →o Fin (q + 1))) :
    mProj (k := k) p q a b n (generatorSum s t) =
      Finsupp.single (s a b h) 1 ⊗ₜ[k] Finsupp.single (t a b h) 1 := by
  rw [generatorSum, map_sum, Finset.sum_eq_single ⟨(a, b), Finset.mem_antidiagonal.mpr h⟩]
  · exact mProj_generator _ _ _
  · rintro ⟨⟨a', b'⟩, hx⟩ _ hne
    refine mProj_generator_of_ne _ ?_ _ _
    rintro ⟨rfl, rfl⟩
    exact hne rfl
  · intro hn
    exact absurd (Finset.mem_attach _ _) hn

/-- Total tensor model chains are determined by their bidegree components. -/
private theorem modelTensor_ext {p q n : ℕ}
    {z z' : (tensorObj (simplexModelComplex k (Fin (p + 1)))
      (simplexModelComplex k (Fin (q + 1)))).X n}
    (h : ∀ a b, a + b = n → mProj (k := k) p q a b n z = mProj p q a b n z') : z = z' := by
  have ht := tensorProj_total (simplexModelComplex k (Fin (p + 1)))
    (simplexModelComplex k (Fin (q + 1))) n
  have hz := congrArg (fun φ => ModuleCat.Hom.hom φ z) ht
  have hz' := congrArg (fun φ => ModuleCat.Hom.hom φ z') ht
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] at hz hz'
  rw [← hz, ← hz']
  refine Finset.sum_congr rfl fun x _ => ?_
  exact congrArg (fun w => (ιTensorObj (simplexModelComplex k (Fin (p + 1)))
    (simplexModelComplex k (Fin (q + 1))) x.1.1 x.1.2 n (Finset.mem_antidiagonal.mp x.2)).hom w)
    (h _ _ (Finset.mem_antidiagonal.mp x.2))

/-- The front face in the Alexander–Whitney decomposition of total degree `n`. -/
private def awFront {a b n : ℕ} (h : a + b = n) : Fin (a + 1) →o Fin (n + 1) :=
  (frontSimplexMap a b ≫ eqToHom (congrArg SimplexCategory.mk h)).toOrderHom

/-- The back face in the Alexander–Whitney decomposition of total degree `n`. -/
private def awBack {a b n : ℕ} (h : a + b = n) : Fin (b + 1) →o Fin (n + 1) :=
  (backSimplexMap a b ≫ eqToHom (congrArg SimplexCategory.mk h)).toOrderHom

private theorem awFront_val {a b n : ℕ} (h : a + b = n) (i : Fin (a + 1)) :
    ((awFront h) i).val = i.val := by
  subst h
  rfl

private theorem awBack_val {a b n : ℕ} (h : a + b = n) (i : Fin (b + 1)) :
    ((awBack h) i).val = a + i.val := by
  subst h
  rfl

private theorem awFront_eq {a b n : ℕ} (h : a + b = n) (f : Fin (a + 1) →o Fin (n + 1))
    (hf : ∀ i, (f i).val = i.val) : awFront h = f :=
  OrderHom.ext _ _ (funext fun i => Fin.ext ((awFront_val h i).trans (hf i).symm))

private theorem awBack_eq {a b n : ℕ} (h : a + b = n) (f : Fin (b + 1) →o Fin (n + 1))
    (hf : ∀ i, (f i).val = a + i.val) : awBack h = f :=
  OrderHom.ext _ _ (funext fun i => Fin.ext ((awBack_val h i).trans (hf i).symm))

/-- The Alexander–Whitney chain on the diagonal of the standard simplex. -/
private def awModel (n : ℕ) :
    (tensorObj (simplexModelComplex k (Fin (n + 1))) (simplexModelComplex k (Fin (n + 1)))).X n :=
  generatorSum (fun _ _ h => awFront h) (fun _ _ h => awBack h)

/-- The boundary of the Alexander–Whitney chain is the alternating sum of its
images under the cofaces. -/
private theorem awModel_boundary (n : ℕ) :
    ((tensorObj (simplexModelComplex k (Fin (n + 1 + 1)))
        (simplexModelComplex k (Fin (n + 1 + 1)))).d (n + 1) n).hom (awModel (n + 1)) =
      ∑ i : Fin (n + 2), (-1 : k) ^ i.val •
        generatorSum (fun _ _ h => (SimplexCategory.δ i).toOrderHom.comp (awFront h))
          (fun _ _ h => (SimplexCategory.δ i).toOrderHom.comp (awBack h)) := by
  apply modelTensor_ext
  intro p q hpq
  subst hpq
  have h1 : p + 1 + q = p + q + 1 := by omega
  have h2 : p + (q + 1) = p + q + 1 := by omega
  have h0 : p + q = p + q := rfl
  rw [chainTensor_d_proj_apply (p + q + 1) (p + q + 1) h0, awModel, mProj_generatorSum h1,
    mProj_generatorSum h2, map_sum]
  simp only [map_smul, mProj_generatorSum h0]
  rw [awFront_eq h1 (nextFrontInclusion p q).toOrderHom (fun _ => rfl),
    awBack_eq h1 (nextBackInclusion p q).toOrderHom (fun _ => rfl),
    awFront_eq h2 (frontInclusion p (q + 1)).toOrderHom (fun _ => rfl),
    awBack_eq h2 (backInclusion p (q + 1)).toOrderHom (fun _ => rfl),
    awFront_eq h0 (frontInclusion p q).toOrderHom (fun _ => rfl),
    awBack_eq h0 (backInclusion p q).toOrderHom (fun _ => rfl)]
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, simplexModelBoundary_single,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]
  have hS := alexanderWhitney_face_sum (k := k)
    (M := simplexModelChains k (Fin (p + q + 1 + 1)) p ⊗[k]
      simplexModelChains k (Fin (p + q + 1 + 1)) q) p q
    (fun f g => (Finsupp.single f.toOrderHom (1 : k) : simplexModelChains k (Fin (p + q + 1 + 1)) p)
      ⊗ₜ[k] (Finsupp.single g.toOrderHom (1 : k) : simplexModelChains k (Fin (p + q + 1 + 1)) q))
  exact hS.symm

/-- The Alexander–Whitney map from the diagonal simplex models to the tensor
models. -/
private def awChain (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂] :
    simplexModelComplex k (S₁ × S₂) ⟶
      tensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂) where
  f n := ModuleCat.ofHom (simplexModelDiagonalToTensor (n := n) (m := n) (awModel n))
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro x a
    change ((tensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂)).d (j + 1) j).hom
        (simplexModelDiagonalToTensor (awModel (j + 1)) (Finsupp.single x a)) =
      simplexModelDiagonalToTensor (awModel j)
        (((simplexModelComplex k (S₁ × S₂)).d (j + 1) j).hom (Finsupp.single x a))
    have hb : ((simplexModelComplex k (S₁ × S₂)).d (j + 1) j).hom (Finsupp.single x a) =
        ∑ i : Fin (j + 2), (-1 : k) ^ i.val • Finsupp.single (simplexModelFace i x) a :=
      (DFunLike.congr_fun (simplexModelComplex_d (k := k) (S := S₁ × S₂) j) (Finsupp.single x a)).trans
        (simplexModelBoundary_single j x a)
    rw [hb]
    simp only [simplexModelDiagonalToTensor, simplexModelLinearize_single, map_sum, map_smul]
    have hd := congrArg (fun φ => ModuleCat.Hom.hom φ (awModel (k := k) (j + 1)))
      ((simplexModelTensorMap (k := k) (OrderHom.fst.comp x) (OrderHom.snd.comp x)).comm (j + 1) j)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hd
    rw [hd, awModel_boundary]
    simp only [map_sum, map_smul, tensorMap_generatorSum, awModel, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm]
    rfl

private theorem awChain_naturality {P Q P' Q' : Type} [PartialOrder P] [PartialOrder Q]
    [PartialOrder P'] [PartialOrder Q'] (f : P →o P') (g : Q →o Q') :
    simplexModelChainMap (OrderHom.prodMap f g) ≫ awChain (k := k) P' Q' =
      awChain P Q ≫ simplexModelTensorMap f g := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro x a
  change simplexModelDiagonalToTensor (awModel n)
      (simplexModelPushforward (OrderHom.prodMap f g) n (Finsupp.single x a)) =
    ((simplexModelTensorMap (k := k) f g).f n).hom
      (simplexModelDiagonalToTensor (awModel n) (Finsupp.single x a))
  simp only [simplexModelPushforward_single, simplexModelDiagonalToTensor,
    simplexModelLinearize_single, map_smul, awModel, tensorMap_generatorSum]
  rfl

private theorem awChain_diagonal (n : ℕ) :
    ((awChain (k := k) (Fin (n + 1)) (Fin (n + 1))).f n).hom
        (Finsupp.single (simplexModelDiagonalGenerator n) 1) = awModel n := by
  change simplexModelDiagonalToTensor (awModel n)
    (Finsupp.single (simplexModelDiagonalGenerator n) (1 : k)) = _
  rw [simplexModelDiagonalToTensor, simplexModelLinearize_single, one_smul, awModel,
    tensorMap_generatorSum]
  rfl

end ModelAlexanderWhitney

section Comparison

/-- The chosen natural chain maps from the tensor models to the diagonal models. -/
private def ezFamily : ∀ n, simplexModelTensorToDiagonalFamily k n n :=
  (simplexModelTensorToDiagonal_chainFamily (k := k)).choose

private theorem ezFamily_zero : ezFamily (k := k) 0 = simplexModelTensorToDiagonalVertices :=
  (simplexModelTensorToDiagonal_chainFamily (k := k)).choose_spec.1

/-- The shuffle map from the tensor models to the diagonal models, chosen by
acyclic models. -/
private def ezChain (S₁ S₂ : Type) [PartialOrder S₁] [PartialOrder S₂] :
    tensorObj (simplexModelComplex k S₁) (simplexModelComplex k S₂) ⟶
      simplexModelComplex k (S₁ × S₂) :=
  simplexModelTensorToDiagonal_chainMap ezFamily
    (simplexModelTensorToDiagonal_chainFamily (k := k)).choose_spec.2 S₁ S₂

private theorem ezChain_naturality {P Q P' Q' : Type} [PartialOrder P] [PartialOrder Q]
    [PartialOrder P'] [PartialOrder Q'] (f : P →o P') (g : Q →o Q') :
    simplexModelTensorMap f g ≫ ezChain (k := k) P' Q' =
      ezChain P Q ≫ simplexModelChainMap (OrderHom.prodMap f g) :=
  simplexModelTensorToDiagonal_chainMap_naturality _ _ f g

private theorem ezChain_zero_fin_one (v : Fin 1 →o Fin 1 × Fin 1) {a b : ℕ} (h : a + b = 0)
    (s : Fin (a + 1) →o Fin 1) (t : Fin (b + 1) →o Fin 1) :
    ((ezChain (k := k) (Fin 1) (Fin 1)).f 0).hom (simplexModelTensorGenerator h s t) =
      Finsupp.single v 1 := by
  change (simplexModelTensorToDiagonal (ezFamily (k := k) 0)).hom
    (simplexModelTensorGenerator h s t) = _
  simp only [simplexModelTensorToDiagonal_generator, ezFamily_zero,
    simplexModelTensorToDiagonalVertices, simplexModelPushforward_single]
  exact congrArg (fun w => Finsupp.single w (1 : k)) (orderHom_eq_of_subsingleton _ _)

private theorem diagonalOperator_natural {P Q P' Q' : Type} [PartialOrder P] [PartialOrder Q]
    [PartialOrder P'] [PartialOrder Q'] (f : P →o P') (g : Q →o Q') :
    simplexModelChainMap (OrderHom.prodMap f g) ≫ (awChain (k := k) P' Q' ≫ ezChain P' Q' - 𝟙 _) =
      (awChain P Q ≫ ezChain P Q - 𝟙 _) ≫ simplexModelChainMap (OrderHom.prodMap f g) := by
  rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
    ← Category.assoc, awChain_naturality, Category.assoc, ezChain_naturality, Category.assoc]

private theorem tensorOperator_natural {P Q P' Q' : Type} [PartialOrder P] [PartialOrder Q]
    [PartialOrder P'] [PartialOrder Q'] (f : P →o P') (g : Q →o Q') :
    simplexModelTensorMap f g ≫ (ezChain (k := k) P' Q' ≫ awChain P' Q' - 𝟙 _) =
      (ezChain P Q ≫ awChain P Q - 𝟙 _) ≫ simplexModelTensorMap f g := by
  rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
    ← Category.assoc, ezChain_naturality, Category.assoc, awChain_naturality, Category.assoc]

private theorem diagonalOperator_zero :
    ((awChain (k := k) (Fin 1) (Fin 1) ≫ ezChain (Fin 1) (Fin 1)) - 𝟙 _).f 0 = 0 := by
  rw [HomologicalComplex.sub_f_apply, HomologicalComplex.comp_f, HomologicalComplex.id_f,
    sub_eq_zero]
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro v a
  change ((ezChain (k := k) (Fin 1) (Fin 1)).f 0).hom
      (simplexModelDiagonalToTensor (awModel 0) (Finsupp.single v a)) = Finsupp.single v a
  rw [simplexModelDiagonalToTensor, simplexModelLinearize_single, map_smul, awModel,
    tensorMap_generatorSum, generatorSum_zero, ezChain_zero_fin_one v]
  exact Finsupp.smul_single_one v a

private theorem tensorOperator_zero :
    ((ezChain (k := k) (Fin 1) (Fin 1) ≫ awChain (Fin 1) (Fin 1)) - 𝟙 _).f 0 = 0 := by
  rw [HomologicalComplex.sub_f_apply, HomologicalComplex.comp_f, HomologicalComplex.id_f,
    sub_eq_zero]
  apply simplexModelTensorGenerator_hom_ext
  intro a b h s t
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
  change ((awChain (k := k) (Fin 1) (Fin 1)).f 0).hom
      (((ezChain (Fin 1) (Fin 1)).f 0).hom (simplexModelTensorGenerator h s t)) =
    simplexModelTensorGenerator h s t
  rw [ezChain_zero_fin_one (simplexModelDiagonalGenerator 0) h s t]
  change simplexModelDiagonalToTensor (awModel 0) (Finsupp.single _ (1 : k)) = _
  rw [simplexModelDiagonalToTensor, simplexModelLinearize_single, one_smul, awModel,
    tensorMap_generatorSum, generatorSum_zero]
  congr 1 <;> exact orderHom_eq_of_subsingleton _ _

private theorem chainHomotopy_zero_apply {C : ChainComplex (ModuleCat.{u} k) ℕ} {A : C ⟶ C}
    (h : Homotopy A 0) (z : C.X 0) :
    (A.f 0).hom z = (C.d (0 + 1) 0).hom ((h.hom 0 (0 + 1)).hom z) := by
  have hc := h.comm 0
  have hNext : ¬(ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by
    intro hr
    change (ComplexShape.down ℕ).next 0 + 1 = 0 at hr
    omega
  rw [dNext_eq_zero _ _ hNext, prevD_eq _ (show (ComplexShape.down ℕ).Rel (0 + 1) 0 from rfl),
    zero_add, HomologicalComplex.zero_f, add_zero] at hc
  rw [hc]
  rfl

private theorem chainHomotopy_succ_apply {C : ChainComplex (ModuleCat.{u} k) ℕ} {A : C ⟶ C}
    (h : Homotopy A 0) (m : ℕ) (z : C.X (m + 1)) :
    (A.f (m + 1)).hom z = (C.d (m + 1 + 1) (m + 1)).hom ((h.hom (m + 1) (m + 1 + 1)).hom z) +
      (h.hom m (m + 1)).hom ((C.d (m + 1) m).hom z) := by
  have hc := h.comm (m + 1)
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (m + 1 + 1) (m + 1) from rfl),
    HomologicalComplex.zero_f, add_zero] at hc
  rw [hc, ModuleCat.hom_add, LinearMap.add_apply]
  exact add_comm _ _

private def cochainPredecessorHom {C D : CochainComplex (ModuleCat.{u} k) ℕ}
    (s : ∀ n, C.X (n + 1) ⟶ D.X n) (i j : ℕ) : C.X i ⟶ D.X j :=
  if h : j + 1 = i then h ▸ s j else 0

private theorem cochainPredecessorHom_succ {C D : CochainComplex (ModuleCat.{u} k) ℕ}
    (s : ∀ n, C.X (n + 1) ⟶ D.X n) (j : ℕ) : cochainPredecessorHom s (j + 1) j = s j :=
  dite_eq_left (rfl : j + 1 = j + 1)

/-- A cochain homotopy from degree-lowering components and the two homotopy
equations. -/
private def cochainHomotopyOfPredecessor {C D : CochainComplex (ModuleCat.{u} k) ℕ}
    (f g : C ⟶ D) (s : ∀ n, C.X (n + 1) ⟶ D.X n)
    (hZero : f.f 0 = C.d 0 (0 + 1) ≫ s 0 + g.f 0)
    (hSucc : ∀ n, f.f (n + 1) =
      C.d (n + 1) (n + 1 + 1) ≫ s (n + 1) + s n ≫ D.d n (n + 1) + g.f (n + 1)) :
    Homotopy f g where
  hom := cochainPredecessorHom s
  zero _ _ h := dite_eq_right h
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel i (i + 1) from rfl), cochainPredecessorHom_succ]
    cases i with
    | zero =>
      have hPrev : ¬(ComplexShape.up ℕ).Rel ((ComplexShape.up ℕ).prev 0) 0 := by
        intro hr
        change (ComplexShape.up ℕ).prev 0 + 1 = 0 at hr
        omega
      rw [prevD_eq_zero _ _ hPrev, add_zero]
      exact hZero
    | succ n =>
      rw [prevD_eq _ (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl), cochainPredecessorHom_succ]
      exact hSucc n

/-- The boundary of the diagonal models on the standard simplex pair. -/
private def diagonalModelBoundary (p q n : ℕ) :
    simplexModelChains k (Fin (p + 1) × Fin (q + 1)) (n + 1) →ₗ[k]
      simplexModelChains k (Fin (p + 1) × Fin (q + 1)) n :=
  ((simplexModelComplex k (Fin (p + 1) × Fin (q + 1))).d (n + 1) n).hom

/-- The Alexander–Whitney map on the standard simplex pair, as a linear map. -/
private def awLin (p q n : ℕ) :
    simplexModelChains k (Fin (p + 1) × Fin (q + 1)) n →ₗ[k]
      (tensorObj (simplexModelComplex k (Fin (p + 1))) (simplexModelComplex k (Fin (q + 1)))).X n :=
  ((awChain (k := k) (Fin (p + 1)) (Fin (q + 1))).f n).hom

/-- The shuffle map on the standard simplex pair, as a linear map. -/
private def ezLin (p q n : ℕ) :
    (tensorObj (simplexModelComplex k (Fin (p + 1))) (simplexModelComplex k (Fin (q + 1)))).X n →ₗ[k]
      simplexModelChains k (Fin (p + 1) × Fin (q + 1)) n :=
  ((ezChain (k := k) (Fin (p + 1)) (Fin (q + 1))).f n).hom

/-- A diagonal-model homotopy on the standard simplex pair, as a linear map. -/
private def diagonalHomotopyLin
    (H : ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q] (i j : ℕ),
      (simplexModelComplex k (P × Q)).X i ⟶ (simplexModelComplex k (P × Q)).X j) (p q m : ℕ) :
    simplexModelChains k (Fin (p + 1) × Fin (q + 1)) m →ₗ[k]
      simplexModelChains k (Fin (p + 1) × Fin (q + 1)) (m + 1) :=
  (H (Fin (p + 1)) (Fin (q + 1)) m (m + 1)).hom

private theorem awChain_push {P Q P' Q' : Type} [PartialOrder P] [PartialOrder Q]
    [PartialOrder P'] [PartialOrder Q'] (f : P →o P') (g : Q →o Q') (n : ℕ)
    (c : simplexModelChains k (P × Q) n) :
    ((awChain (k := k) P' Q').f n).hom (simplexModelPushforward (OrderHom.prodMap f g) n c) =
      ((simplexModelTensorMap (k := k) f g).f n).hom (((awChain P Q).f n).hom c) := by
  have h := congrArg (fun φ => ModuleCat.Hom.hom (HomologicalComplex.Hom.f φ n) c)
    (awChain_naturality (k := k) f g)
  exact h

private theorem ezChain_push {P Q P' Q' : Type} [PartialOrder P] [PartialOrder Q]
    [PartialOrder P'] [PartialOrder Q'] (f : P →o P') (g : Q →o Q') (n : ℕ)
    (z : (tensorObj (simplexModelComplex k P) (simplexModelComplex k Q)).X n) :
    ((ezChain (k := k) P' Q').f n).hom (((simplexModelTensorMap (k := k) f g).f n).hom z) =
      simplexModelPushforward (OrderHom.prodMap f g) n (((ezChain P Q).f n).hom z) := by
  have h := congrArg (fun φ => ModuleCat.Hom.hom (HomologicalComplex.Hom.f φ n) z)
    (ezChain_naturality (k := k) f g)
  exact h

private theorem awChain_diagonal' (n : ℕ) :
    awLin (k := k) n n n (Finsupp.single (simplexModelDiagonalGenerator n) 1) = awModel n :=
  awChain_diagonal n

private theorem awLin_comm (p q n : ℕ) (c : simplexModelChains k (Fin (p + 1) × Fin (q + 1)) (n + 1)) :
    ((tensorObj (simplexModelComplex k (Fin (p + 1)))
        (simplexModelComplex k (Fin (q + 1)))).d (n + 1) n).hom (awLin p q (n + 1) c) =
      awLin p q n (diagonalModelBoundary p q n c) := by
  have h := congrArg (fun φ => ModuleCat.Hom.hom φ c)
    ((awChain (k := k) (Fin (p + 1)) (Fin (q + 1))).comm (n + 1) n)
  exact h

private theorem ezLin_comm (p q n : ℕ)
    (z : (tensorObj (simplexModelComplex k (Fin (p + 1)))
      (simplexModelComplex k (Fin (q + 1)))).X (n + 1)) :
    diagonalModelBoundary p q n (ezLin p q (n + 1) z) =
      ezLin p q n (((tensorObj (simplexModelComplex k (Fin (p + 1)))
        (simplexModelComplex k (Fin (q + 1)))).d (n + 1) n).hom z) := by
  have h := congrArg (fun φ => ModuleCat.Hom.hom φ z)
    ((ezChain (k := k) (Fin (p + 1)) (Fin (q + 1))).comm (n + 1) n)
  exact h

variable (F G : CosimplicialObject (ModuleCat.{u} k))

/-- Maps into the total tensor cochains are determined by their bidegree components. -/
private theorem cochainTensor_ext_cProj {n : ℕ} {Y : Type u} [AddCommGroup Y] [Module k Y]
    {f g : Y →ₗ[k] (tensorObj (obj F) (obj G)).X n}
    (h : ∀ a b, a + b = n → (cProj F G a b n).comp f = (cProj F G a b n).comp g) :
    f = g := by
  have key : ModuleCat.ofHom (X := Y) (Y := (tensorObj (obj F) (obj G)).X n) f =
      ModuleCat.ofHom g := by
    apply tensorObj_ext_proj (obj F) (obj G)
    intro a b hab
    exact ModuleCat.hom_ext (h a b hab)
  exact congrArg ModuleCat.Hom.hom key

/-- The cochain differential of the diagonal, on the underlying tensor products. -/
private def diagD (n : ℕ) : F.obj ⦋n⦌ ⊗[k] G.obj ⦋n⦌ →ₗ[k] F.obj ⦋n + 1⦌ ⊗[k] G.obj ⦋n + 1⦌ :=
  ((obj (F ⊗ G)).d n (n + 1)).hom

private theorem diagEval_boundary' (p q n : ℕ)
    (c : simplexModelChains k (Fin (p + 1) × Fin (q + 1)) (n + 1)) :
    simplexModelDiagonalEval F G p q n (diagonalModelBoundary p q n c) =
      (simplexModelDiagonalEval F G p q (n + 1) c).comp (diagD F G n) :=
  diagEval_boundary F G p q n c

private theorem diagD_eq (n : ℕ) :
    diagD F G n = simplexModelDiagonalEval F G (n + 1) (n + 1) n
      (diagonalModelBoundary (n + 1) (n + 1) n
        (Finsupp.single (simplexModelDiagonalGenerator (n + 1)) 1)) := by
  rw [diagEval_boundary', diagEval_diagonal, LinearMap.id_comp]

private theorem cProj_eq_eval {a b n : ℕ} (h : a + b = n) :
    cProj F G a b n = (tensorEvalT F G a b n).hom
      (simplexModelTensorGenerator h OrderHom.id OrderHom.id) := by
  rw [tensorEvalT_generator, evMap_id, LinearMap.id_comp]

private theorem cProj_comp_d {a b n : ℕ} (h : a + b = n + 1) :
    (cProj F G a b (n + 1)).comp ((tensorObj (obj F) (obj G)).d n (n + 1)).hom =
      (tensorEvalT F G a b n).hom (((tensorObj (simplexModelComplex k (Fin (a + 1)))
        (simplexModelComplex k (Fin (b + 1)))).d (n + 1) n).hom
          (simplexModelTensorGenerator h OrderHom.id OrderHom.id)) := by
  rw [tensorEvalT_boundary, ← cProj_eq_eval]

/-- The evaluated Alexander–Whitney map. -/
private def awEval (n : ℕ) : (tensorObj (obj F) (obj G)).X n →ₗ[k] F.obj ⦋n⦌ ⊗[k] G.obj ⦋n⦌ :=
  (tensorEvalT F G n n n).hom (awModel n)

private theorem diagEval_comp_awEval {p q n : ℕ}
    (c : simplexModelChains k (Fin (p + 1) × Fin (q + 1)) n) :
    (simplexModelDiagonalEval F G p q n c).comp (awEval F G n) =
      (tensorEvalT F G p q n).hom (awLin p q n c) := by
  have h := diagEval_comp_eval F G (Y := ((tensorObj (obj F) (obj G)).X n : Type u))
    (fun p q => ((tensorObj (simplexModelComplex k (Fin (p + 1)))
      (simplexModelComplex k (Fin (q + 1)))).X n : Type u))
    (fun s t => ((simplexModelTensorMap (k := k) s t).f n).hom)
    (fun p q => (tensorEvalT F G p q n).hom)
    (fun s t w => tensorEvalT_push F G s t w)
    (fun p q => awLin p q n)
    (fun s t c => awChain_push s t n c) p q c
  rw [awEval, ← awChain_diagonal']
  exact h

/-- The evaluated shuffle map, assembled from the tensor-to-diagonal models. -/
private def ezEval (n : ℕ) : F.obj ⦋n⦌ ⊗[k] G.obj ⦋n⦌ →ₗ[k] (tensorObj (obj F) (obj G)).X n :=
  tensorLiftL F G n fun a b h => simplexModelDiagonalEval F G a b n
    (ezLin a b n (simplexModelTensorGenerator h OrderHom.id OrderHom.id))

private theorem tensorEval_comp_ezEval {p q n : ℕ}
    (z : (tensorObj (simplexModelComplex k (Fin (p + 1)))
      (simplexModelComplex k (Fin (q + 1)))).X n) :
    ((tensorEvalT F G p q n).hom z).comp (ezEval F G n) =
      simplexModelDiagonalEval F G p q n (ezLin p q n z) :=
  tensorEvalT_comp_lift F G (fun p q => simplexModelChains k (Fin (p + 1) × Fin (q + 1)) n)
    (fun s t => simplexModelPushforward (OrderHom.prodMap s t) n)
    (fun p q => simplexModelDiagonalEval F G p q n)
    (fun s t w => diagEval_push F G s t w)
    (fun p q => ezLin p q n)
    (fun s t z => ezChain_push s t n z) p q z

private theorem awEval_comp_ezEval (n : ℕ) :
    (awEval F G n).comp (ezEval F G n) =
      simplexModelDiagonalEval F G n n n (ezLin n n n (awModel n)) :=
  tensorEval_comp_ezEval F G (awModel n)

private theorem cProj_comp_ezEval {a b n : ℕ} (h : a + b = n) :
    (cProj F G a b n).comp (ezEval F G n) = simplexModelDiagonalEval F G a b n
      (ezLin a b n (simplexModelTensorGenerator h OrderHom.id OrderHom.id)) :=
  cProj_tensorLiftL F G n _ h

private theorem awEval_comm (n : ℕ) :
    (diagD F G n).comp (awEval F G n) =
      (awEval F G (n + 1)).comp ((tensorObj (obj F) (obj G)).d n (n + 1)).hom := by
  rw [diagD_eq, diagEval_comp_awEval, ← awLin_comm, awChain_diagonal', tensorEvalT_boundary]
  rfl

private theorem ezEval_comm (n : ℕ) :
    ((tensorObj (obj F) (obj G)).d n (n + 1)).hom.comp (ezEval F G n) =
      (ezEval F G (n + 1)).comp (diagD F G n) := by
  apply cochainTensor_ext_cProj F G
  intro a b h
  rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, cProj_comp_d F G h, tensorEval_comp_ezEval,
    cProj_comp_ezEval F G h, ← diagEval_boundary', ezLin_comm]

/-- The evaluated Alexander–Whitney cochain map. -/
private def awCochain : tensorObj (obj F) (obj G) ⟶ obj (F ⊗ G) where
  f n := ModuleCat.ofHom (awEval F G n)
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    apply ModuleCat.hom_ext
    exact awEval_comm F G i

/-- The evaluated shuffle cochain map. -/
private def ezCochain : obj (F ⊗ G) ⟶ tensorObj (obj F) (obj G) where
  f n := ModuleCat.ofHom (ezEval F G n)
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    apply ModuleCat.hom_ext
    exact ezEval_comm F G i

private theorem awCochain_ι (a b : ℕ) :
    ιTensorObj (obj F) (obj G) a b (a + b) rfl ≫ (awCochain F G).f (a + b) =
      F.map (frontSimplexMap a b) ⊗ₘ G.map (backSimplexMap a b) := by
  apply ModuleCat.hom_ext
  change (awEval F G (a + b)).comp (cInc F G (rfl : a + b = a + b)) =
    TensorProduct.map (F.map (frontSimplexMap a b)).hom (G.map (backSimplexMap a b)).hom
  rw [awEval, tensorEvalT_comp_ι, awModel, mProj_generatorSum (rfl : a + b = a + b),
    awFront_eq (rfl : a + b = a + b) (frontSimplexMap a b).toOrderHom (fun _ => rfl),
    awBack_eq (rfl : a + b = a + b) (backSimplexMap a b).toOrderHom (fun _ => rfl)]
  exact simplexModelTensorEval_frontBack F G a b

/-- The evaluation of a tensor-model homotopy, assembled over the bidegrees. -/
private def tensorHomotopyEval
    (H : ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q] (i j : ℕ),
      (tensorObj (simplexModelComplex k P) (simplexModelComplex k Q)).X i ⟶
        (tensorObj (simplexModelComplex k P) (simplexModelComplex k Q)).X j) (n : ℕ) :
    (tensorObj (obj F) (obj G)).X (n + 1) →ₗ[k] (tensorObj (obj F) (obj G)).X n :=
  tensorLiftL F G n fun a b h => (tensorEvalT F G a b (n + 1)).hom
    ((H (Fin (a + 1)) (Fin (b + 1)) n (n + 1)).hom
      (simplexModelTensorGenerator h OrderHom.id OrderHom.id))

private theorem tensorHomotopyEval_comp
    (H : ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q] (i j : ℕ),
      (tensorObj (simplexModelComplex k P) (simplexModelComplex k Q)).X i ⟶
        (tensorObj (simplexModelComplex k P) (simplexModelComplex k Q)).X j)
    (hH : ∀ (P Q P' Q' : Type) [PartialOrder P] [PartialOrder Q]
        [PartialOrder P'] [PartialOrder Q'] (f : P →o P') (g : Q →o Q') (i j : ℕ),
      (simplexModelTensorMap (k := k) f g).f i ≫ H P' Q' i j =
        H P Q i j ≫ (simplexModelTensorMap (k := k) f g).f j)
    (m : ℕ) {a b : ℕ}
    (z : (tensorObj (simplexModelComplex k (Fin (a + 1)))
      (simplexModelComplex k (Fin (b + 1)))).X m) :
    ((tensorEvalT F G a b m).hom z).comp (tensorHomotopyEval F G H m) =
      (tensorEvalT F G a b (m + 1)).hom ((H (Fin (a + 1)) (Fin (b + 1)) m (m + 1)).hom z) :=
  tensorEvalT_comp_lift F G
    (fun p q => ((tensorObj (simplexModelComplex k (Fin (p + 1)))
      (simplexModelComplex k (Fin (q + 1)))).X (m + 1) : Type u))
    (fun s t => ((simplexModelTensorMap (k := k) s t).f (m + 1)).hom)
    (fun p q => (tensorEvalT F G p q (m + 1)).hom)
    (fun s t w => tensorEvalT_push F G s t w)
    (fun p q => (H (Fin (p + 1)) (Fin (q + 1)) m (m + 1)).hom)
    (fun s t z => by
      have h := congrArg (fun φ => ModuleCat.Hom.hom φ z) (hH _ _ _ _ s t m (m + 1))
      exact h) a b z

/-- The evaluation of a diagonal-model homotopy on the diagonal generator. -/
private def diagonalHomotopyEval
    (H : ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q] (i j : ℕ),
      (simplexModelComplex k (P × Q)).X i ⟶ (simplexModelComplex k (P × Q)).X j) (n : ℕ) :
    F.obj ⦋n + 1⦌ ⊗[k] G.obj ⦋n + 1⦌ →ₗ[k] F.obj ⦋n⦌ ⊗[k] G.obj ⦋n⦌ :=
  simplexModelDiagonalEval F G n n (n + 1)
    (diagonalHomotopyLin H n n n (Finsupp.single (simplexModelDiagonalGenerator n) 1))

private theorem diagEval_comp_diagonalHomotopyEval
    (H : ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q] (i j : ℕ),
      (simplexModelComplex k (P × Q)).X i ⟶ (simplexModelComplex k (P × Q)).X j)
    (hH : ∀ (P Q P' Q' : Type) [PartialOrder P] [PartialOrder Q]
        [PartialOrder P'] [PartialOrder Q'] (f : P →o P') (g : Q →o Q') (i j : ℕ),
      (simplexModelChainMap (OrderHom.prodMap f g)).f i ≫ H P' Q' i j =
        H P Q i j ≫ (simplexModelChainMap (OrderHom.prodMap f g)).f j)
    (m : ℕ) {p q : ℕ} (c : simplexModelChains k (Fin (p + 1) × Fin (q + 1)) m) :
    (simplexModelDiagonalEval F G p q m c).comp (diagonalHomotopyEval F G H m) =
      simplexModelDiagonalEval F G p q (m + 1) (diagonalHomotopyLin H p q m c) :=
  diagEval_comp_eval F G (fun p q => simplexModelChains k (Fin (p + 1) × Fin (q + 1)) (m + 1))
    (fun s t => simplexModelPushforward (OrderHom.prodMap s t) (m + 1))
    (fun p q => simplexModelDiagonalEval F G p q (m + 1))
    (fun s t w => diagEval_push F G s t w)
    (fun p q => diagonalHomotopyLin H p q m)
    (fun s t c => by
      have h := congrArg (fun φ => ModuleCat.Hom.hom φ c) (hH _ _ _ _ s t m (m + 1))
      exact h) p q c

private def tensorSide_homotopy
    (h : ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q],
      Homotopy (ezChain (k := k) P Q ≫ awChain P Q - 𝟙 _) 0)
    (hH : ∀ (P Q P' Q' : Type) [PartialOrder P] [PartialOrder Q]
        [PartialOrder P'] [PartialOrder Q'] (f : P →o P') (g : Q →o Q') (i j : ℕ),
      (simplexModelTensorMap (k := k) f g).f i ≫ (h P' Q').hom i j =
        (h P Q).hom i j ≫ (simplexModelTensorMap (k := k) f g).f j) :
    Homotopy (awCochain F G ≫ ezCochain F G) (𝟙 _) :=
  cochainHomotopyOfPredecessor _ _
    (fun n => ModuleCat.ofHom (tensorHomotopyEval F G (fun P Q _ _ => (h P Q).hom) n))
    (by
      apply ModuleCat.hom_ext
      change (ezEval F G 0).comp (awEval F G 0) =
        (tensorHomotopyEval F G (fun P Q _ _ => (h P Q).hom) 0).comp
          ((tensorObj (obj F) (obj G)).d 0 (0 + 1)).hom + LinearMap.id
      apply cochainTensor_ext_cProj F G
      intro a b hab
      rw [LinearMap.comp_add, LinearMap.comp_id, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
        cProj_comp_ezEval F G hab, diagEval_comp_awEval, tensorHomotopyEval,
        cProj_tensorLiftL F G 0 _ hab, ← tensorEvalT_boundary, cProj_eq_eval F G hab, ← map_add]
      congr 1
      have hz := chainHomotopy_zero_apply (h (Fin (a + 1)) (Fin (b + 1)))
        (simplexModelTensorGenerator hab OrderHom.id OrderHom.id)
      simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.comp_f,
        HomologicalComplex.id_f, ModuleCat.hom_sub, ModuleCat.hom_comp, ModuleCat.hom_id,
        LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at hz
      exact eq_add_of_sub_eq hz)
    (fun m => by
      apply ModuleCat.hom_ext
      change (ezEval F G (m + 1)).comp (awEval F G (m + 1)) =
        (tensorHomotopyEval F G (fun P Q _ _ => (h P Q).hom) (m + 1)).comp
            ((tensorObj (obj F) (obj G)).d (m + 1) (m + 1 + 1)).hom +
          ((tensorObj (obj F) (obj G)).d m (m + 1)).hom.comp
            (tensorHomotopyEval F G (fun P Q _ _ => (h P Q).hom) m) + LinearMap.id
      apply cochainTensor_ext_cProj F G
      intro a b hab
      rw [LinearMap.comp_add, LinearMap.comp_add, LinearMap.comp_id]
      simp only [← LinearMap.comp_assoc]
      rw [cProj_comp_ezEval F G hab, diagEval_comp_awEval, cProj_comp_d F G hab,
        tensorHomotopyEval_comp F G (fun P Q _ _ => (h P Q).hom)
          (fun P Q P' Q' _ _ _ _ f g i j => hH P Q P' Q' f g i j),
        tensorHomotopyEval, cProj_tensorLiftL F G (m + 1) _ hab, ← tensorEvalT_boundary,
        cProj_eq_eval F G hab, ← map_add, ← map_add]
      congr 1
      have hz := chainHomotopy_succ_apply (h (Fin (a + 1)) (Fin (b + 1))) m
        (simplexModelTensorGenerator hab OrderHom.id OrderHom.id)
      simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.comp_f,
        HomologicalComplex.id_f, ModuleCat.hom_sub, ModuleCat.hom_comp, ModuleCat.hom_id,
        LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at hz
      exact eq_add_of_sub_eq hz)

private def diagonalSide_homotopy
    (h : ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q],
      Homotopy (awChain (k := k) P Q ≫ ezChain P Q - 𝟙 _) 0)
    (hH : ∀ (P Q P' Q' : Type) [PartialOrder P] [PartialOrder Q]
        [PartialOrder P'] [PartialOrder Q'] (f : P →o P') (g : Q →o Q') (i j : ℕ),
      (simplexModelChainMap (OrderHom.prodMap f g)).f i ≫ (h P' Q').hom i j =
        (h P Q).hom i j ≫ (simplexModelChainMap (OrderHom.prodMap f g)).f j) :
    Homotopy (ezCochain F G ≫ awCochain F G) (𝟙 _) :=
  cochainHomotopyOfPredecessor _ _
    (fun n => ModuleCat.ofHom (diagonalHomotopyEval F G (fun P Q _ _ => (h P Q).hom) n))
    (by
      apply ModuleCat.hom_ext
      change (awEval F G 0).comp (ezEval F G 0) =
        (diagonalHomotopyEval F G (fun P Q _ _ => (h P Q).hom) 0).comp (diagD F G 0) +
          LinearMap.id
      rw [awEval_comp_ezEval, ← awChain_diagonal', diagonalHomotopyEval,
        ← diagEval_boundary', ← diagEval_diagonal F G 0, ← map_add]
      congr 1
      have hz := chainHomotopy_zero_apply (h (Fin (0 + 1)) (Fin (0 + 1)))
        (Finsupp.single (simplexModelDiagonalGenerator 0) 1)
      simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.comp_f,
        HomologicalComplex.id_f, ModuleCat.hom_sub, ModuleCat.hom_comp, ModuleCat.hom_id,
        LinearMap.id_apply] at hz
      exact eq_add_of_sub_eq hz)
    (fun m => by
      apply ModuleCat.hom_ext
      change (awEval F G (m + 1)).comp (ezEval F G (m + 1)) =
        (diagonalHomotopyEval F G (fun P Q _ _ => (h P Q).hom) (m + 1)).comp
            (diagD F G (m + 1)) +
          (diagD F G m).comp (diagonalHomotopyEval F G (fun P Q _ _ => (h P Q).hom) m) +
            LinearMap.id
      rw [diagD_eq F G m, diagEval_comp_diagonalHomotopyEval F G (fun P Q _ _ => (h P Q).hom)
          (fun P Q P' Q' _ _ _ _ f g i j => hH P Q P' Q' f g i j),
        awEval_comp_ezEval, ← awChain_diagonal', diagonalHomotopyEval,
        ← diagEval_boundary', ← diagEval_diagonal F G (m + 1), ← map_add, ← map_add]
      congr 1
      have hz := chainHomotopy_succ_apply (h (Fin (m + 1 + 1)) (Fin (m + 1 + 1))) m
        (Finsupp.single (simplexModelDiagonalGenerator (m + 1)) 1)
      simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.comp_f,
        HomologicalComplex.id_f, ModuleCat.hom_sub, ModuleCat.hom_comp, ModuleCat.hom_id,
        LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at hz
      exact eq_add_of_sub_eq hz)

/-- The Alexander–Whitney cochain map is a homotopy equivalence, given natural
null homotopies on the diagonal and tensor simplex models. -/
private theorem cosimplicialComparison (hDiagonal : DiagonalNullHomotopies k)
    (hTensor : TensorNullHomotopies k) :
    ∃ e : HomotopyEquiv (tensorObj (obj F) (obj G)) (obj (F ⊗ G)),
      ∀ a b : ℕ, ιTensorObj (obj F) (obj G) a b (a + b) rfl ≫ e.hom.f (a + b) =
        F.map (frontSimplexMap a b) ⊗ₘ G.map (backSimplexMap a b) := by
  obtain ⟨hD, hDnat⟩ := hDiagonal (fun P Q _ _ => awChain P Q ≫ ezChain P Q - 𝟙 _)
    (fun P Q P' Q' _ _ _ _ f g => diagonalOperator_natural f g) diagonalOperator_zero
  obtain ⟨hT, hTnat⟩ := hTensor (fun P Q _ _ => ezChain P Q ≫ awChain P Q - 𝟙 _)
    (fun P Q P' Q' _ _ _ _ f g => tensorOperator_natural f g) tensorOperator_zero
  exact ⟨⟨awCochain F G, ezCochain F G, tensorSide_homotopy F G hT hTnat,
    diagonalSide_homotopy F G hD hDnat⟩, awCochain_ι F G⟩

end Comparison

#print axioms awChain
#print axioms cosimplicialComparison

end HodgeLean.Foundations.Library.Cosimplicial
