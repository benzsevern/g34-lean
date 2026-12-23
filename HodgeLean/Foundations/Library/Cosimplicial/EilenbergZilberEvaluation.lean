module

public import HodgeLean.Foundations.Library.Cosimplicial.EilenbergZilberDefs
import all HodgeLean.Foundations.Library.Cosimplicial.EilenbergZilberModels
import all HodgeLean.Foundations.Library.Cosimplicial.EilenbergZilberModelEquations

/-! Bidegree projections of total tensor complexes and the evaluation of
simplex-model chains on the cochains of two cosimplicial modules. -/

noncomputable section

open AlgebraicTopology.AlternatingCofaceMapComplex (obj objD)
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory Simplicial TensorProduct

namespace HodgeLean.Foundations.Library.Cosimplicial

universe u

variable {k : Type u} [Field k]

section Projection

variable {c : ComplexShape ℕ} [c.TensorSigns]

/-- The projection of a total tensor complex onto one bidegree. -/
private def tensorProj (K L : HomologicalComplex (ModuleCat.{u} k) c) [HasTensor K L]
    (a b n : ℕ) : (tensorObj K L).X n ⟶ K.X a ⊗ L.X b :=
  mapBifunctorDesc (F := MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (c := c)
    fun a' b' _ => if h : a' = a ∧ b' = b then eqToHom (by obtain ⟨rfl, rfl⟩ := h; rfl) else 0

private theorem ι_tensorProj (K L : HomologicalComplex (ModuleCat.{u} k) c) [HasTensor K L]
    {a b n : ℕ} (h : a + b = n) :
    ιTensorObj K L a b n h ≫ tensorProj K L a b n = 𝟙 _ :=
  (ι_mapBifunctorDesc _ a b h).trans (by rw [dif_pos ⟨rfl, rfl⟩, eqToHom_refl]; rfl)

private theorem ι_tensorProj_of_ne (K L : HomologicalComplex (ModuleCat.{u} k) c)
    [HasTensor K L] {a b a' b' n : ℕ} (h : a' + b' = n) (hne : ¬(a' = a ∧ b' = b)) :
    ιTensorObj K L a' b' n h ≫ tensorProj K L a b n = 0 :=
  (ι_mapBifunctorDesc _ a' b' h).trans (dif_neg hne)

private theorem ι_tensorProj_assoc (K L : HomologicalComplex (ModuleCat.{u} k) c)
    [HasTensor K L] {a b n : ℕ} (h : a + b = n) {Z : ModuleCat.{u} k} (g : K.X a ⊗ L.X b ⟶ Z) :
    ιTensorObj K L a b n h ≫ tensorProj K L a b n ≫ g = g := by
  rw [← Category.assoc, ι_tensorProj K L h, Category.id_comp]

private theorem ι_tensorProj_of_ne_assoc (K L : HomologicalComplex (ModuleCat.{u} k) c)
    [HasTensor K L] {a b a' b' n : ℕ} (h : a' + b' = n) (hne : ¬(a' = a ∧ b' = b))
    {Z : ModuleCat.{u} k} (g : K.X a ⊗ L.X b ⟶ Z) :
    ιTensorObj K L a' b' n h ≫ tensorProj K L a b n ≫ g = 0 := by
  rw [← Category.assoc, ι_tensorProj_of_ne K L h hne, zero_comp]

private theorem tensorProj_total (K L : HomologicalComplex (ModuleCat.{u} k) c) [HasTensor K L]
    (n : ℕ) :
    ∑ x ∈ (Finset.antidiagonal n).attach, tensorProj K L x.1.1 x.1.2 n ≫
      ιTensorObj K L x.1.1 x.1.2 n (Finset.mem_antidiagonal.mp x.2) = 𝟙 _ := by
  apply mapBifunctor.hom_ext
  intro a b h
  change a + b = n at h
  rw [Preadditive.comp_sum, Category.comp_id,
    Finset.sum_eq_single ⟨(a, b), Finset.mem_antidiagonal.mpr h⟩]
  · exact ι_tensorProj_assoc K L h _
  · rintro ⟨⟨a', b'⟩, hx⟩ _ hne
    refine ι_tensorProj_of_ne_assoc K L h ?_ _
    rintro ⟨rfl, rfl⟩
    exact hne rfl
  · intro hn
    exact absurd (Finset.mem_attach _ _) hn

private theorem tensorObj_ext_proj (K L : HomologicalComplex (ModuleCat.{u} k) c)
    [HasTensor K L] {n : ℕ} {Y : ModuleCat.{u} k} {f g : Y ⟶ (tensorObj K L).X n}
    (hfg : ∀ a b, a + b = n → f ≫ tensorProj K L a b n = g ≫ tensorProj K L a b n) :
    f = g := by
  have ht := tensorProj_total K L n
  calc f = f ≫ 𝟙 _ := (Category.comp_id f).symm
    _ = g ≫ 𝟙 _ := by
      rw [← ht, Preadditive.comp_sum, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Category.assoc, ← Category.assoc, hfg _ _ (Finset.mem_antidiagonal.mp x.2)]
    _ = g := Category.comp_id g

end Projection

section Differentials

/-- The total differential of two cochain complexes on one bidegree. -/
private theorem cochainTensor_ι_d (K L : CochainComplex (ModuleCat.{u} k) ℕ) [HasTensor K L]
    {a b n : ℕ} (h : a + b = n) :
    ιTensorObj K L a b n h ≫ (tensorObj K L).d n (n + 1) =
      (K.d a (a + 1) ▷ L.X b) ≫ ιTensorObj K L (a + 1) b (n + 1) (by omega) +
        ((-1 : ℤˣ) ^ a) • ((K.X a ◁ L.d b (b + 1)) ≫
          ιTensorObj K L a (b + 1) (n + 1) (by omega)) := by
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq K L (MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (ComplexShape.up ℕ)
      (show (ComplexShape.up ℕ).Rel a (a + 1) from rfl) b (n + 1)
      (show a + 1 + b = n + 1 by omega),
    mapBifunctor.d₂_eq K L (MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (ComplexShape.up ℕ) a
      (show (ComplexShape.up ℕ).Rel b (b + 1) from rfl) (n + 1)
      (show a + (b + 1) = n + 1 by omega),
    show (ComplexShape.up ℕ).ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (a, b) = 1 from rfl,
    show (ComplexShape.up ℕ).ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (a, b) =
      (-1 : ℤˣ) ^ a from rfl, one_smul]
  rfl

private theorem chainTensor_d₁_proj_of_ne (K L : ChainComplex (ModuleCat.{u} k) ℕ)
    [HasTensor K L] {a b a' b' n : ℕ} (hb : b' ≠ b) :
    mapBifunctor.d₁ K L (MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (ComplexShape.down ℕ) a' b' n ≫
      tensorProj K L a b n = 0 := by
  rcases a' with _ | a'
  · rw [mapBifunctor.d₁_eq_zero K L (MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (ComplexShape.down ℕ) 0 b' n
      (fun h => Nat.succ_ne_zero _ h), zero_comp]
  · by_cases h : a' + b' = n
    · rw [mapBifunctor.d₁_eq K L (MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (ComplexShape.down ℕ)
        (show (ComplexShape.down ℕ).Rel (a' + 1) a' from rfl) b' n h,
        Linear.units_smul_comp, Category.assoc, ι_tensorProj_of_ne K L h (fun h' => hb h'.2),
        comp_zero, smul_zero]
    · rw [mapBifunctor.d₁_eq_zero' K L (MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (ComplexShape.down ℕ)
        (show (ComplexShape.down ℕ).Rel (a' + 1) a' from rfl) b' n h, zero_comp]

private theorem chainTensor_d₂_proj_of_ne (K L : ChainComplex (ModuleCat.{u} k) ℕ)
    [HasTensor K L] {a b a' b' n : ℕ} (ha : a' ≠ a) :
    mapBifunctor.d₂ K L (MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (ComplexShape.down ℕ) a' b' n ≫
      tensorProj K L a b n = 0 := by
  rcases b' with _ | b'
  · rw [mapBifunctor.d₂_eq_zero K L (MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (ComplexShape.down ℕ) a' 0 n
      (fun h => Nat.succ_ne_zero _ h), zero_comp]
  · by_cases h : a' + b' = n
    · rw [mapBifunctor.d₂_eq K L (MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (ComplexShape.down ℕ) a'
        (show (ComplexShape.down ℕ).Rel (b' + 1) b' from rfl) n h,
        Linear.units_smul_comp, Category.assoc, ι_tensorProj_of_ne K L h (fun h' => ha h'.1),
        comp_zero, smul_zero]
    · rw [mapBifunctor.d₂_eq_zero' K L (MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (ComplexShape.down ℕ) a'
        (show (ComplexShape.down ℕ).Rel (b' + 1) b' from rfl) n h, zero_comp]

private theorem chainTensor_d₁_proj (K L : ChainComplex (ModuleCat.{u} k) ℕ) [HasTensor K L]
    {a b n : ℕ} (h : a + b = n) :
    mapBifunctor.d₁ K L (MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (ComplexShape.down ℕ) (a + 1) b n ≫
      tensorProj K L a b n = K.d (a + 1) a ▷ L.X b := by
  rw [mapBifunctor.d₁_eq K L (MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (ComplexShape.down ℕ)
      (show (ComplexShape.down ℕ).Rel (a + 1) a from rfl) b n h,
    show (ComplexShape.down ℕ).ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (a + 1, b) = 1
      from rfl, one_smul, Category.assoc, ι_tensorProj K L h]
  exact Category.comp_id _

private theorem chainTensor_d₂_proj (K L : ChainComplex (ModuleCat.{u} k) ℕ) [HasTensor K L]
    {a b n : ℕ} (h : a + b = n) :
    mapBifunctor.d₂ K L (MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (ComplexShape.down ℕ) a (b + 1) n ≫
      tensorProj K L a b n = ((-1 : ℤˣ) ^ a) • (K.X a ◁ L.d (b + 1) b) := by
  rw [mapBifunctor.d₂_eq K L (MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (ComplexShape.down ℕ) a
      (show (ComplexShape.down ℕ).Rel (b + 1) b from rfl) n h,
    show (ComplexShape.down ℕ).ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (a, b + 1) =
      (-1 : ℤˣ) ^ a from rfl,
    Linear.units_smul_comp, Category.assoc, ι_tensorProj K L h]
  congr 1

/-- The total differential of two chain complexes, followed by a bidegree projection. -/
private theorem chainTensor_d_proj (K L : ChainComplex (ModuleCat.{u} k) ℕ) [HasTensor K L]
    {a b n : ℕ} (hab : a + b = n) :
    (tensorObj K L).d (n + 1) n ≫ tensorProj K L a b n =
      tensorProj K L (a + 1) b (n + 1) ≫ (K.d (a + 1) a ▷ L.X b) +
        ((-1 : ℤˣ) ^ a) • (tensorProj K L a (b + 1) (n + 1) ≫ (K.X a ◁ L.d (b + 1) b)) := by
  apply mapBifunctor.hom_ext
  intro a' b' h'
  change a' + b' = n + 1 at h'
  rw [mapBifunctor.d_eq, Preadditive.add_comp, Preadditive.comp_add,
    mapBifunctor.ι_D₁_assoc, mapBifunctor.ι_D₂_assoc, Preadditive.comp_add,
    Linear.comp_units_smul]
  by_cases h1 : a' = a + 1 ∧ b' = b
  · obtain ⟨rfl, rfl⟩ := h1
    rw [chainTensor_d₁_proj K L hab, chainTensor_d₂_proj_of_ne K L (by omega : a + 1 ≠ a),
      add_zero, ι_tensorProj_assoc K L h', ι_tensorProj_of_ne_assoc K L h' (by omega),
      smul_zero, add_zero]
  · by_cases h2 : a' = a ∧ b' = b + 1
    · obtain ⟨rfl, rfl⟩ := h2
      rw [chainTensor_d₁_proj_of_ne K L (by omega : b + 1 ≠ b), zero_add,
        chainTensor_d₂_proj K L hab, ι_tensorProj_of_ne_assoc K L h' h1, zero_add,
        ι_tensorProj_assoc K L h']
    · have hb : b' ≠ b := fun hb => h1 ⟨by omega, hb⟩
      have ha : a' ≠ a := fun ha => h2 ⟨ha, by omega⟩
      rw [chainTensor_d₁_proj_of_ne K L hb, chainTensor_d₂_proj_of_ne K L ha, add_zero,
        ι_tensorProj_of_ne_assoc K L h' h1, ι_tensorProj_of_ne_assoc K L h' h2, smul_zero,
        add_zero]

private theorem unitsSign_hom (a : ℕ) {X Y : ModuleCat.{u} k} (f : X ⟶ Y) :
    ((-1 : ℤˣ) ^ a • f).hom = (-1 : k) ^ a • f.hom := by
  rcases Nat.even_or_odd a with ha | ha
  · rw [ha.neg_one_pow, ha.neg_one_pow, one_smul, one_smul]
  · rw [ha.neg_one_pow, ha.neg_one_pow, Units.neg_smul, one_smul, neg_smul, one_smul,
      ModuleCat.hom_neg]

private theorem obj_d (X : CosimplicialObject (ModuleCat.{u} k)) (n : ℕ) :
    (obj X).d n (n + 1) = objD X n := by
  simp only [obj, CochainComplex.of_d]

private theorem objD_apply (X : CosimplicialObject (ModuleCat.{u} k)) (n : ℕ) (z : X.obj ⦋n⦌) :
    (objD X n).hom z =
      ∑ i : Fin (n + 2), (-1 : k) ^ i.val • (X.map (SimplexCategory.δ i)).hom z := by
  rw [objD, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change (((-1 : ℤ) ^ i.val) • (X.map (SimplexCategory.δ i)).hom) z = _
  rw [LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one]

private theorem tensorFunctor_map_hom (F G : CosimplicialObject (ModuleCat.{u} k))
    {a b : SimplexCategory} (f : a ⟶ b) :
    ((F ⊗ G).map f).hom = TensorProduct.map (F.map f).hom (G.map f).hom :=
  rfl

end Differentials

section Evaluation

/-- The tensor action of a pair of simplex maps on two cosimplicial modules. -/
private def evMap (F G : CosimplicialObject (ModuleCat.{u} k)) {a b p q : ℕ}
    (s : Fin (a + 1) →o Fin (p + 1)) (t : Fin (b + 1) →o Fin (q + 1)) :
    (F.obj ⦋a⦌ ⊗[k] G.obj ⦋b⦌) →ₗ[k] (F.obj ⦋p⦌ ⊗[k] G.obj ⦋q⦌) :=
  TensorProduct.map (F.map (SimplexCategory.Hom.mk s : ⦋a⦌ ⟶ ⦋p⦌)).hom
    (G.map (SimplexCategory.Hom.mk t : ⦋b⦌ ⟶ ⦋q⦌)).hom

private theorem evMap_comp (F G : CosimplicialObject (ModuleCat.{u} k)) {a b a' b' p q : ℕ}
    (s : Fin (a' + 1) →o Fin (p + 1)) (t : Fin (b' + 1) →o Fin (q + 1))
    (s₀ : Fin (a + 1) →o Fin (a' + 1)) (t₀ : Fin (b + 1) →o Fin (b' + 1)) :
    (evMap F G s t).comp (evMap F G s₀ t₀) = evMap F G (s.comp s₀) (t.comp t₀) := by
  simp only [evMap]
  rw [← TensorProduct.map_comp, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← F.map_comp,
    ← G.map_comp]
  rfl

private theorem evMap_id (F G : CosimplicialObject (ModuleCat.{u} k)) (a b : ℕ) :
    evMap F G (OrderHom.id : Fin (a + 1) →o Fin (a + 1)) (OrderHom.id : Fin (b + 1) →o Fin (b + 1)) =
      LinearMap.id := by
  simp only [evMap]
  rw [show (SimplexCategory.Hom.mk OrderHom.id : ⦋a⦌ ⟶ ⦋a⦌) = 𝟙 ⦋a⦌ from rfl,
    show (SimplexCategory.Hom.mk OrderHom.id : ⦋b⦌ ⟶ ⦋b⦌) = 𝟙 ⦋b⦌ from rfl, F.map_id, G.map_id,
    ModuleCat.hom_id, ModuleCat.hom_id, TensorProduct.map_id]

private theorem diagEval_push (F G : CosimplicialObject (ModuleCat.{u} k)) {p q p' q' n : ℕ}
    (s : Fin (p + 1) →o Fin (p' + 1)) (t : Fin (q + 1) →o Fin (q' + 1))
    (c : simplexModelChains k (Fin (p + 1) × Fin (q + 1)) n) :
    simplexModelDiagonalEval F G p' q' n (simplexModelPushforward (OrderHom.prodMap s t) n c) =
      (evMap F G s t).comp (simplexModelDiagonalEval F G p q n c) := by
  have key : (simplexModelDiagonalEval F G p' q' n).comp
      (simplexModelPushforward (OrderHom.prodMap s t) n) =
      (LinearMap.llcomp k _ _ _ (evMap F G s t)).comp (simplexModelDiagonalEval F G p q n) := by
    apply Finsupp.lhom_ext'
    intro x
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, simplexModelPushforward_single,
      simplexModelDiagonalEval, simplexModelLinearize_single, one_smul, LinearMap.llcomp_apply]
    change evMap F G (OrderHom.fst.comp ((OrderHom.prodMap s t).comp x))
        (OrderHom.snd.comp ((OrderHom.prodMap s t).comp x)) =
      (evMap F G s t).comp (evMap F G (OrderHom.fst.comp x) (OrderHom.snd.comp x))
    rw [evMap_comp]
    rfl
  exact DFunLike.congr_fun key c

private theorem diagEval_boundary (F G : CosimplicialObject (ModuleCat.{u} k)) (p q n : ℕ)
    (c : simplexModelChains k (Fin (p + 1) × Fin (q + 1)) (n + 1)) :
    simplexModelDiagonalEval F G p q n
        (((simplexModelComplex k (Fin (p + 1) × Fin (q + 1))).d (n + 1) n).hom c) =
      (simplexModelDiagonalEval F G p q (n + 1) c).comp ((obj (F ⊗ G)).d n (n + 1)).hom := by
  refine (congrArg (simplexModelDiagonalEval F G p q n)
    (DFunLike.congr_fun (simplexModelComplex_d (k := k) (S := Fin (p + 1) × Fin (q + 1)) n) c)).trans
    ((simplexModelDiagonalEval_boundary F G p q n c).trans ?_)
  rw [obj_d]
  apply LinearMap.ext
  intro w
  change (∑ i : Fin (n + 2), (-1 : k) ^ i.val • (simplexModelDiagonalEval F G p q (n + 1) c).comp
      (TensorProduct.map (F.map (SimplexCategory.δ i)).hom (G.map (SimplexCategory.δ i)).hom)) w =
    simplexModelDiagonalEval F G p q (n + 1) c ((objD (F ⊗ G) n).hom w)
  rw [objD_apply (F ⊗ G) n w]
  change (∑ i : Fin (n + 2), (-1 : k) ^ i.val • (simplexModelDiagonalEval F G p q (n + 1) c).comp
      (TensorProduct.map (F.map (SimplexCategory.δ i)).hom (G.map (SimplexCategory.δ i)).hom)) w =
    simplexModelDiagonalEval F G p q (n + 1) c
      (∑ i : Fin (n + 2), (-1 : k) ^ i.val •
        TensorProduct.map (F.map (SimplexCategory.δ i)).hom (G.map (SimplexCategory.δ i)).hom w)
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, LinearMap.comp_apply]

private theorem diagEval_diagonal (F G : CosimplicialObject (ModuleCat.{u} k)) (n : ℕ) :
    simplexModelDiagonalEval F G n n n (Finsupp.single (simplexModelDiagonalGenerator n) 1) =
      LinearMap.id := by
  rw [simplexModelDiagonalEval, simplexModelLinearize_single, one_smul]
  exact evMap_id F G n n

/-- Bidegree projection of the total tensor cochains, as a linear map. -/
private def cProj (F G : CosimplicialObject (ModuleCat.{u} k)) (a b n : ℕ) :
    (tensorObj (obj F) (obj G)).X n →ₗ[k] F.obj ⦋a⦌ ⊗[k] G.obj ⦋b⦌ :=
  (tensorProj (obj F) (obj G) a b n).hom

/-- Bidegree inclusion into the total tensor cochains, as a linear map. -/
private def cInc (F G : CosimplicialObject (ModuleCat.{u} k)) {a b n : ℕ} (h : a + b = n) :
    F.obj ⦋a⦌ ⊗[k] G.obj ⦋b⦌ →ₗ[k] (tensorObj (obj F) (obj G)).X n :=
  (ιTensorObj (obj F) (obj G) a b n h).hom

private theorem cProj_cInc (F G : CosimplicialObject (ModuleCat.{u} k)) {a b n : ℕ}
    (h : a + b = n) : (cProj F G a b n).comp (cInc F G h) = LinearMap.id := by
  have hm := congrArg ModuleCat.Hom.hom (ι_tensorProj (obj F) (obj G) h)
  exact hm

private theorem cProj_cInc_of_ne (F G : CosimplicialObject (ModuleCat.{u} k)) {a b a' b' n : ℕ}
    (h : a' + b' = n) (hne : ¬(a' = a ∧ b' = b)) :
    (cProj F G a b n).comp (cInc F G h) = 0 := by
  have hm := congrArg ModuleCat.Hom.hom (ι_tensorProj_of_ne (obj F) (obj G) h hne)
  exact hm

private theorem cochainTensor_linearMap_ext (F G : CosimplicialObject (ModuleCat.{u} k))
    {n : ℕ} {P : Type u} [AddCommGroup P] [Module k P]
    {f g : (tensorObj (obj F) (obj G)).X n →ₗ[k] P}
    (h : ∀ a b (hab : a + b = n), f.comp (cInc F G hab) = g.comp (cInc F G hab)) : f = g := by
  have key : ModuleCat.ofHom (X := (tensorObj (obj F) (obj G)).X n) (Y := ModuleCat.of k P) f =
      ModuleCat.ofHom g := by
    apply mapBifunctor.hom_ext
    intro a b hab
    exact ModuleCat.hom_ext (h a b hab)
  exact congrArg ModuleCat.Hom.hom key

private theorem cochainTensor_d_cInc (F G : CosimplicialObject (ModuleCat.{u} k)) {a b n : ℕ}
    (h : a + b = n) :
    ((tensorObj (obj F) (obj G)).d n (n + 1)).hom.comp (cInc F G h) =
      (cInc F G (show a + 1 + b = n + 1 by omega)).comp
          (TensorProduct.map (objD F a).hom LinearMap.id) +
        (-1 : k) ^ a • (cInc F G (show a + (b + 1) = n + 1 by omega)).comp
          (TensorProduct.map LinearMap.id (objD G b).hom) := by
  have hm := congrArg ModuleCat.Hom.hom (cochainTensor_ι_d (obj F) (obj G) h)
  rw [ModuleCat.hom_comp, ModuleCat.hom_add, unitsSign_hom, ModuleCat.hom_comp, ModuleCat.hom_comp,
    ModuleCat.hom_whiskerRight, ModuleCat.hom_whiskerLeft, obj_d, obj_d] at hm
  exact hm

/-- Bidegree projection of the total tensor model chains, as a linear map. -/
private def mProj (p q a b n : ℕ) :
    (tensorObj (simplexModelComplex k (Fin (p + 1))) (simplexModelComplex k (Fin (q + 1)))).X n →ₗ[k]
      simplexModelChains k (Fin (p + 1)) a ⊗[k] simplexModelChains k (Fin (q + 1)) b :=
  (tensorProj (simplexModelComplex k (Fin (p + 1))) (simplexModelComplex k (Fin (q + 1))) a b n).hom

private theorem chainTensor_d_proj_apply (p q : ℕ) {a b n : ℕ} (hab : a + b = n)
    (z : (tensorObj (simplexModelComplex k (Fin (p + 1)))
      (simplexModelComplex k (Fin (q + 1)))).X (n + 1)) :
    mProj (k := k) p q a b n (((tensorObj (simplexModelComplex k (Fin (p + 1)))
        (simplexModelComplex k (Fin (q + 1)))).d (n + 1) n).hom z) =
      TensorProduct.map (simplexModelBoundary a) LinearMap.id (mProj p q (a + 1) b (n + 1) z) +
        (-1 : k) ^ a •
          TensorProduct.map LinearMap.id (simplexModelBoundary b) (mProj p q a (b + 1) (n + 1) z) := by
  have hm := congrArg (fun f => f.hom z) (chainTensor_d_proj (simplexModelComplex k (Fin (p + 1)))
    (simplexModelComplex k (Fin (q + 1))) hab)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_add, unitsSign_hom, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, ModuleCat.hom_whiskerRight,
    ModuleCat.hom_whiskerLeft, simplexModelComplex_d] at hm
  exact hm

/-- Evaluation of a total tensor chain on the standard simplex pair against the
total tensor cochains. -/
private def tensorEvalT (F G : CosimplicialObject (ModuleCat.{u} k)) (p q n : ℕ) :
    (tensorObj (simplexModelComplex k (Fin (p + 1))) (simplexModelComplex k (Fin (q + 1)))).X n ⟶
      ModuleCat.of k ((tensorObj (obj F) (obj G)).X n →ₗ[k] F.obj ⦋p⦌ ⊗[k] G.obj ⦋q⦌) :=
  mapBifunctorDesc (F := MonoidalCategory.curriedTensor (ModuleCat k)) (c := ComplexShape.down ℕ)
    fun a b _ => ModuleCat.ofHom
      ((LinearMap.lcomp k (F.obj ⦋p⦌ ⊗[k] G.obj ⦋q⦌) (cProj F G a b n)).comp
        (simplexModelTensorEval F G p q a b))

private theorem tensorEvalT_ι (F G : CosimplicialObject (ModuleCat.{u} k)) (p q : ℕ)
    {a b n : ℕ} (h : a + b = n) :
    ιTensorObj (simplexModelComplex k (Fin (p + 1))) (simplexModelComplex k (Fin (q + 1)))
        a b n h ≫ tensorEvalT F G p q n =
      ModuleCat.ofHom ((LinearMap.lcomp k (F.obj ⦋p⦌ ⊗[k] G.obj ⦋q⦌) (cProj F G a b n)).comp
        (simplexModelTensorEval F G p q a b)) :=
  ι_mapBifunctorDesc _ _ _ h

private theorem tensorEvalT_generator (F G : CosimplicialObject (ModuleCat.{u} k))
    {p q a b n : ℕ} (h : a + b = n) (s : Fin (a + 1) →o Fin (p + 1))
    (t : Fin (b + 1) →o Fin (q + 1)) :
    (tensorEvalT F G p q n).hom (simplexModelTensorGenerator h s t) =
      (evMap F G s t).comp (cProj F G a b n) := by
  change (ιTensorObj (simplexModelComplex k (Fin (p + 1))) (simplexModelComplex k (Fin (q + 1)))
      a b n h ≫ tensorEvalT F G p q n).hom (Finsupp.single s 1 ⊗ₜ[k] Finsupp.single t 1) = _
  rw [tensorEvalT_ι]
  change (simplexModelTensorEval F G p q a b (Finsupp.single s 1 ⊗ₜ[k] Finsupp.single t 1)).comp
    (cProj F G a b n) = _
  rw [simplexModelTensorEval_tmul]
  simp only [simplexModelEval, simplexModelLinearize_single, one_smul, evMap]

private theorem tensorEvalT_push (F G : CosimplicialObject (ModuleCat.{u} k)) {p q p' q' n : ℕ}
    (s : Fin (p + 1) →o Fin (p' + 1)) (t : Fin (q + 1) →o Fin (q' + 1))
    (z : (tensorObj (simplexModelComplex k (Fin (p + 1)))
      (simplexModelComplex k (Fin (q + 1)))).X n) :
    (tensorEvalT F G p' q' n).hom (((simplexModelTensorMap (k := k) s t).f n).hom z) =
      (evMap F G s t).comp ((tensorEvalT F G p q n).hom z) := by
  have key : (simplexModelTensorMap (k := k) s t).f n ≫ tensorEvalT F G p' q' n =
      tensorEvalT F G p q n ≫ ModuleCat.ofHom (LinearMap.llcomp k _ _ _ (evMap F G s t)) := by
    apply simplexModelTensorGenerator_hom_ext
    intro a b h s₀ t₀
    change (tensorEvalT F G p' q' n).hom (((simplexModelTensorMap (k := k) s t).f n).hom
        (simplexModelTensorGenerator h s₀ t₀)) =
      (evMap F G s t).comp ((tensorEvalT F G p q n).hom (simplexModelTensorGenerator h s₀ t₀))
    rw [simplexModelTensorMap_generator, tensorEvalT_generator, tensorEvalT_generator,
      ← LinearMap.comp_assoc, evMap_comp]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) z

private theorem tensorEvalT_comp_ι (F G : CosimplicialObject (ModuleCat.{u} k)) (p q : ℕ)
    {a b n : ℕ} (h : a + b = n)
    (w : (tensorObj (simplexModelComplex k (Fin (p + 1)))
      (simplexModelComplex k (Fin (q + 1)))).X n) :
    ((tensorEvalT F G p q n).hom w).comp (cInc F G h) =
      simplexModelTensorEval F G p q a b (mProj p q a b n w) := by
  have key : tensorEvalT F G p q n ≫ ModuleCat.ofHom (LinearMap.lcomp k (F.obj ⦋p⦌ ⊗[k] G.obj ⦋q⦌)
      (cInc F G h)) =
      tensorProj (simplexModelComplex k (Fin (p + 1))) (simplexModelComplex k (Fin (q + 1))) a b n ≫
        ModuleCat.ofHom (simplexModelTensorEval F G p q a b) := by
    apply mapBifunctor.hom_ext
    intro a' b' h'
    change a' + b' = n at h'
    rw [← Category.assoc, tensorEvalT_ι]
    by_cases he : a' = a ∧ b' = b
    · obtain ⟨rfl, rfl⟩ := he
      rw [ι_tensorProj_assoc]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      change (simplexModelTensorEval F G p q a' b' v).comp
          ((cProj F G a' b' n).comp (cInc F G h)) = simplexModelTensorEval F G p q a' b' v
      rw [cProj_cInc, LinearMap.comp_id]
    · rw [ι_tensorProj_of_ne_assoc _ _ h' he]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      change (simplexModelTensorEval F G p q a' b' v).comp
          ((cProj F G a' b' n).comp (cInc F G h)) = 0
      rw [cProj_cInc_of_ne F G h (fun h'' => he ⟨h''.1.symm, h''.2.symm⟩), LinearMap.comp_zero]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) w

/-- Evaluation turns the model boundary into precomposition with the cochain differential. -/
private theorem tensorEvalT_boundary (F G : CosimplicialObject (ModuleCat.{u} k)) (p q n : ℕ)
    (z : (tensorObj (simplexModelComplex k (Fin (p + 1)))
      (simplexModelComplex k (Fin (q + 1)))).X (n + 1)) :
    (tensorEvalT F G p q n).hom (((tensorObj (simplexModelComplex k (Fin (p + 1)))
        (simplexModelComplex k (Fin (q + 1)))).d (n + 1) n).hom z) =
      ((tensorEvalT F G p q (n + 1)).hom z).comp ((tensorObj (obj F) (obj G)).d n (n + 1)).hom := by
  apply cochainTensor_linearMap_ext F G
  intro a b hab
  rw [tensorEvalT_comp_ι, chainTensor_d_proj_apply p q hab, simplexModelTensorEval_boundary,
    LinearMap.comp_assoc, cochainTensor_d_cInc F G hab, LinearMap.comp_add, LinearMap.comp_smul,
    ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, tensorEvalT_comp_ι, tensorEvalT_comp_ι]

end Evaluation

section Composition

/-- A family of linear maps into the bidegrees assembles into a map into the
total tensor cochains. -/
private def tensorLiftL (F G : CosimplicialObject (ModuleCat.{u} k)) (n : ℕ) {Y : Type u}
    [AddCommGroup Y] [Module k Y]
    (φ : ∀ a b : ℕ, a + b = n → Y →ₗ[k] F.obj ⦋a⦌ ⊗[k] G.obj ⦋b⦌) :
    Y →ₗ[k] (tensorObj (obj F) (obj G)).X n :=
  ∑ x ∈ (Finset.antidiagonal n).attach,
    (cInc F G (Finset.mem_antidiagonal.mp x.2)).comp
      (φ x.1.1 x.1.2 (Finset.mem_antidiagonal.mp x.2))

private theorem cProj_tensorLiftL (F G : CosimplicialObject (ModuleCat.{u} k)) (n : ℕ)
    {Y : Type u} [AddCommGroup Y] [Module k Y]
    (φ : ∀ a b : ℕ, a + b = n → Y →ₗ[k] F.obj ⦋a⦌ ⊗[k] G.obj ⦋b⦌) {a b : ℕ} (h : a + b = n) :
    (cProj F G a b n).comp (tensorLiftL F G n φ) = φ a b h := by
  change LinearMap.llcomp k Y _ _ (cProj F G a b n) (tensorLiftL F G n φ) = φ a b h
  rw [tensorLiftL, map_sum, Finset.sum_eq_single ⟨(a, b), Finset.mem_antidiagonal.mpr h⟩]
  · change (cProj F G a b n).comp ((cInc F G h).comp (φ a b h)) = φ a b h
    rw [← LinearMap.comp_assoc, cProj_cInc]
    exact LinearMap.id_comp _
  · rintro ⟨⟨a', b'⟩, hx⟩ _ hne
    change (cProj F G a b n).comp ((cInc F G (Finset.mem_antidiagonal.mp hx)).comp
      (φ a' b' (Finset.mem_antidiagonal.mp hx))) = 0
    rw [← LinearMap.comp_assoc, cProj_cInc_of_ne, LinearMap.zero_comp]
    rintro ⟨rfl, rfl⟩
    exact hne rfl
  · intro hn
    exact absurd (Finset.mem_attach _ _) hn

/-- Evaluating a natural operator out of the diagonal models on the diagonal
generator and composing with the evaluation of a diagonal chain agrees with
evaluating the operator on that chain. -/
private theorem diagEval_comp_eval (F G : CosimplicialObject (ModuleCat.{u} k)) {n : ℕ}
    {Y : Type u} [AddCommGroup Y] [Module k Y]
    (M : ℕ → ℕ → Type u) [∀ p q, AddCommGroup (M p q)] [∀ p q, Module k (M p q)]
    (push : ∀ {p q p' q' : ℕ}, (Fin (p + 1) →o Fin (p' + 1)) → (Fin (q + 1) →o Fin (q' + 1)) →
      M p q →ₗ[k] M p' q')
    (ev : ∀ p q, M p q →ₗ[k] (Y →ₗ[k] F.obj ⦋p⦌ ⊗[k] G.obj ⦋q⦌))
    (hev : ∀ {p q p' q' : ℕ} (s : Fin (p + 1) →o Fin (p' + 1)) (t : Fin (q + 1) →o Fin (q' + 1))
      (w : M p q), ev p' q' (push s t w) = (evMap F G s t).comp (ev p q w))
    (θ : ∀ p q, simplexModelChains k (Fin (p + 1) × Fin (q + 1)) n →ₗ[k] M p q)
    (hθ : ∀ {p q p' q' : ℕ} (s : Fin (p + 1) →o Fin (p' + 1)) (t : Fin (q + 1) →o Fin (q' + 1))
      (c : simplexModelChains k (Fin (p + 1) × Fin (q + 1)) n),
      θ p' q' (simplexModelPushforward (OrderHom.prodMap s t) n c) = push s t (θ p q c))
    (p q : ℕ) (c : simplexModelChains k (Fin (p + 1) × Fin (q + 1)) n) :
    (simplexModelDiagonalEval F G p q n c).comp
        (ev n n (θ n n (Finsupp.single (simplexModelDiagonalGenerator n) 1))) =
      ev p q (θ p q c) := by
  have key : (LinearMap.lcomp k (F.obj ⦋p⦌ ⊗[k] G.obj ⦋q⦌)
      (ev n n (θ n n (Finsupp.single (simplexModelDiagonalGenerator n) 1)))).comp
      (simplexModelDiagonalEval F G p q n) = (ev p q).comp (θ p q) := by
    apply Finsupp.lhom_ext'
    intro x
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, simplexModelDiagonalEval,
      simplexModelLinearize_single, one_smul]
    change (evMap F G (OrderHom.fst.comp x) (OrderHom.snd.comp x)).comp
      (ev n n (θ n n (Finsupp.single (simplexModelDiagonalGenerator n) 1))) = _
    rw [← hev, ← hθ, simplexModelPushforward_single]
    rfl
  exact DFunLike.congr_fun key c

/-- Evaluating a natural operator out of the tensor models on the identity
generators, assembled over the bidegrees, and composing with the evaluation of a
tensor chain agrees with evaluating the operator on that chain. -/
private theorem tensorEvalT_comp_lift (F G : CosimplicialObject (ModuleCat.{u} k)) {n : ℕ}
    {Y : Type u} [AddCommGroup Y] [Module k Y]
    (M : ℕ → ℕ → Type u) [∀ p q, AddCommGroup (M p q)] [∀ p q, Module k (M p q)]
    (push : ∀ {p q p' q' : ℕ}, (Fin (p + 1) →o Fin (p' + 1)) → (Fin (q + 1) →o Fin (q' + 1)) →
      M p q →ₗ[k] M p' q')
    (ev : ∀ p q, M p q →ₗ[k] (Y →ₗ[k] F.obj ⦋p⦌ ⊗[k] G.obj ⦋q⦌))
    (hev : ∀ {p q p' q' : ℕ} (s : Fin (p + 1) →o Fin (p' + 1)) (t : Fin (q + 1) →o Fin (q' + 1))
      (w : M p q), ev p' q' (push s t w) = (evMap F G s t).comp (ev p q w))
    (θ : ∀ p q, (tensorObj (simplexModelComplex k (Fin (p + 1)))
      (simplexModelComplex k (Fin (q + 1)))).X n →ₗ[k] M p q)
    (hθ : ∀ {p q p' q' : ℕ} (s : Fin (p + 1) →o Fin (p' + 1)) (t : Fin (q + 1) →o Fin (q' + 1))
      (z : (tensorObj (simplexModelComplex k (Fin (p + 1)))
        (simplexModelComplex k (Fin (q + 1)))).X n),
      θ p' q' (((simplexModelTensorMap (k := k) s t).f n).hom z) = push s t (θ p q z))
    (p q : ℕ) (z : (tensorObj (simplexModelComplex k (Fin (p + 1)))
      (simplexModelComplex k (Fin (q + 1)))).X n) :
    ((tensorEvalT F G p q n).hom z).comp
        (tensorLiftL F G n fun a b h =>
          ev a b (θ a b (simplexModelTensorGenerator h OrderHom.id OrderHom.id))) =
      ev p q (θ p q z) := by
  have key : tensorEvalT F G p q n ≫ ModuleCat.ofHom (LinearMap.lcomp k (F.obj ⦋p⦌ ⊗[k] G.obj ⦋q⦌)
      (tensorLiftL F G n fun a b h =>
        ev a b (θ a b (simplexModelTensorGenerator h OrderHom.id OrderHom.id)))) =
      ModuleCat.ofHom ((ev p q).comp (θ p q)) := by
    apply simplexModelTensorGenerator_hom_ext
    intro a b h s t
    change ((tensorEvalT F G p q n).hom (simplexModelTensorGenerator h s t)).comp
        (tensorLiftL F G n fun a b h =>
          ev a b (θ a b (simplexModelTensorGenerator h OrderHom.id OrderHom.id))) =
      ev p q (θ p q (simplexModelTensorGenerator h s t))
    rw [tensorEvalT_generator, LinearMap.comp_assoc, cProj_tensorLiftL F G n _ h, ← hev, ← hθ,
      simplexModelTensorMap_generator, OrderHom.comp_id, OrderHom.comp_id]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) z

end Composition

#print axioms tensorProj_total
#print axioms chainTensor_d_proj
#print axioms tensorEvalT_boundary
#print axioms diagEval_comp_eval
#print axioms tensorEvalT_comp_lift

end HodgeLean.Foundations.Library.Cosimplicial
