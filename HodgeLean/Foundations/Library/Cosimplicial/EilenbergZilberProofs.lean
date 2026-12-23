module

public import HodgeLean.Foundations.Library.Cosimplicial.EilenbergZilberDefs
import all HodgeLean.Foundations.Library.Cosimplicial.EilenbergZilberModels
import all HodgeLean.Foundations.Library.Cosimplicial.EilenbergZilberModelEquations
import all HodgeLean.Foundations.Library.Cosimplicial.EilenbergZilberComparison
import HodgeLean.Foundations.Port.AlgebraicTopology.Singular.Cap.Simplicial

/-! Proof targets for the model homotopies and their cosimplicial evaluation. -/

public section

open AlgebraicTopology.AlternatingCofaceMapComplex (obj)
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory Simplicial

namespace HodgeLean.Foundations.Library.Cosimplicial

universe u

private def chainSuccessorHom {k : Type u} [Field k]
    {C : ChainComplex (ModuleCat.{u} k) ℕ} (s : ∀ n, C.X n ⟶ C.X (n + 1))
    (i j : ℕ) : C.X i ⟶ C.X j :=
  if h : i + 1 = j then h ▸ s i else 0

private theorem chainSuccessorHom_succ {k : Type u} [Field k]
    {C : ChainComplex (ModuleCat.{u} k) ℕ} (s : ∀ n, C.X n ⟶ C.X (n + 1))
    (i : ℕ) : chainSuccessorHom s i (i + 1) = s i :=
  dite_eq_left (rfl : i + 1 = i + 1)

private def chainNullHomotopyOfSuccessor {k : Type u} [Field k]
    {C : ChainComplex (ModuleCat.{u} k) ℕ} (A : C ⟶ C)
    (s : ∀ n, C.X n ⟶ C.X (n + 1))
    (hZero : A.f 0 = s 0 ≫ C.d 1 0)
    (hSucc : ∀ n, A.f (n + 1) = C.d (n + 1) n ≫ s n + s (n + 1) ≫ C.d (n + 2) (n + 1)) :
    Homotopy A 0 where
  hom := chainSuccessorHom s
  zero _ _ h := dite_eq_right h
  comm i := by
    rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl),
      chainSuccessorHom_succ]
    cases i with
    | zero =>
      have hNext : ¬(ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by
        intro h
        change (ComplexShape.down ℕ).next 0 + 1 = 0 at h
        omega
      rw [dNext_eq_zero _ _ hNext]
      simpa only [zero_f, zero_add, add_zero] using hZero
    | succ n =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)]
      simpa only [chainSuccessorHom_succ, zero_f, add_zero] using hSucc n

theorem simplexModel_diagonal_nullHomotopic_aux (k : Type u) [Field k] :
    DiagonalNullHomotopies k := by
  intro A hA hZero
  have hNat (n : ℕ) (P Q P' Q' : Type) [PartialOrder P] [PartialOrder Q]
      [PartialOrder P'] [PartialOrder Q'] (f : P →o P') (g : Q →o Q') :
      (simplexModelChainMap (OrderHom.prodMap f g)).f n ≫ (A P' Q').f n =
        (A P Q).f n ≫ (simplexModelChainMap (OrderHom.prodMap f g)).f n :=
    congrArg (fun m => HomologicalComplex.Hom.f m n) (hA P Q P' Q' f g)
  have hAug : simplexModelAugmentation (((A (Fin 1) (Fin 1)).f 0).hom
      (Finsupp.single (simplexModelDiagonalGenerator 0) 1)) = 0 := by
    rw [hZero]
    change simplexModelAugmentation (0 : simplexModelChains k (Fin 1 × Fin 1) 0) = 0
    exact map_zero _
  obtain ⟨c, hcZero, hcSucc⟩ := simplexModelDiagonalEnd_homotopyFamily A hNat hAug
  let h (P Q : Type) [PartialOrder P] [PartialOrder Q] : Homotopy (A P Q) 0 :=
    chainNullHomotopyOfSuccessor (A P Q) (fun n => simplexModelDiagonalEnd (c n))
      (hcZero P Q) (fun n => hcSucc n P Q)
  refine ⟨h, fun P Q P' Q' _ _ _ _ f g i j => ?_⟩
  by_cases hij : i + 1 = j
  · subst j
    simpa only [h, chainNullHomotopyOfSuccessor, chainSuccessorHom_succ] using
      simplexModelDiagonalEnd_naturality (c i) f g
  · rw [(h P' Q').zero i j hij, (h P Q).zero i j hij, comp_zero, zero_comp]

open scoped TensorProduct

private noncomputable abbrev tensorModel (k : Type u) [Field k]
    (P Q : Type) [PartialOrder P] [PartialOrder Q] :=
  tensorObj (simplexModelComplex k P) (simplexModelComplex k Q)

private abbrev TensorModelFillers (k : Type u) [Field k] (n m : ℕ) :=
  ∀ a b : ℕ, a + b = n → (tensorModel k (Fin (a + 1)) (Fin (b + 1))).X m

private noncomputable def tensorModelFillerBidegree {k : Type u} [Field k]
    {P Q : Type} [PartialOrder P] [PartialOrder Q] {a b m : ℕ}
    (c : (tensorModel k (Fin (a + 1)) (Fin (b + 1))).X m) :
    simplexModelChains k P a ⊗[k] simplexModelChains k Q b →ₗ[k] (tensorModel k P Q).X m :=
  TensorProduct.lift (simplexModelLinearize fun s => simplexModelLinearize fun t =>
    ((simplexModelTensorMap s t).f m).hom c)

private noncomputable def extendTensorModelFillers {k : Type u} [Field k]
    {P Q : Type} [PartialOrder P] [PartialOrder Q] {n m : ℕ}
    (c : TensorModelFillers k n m) : (tensorModel k P Q).X n ⟶ (tensorModel k P Q).X m :=
  mapBifunctorDesc (K₁ := simplexModelComplex k P) (K₂ := simplexModelComplex k Q)
    (F := MonoidalCategory.curriedTensor (ModuleCat k)) (c := ComplexShape.down ℕ)
    (fun a b h => ModuleCat.ofHom (tensorModelFillerBidegree (c a b h)))

private theorem extendTensorModelFillers_generator {k : Type u} [Field k]
    {P Q : Type} [PartialOrder P] [PartialOrder Q] {n m a b : ℕ}
    (c : TensorModelFillers k n m) (h : a + b = n) (s : Fin (a + 1) →o P)
    (t : Fin (b + 1) →o Q) :
    (extendTensorModelFillers c).hom (simplexModelTensorGenerator h s t) =
      ((simplexModelTensorMap s t).f m).hom (c a b h) := by
  change (ιTensorObj (simplexModelComplex k P) (simplexModelComplex k Q) a b n h ≫
    extendTensorModelFillers c).hom (Finsupp.single s 1 ⊗ₜ[k] Finsupp.single t 1) = _
  have hBidegree :
      ιTensorObj (simplexModelComplex k P) (simplexModelComplex k Q) a b n h ≫
          extendTensorModelFillers c =
        ModuleCat.ofHom (tensorModelFillerBidegree (c a b h)) :=
    ι_mapBifunctorDesc _ _ _ h
  rw [hBidegree]
  change tensorModelFillerBidegree (c a b h)
    (Finsupp.single s 1 ⊗ₜ[k] Finsupp.single t 1) = _
  simp only [tensorModelFillerBidegree, TensorProduct.lift.tmul,
    simplexModelLinearize_single, one_smul]

private abbrev TensorModelOperator (k : Type u) [Field k] (n m : ℕ) :=
  ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q], (tensorModel k P Q).X n ⟶ (tensorModel k P Q).X m

private abbrev TensorModelNatural {k : Type u} [Field k] {n m : ℕ}
    (R : TensorModelOperator k n m) : Prop :=
  ∀ (P Q P' Q' : Type) [PartialOrder P] [PartialOrder Q] [PartialOrder P'] [PartialOrder Q']
    (f : P →o P') (g : Q →o Q'),
    (simplexModelTensorMap f g).f n ≫ R P' Q' = R P Q ≫ (simplexModelTensorMap f g).f m

private theorem extendTensorModelFillers_naturality {k : Type u} [Field k] {n m : ℕ}
    (c : TensorModelFillers k n m) :
    TensorModelNatural (fun P Q => extendTensorModelFillers (P := P) (Q := Q) c) := by
  intro P Q P' Q' _ _ _ _ f g
  apply simplexModelTensorGenerator_hom_ext
  intro a b h s t
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, simplexModelTensorMap_generator,
    extendTensorModelFillers_generator]
  exact congrArg (fun F : tensorModel k (Fin (a + 1)) (Fin (b + 1)) ⟶ tensorModel k P' Q' =>
    (F.f m).hom (c a b h)) (simplexModelTensorMap_comp s t f g).symm

private theorem extendTensorModelFillers_boundary {k : Type u} [Field k] {n : ℕ}
    (R : TensorModelOperator k n n) (hR : TensorModelNatural R)
    (c : TensorModelFillers k n (n + 1))
    (hc : ∀ a b (h : a + b = n),
      ((tensorModel k (Fin (a + 1)) (Fin (b + 1))).d (n + 1) n).hom (c a b h) =
        (R (Fin (a + 1)) (Fin (b + 1))).hom
          (simplexModelTensorGenerator h OrderHom.id OrderHom.id)) :
    ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q],
      extendTensorModelFillers c ≫ (tensorModel k P Q).d (n + 1) n = R P Q := by
  intro P Q _ _
  apply simplexModelTensorGenerator_hom_ext
  intro a b h s t
  let F := simplexModelTensorMap (k := k) s t
  have hGen : (F.f n).hom (simplexModelTensorGenerator h OrderHom.id OrderHom.id) =
      simplexModelTensorGenerator h s t := by
    simp only [F, simplexModelTensorMap_generator, OrderHom.comp_id]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, extendTensorModelFillers_generator]
  change ((F.f (n + 1) ≫ (tensorModel k P Q).d (n + 1) n).hom) (c a b h) = _
  rw [F.comm, ModuleCat.hom_comp, LinearMap.comp_apply, hc, ← hGen]
  exact congrArg (fun f => f.hom (simplexModelTensorGenerator h OrderHom.id OrderHom.id))
    (hR (Fin (a + 1)) (Fin (b + 1)) P Q s t).symm

theorem simplexModel_tensor_nullHomotopic_aux (k : Type u) [Field k] :
    TensorNullHomotopies k := by
  intro A hA hZero
  have hNat (n : ℕ) : TensorModelNatural (fun P Q => (A P Q).f n) :=
    fun P Q P' Q' _ _ _ _ f g =>
      congrArg (fun m => HomologicalComplex.Hom.f m n) (hA P Q P' Q' f g)
  let Model (n : ℕ) := TensorModelFillers k n (n + 1)
  let zeroFiller : Model 0 := fun _ _ _ => 0
  have hInit (P Q : Type) [PartialOrder P] [PartialOrder Q] :
      (A P Q).f 0 = extendTensorModelFillers zeroFiller ≫ (tensorModel k P Q).d 1 0 := by
    symm
    apply extendTensorModelFillers_boundary (fun P Q => (A P Q).f 0) (hNat 0)
    intro a b h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a
    subst b
    rw [hZero]
    exact map_zero _
  let Equation {n : ℕ} (c : Model n) (b : Model (n + 1)) :=
    ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q],
      (A P Q).f (n + 1) = (tensorModel k P Q).d (n + 1) n ≫ extendTensorModelFillers c +
        extendTensorModelFillers b ≫ (tensorModel k P Q).d (n + 2) (n + 1)
  have hStep {n j : ℕ} (c : Model n)
      (hPrev : ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q],
        ∃ s : (tensorModel k P Q).X j ⟶ (tensorModel k P Q).X n,
          (A P Q).f n = (tensorModel k P Q).d n j ≫ s +
            extendTensorModelFillers c ≫ (tensorModel k P Q).d (n + 1) n) :
      ∃ b : Model (n + 1), Equation c b := by
    let R : TensorModelOperator k (n + 1) (n + 1) := fun P Q =>
      (A P Q).f (n + 1) - (tensorModel k P Q).d (n + 1) n ≫ extendTensorModelFillers c
    have hR : TensorModelNatural R := by
      intro P Q P' Q' _ _ _ _ f g
      let F := simplexModelTensorMap (k := k) f g
      change F.f (n + 1) ≫ ((A P' Q').f (n + 1) -
        (tensorModel k P' Q').d (n + 1) n ≫ extendTensorModelFillers c) =
        R P Q ≫ F.f (n + 1)
      unfold R
      rw [Preadditive.comp_sub, Preadditive.sub_comp, hNat (n + 1) P Q P' Q' f g,
        ← Category.assoc, F.comm, Category.assoc,
        extendTensorModelFillers_naturality c P Q P' Q' f g, Category.assoc]
    have hFill (a b : ℕ) (h : a + b = n + 1) :
        ∃ x : (tensorModel k (Fin (a + 1)) (Fin (b + 1))).X (n + 2),
          ((tensorModel k (Fin (a + 1)) (Fin (b + 1))).d (n + 2) (n + 1)).hom x =
            (R (Fin (a + 1)) (Fin (b + 1))).hom
              (simplexModelTensorGenerator h OrderHom.id OrderHom.id) := by
      let P := Fin (a + 1)
      let Q := Fin (b + 1)
      let C := tensorModel k P Q
      let x := simplexModelTensorGenerator (k := k) h OrderHom.id OrderHom.id
      obtain ⟨s, hs⟩ := hPrev P Q
      have hCycle : R P Q ≫ C.d (n + 1) n = 0 :=
        simplexModelResidual_comp_boundary (A P Q) s (extendTensorModelFillers c) hs
      refine simplexModel_fillCycle C n (simplexModelTensor_exactAt P Q n) ((R P Q).hom x) ?_
      change (R P Q ≫ C.d (n + 1) n).hom x = 0
      rw [hCycle]
      exact LinearMap.zero_apply x
    choose b hb using hFill
    refine ⟨b, fun P Q _ _ => ?_⟩
    have hBoundary := extendTensorModelFillers_boundary R hR b hb P Q
    exact (sub_eq_iff_eq_add.mp hBoundary.symm).trans (add_comm _ _)
  have hFirst : ∃ b : Model 1, Equation zeroFiller b :=
    hStep (j := 0) zeroFiller fun P Q _ _ =>
      ⟨0, by simpa only [comp_zero, zero_add] using hInit P Q⟩
  let Stage (n : ℕ) := Σ c : Model n, {b : Model (n + 1) // Equation c b}
  let stage : ∀ n, Stage n := Nat.rec
    ⟨zeroFiller, ⟨hFirst.choose, hFirst.choose_spec⟩⟩
    (fun _ p =>
      let hNext := hStep p.2.1 fun P Q _ _ => ⟨extendTensorModelFillers p.1, p.2.2 P Q⟩
      ⟨p.2.1, ⟨hNext.choose, hNext.choose_spec⟩⟩)
  let h (P Q : Type) [PartialOrder P] [PartialOrder Q] : Homotopy (A P Q) 0 :=
    chainNullHomotopyOfSuccessor (A P Q) (fun n => extendTensorModelFillers (stage n).1)
      (hInit P Q) (fun n => (stage n).2.2 P Q)
  refine ⟨h, fun P Q P' Q' _ _ _ _ f g i j => ?_⟩
  by_cases hij : i + 1 = j
  · subst j
    simpa only [h, chainNullHomotopyOfSuccessor, chainSuccessorHom_succ] using
      extendTensorModelFillers_naturality (stage i).1 P Q P' Q' f g
  · rw [(h P' Q').zero i j hij, (h P Q).zero i j hij, comp_zero, zero_comp]

theorem cosimplicial_alexanderWhitney_homotopyEquiv_aux {k : Type u} [Field k]
    (F G : CosimplicialObject (ModuleCat.{u} k))
    (hDiagonal : DiagonalNullHomotopies k) (hTensor : TensorNullHomotopies k) :
    ∃ e : HomotopyEquiv (tensorObj (obj F) (obj G)) (obj (F ⊗ G)),
      ∀ a b : ℕ, ιTensorObj (obj F) (obj G) a b (a + b) rfl ≫ e.hom.f (a + b) =
        F.map (frontSimplexMap a b) ⊗ₘ G.map (backSimplexMap a b) :=
  cosimplicialComparison F G hDiagonal hTensor

end HodgeLean.Foundations.Library.Cosimplicial
