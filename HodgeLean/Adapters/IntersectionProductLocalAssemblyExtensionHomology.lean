module

public import HodgeLean.Adapters.IntersectionProductLocalAssemblyColumnIntervals

@[expose] public section

/-! # Local intersection assembly: ExtensionHomology

Declarations extracted in their original order from `IntersectionProductLocalAssembly`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeLean.Adapters

universe u v w x

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the homology, opcycle, and cycle comparisons for
extension form a morphism between the two homology-sequence snake diagrams. -/
def a3sv_extendSnakeInput
    {D : Type u} [Category D] [Abelian D]
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (S : ShortComplex (HomologicalComplex D c)) (hS : S.ShortExact)
    (e : c.Embedding c') (hE : (S.map (e.extendFunctor D)).ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    HomologicalComplex.HomologySequence.snakeInput hE (e.f i) (e.f j) (e.rel hij) ⟶
      HomologicalComplex.HomologySequence.snakeInput hS i j hij where
  f₀ := ShortComplex.homMk
    (S.X₁.extendHomologyIso e rfl).hom
    (S.X₂.extendHomologyIso e rfl).hom
    (S.X₃.extendHomologyIso e rfl).hom
    (by exact (HomologicalComplex.extendHomologyIso_hom_naturality S.f e rfl).symm)
    (by exact (HomologicalComplex.extendHomologyIso_hom_naturality S.g e rfl).symm)
  f₁ := ShortComplex.homMk
    (S.X₁.extendOpcyclesIso e rfl).hom
    (S.X₂.extendOpcyclesIso e rfl).hom
    (S.X₃.extendOpcyclesIso e rfl).hom
    (by exact (a3sv_extendOpcyclesIso_hom_naturality S.f e rfl).symm)
    (by exact (a3sv_extendOpcyclesIso_hom_naturality S.g e rfl).symm)
  f₂ := ShortComplex.homMk
    (S.X₁.extendCyclesIso e rfl).hom
    (S.X₂.extendCyclesIso e rfl).hom
    (S.X₃.extendCyclesIso e rfl).hom
    (by exact (HomologicalComplex.extendCyclesIso_hom_naturality S.f e rfl).symm)
    (by exact (HomologicalComplex.extendCyclesIso_hom_naturality S.g e rfl).symm)
  f₃ := ShortComplex.homMk
    (S.X₁.extendHomologyIso e rfl).hom
    (S.X₂.extendHomologyIso e rfl).hom
    (S.X₃.extendHomologyIso e rfl).hom
    (by exact (HomologicalComplex.extendHomologyIso_hom_naturality S.f e rfl).symm)
    (by exact (HomologicalComplex.extendHomologyIso_hom_naturality S.g e rfl).symm)
  comm₀₁ := by
    ext <;> exact HomologicalComplex.extendHomologyIso_hom_homologyι _ e rfl
  comm₁₂ := by
    ext <;> exact (a3sv_extend_opcyclesToCycles _ e rfl rfl).symm
  comm₂₃ := by
    ext <;> exact (HomologicalComplex.homologyπ_extendHomologyIso_hom _ e rfl).symm

/-- IntersectionProductSV: extension along a complex-shape embedding preserves
short exact sequences of complexes. -/
theorem a3sv_extend_shortExact
    {D : Type u} [Category D] [Abelian D]
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (S : ShortComplex (HomologicalComplex D c)) (hS : S.ShortExact)
    (e : c.Embedding c') : (S.map (e.extendFunctor D)).ShortExact := by
  letI := hS.mono_f
  letI := hS.epi_g
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j'
  by_cases hj : ∃ j, e.f j = j'
  · obtain ⟨j, hj⟩ := hj
    exact (ShortComplex.shortExact_iff_of_iso
      (S.mapNatIso (e.extendFunctorCompEvalIso D hj))).mpr
        (hS.map (HomologicalComplex.eval D c j))
  · have hz (K : HomologicalComplex D c) : IsZero ((K.extend e).X j') :=
      K.isZero_extend_X e j' (fun j h => hj ⟨j, h⟩)
    exact
      { exact := ShortComplex.exact_of_isZero_X₂ _ (hz S.X₂)
        mono_f := (hz S.X₁).mono _
        epi_g := (hz S.X₃).epi _ }

/-- IntersectionProductSV: extension preserves homology connecting maps under
the canonical homology comparisons. -/
theorem a3sv_extend_delta
    {D : Type u} [Category D] [Abelian D]
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (S : ShortComplex (HomologicalComplex D c)) (hS : S.ShortExact)
    (e : c.Embedding c') (hE : (S.map (e.extendFunctor D)).ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    hE.δ (e.f i) (e.f j) (e.rel hij) ≫ (S.X₁.extendHomologyIso e rfl).hom =
      (S.X₃.extendHomologyIso e rfl).hom ≫ hS.δ i j hij :=
  ShortComplex.SnakeInput.naturality_δ (a3sv_extendSnakeInput S hS e hE i j hij)

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: extending a cokernel complex and then taking homology
agrees with the homology of the cokernel of the extended map. -/
def a3sv_extendCokernelHomologyIso
    {D : Type u} [Category D] [Abelian D]
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (e : c.Embedding c') [PreservesColimitsOfShape WalkingParallelPair (e.extendFunctor D)]
    {X Y : HomologicalComplex D c} (f : X ⟶ Y) (i : ι) {i' : ι'} (hi : e.f i = i') :
    (cokernel ((e.extendFunctor D).map f)).homology i' ≅ (cokernel f).homology i :=
  (HomologicalComplex.homologyMapIso (PreservesCokernel.iso (e.extendFunctor D) f)
    i').symm ≪≫ (cokernel f).extendHomologyIso e hi

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the quotient connecting map commutes with extension
under the canonical cokernel and homology comparisons. -/
theorem a3sv_extendCokernelHomologyIso_delta
    {D : Type u} [Category D] [Abelian D]
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (e : c.Embedding c') [PreservesColimitsOfShape WalkingParallelPair (e.extendFunctor D)]
    {X Y Z : HomologicalComplex D c} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Mono f] [Mono g] [Mono ((e.extendFunctor D).map f)] [Mono ((e.extendFunctor D).map g)]
    (i j : ι) (hij : c.Rel i j) {i' j' : ι'}
    (hi : e.f i = i') (hj : e.f j = j') :
    (a3sv_extendCokernelHomologyIso e g i hi).inv ≫
      (a3sv_cokernelCompShortComplex_shortExact
        ((e.extendFunctor D).map f) ((e.extendFunctor D).map g)).δ
          i' j' (by rw [← hi, ← hj]; exact e.rel hij) ≫
      (a3sv_extendCokernelHomologyIso e f j hj).hom =
        (a3sv_cokernelCompShortComplex_shortExact f g).δ i j hij := by
  subst i' j'
  let E := e.extendFunctor D
  let S := a3sv_cokernelCompShortComplex f g
  let hS := a3sv_cokernelCompShortComplex_shortExact f g
  let hE := a3sv_extend_shortExact S hS e
  let hT := a3sv_cokernelCompShortComplex_shortExact (E.map f) (E.map g)
  let φ := (a3sv_cokernelCompShortComplexMapIso E f g).hom
  have hn : hE.δ (e.f i) (e.f j) (e.rel hij) ≫
      (HomologicalComplex.homologyMapIso (PreservesCokernel.iso E f) (e.f j)).hom =
    (HomologicalComplex.homologyMapIso (PreservesCokernel.iso E g) (e.f i)).hom ≫
      hT.δ (e.f i) (e.f j) (e.rel hij) :=
    HomologicalComplex.HomologySequence.δ_naturality φ hE hT (e.f i) (e.f j) (e.rel hij)
  have he : hE.δ (e.f i) (e.f j) (e.rel hij) ≫
      ((cokernel f).extendHomologyIso e rfl).hom =
    ((cokernel g).extendHomologyIso e rfl).hom ≫ hS.δ i j hij :=
    a3sv_extend_delta S hS e hE i j hij
  dsimp only [a3sv_extendCokernelHomologyIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv]
  simp only [Category.assoc]
  rw [← reassoc_of% hn, Iso.hom_inv_id_assoc, he, Iso.inv_hom_id_assoc]

/-- IntersectionProductSV: extension by zero along the downward natural-number
embedding preserves parallel-pair colimits. -/
theorem a3sv_extendDownNat_preserves_parallelPair {B : Type u} [CommRing B] :
    PreservesColimitsOfShape WalkingParallelPair
      (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} B)) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ (fun j => by
    by_cases hj : ∃ i, ComplexShape.embeddingDownNat.f i = j
    · obtain ⟨i, hi⟩ := hj
      exact preservesColimitsOfShape_of_natIso
        (ComplexShape.embeddingDownNat.extendFunctorCompEvalIso (ModuleCat.{u} B) hi).symm
    · apply Functor.preservesColimitsOfShape_of_isZero _ _ _
      rw [IsZero.iff_id_eq_zero]
      apply NatTrans.ext
      funext K
      exact (K.isZero_extend_X ComplexShape.embeddingDownNat j
        (fun i hi => hj ⟨i, hi⟩)).eq_of_src _ _)

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the first page is vertical homology through
canonical quotient-cycle and extension comparisons. -/
def a3sv_totalColumnFirstPageColumnIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    ((a3sv_totalColumnSpectralSequence K).page 1).X ((p : ℤ), (q : ℤ)) ≅
      (K.X p).homology q := by
  letI := a3sv_extendDownNat_preserves_parallelPair (B := B)
  exact a3sv_totalColumnFirstPageCokernelIso K (p : ℤ) (q : ℤ) ≪≫
    a3sv_extendCokernelHomologyIso ComplexShape.embeddingDownNat
      ((a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p))) (p + q)
      (by change -((p + q : ℕ) : ℤ) = -(p : ℤ) - (q : ℤ); omega) ≪≫
    a3sv_columnQuotientHomologyIso K p q

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the first column differential is the spectral
connecting morphism between the two adjacent filtration intervals. -/
theorem a3sv_totalColumn_firstPage_d_eq {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    let S := a3sv_totalColumnSpectralObject K
    ((a3sv_totalColumnSpectralSequence K).page 1).d
        (((p + 1 : ℕ) : ℤ), (q : ℤ)) ((p : ℤ), (q : ℤ)) =
      (a3sv_totalColumnFirstPageIso K ((p + 1 : ℕ) : ℤ) (q : ℤ)).hom ≫ S.δ
        (homOfLE (show (p : ℤ) ≤ p + 1 by omega))
        (homOfLE (show ((p + 1 : ℕ) : ℤ) ≤ p + 2 by omega))
        (-((p + 1 : ℕ) : ℤ) - (q : ℤ)) (-(p : ℤ) - (q : ℤ)) (by omega) ≫
      (a3sv_totalColumnFirstPageIso K (p : ℤ) (q : ℤ)).inv := by
  letI := a3sv_homologicalFiltration_hasSpectralSequence
    (a3sv_totalColumnSpectralObject K)
  letI := a3sv_homologicalFiltration_firstPage
  dsimp only [a3sv_totalColumnSpectralSequence]
  dsimp only [a3sv_totalColumnFirstPageIso]
  convert CategoryTheory.Abelian.SpectralObject.spectralSequence_first_page_d_eq
    (a3sv_totalColumnSpectralObject K) a3sv_homologicalFiltrationData
    (((p + 1 : ℕ) : ℤ), (q : ℤ)) ((p : ℤ), (q : ℤ)) (by
      change ((((p + 1 : ℕ) : ℤ), (q : ℤ)) + (-1, 0)) =
        ((p : ℤ), (q : ℤ))
      ext <;> simp)
    (p : ℤ) ((p + 1 : ℕ) : ℤ) ((p + 2 : ℕ) : ℤ)
    rfl rfl (by dsimp [a3sv_homologicalFiltrationData]; omega)
      (-((p + 1 : ℕ) : ℤ) - (q : ℤ)) (-(p : ℤ) - (q : ℤ)) rfl (by omega) using 1 <;>
    simp <;> congr 1

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the first column differential is the connecting map
for the short exact sequence of the two consecutive quotient columns. -/
theorem a3sv_totalColumnFirstPageCokernel_d {B : Type} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{0} B) ℕ) ℕ) (p q : ℕ) :
    let F := a3sv_totalColumnExtendedFunctor K
    let f : (p : ℤ) ⟶ p + 1 := homOfLE (by omega)
    let g : ((p + 1 : ℕ) : ℤ) ⟶ p + 2 := homOfLE (by omega)
    (a3sv_totalColumnFirstPageCokernelIso K ((p + 1 : ℕ) : ℤ) (q : ℤ)).inv ≫
        ((a3sv_totalColumnSpectralSequence K).page 1).d
          (((p + 1 : ℕ) : ℤ), (q : ℤ)) ((p : ℤ), (q : ℤ)) ≫
        (a3sv_totalColumnFirstPageCokernelIso K (p : ℤ) (q : ℤ)).hom =
      (a3sv_cokernelCompShortComplex_shortExact (F.map f) (F.map g)).δ
        (-((p + 1 : ℕ) : ℤ) - (q : ℤ)) (-(p : ℤ) - (q : ℤ)) (by
          change -((p + 1 : ℕ) : ℤ) - (q : ℤ) + 1 = -(p : ℤ) - (q : ℤ)
          omega) := by
  dsimp only
  rw [a3sv_totalColumn_firstPage_d_eq]
  dsimp only [a3sv_totalColumnFirstPageCokernelIso, Iso.trans_hom, Iso.trans_inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hh := a3sv_filtration_quotient_delta (a3sv_totalColumnExtendedFunctor K)
    (homOfLE (show (p : ℤ) ≤ p + 1 by omega))
    (homOfLE (show ((p + 1 : ℕ) : ℤ) ≤ p + 2 by omega))
    (-((p + 1 : ℕ) : ℤ) - (q : ℤ)) (-(p : ℤ) - (q : ℤ)) (by omega)
  have hh' := congrArg (fun a =>
    (a3sv_mappingConeCokernelHomologyIso
      ((a3sv_totalColumnExtendedFunctor K).map
        (homOfLE (show ((p + 1 : ℕ) : ℤ) ≤ p + 2 by omega)))
      (-((p + 1 : ℕ) : ℤ) - (q : ℤ))).inv ≫ a) hh
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, a3sv_totalColumnSpectralObject,
    a3sv_totalColumnExtendedFunctor] using hh'

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the first spectral differential is the horizontal
map induced on vertical homology. -/
theorem a3sv_totalColumn_firstPage_horizontal {B : Type} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{0} B) ℕ) ℕ) (p q : ℕ) :
    (a3sv_totalColumnFirstPageColumnIso K (p + 1) q).inv ≫
      ((a3sv_totalColumnSpectralSequence K).page 1).d
        (((p + 1 : ℕ) : ℤ), (q : ℤ)) ((p : ℤ), (q : ℤ)) ≫
      (a3sv_totalColumnFirstPageColumnIso K p q).hom =
        HomologicalComplex.homologyMap (K.d (p + 1) p) q := by
  letI := a3sv_extendDownNat_preserves_parallelPair (B := B)
  let E := ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{0} B)
  let f := (a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p))
  let g := (a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ (p + 1)))
  haveI : Mono (E.map f) := a3sv_totalColumnExtendedFunctor_map_mono K
    (homOfLE (show (p : ℤ) ≤ p + 1 by omega))
  haveI : Mono (E.map g) := a3sv_totalColumnExtendedFunctor_map_mono K
    (homOfLE (show ((p + 1 : ℕ) : ℤ) ≤ p + 2 by omega))
  dsimp only [a3sv_totalColumnFirstPageColumnIso, Iso.trans_inv, Iso.trans_hom]
  simp only [Category.assoc]
  rw [reassoc_of% (a3sv_totalColumnFirstPageCokernel_d K p q)]
  have hh := a3sv_extendCokernelHomologyIso_delta ComplexShape.embeddingDownNat f g
    (p + 1 + q) (p + q) (by change p + q + 1 = p + 1 + q; omega)
    (show ComplexShape.embeddingDownNat.f (p + 1 + q) =
        -((p + 1 : ℕ) : ℤ) - (q : ℤ) by change -((p + 1 + q : ℕ) : ℤ) = _; omega)
    (show ComplexShape.embeddingDownNat.f (p + q) = -(p : ℤ) - (q : ℤ) by
      change -((p + q : ℕ) : ℤ) = _; omega)
  rw [reassoc_of% hh]
  exact a3sv_columnQuotientHomologyIso_delta K p q

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the first column-filtration page vanishes in
negative columns. -/
theorem a3sv_totalColumnFirstPage_isZero_of_neg_column {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q : ℤ) (hp : p < 0) :
    IsZero (((a3sv_totalColumnSpectralSequence K).page 1).X (p, q)) := by
  let f : p ⟶ p + 1 := homOfLE (by omega)
  let a : p.toNat ⟶ (p + 1).toNat :=
    homOfLE (Int.toNat_le_toNat (show p ≤ p + 1 by omega))
  have ha : a = eqToHom (show p.toNat = (p + 1).toNat by omega) := Subsingleton.elim _ _
  haveI : IsIso a := by rw [ha]; infer_instance
  haveI : IsIso ((a3sv_totalColumnExtendedFunctor K).map f) := by
    change IsIso ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} B)).map
      ((a3sv_totalColumnFunctor K).map a))
    infer_instance
  apply IsZero.of_iso _ (a3sv_totalColumnFirstPageCokernelIso K p q)
  exact (HomologicalComplex.homologyFunctor (ModuleCat.{u} B) (ComplexShape.up ℤ)
    (-p - q)).map_isZero (isZero_cokernel_of_epi ((a3sv_totalColumnExtendedFunctor K).map f))

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the first column-filtration page vanishes in
negative rows above every natural-number column. -/
theorem a3sv_totalColumnFirstPage_isZero_of_neg_row {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p : ℕ) (q : ℤ) (hq : q < 0) :
    IsZero (((a3sv_totalColumnSpectralSequence K).page 1).X ((p : ℤ), q)) := by
  letI := a3sv_extendDownNat_preserves_parallelPair (B := B)
  let E := ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} B)
  let f := (a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p))
  let C := cokernel f
  apply IsZero.of_iso _ (a3sv_totalColumnFirstPageCokernelIso K (p : ℤ) q)
  change IsZero ((cokernel (E.map f)).homology (-(p : ℤ) - q))
  apply IsZero.of_iso _
    (HomologicalComplex.homologyMapIso (PreservesCokernel.iso E f).symm (-(p : ℤ) - q))
  apply ((C.extend ComplexShape.embeddingDownNat).sc (-(p : ℤ) - q)).isZero_homology_of_isZero_X₂
  change IsZero ((C.extend ComplexShape.embeddingDownNat).X (-(p : ℤ) - q))
  by_cases h : ∃ n, ComplexShape.embeddingDownNat.f n = -(p : ℤ) - q
  · obtain ⟨n, hn⟩ := h
    apply IsZero.of_iso _ (C.extendXIso ComplexShape.embeddingDownNat hn)
    apply a3sv_totalColumnTransitionCokernel_isZero_of_lt K p n
    change -(n : ℤ) = -(p : ℤ) - q at hn
    omega
  · exact C.isZero_extend_X ComplexShape.embeddingDownNat (-(p : ℤ) - q)
      (fun n hn => h ⟨n, hn⟩)

/-- IntersectionProductSV: the first-page comparisons intertwine adjacent
horizontal differentials. -/
theorem a3sv_totalColumn_firstPage_horizontal_comm {B : Type} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{0} B) ℕ) ℕ) (p q : ℕ) :
    (a3sv_totalColumnFirstPageColumnIso K (p + 1) q).hom ≫
      HomologicalComplex.homologyMap (K.d (p + 1) p) q =
    ((a3sv_totalColumnSpectralSequence K).page 1).d
      (((p + 1 : ℕ) : ℤ), (q : ℤ)) ((p : ℤ), (q : ℤ)) ≫
      (a3sv_totalColumnFirstPageColumnIso K p q).hom := by
  have h := congrArg (fun a =>
    (a3sv_totalColumnFirstPageColumnIso K (p + 1) q).hom ≫ a)
    (a3sv_totalColumn_firstPage_horizontal K p q)
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h.symm

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the second column-filtration page is horizontal
homology of vertical homology, including the boundary column. -/
def a3sv_totalColumnSecondPageIso {B : Type} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{0} B) ℕ) ℕ) (p q : ℕ) :
    ((a3sv_totalColumnSpectralSequence K).page 2).X ((p : ℤ), (q : ℤ)) ≅
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} B) (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homology p := by
  let P := (a3sv_totalColumnSpectralSequence K).page 1
  let R := ((HomologicalComplex.homologyFunctor (ModuleCat.{0} B) (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj K
  refine ((a3sv_totalColumnSpectralSequence K).iso 1 2 ((p : ℤ), (q : ℤ)) rfl).symm ≪≫ ?_
  cases p with
  | succ p =>
    let i : ℤ × ℤ := (((p + 2 : ℕ) : ℤ), (q : ℤ))
    let j : ℤ × ℤ := (((p + 1 : ℕ) : ℤ), (q : ℤ))
    let k : ℤ × ℤ := ((p : ℤ), (q : ℤ))
    let e : P.sc' i j k ≅ R.sc' (p + 2) (p + 1) p :=
      ShortComplex.isoMk (a3sv_totalColumnFirstPageColumnIso K (p + 2) q)
        (a3sv_totalColumnFirstPageColumnIso K (p + 1) q)
        (a3sv_totalColumnFirstPageColumnIso K p q)
        (by exact a3sv_totalColumn_firstPage_horizontal_comm K (p + 1) q)
        (by exact a3sv_totalColumn_firstPage_horizontal_comm K p q)
    refine P.homologyIsoSc' i j k ?_ ?_ ≪≫ ShortComplex.homologyMapIso e ≪≫
      (R.homologyIsoSc' (p + 2) (p + 1) p ?_ ?_).symm
    · apply ComplexShape.prev_eq'
      change ((((p + 2 : ℕ) : ℤ), (q : ℤ)) + (-1, 1 - 1)) =
        (((p + 1 : ℕ) : ℤ), (q : ℤ))
      ext <;> dsimp <;> omega
    · apply ComplexShape.next_eq'
      change ((((p + 1 : ℕ) : ℤ), (q : ℤ)) + (-1, 1 - 1)) = ((p : ℤ), (q : ℤ))
      ext <;> dsimp <;> omega
    · simp [ChainComplex.prev]
    · exact ChainComplex.next_nat_succ p
  | zero =>
    let i : ℤ × ℤ := (1, (q : ℤ))
    let j : ℤ × ℤ := (0, (q : ℤ))
    let k : ℤ × ℤ := (-1, (q : ℤ))
    let φ : P.sc' i j k ⟶ R.sc' 1 0 0 :=
      ShortComplex.homMk (a3sv_totalColumnFirstPageColumnIso K 1 q).hom
        (a3sv_totalColumnFirstPageColumnIso K 0 q).hom 0
        (by exact a3sv_totalColumn_firstPage_horizontal_comm K 0 q)
        (by
          change (a3sv_totalColumnFirstPageColumnIso K 0 q).hom ≫ R.d 0 0 = P.d j k ≫ 0
          rw [R.shape 0 0 (by simp), comp_zero, comp_zero])
    haveI : Epi φ.τ₁ := by change Epi (a3sv_totalColumnFirstPageColumnIso K 1 q).hom; infer_instance
    haveI : IsIso φ.τ₂ := by change IsIso (a3sv_totalColumnFirstPageColumnIso K 0 q).hom; infer_instance
    haveI : Mono φ.τ₃ :=
      (a3sv_totalColumnFirstPage_isZero_of_neg_column K (-1) (q : ℤ) (by omega)).mono _
    refine P.homologyIsoSc' i j k ?_ ?_ ≪≫ asIso (ShortComplex.homologyMap φ) ≪≫
      (R.homologyIsoSc' 1 0 0 ?_ ?_).symm
    · apply ComplexShape.prev_eq'
      change ((1, (q : ℤ)) + (-1, 1 - 1)) = (0, (q : ℤ))
      ext <;> simp
    · apply ComplexShape.next_eq'
      change ((0, (q : ℤ)) + (-1, 1 - 1)) = (-1, (q : ℤ))
      ext <;> simp
    · exact ChainComplex.prev ℕ 0
    · exact ChainComplex.next_nat_zero

/-- IntersectionProductSV: the second column-filtration page vanishes outside
the first quadrant. -/
theorem a3sv_totalColumnSecondPage_isZero_of_negative {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q : ℤ) (hpq : p < 0 ∨ q < 0) :
    IsZero (((a3sv_totalColumnSpectralSequence K).page 2).X (p, q)) := by
  apply IsZero.of_iso _ ((a3sv_totalColumnSpectralSequence K).iso 1 2 (p, q) rfl).symm
  apply (((a3sv_totalColumnSpectralSequence K).page 1).sc (p, q)).isZero_homology_of_isZero_X₂
  rcases hpq with hp | hq
  · exact a3sv_totalColumnFirstPage_isZero_of_neg_column K p q hp
  · by_cases hp : p < 0
    · exact a3sv_totalColumnFirstPage_isZero_of_neg_column K p q hp
    · have hp' : (p.toNat : ℤ) = p := Int.toNat_of_nonneg (le_of_not_gt hp)
      rw [← hp']
      exact a3sv_totalColumnFirstPage_isZero_of_neg_row K p.toNat q hq

/-- IntersectionProductSV: finite length and a fixed finite support persist
from any chosen page through all later pages. -/
theorem a3sv_spectralSequence_finite_after {B : Type u} [CommRing B] {ι : Type*}
    {c : ℤ → ComplexShape ι} {r₀ : ℤ}
    (E : SpectralSequence (ModuleCat.{u} B) c r₀)
    (r : ℤ) (hr : r₀ ≤ r) (s : Finset ι)
    (hfinite : ∀ i ∈ s, Module.length B ((E.page r hr).X i) ≠ ⊤)
    (hbounded : ∀ i ∉ s, IsZero ((E.page r hr).X i)) (k : ℕ) :
    (∀ i ∈ s, Module.length B ((E.page (r + k) (by omega)).X i) ≠ ⊤) ∧
      (∀ i ∉ s, IsZero ((E.page (r + k) (by omega)).X i)) := by
  induction k with
  | zero =>
    constructor
    · intro i hi
      rw [← (E.pageXIsoOfEq i r (r + (0 : ℕ)) (by omega) hr).toLinearEquiv.length_eq]
      exact hfinite i hi
    · intro i hi
      exact IsZero.of_iso (hbounded i hi)
        (E.pageXIsoOfEq i r (r + (0 : ℕ)) (by omega) hr).symm
  | succ k ih =>
    have h := a3sv_spectralSequence_page_finite E (r + k) (by omega) s ih.1 ih.2
    constructor
    · intro i hi
      rw [← (E.pageXIsoOfEq i (r + k + 1) (r + (k + 1 : ℕ))
        (by omega) (by omega)).toLinearEquiv.length_eq]
      exact h.1 i hi
    · intro i hi
      exact IsZero.of_iso (h.2 i hi)
        (E.pageXIsoOfEq i (r + k + 1) (r + (k + 1 : ℕ)) (by omega) (by omega)).symm

/-- IntersectionProductSV: a finite-length spectral Euler sum can be started
at any page with finite support. -/
theorem a3sv_spectralSequence_euler_from {B : Type u} [CommRing B] {ι : Type*}
    {c : ℤ → ComplexShape ι} {r₀ : ℤ}
    (E : SpectralSequence (ModuleCat.{u} B) c r₀)
    (r : ℤ) (hr : r₀ ≤ r) (s : Finset ι) (sign : ι → ℤ)
    (hsign : ∀ t, r ≤ t → ∀ i j, (c t).Rel i j → sign i = -sign j)
    (hfinite : ∀ i ∈ s, Module.length B ((E.page r hr).X i) ≠ ⊤)
    (hbounded : ∀ i ∉ s, IsZero ((E.page r hr).X i)) (k : ℕ) :
    (∑ i ∈ s, sign i * ((Module.length B ((E.page (r + k) (by omega)).X i)).toNat : ℤ)) =
      ∑ i ∈ s, sign i * ((Module.length B ((E.page r hr).X i)).toNat : ℤ) := by
  let E' : SpectralSequence (ModuleCat.{u} B) c r :=
    { page t ht := E.page t (hr.trans ht)
      iso t t' i htt' ht := E.iso t t' i htt' (hr.trans ht) }
  exact a3sv_spectralSequence_euler E' s sign hsign hfinite hbounded k

/-- IntersectionProductSV: a triangular degree sum of a rectangularly
supported function equals its rectangular double sum. -/
theorem a3sv_triangle_sum_eq_rectangle (F : ℕ → ℕ → ℤ) (m n : ℕ)
    (hz : ∀ p q, m < p ∨ n < q → F p q = 0) :
    (∑ i ∈ Finset.range (m + n + 1), ∑ p ∈ Finset.range (i + 1), F p (i - p)) =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (n + 1), F p q := by
  rw [Finset.sum_sigma' (Finset.range (m + n + 1))
      (fun i => Finset.range (i + 1)) (fun i p => F p (i - p)),
    ← Finset.sum_product' (Finset.range (m + 1)) (Finset.range (n + 1)) F]
  refine Finset.sum_bij_ne_zero (fun a _ _ => (a.2, a.1 - a.2)) ?_ ?_ ?_ ?_
  · intro a ha hF
    have hp : a.2 ≤ m := by
      by_contra h
      exact hF (hz _ _ (Or.inl (by omega)))
    have hq : a.1 - a.2 ≤ n := by
      by_contra h
      exact hF (hz _ _ (Or.inr (by omega)))
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · rintro ⟨i, p⟩ hi hFi ⟨j, q⟩ hj hFj he
    simp only [Finset.mem_sigma, Finset.mem_range] at hi hj
    have hpq : p = q := congrArg Prod.fst he
    have hs : i - p = j - q := congrArg Prod.snd he
    exact Sigma.ext (by change i = j; omega) (heq_of_eq hpq)
  · rintro ⟨p, q⟩ hpq hF
    simp only [Finset.mem_product, Finset.mem_range] at hpq
    refine ⟨⟨p + q, p⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · simpa using hF
    · simp
  · intro a ha hF
    rfl

/-- IntersectionProductSV: the integer bidegrees in a bounded first-quadrant rectangle. -/
def a3sv_columnRectangle (m n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (n + 1))).map
    ⟨fun pq => ((pq.1 : ℤ), (pq.2 : ℤ)), by
      intro a b h
      apply Prod.ext
      · exact Int.ofNat.inj (congrArg Prod.fst h)
      · exact Int.ofNat.inj (congrArg Prod.snd h)⟩

/-- IntersectionProductSV: membership of a natural bidegree in the column rectangle. -/
theorem a3sv_mem_columnRectangle (m n p q : ℕ) :
    ((p : ℤ), (q : ℤ)) ∈ a3sv_columnRectangle m n ↔ p ≤ m ∧ q ≤ n := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_map.mp h
    have ha : a = p := Int.ofNat.inj (congrArg Prod.fst he)
    have hb : b = q := Int.ofNat.inj (congrArg Prod.snd he)
    subst a; subst b
    simpa only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] using hab
  · intro h
    apply Finset.mem_map.mpr
    refine ⟨(p, q), ?_, rfl⟩
    simpa only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] using h

/-- IntersectionProductSV: summation over the integer column rectangle is the
corresponding natural-number double sum. -/
theorem a3sv_columnRectangle_sum (m n : ℕ) (f : ℤ × ℤ → ℤ) :
    (∑ i ∈ a3sv_columnRectangle m n, f i) =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (n + 1), f ((p : ℤ), (q : ℤ)) := by
  simp only [a3sv_columnRectangle, Finset.sum_map, Finset.sum_product]
  rfl

/-- IntersectionProductSV: the first total-column differential factors through
the packaged homology map of consecutive filtration cones. -/
theorem a3sv_totalColumn_firstPage_d_factorization {B : Type} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{0} B) ℕ) ℕ) (p q : ℕ) :
    let F := a3sv_totalColumnExtendedFunctor K
    let f : (p : ℤ) ⟶ p + 1 := homOfLE (by omega)
    let g : ((p + 1 : ℕ) : ℤ) ⟶ p + 2 := homOfLE (by omega)
    ((a3sv_totalColumnSpectralSequence K).page 1).d
        (((p + 1 : ℕ) : ℤ), (q : ℤ)) ((p : ℤ), (q : ℤ)) =
      (a3sv_totalColumnFirstPageIso K ((p + 1 : ℕ) : ℤ) (q : ℤ)).hom ≫
        a3sv_mappingConePrecompHomologyMap F f g
          (-((p + 1 : ℕ) : ℤ) - (q : ℤ)) (-(p : ℤ) - (q : ℤ)) (by omega) ≫
      (a3sv_totalColumnFirstPageIso K (p : ℤ) (q : ℤ)).inv := by
  dsimp only
  rw [a3sv_totalColumn_firstPage_d_eq]
  rw [a3sv_totalColumn_delta_factorization]
  congr 1

/-- IntersectionProductSV: the first total-column differential transported to
the vertical homology of adjacent bicomplex columns. -/
def a3sv_totalColumnVerticalHomologyDifferential {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    (K.X (p + 1)).homology q ⟶ (K.X p).homology q :=
  (a3sv_totalColumnFirstPageColumnIso K (p + 1) q).inv ≫
    ((a3sv_totalColumnSpectralSequence K).page 1).d
      (((p + 1 : ℕ) : ℤ), (q : ℤ)) ((p : ℤ), (q : ℤ)) ≫
    (a3sv_totalColumnFirstPageColumnIso K p q).hom

/-- IntersectionProductSV: each component of the inclusion into the total complex is the submodule subtype map. -/
theorem a3sv_totalColumnInclusion_f {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p i : ℕ) :
    (a3sv_totalColumnInclusion K p).f i =
      ModuleCat.ofHom (a3sv_totalColumnFiltration K i p).subtype := rfl

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the column filtration inclusions form a cocone over the filtration functor. -/
theorem a3sv_totalColumnFunctorInclusion_naturality {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q : ℕ) (hpq : p ≤ q) :
    (a3sv_totalColumnFunctor K).map (homOfLE hpq) ≫
      (a3sv_totalColumnFunctorObjIso K q).hom ≫ a3sv_totalColumnInclusion K q =
    (a3sv_totalColumnFunctorObjIso K p).hom ≫ a3sv_totalColumnInclusion K p := by
  apply HomologicalComplex.Hom.ext
  funext i
  rewrite [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, a3sv_totalColumnFunctorObjIso_hom_f,
    a3sv_totalColumnFunctorObjIso_hom_f, a3sv_totalColumnFunctor_map_f,
    a3sv_totalColumnInclusion_f, a3sv_totalColumnInclusion_f]
  have h (M : ModuleCat.{u} B) (S T : Submodule B M) (hST : S ≤ T) :
      ModuleCat.ofHom (Submodule.inclusion hST) ≫ 𝟙 (ModuleCat.of B T) ≫
        ModuleCat.ofHom T.subtype =
      𝟙 (ModuleCat.of B S) ≫ ModuleCat.ofHom S.subtype := by
    ext x
    rfl
  exact h _ _ _ _

set_option backward.isDefEq.respectTransparency false in
open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: maps of column intervals with zero lower endpoint induce the homology maps of filtration inclusions. -/
theorem a3sv_totalColumnIntervalHomologyIso_naturality {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q r : ℤ) (hpq : p ≤ q) (hqr : q ≤ r) (hp : p ≤ 0) (i : ℕ) :
    ((a3sv_totalColumnSpectralObject K).H (-(i : ℤ))).map
        (twoδ₂Toδ₁ (homOfLE hpq) (homOfLE hqr) (homOfLE (hpq.trans hqr)) rfl) ≫
      (a3sv_totalColumnIntervalHomologyIso K p r (hpq.trans hqr) hp i).hom =
    (a3sv_totalColumnIntervalHomologyIso K p q hpq hp i).hom ≫
      HomologicalComplex.homologyMap
        ((a3sv_totalColumnFunctor K).map (homOfLE (Int.toNat_le_toNat hqr))) i := by
  let F := (show Monotone Int.toNat from fun _ _ h => Int.toNat_le_toNat h).functor ⋙
    a3sv_totalColumnFunctor K ⋙ ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} B)
  have hz : IsZero (F.obj p) := by
    change IsZero ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} B)).obj
      ((a3sv_totalColumnFunctor K).obj p.toNat))
    rw [Int.toNat_eq_zero.mpr hp]
    exact (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} B)).map_isZero
      (IsZero.of_iso (a3sv_totalColumnComplex_zero K) (a3sv_totalColumnFunctorObjIso K 0))
  dsimp only [a3sv_totalColumnIntervalHomologyIso, Iso.trans_hom, a3sv_totalColumnSpectralObject]
  rw [← Category.assoc, a3sv_spectralIntervalFromZeroIso_naturality (hf := hz)]
  simp only [Category.assoc]
  congr 1
  exact HomologicalComplex.extendHomologyIso_hom_naturality
    ((a3sv_totalColumnFunctor K).map (homOfLE (Int.toNat_le_toNat hqr)))
    ComplexShape.embeddingDownNat rfl

open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: an interval containing the entire bounded column filtration computes total-complex homology. -/
def a3sv_totalColumnIntervalTotalHomologyIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (m : ℕ) (hK : ∀ a, m < a → IsZero (K.X a))
    (p q : ℤ) (hpq : p ≤ q) (hp : p ≤ 0) (hmq : m < q.toNat) (i : ℕ) :
    ((a3sv_totalColumnSpectralObject K).H (-(i : ℤ))).obj (mk₁ (homOfLE hpq)) ≅
      (HomologicalComplex₂.total K (ComplexShape.down ℕ)).homology i := by
  letI := a3sv_totalColumnInclusion_isIso_of_bound K m q.toNat hmq hK
  exact a3sv_totalColumnIntervalHomologyIso K p q hpq hp i ≪≫
    HomologicalComplex.homologyMapIso (a3sv_totalColumnFunctorObjIso K q.toNat) i ≪≫
      HomologicalComplex.homologyMapIso (asIso (a3sv_totalColumnInclusion K q.toNat)) i

/-- IntersectionProductSV: an interval whose upper endpoint exhausts the
three terms around one total degree computes homology in that degree. -/
def a3sv_totalColumnIntervalDegreeHomologyIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q : ℤ) (hpq : p ≤ q) (hp : p ≤ 0) (i : ℕ) (hiq : i + 1 < q.toNat) :
    ((a3sv_totalColumnSpectralObject K).H (-(i : ℤ))).obj
        (CategoryTheory.ComposableArrows.mk₁ (homOfLE hpq)) ≅
      (HomologicalComplex₂.total K (ComplexShape.down ℕ)).homology i := by
  letI := a3sv_totalColumnInclusion_homologyMap_isIso K q.toNat i hiq
  exact a3sv_totalColumnIntervalHomologyIso K p q hpq hp i ≪≫
    HomologicalComplex.homologyMapIso (a3sv_totalColumnFunctorObjIso K q.toNat) i ≪≫
      asIso (HomologicalComplex.homologyMap
        (a3sv_totalColumnInclusion K q.toNat) i)

set_option backward.isDefEq.respectTransparency false in
open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: an interval map into an exhaustive column interval is the homology map of the column inclusion. -/
theorem a3sv_totalColumnIntervalTotalHomologyIso_naturality {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (m : ℕ) (hK : ∀ a, m < a → IsZero (K.X a))
    (p q r : ℤ) (hpq : p ≤ q) (hqr : q ≤ r) (hp : p ≤ 0)
    (hmr : m < r.toNat) (i : ℕ) :
    ((a3sv_totalColumnSpectralObject K).H (-(i : ℤ))).map
        (twoδ₂Toδ₁ (homOfLE hpq) (homOfLE hqr) (homOfLE (hpq.trans hqr)) rfl) ≫
      (a3sv_totalColumnIntervalTotalHomologyIso K m hK p r (hpq.trans hqr) hp hmr i).hom =
    (a3sv_totalColumnIntervalHomologyIso K p q hpq hp i).hom ≫
      HomologicalComplex.homologyMap (a3sv_totalColumnFunctorObjIso K q.toNat).hom i ≫
      HomologicalComplex.homologyMap (a3sv_totalColumnInclusion K q.toNat) i := by
  dsimp only [a3sv_totalColumnIntervalTotalHomologyIso, Iso.trans_hom,
    HomologicalComplex.homologyMapIso_hom, asIso_hom]
  rw [← Category.assoc, ← Category.assoc,
    a3sv_totalColumnIntervalHomologyIso_naturality]
  have h := congrArg (fun f => HomologicalComplex.homologyMap f i)
    (a3sv_totalColumnFunctorInclusion_naturality K q.toNat r.toNat
      (Int.toNat_le_toNat hqr))
  simp only [HomologicalComplex.homologyMap_comp, Category.assoc] at h ⊢
  simpa only [HomologicalComplex.homologyMapIso_hom, asIso_hom] using
    congrArg ((a3sv_totalColumnIntervalHomologyIso K p q hpq hp i).hom ≫ ·) h

set_option backward.isDefEq.respectTransparency false in
open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: a map into a degreewise exhaustive interval agrees
with the homology map of the column inclusion. -/
theorem a3sv_totalColumnIntervalDegreeHomologyIso_naturality
    {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q r : ℤ) (hpq : p ≤ q) (hqr : q ≤ r) (hp : p ≤ 0)
    (i : ℕ) (hir : i + 1 < r.toNat) :
    ((a3sv_totalColumnSpectralObject K).H (-(i : ℤ))).map
        (twoδ₂Toδ₁ (homOfLE hpq) (homOfLE hqr)
          (homOfLE (hpq.trans hqr)) rfl) ≫
      (a3sv_totalColumnIntervalDegreeHomologyIso K p r
        (hpq.trans hqr) hp i hir).hom =
    (a3sv_totalColumnIntervalHomologyIso K p q hpq hp i).hom ≫
      HomologicalComplex.homologyMap
        (a3sv_totalColumnFunctorObjIso K q.toNat).hom i ≫
      HomologicalComplex.homologyMap
        (a3sv_totalColumnInclusion K q.toNat) i := by
  dsimp only [a3sv_totalColumnIntervalDegreeHomologyIso, Iso.trans_hom,
    HomologicalComplex.homologyMapIso_hom, asIso_hom]
  rw [← Category.assoc, ← Category.assoc,
    a3sv_totalColumnIntervalHomologyIso_naturality]
  have h := congrArg (fun f => HomologicalComplex.homologyMap f i)
    (a3sv_totalColumnFunctorInclusion_naturality K q.toNat r.toNat
      (Int.toNat_le_toNat hqr))
  simp only [HomologicalComplex.homologyMap_comp, Category.assoc] at h ⊢
  simpa only [HomologicalComplex.homologyMapIso_hom] using
    congrArg ((a3sv_totalColumnIntervalHomologyIso K p q hpq hp i).hom ≫ ·) h

open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: the image of a column interval inside an exhaustive interval is the induced homology filtration. -/
theorem a3sv_totalColumnInterval_range {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (m : ℕ) (hK : ∀ a, m < a → IsZero (K.X a))
    (p q r : ℤ) (hpq : p ≤ q) (hqr : q ≤ r) (hp : p ≤ 0)
    (hmr : m < r.toNat) (i : ℕ) :
    (((a3sv_totalColumnSpectralObject K).H (-(i : ℤ))).map
      (twoδ₂Toδ₁ (homOfLE hpq) (homOfLE hqr) (homOfLE (hpq.trans hqr)) rfl)).hom.range.map
        (a3sv_totalColumnIntervalTotalHomologyIso K m hK p r (hpq.trans hqr) hp hmr i).hom.hom =
    a3sv_homologyFiltration (HomologicalComplex₂.total K (ComplexShape.down ℕ))
      i (a3sv_totalColumnFiltration K i) q.toNat := by
  have he : (a3sv_totalColumnIntervalHomologyIso K p q hpq hp i).hom.hom.range = ⊤ :=
    LinearMap.range_eq_top.mpr
      (a3sv_totalColumnIntervalHomologyIso K p q hpq hp i).toLinearEquiv.surjective
  have hq : (HomologicalComplex.homologyMap
      (a3sv_totalColumnFunctorObjIso K q.toNat).hom i).hom.range = ⊤ :=
    LinearMap.range_eq_top.mpr
      (HomologicalComplex.homologyMapIso
        (a3sv_totalColumnFunctorObjIso K q.toNat) i).toLinearEquiv.surjective
  have h := congrArg (fun f => f.hom.range)
    (a3sv_totalColumnIntervalTotalHomologyIso_naturality K m hK p q r hpq hqr hp hmr i)
  rw [← a3sv_totalColumn_homologyMap_range K q.toNat i]
  simpa only [ModuleCat.hom_comp, LinearMap.range_comp, he, hq, Submodule.map_top] using h

open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: the image inside a degreewise exhaustive interval
is the induced filtration on total homology. -/
theorem a3sv_totalColumnIntervalDegree_range {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q r : ℤ) (hpq : p ≤ q) (hqr : q ≤ r) (hp : p ≤ 0)
    (i : ℕ) (hir : i + 1 < r.toNat) :
    (((a3sv_totalColumnSpectralObject K).H (-(i : ℤ))).map
      (twoδ₂Toδ₁ (homOfLE hpq) (homOfLE hqr)
        (homOfLE (hpq.trans hqr)) rfl)).hom.range.map
        (a3sv_totalColumnIntervalDegreeHomologyIso K p r
          (hpq.trans hqr) hp i hir).hom.hom =
    a3sv_homologyFiltration (HomologicalComplex₂.total K (ComplexShape.down ℕ))
      i (a3sv_totalColumnFiltration K i) q.toNat := by
  have he : (a3sv_totalColumnIntervalHomologyIso K p q hpq hp i).hom.hom.range = ⊤ :=
    LinearMap.range_eq_top.mpr
      (a3sv_totalColumnIntervalHomologyIso K p q hpq hp i).toLinearEquiv.surjective
  have hq : (HomologicalComplex.homologyMap
      (a3sv_totalColumnFunctorObjIso K q.toNat).hom i).hom.range = ⊤ :=
    LinearMap.range_eq_top.mpr
      (HomologicalComplex.homologyMapIso
        (a3sv_totalColumnFunctorObjIso K q.toNat) i).toLinearEquiv.surjective
  have h := congrArg (fun f => f.hom.range)
    (a3sv_totalColumnIntervalDegreeHomologyIso_naturality
      K p q r hpq hqr hp i hir)
  rw [← a3sv_totalColumn_homologyMap_range K q.toNat i]
  simpa only [ModuleCat.hom_comp, LinearMap.range_comp, he, hq,
    Submodule.map_top] using h

/-- IntersectionProductSV: an ambient linear equivalence transports quotients of submodules by their intersections with another submodule. -/
def a3sv_subquotientEquiv {B : Type u} [CommRing B]
    {M N : Type u} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (e : M ≃ₗ[B] N) (S T : Submodule B M) (S' T' : Submodule B N)
    (hS : S.map e.toLinearMap = S') (hT : T.map e.toLinearMap = T') :
    (T ⧸ S.comap T.subtype) ≃ₗ[B] (T' ⧸ S'.comap T'.subtype) := by
  let eT := e.ofSubmodules T T' hT
  apply Submodule.Quotient.equiv _ _ eT
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change e (y : M) ∈ S'
    rw [← hS]
    exact ⟨y, hy, rfl⟩
  · intro hx
    refine ⟨eT.symm x, ?_, eT.apply_symm_apply x⟩
    change ((eT.symm x : T) : M) ∈ S
    change (x : N) ∈ S' at hx
    rw [← hS] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have he : e ((eT.symm x : T) : M) = (x : N) :=
      congrArg Subtype.val (eT.apply_symm_apply x)
    rw [e.injective (he.trans hxy.symm)]
    exact hy

/-- IntersectionProductSV: a commutative square with invertible vertical maps transports the image submodule. -/
theorem a3sv_range_map_of_iso_square {B : Type u} [CommRing B]
    {M N M' N' : ModuleCat.{u} B} (f : M ⟶ N) (g : M' ⟶ N')
    (eM : M ≅ M') (eN : N ≅ N') (h : f ≫ eN.hom = eM.hom ≫ g) :
    f.hom.range.map eN.hom.hom = g.hom.range := by
  have he : eM.hom.hom.range = ⊤ :=
    LinearMap.range_eq_top.mpr eM.toLinearEquiv.surjective
  have hr := congrArg (fun k => k.hom.range) h
  simpa only [ModuleCat.hom_comp, LinearMap.range_comp, he, Submodule.map_top] using hr

/-- IntersectionProductSV: isomorphic diagrams of two linear maps have isomorphic image subquotients. -/
def a3sv_imageSubquotientIso {B : Type u} [CommRing B]
    {L M N L' M' N' : ModuleCat.{u} B}
    (a : L ⟶ M) (b : M ⟶ N) (a' : L' ⟶ M') (b' : M' ⟶ N')
    (eL : L ≅ L') (eM : M ≅ M') (eN : N ≅ N')
    (ha : a ≫ eM.hom = eL.hom ≫ a') (hb : b ≫ eN.hom = eM.hom ≫ b') :
    ModuleCat.of B (b.hom.range ⧸ (a.hom.range.map b.hom).comap b.hom.range.subtype) ≅
      ModuleCat.of B (b'.hom.range ⧸ (a'.hom.range.map b'.hom).comap b'.hom.range.subtype) := by
  have hab : (a ≫ b) ≫ eN.hom = eL.hom ≫ (a' ≫ b') := by
    rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc]
  have hS : (a.hom.range.map b.hom).map eN.hom.hom = a'.hom.range.map b'.hom := by
    simpa only [ModuleCat.hom_comp, LinearMap.range_comp] using
      a3sv_range_map_of_iso_square (a ≫ b) (a' ≫ b') eL eN hab
  exact (a3sv_subquotientEquiv eN.toLinearEquiv
    (a.hom.range.map b.hom) b.hom.range
    (a'.hom.range.map b'.hom) b'.hom.range hS
    (a3sv_range_map_of_iso_square b b' eM eN hb)).toModuleIso

set_option backward.isDefEq.respectTransparency false in
open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: a column spectral page beyond both filtration endpoints is a successive quotient of total homology. -/
def a3sv_totalColumnStablePageIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (m : ℕ) (hK : ∀ a, m < a → IsZero (K.X a))
    (r : ℤ) (hr : 1 ≤ r) (p i : ℕ)
    (hp : (p : ℤ) - r + 1 ≤ 0) (hmr : m < ((p : ℤ) + r).toNat) :
    ((a3sv_totalColumnSpectralSequence K).page r hr).X ((p : ℤ), (i : ℤ) - p) ≅
      a3sv_filteredHomologyPiece (HomologicalComplex₂.total K (ComplexShape.down ℕ))
        i (a3sv_totalColumnFiltration K i) p := by
  let S := a3sv_totalColumnSpectralObject K
  let t : ℤ := (p : ℤ) - r + 1
  let f : t ⟶ (p : ℤ) := homOfLE (by dsimp [t]; omega)
  let g : (p : ℤ) ⟶ (p : ℤ) + 1 := homOfLE (by omega)
  let h : (p : ℤ) + 1 ⟶ (p : ℤ) + r := homOfLE (by omega)
  let a := (S.H (-(i : ℤ))).map (twoδ₂Toδ₁ f g (f ≫ g) rfl)
  let b := (S.H (-(i : ℤ))).map (twoδ₂Toδ₁ (f ≫ g) h ((f ≫ g) ≫ h) rfl)
  let c := (S.H (-(i : ℤ))).map (twoδ₂Toδ₁ f (g ≫ h) (f ≫ g ≫ h) rfl)
  let T := HomologicalComplex₂.total K (ComplexShape.down ℕ)
  let H := a3sv_homologyFiltration T i (a3sv_totalColumnFiltration K i)
  let e := a3sv_totalColumnIntervalTotalHomologyIso K m hK t ((p : ℤ) + r)
    (by dsimp [t]; omega) hp hmr i
  have epage : ((a3sv_totalColumnSpectralSequence K).page r hr).X
      ((p : ℤ), (i : ℤ) - p) ≅
      ModuleCat.of B (b.hom.range ⧸ (a.hom.range.map b.hom).comap b.hom.range.subtype) := by
    have hn : -(p : ℤ) - ((i : ℤ) - p) = -(i : ℤ) := by omega
    have ee := a3sv_totalColumnPageImageIso K r hr (p : ℤ) ((i : ℤ) - p)
    dsimp only at ee
    rw [hn] at ee
    exact ee
  have hb : b.hom.range.map e.hom.hom = H (p + 1) := by
    have hn : ((p : ℤ) + 1).toNat = p + 1 := by omega
    have hh := a3sv_totalColumnInterval_range K m hK t ((p : ℤ) + 1)
      ((p : ℤ) + r) (by dsimp [t]; omega) (by omega) hp hmr i
    rw [hn] at hh
    exact hh
  have hc : c.hom.range.map e.hom.hom = H p := by
    have hh := a3sv_totalColumnInterval_range K m hK t (p : ℤ)
      ((p : ℤ) + r) (by dsimp [t]; omega) (by omega) hp hmr i
    rw [Int.toNat_natCast] at hh
    exact hh
  have hab : a ≫ b = c := by
    dsimp only [a, b, c]
    rw [← Functor.map_comp]
    congr 1
  have hs : (a.hom.range.map b.hom).map e.hom.hom = H p := by
    rw [← LinearMap.range_comp, ← ModuleCat.hom_comp, hab]
    exact hc
  refine epage ≪≫ (a3sv_subquotientEquiv e.toLinearEquiv
    (a.hom.range.map b.hom) b.hom.range (H p) (H (p + 1)) hs hb).toModuleIso ≪≫ ?_
  have ee := (a3sv_filteredHomologyPieceIso T i (a3sv_totalColumnFiltration K i) p).symm
  rw [Submodule.range_inclusion] at ee
  exact ee

set_option backward.isDefEq.respectTransparency false in
open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: a column page whose defining interval exhausts one
total degree is the corresponding filtered homology piece. -/
def a3sv_totalColumnStablePageDegreeIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (r : ℤ) (hr : 1 ≤ r) (p i : ℕ)
    (hp : (p : ℤ) - r + 1 ≤ 0)
    (hir : i + 1 < ((p : ℤ) + r).toNat) :
    ((a3sv_totalColumnSpectralSequence K).page r hr).X
        ((p : ℤ), (i : ℤ) - p) ≅
      a3sv_filteredHomologyPiece (HomologicalComplex₂.total K
        (ComplexShape.down ℕ)) i (a3sv_totalColumnFiltration K i) p := by
  let S := a3sv_totalColumnSpectralObject K
  let t : ℤ := (p : ℤ) - r + 1
  let f : t ⟶ (p : ℤ) := homOfLE (by dsimp [t]; omega)
  let g : (p : ℤ) ⟶ (p : ℤ) + 1 := homOfLE (by omega)
  let h : (p : ℤ) + 1 ⟶ (p : ℤ) + r := homOfLE (by omega)
  let a := (S.H (-(i : ℤ))).map (twoδ₂Toδ₁ f g (f ≫ g) rfl)
  let b := (S.H (-(i : ℤ))).map
    (twoδ₂Toδ₁ (f ≫ g) h ((f ≫ g) ≫ h) rfl)
  let c := (S.H (-(i : ℤ))).map
    (twoδ₂Toδ₁ f (g ≫ h) (f ≫ g ≫ h) rfl)
  let T := HomologicalComplex₂.total K (ComplexShape.down ℕ)
  let H := a3sv_homologyFiltration T i (a3sv_totalColumnFiltration K i)
  let e := a3sv_totalColumnIntervalDegreeHomologyIso K t ((p : ℤ) + r)
    (by dsimp [t]; omega) hp i hir
  have epage : ((a3sv_totalColumnSpectralSequence K).page r hr).X
      ((p : ℤ), (i : ℤ) - p) ≅
      ModuleCat.of B
        (b.hom.range ⧸ (a.hom.range.map b.hom).comap b.hom.range.subtype) := by
    have hn : -(p : ℤ) - ((i : ℤ) - p) = -(i : ℤ) := by omega
    have ee := a3sv_totalColumnPageImageIso K r hr (p : ℤ) ((i : ℤ) - p)
    dsimp only at ee
    rw [hn] at ee
    exact ee
  have hb : b.hom.range.map e.hom.hom = H (p + 1) := by
    have hn : ((p : ℤ) + 1).toNat = p + 1 := by omega
    have hh := a3sv_totalColumnIntervalDegree_range K t ((p : ℤ) + 1)
      ((p : ℤ) + r) (by dsimp [t]; omega) (by omega) hp i hir
    rw [hn] at hh
    exact hh
  have hc : c.hom.range.map e.hom.hom = H p := by
    have hh := a3sv_totalColumnIntervalDegree_range K t (p : ℤ)
      ((p : ℤ) + r) (by dsimp [t]; omega) (by omega) hp i hir
    rw [Int.toNat_natCast] at hh
    exact hh
  have hab : a ≫ b = c := by
    dsimp only [a, b, c]
    rw [← Functor.map_comp]
    congr 1
  have hs : (a.hom.range.map b.hom).map e.hom.hom = H p := by
    rw [← LinearMap.range_comp, ← ModuleCat.hom_comp, hab]
    exact hc
  refine epage ≪≫ (a3sv_subquotientEquiv e.toLinearEquiv
    (a.hom.range.map b.hom) b.hom.range (H p) (H (p + 1)) hs hb).toModuleIso ≪≫ ?_
  have ee := (a3sv_filteredHomologyPieceIso T i
    (a3sv_totalColumnFiltration K i) p).symm
  rw [Submodule.range_inclusion] at ee
  exact ee

/-- IntersectionProductSV: a finite-length stable column page computes the Euler characteristic of total homology. -/
theorem a3sv_totalEuler_eq_stablePage {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (m n : ℕ) (hK : ∀ a, m < a → IsZero (K.X a))
    (r : ℤ) (hr : 1 ≤ r) (hnr : (n : ℤ) < r) (hmr : (m : ℤ) < r)
    (hfinite : ∀ i ≤ n, ∀ p < i + 1, Module.length B
      (((a3sv_totalColumnSpectralSequence K).page r hr).X ((p : ℤ), (i : ℤ) - p)) ≠ ⊤) :
    a3i_complexEuler n (HomologicalComplex₂.total K (ComplexShape.down ℕ)) =
      ∑ i ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ i * ((Module.length B
          (((a3sv_totalColumnSpectralSequence K).page r hr).X
            ((p : ℤ), (i : ℤ) - p))).toNat : ℤ) := by
  have he (i p : ℕ) (hi : i ≤ n) (hp : p < i + 1) :
      Module.length B (((a3sv_totalColumnSpectralSequence K).page r hr).X
        ((p : ℤ), (i : ℤ) - p)) =
      Module.length B (a3sv_filteredHomologyPiece
        (HomologicalComplex₂.total K (ComplexShape.down ℕ)) i
        (a3sv_totalColumnFiltration K i) p) :=
    (a3sv_totalColumnStablePageIso K m hK r hr p i (by omega) (by omega)).toLinearEquiv.length_eq
  rw [a3sv_totalEuler_eq_filteredPieces K n (fun i hi p hp => by
    rw [← he i p hi hp]
    exact hfinite i hi p hp)]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro p hp
  rw [he i p (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi)
    (Finset.mem_range.mp hp)]

/-- IntersectionProductSV: a degreewise stable finite-length column page
computes the Euler characteristic of total homology in a bounded degree range. -/
theorem a3sv_totalEuler_eq_stablePage_degreewise {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (n : ℕ) (r : ℤ) (hr : 1 ≤ r) (hnr : (n : ℤ) + 1 < r)
    (hfinite : ∀ i ≤ n, ∀ p < i + 1, Module.length B
      (((a3sv_totalColumnSpectralSequence K).page r hr).X
        ((p : ℤ), (i : ℤ) - p)) ≠ ⊤) :
    a3i_complexEuler n (HomologicalComplex₂.total K (ComplexShape.down ℕ)) =
      ∑ i ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ i * ((Module.length B
          (((a3sv_totalColumnSpectralSequence K).page r hr).X
            ((p : ℤ), (i : ℤ) - p))).toNat : ℤ) := by
  have he (i p : ℕ) (hi : i ≤ n) (hp : p < i + 1) :
      Module.length B (((a3sv_totalColumnSpectralSequence K).page r hr).X
        ((p : ℤ), (i : ℤ) - p)) =
      Module.length B (a3sv_filteredHomologyPiece
        (HomologicalComplex₂.total K (ComplexShape.down ℕ)) i
        (a3sv_totalColumnFiltration K i) p) :=
    (a3sv_totalColumnStablePageDegreeIso K r hr p i
      (by omega) (by omega)).toLinearEquiv.length_eq
  rw [a3sv_totalEuler_eq_filteredPieces K n (fun i hi p hp => by
    rw [← he i p hi hp]
    exact hfinite i hi p hp)]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro p hp
  rw [he i p (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi)
    (Finset.mem_range.mp hp)]

/-- IntersectionProductSV: adjacent boundary contributions cancel in an
alternating sum, leaving only the upper boundary. -/
theorem a3sv_alternating_sum_terms (a h b : ℕ → ℤ) (n : ℕ)
    (h0 : a 0 = h 0 + b 0)
    (hs : ∀ i, i + 1 ≤ n → a (i + 1) = h (i + 1) + b (i + 1) + b i) :
    (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * a i) =
      (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * h i) + (-1) ^ n * b n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [Finset.sum_range_succ (n := n + 1), Finset.sum_range_succ (n := n + 1),
      ih (fun i hi => hs i (by omega)), hs n (by omega), pow_succ]
    ring


end HodgeLean.Adapters
