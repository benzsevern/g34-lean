module

public import HodgeLean.Adapters.IntersectionProductLocalAssemblyHomologyFiltration

@[expose] public section

/-! # Local intersection assembly: ColumnSpectralObject

Declarations extracted in their original order from `IntersectionProductLocalAssembly`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeLean.Adapters

universe u v w x

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the filtration induced on total homology equals
the image of the homology of each column subcomplex. -/
theorem a3sv_totalColumn_homologyMap_range {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p i : ℕ) :
    (HomologicalComplex.homologyMap (a3sv_totalColumnInclusion K p) i).hom.range =
      a3sv_homologyFiltration (HomologicalComplex₂.total K (ComplexShape.down ℕ))
        i (a3sv_totalColumnFiltration K i) p := by
  change _ = ((a3sv_totalColumnFiltration K i p).comap
    ((HomologicalComplex₂.total K (ComplexShape.down ℕ)).iCycles i).hom).map
      ((HomologicalComplex₂.total K (ComplexShape.down ℕ)).homologyπ i).hom
  have hr : ((a3sv_totalColumnComplex K p).homologyπ i).hom.range = ⊤ :=
    LinearMap.range_eq_top.mpr
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  have h := congrArg (fun f => f.hom.range)
    (HomologicalComplex.homologyπ_naturality (a3sv_totalColumnInclusion K p) i)
  simpa only [ModuleCat.hom_comp, LinearMap.range_comp, hr, Submodule.map_top,
    a3sv_totalColumn_cyclesMap_range] using h

/-- IntersectionProductSV: the Euler characteristic of total homology is the
sum of the signed lengths of its finite column filtration pieces. -/
theorem a3sv_totalEuler_eq_filteredPieces {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (n : ℕ)
    (hfinite : ∀ i ≤ n, ∀ p < i + 1, Module.length B
      (a3sv_filteredHomologyPiece (HomologicalComplex₂.total K (ComplexShape.down ℕ))
        i (a3sv_totalColumnFiltration K i) p) ≠ ⊤) :
    a3i_complexEuler n (HomologicalComplex₂.total K (ComplexShape.down ℕ)) =
      ∑ i ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ i * ((Module.length B
          (a3sv_filteredHomologyPiece (HomologicalComplex₂.total K (ComplexShape.down ℕ))
            i (a3sv_totalColumnFiltration K i) p)).toNat : ℤ) := by
  unfold a3i_complexEuler
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hzero, htop⟩ := a3sv_totalColumnFiltration_endpoints K i
  rw [a3sv_int_homology_length_eq_filteredPieces
    (HomologicalComplex₂.total K (ComplexShape.down ℕ)) i
    (a3sv_totalColumnFiltration K i) (i + 1) hzero htop
    (hfinite i (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi)), Finset.mul_sum]

/-- IntersectionProductSV: restricting a linear map to nested submodules
commutes with their inclusions. -/
theorem a3sv_submodule_restriction_naturality {B : Type u} [CommRing B]
    {M N : Type u} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (f : M →ₗ[B] N) (S T : Submodule B M) (U V : Submodule B N)
    (hST : S ≤ T) (hUV : U ≤ V) (hS : S ≤ U.comap f) (hT : T ≤ V.comap f) :
    (Submodule.inclusion hUV).comp
        ((f.comp S.subtype).codRestrict U (fun x => hS x.property)) =
      ((f.comp T.subtype).codRestrict V (fun x => hT x.property)).comp
        (Submodule.inclusion hST) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

/-- IntersectionProductSV: nested differential-preserved submodules induce
a morphism of their subcomplexes. -/
def a3sv_submoduleComplexMap {B : Type u} [CommRing B]
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (F G : ∀ i, Submodule B (C.X i))
    (hF : ∀ i j, F i ≤ (F j).comap (C.d i j).hom)
    (hG : ∀ i j, G i ≤ (G j).comap (C.d i j).hom) (hFG : ∀ i, F i ≤ G i) :
    a3sv_submoduleComplex C F hF ⟶ a3sv_submoduleComplex C G hG where
  f i := ModuleCat.ofHom (Submodule.inclusion (hFG i))
  comm' i j _hij := ModuleCat.hom_ext
    (a3sv_submodule_restriction_naturality (C.d i j).hom
      (F i) (G i) (F j) (G j) (hFG i) (hFG j) (hF i j) (hG i j))

/-- IntersectionProductSV: increasing the column bound induces a morphism
between the filtered subcomplexes. -/
def a3sv_totalColumnMap {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    {p q : ℕ} (hpq : p ≤ q) :
    a3sv_totalColumnComplex K p ⟶ a3sv_totalColumnComplex K q :=
  a3sv_submoduleComplexMap (HomologicalComplex₂.total K (ComplexShape.down ℕ))
    (fun i => a3sv_totalColumnFiltration K i p)
    (fun i => a3sv_totalColumnFiltration K i q)
    (fun i j => a3sv_totalColumnFiltration_d K i j p)
    (fun i j => a3sv_totalColumnFiltration_d K i j q)
    (fun i => (a3sv_totalColumnFiltration K i).monotone hpq)

/-- IntersectionProductSV: a monotone differential-preserved filtration is
a functor from its filtration indices to module complexes. -/
def a3sv_submoduleComplexFunctor {B : Type u} [CommRing B]
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (F : ℕ → ∀ i, Submodule B (C.X i))
    (hF : ∀ p q, p ≤ q → ∀ i, F p i ≤ F q i)
    (hd : ∀ p i j, F p i ≤ (F p j).comap (C.d i j).hom) :
    ℕ ⥤ ChainComplex (ModuleCat.{u} B) ℕ where
  obj p := a3sv_submoduleComplex C (F p) (hd p)
  map f := a3sv_submoduleComplexMap C _ _ _ _ (hF _ _ (leOfHom f))
  map_id p := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    rfl
  map_comp f g := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    rfl

/-- IntersectionProductSV: the column filtration as a functor to complexes. -/
def a3sv_totalColumnFunctor {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) :
    ℕ ⥤ ChainComplex (ModuleCat.{u} B) ℕ :=
  a3sv_submoduleComplexFunctor (HomologicalComplex₂.total K (ComplexShape.down ℕ))
    (fun p i => a3sv_totalColumnFiltration K i p)
    (fun _ _ hpq i => (a3sv_totalColumnFiltration K i).monotone hpq)
    (fun p i j => a3sv_totalColumnFiltration_d K i j p)

/-- IntersectionProductSV: all column-filtration transitions are monomorphisms. -/
instance a3sv_totalColumnFunctor_map_mono {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    {p q : ℕ} (f : p ⟶ q) : Mono ((a3sv_totalColumnFunctor K).map f) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  apply (ModuleCat.mono_iff_injective _).mpr
  exact Submodule.inclusion_injective ((a3sv_totalColumnFiltration K i).monotone (leOfHom f))

/-- IntersectionProductSV: the column filtration extended by zero to
integer filtration indices and reindexed as a cochain complex. -/
def a3sv_totalColumnExtendedFunctor {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) :
    ℤ ⥤ CochainComplex (ModuleCat.{u} B) ℤ :=
  (show Monotone Int.toNat from fun _ _ h => Int.toNat_le_toNat h).functor ⋙
    a3sv_totalColumnFunctor K ⋙
    ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} B)

/-- IntersectionProductSV: every transition of the extended column filtration
is a monomorphism of complexes. -/
instance a3sv_totalColumnExtendedFunctor_map_mono {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    {p q : ℤ} (f : p ⟶ q) : Mono ((a3sv_totalColumnExtendedFunctor K).map f) := by
  let hpq : p.toNat ≤ q.toNat := Int.toNat_le_toNat (leOfHom f)
  let φ := (a3sv_totalColumnFunctor K).map (homOfLE hpq)
  have hm (i : ℕ) : Mono (φ.f i) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    change Function.Injective
      (Submodule.inclusion ((a3sv_totalColumnFiltration K i).monotone hpq))
    exact Submodule.inclusion_injective _
  apply HomologicalComplex.mono_of_mono_f
  intro j
  change Mono ((HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat).f j)
  by_cases hj : ∃ i, ComplexShape.embeddingDownNat.f i = j
  · obtain ⟨i, hi⟩ := hj
    rw [HomologicalComplex.extendMap_f _ _ hi]
    letI := hm i
    infer_instance
  · have hz := ((a3sv_totalColumnFunctor K).obj p.toNat).isZero_extend_X
      ComplexShape.embeddingDownNat j (fun i hi => hj ⟨i, hi⟩)
    letI := ModuleCat.isZero_iff_subsingleton.mp hz
    exact (ModuleCat.mono_iff_injective _).mpr (Function.injective_of_subsingleton _)

/-- IntersectionProductSV: inclusion of a bicomplex summand into a column
filtration term whose bound is above that column. -/
def a3sv_totalColumnSummandInclusion {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (b p q i : ℕ) (hp : p < b) (hi : p + q = i) :
    (K.X p).X q ⟶ ((a3sv_totalColumnFunctor K).obj b).X i :=
  ModuleCat.ofHom ((HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) p q i hi).hom.codRestrict
    (a3sv_totalColumnFiltration K i b) (fun x => by
      change _ ∈ ⨆ (a : ℕ) (_ : a < b) (c : ℕ) (h : a + c = i),
        LinearMap.range (HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) a c i h).hom
      exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp
        (Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hi ⟨x, rfl⟩)))))

/-- IntersectionProductSV: a summand lift followed by column projection is the identity. -/
theorem a3sv_totalColumnSummandInclusion_projection {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    a3sv_totalColumnSummandInclusion K (p + 1) p q (p + q) (by omega) rfl ≫
      a3sv_totalColumnProjectionRestrict K p q (p + q) rfl = 𝟙 _ := by
  change HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) p q (p + q) rfl ≫
    a3sv_totalColumnProjection K p q (p + q) rfl = _
  exact a3sv_ιTotal_totalColumnProjection K p q (p + q) rfl

/-- IntersectionProductSV: the spectral object obtained from the mapping
cones of the column filtration, with zero filtration below index zero. -/
def a3sv_totalColumnSpectralObject {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) :
    Abelian.SpectralObject (ModuleCat.{u} B) ℤ :=
  ((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{u} B)).precomp
    ((show Monotone Int.toNat from fun _ _ h => Int.toNat_le_toNat h).functor ⋙
      a3sv_totalColumnFunctor K ⋙
      ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} B))).mapHomologicalFunctor
        (HomotopyCategory.homologyFunctor (ModuleCat.{u} B) (ComplexShape.up ℤ) 0)

/-- IntersectionProductSV: the total-column spectral object is the
mapping-cone spectral object precomposed with the packaged extended filtration. -/
theorem a3sv_totalColumnSpectralObject_eq {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) :
    a3sv_totalColumnSpectralObject K =
      ((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{u} B)).precomp
        (a3sv_totalColumnExtendedFunctor K)).mapHomologicalFunctor
          (HomotopyCategory.homologyFunctor
            (ModuleCat.{u} B) (ComplexShape.up ℤ) 0) := rfl

/-- IntersectionProductSV: homological page indices for an increasing
integer-indexed filtration, starting with its first page. -/
def a3sv_homologicalFiltrationData :
    Abelian.SpectralObject.SpectralSequenceDataCore ℤ
      (fun r => ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)) 1 where
  deg pq := -pq.1 - pq.2
  i₀ r pq _ := pq.1 - r + 1
  i₁ pq := pq.1
  i₂ pq := pq.1 + 1
  i₃ r pq _ := pq.1 + r
  le₀₁ r pq hr := by omega
  le₁₂ pq := by omega
  le₂₃ r pq hr := by omega
  hc := by
    rintro r ⟨p, q⟩ _ rfl hr
    dsimp
    omega
  hc₀₂ := by
    rintro r ⟨p, q⟩ _ rfl hr
    dsimp
    omega
  hc₁₃ := by
    rintro r ⟨p, q⟩ _ rfl hr
    dsimp
    omega
  antitone_i₀ r r' pq hr hrr' := by omega
  monotone_i₃ r r' pq hr hrr' := by omega
  i₀_prev := by
    rintro r r' ⟨p, q⟩ _ rfl hrr' hr
    dsimp
    omega
  i₃_next := by
    rintro r r' ⟨p, q⟩ _ rfl hrr' hr
    dsimp
    omega

/-- IntersectionProductSV: the integer-indexed homological page data produce
a spectral sequence for every spectral object, since every index has both
an incoming and an outgoing differential position. -/
theorem a3sv_homologicalFiltration_hasSpectralSequence {B : Type*} [CommRing B]
    (S : Abelian.SpectralObject (ModuleCat B) ℤ) :
    S.HasSpectralSequence a3sv_homologicalFiltrationData := by
  constructor
  · intro r r' pq hpq n hn hrr' hr
    exact (hpq (pq + ((-r, r - 1) : ℤ × ℤ)) rfl).elim
  · intro r r' pq hpq n hn hrr' hr
    exact (hpq (pq - ((-r, r - 1) : ℤ × ℤ)) (sub_add_cancel _ _)).elim

/-- IntersectionProductSV: the first page of the increasing filtration data
is computed by the spectral object's homology of consecutive levels. -/
theorem a3sv_homologicalFiltration_firstPage :
    a3sv_homologicalFiltrationData.HasFirstPageComputation where
  hi₀₁ pq := by
    change pq.1 - 1 + 1 = pq.1
    omega
  hi₂₃ pq := rfl

/-- IntersectionProductSV: the homological spectral sequence constructed
from the actual column filtration of a first-quadrant total complex. -/
def a3sv_totalColumnSpectralSequence {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) :
    SpectralSequence (ModuleCat.{u} B)
      (fun r => ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)) 1 := by
  letI := a3sv_homologicalFiltration_hasSpectralSequence (a3sv_totalColumnSpectralObject K)
  exact (a3sv_totalColumnSpectralObject K).spectralSequence a3sv_homologicalFiltrationData

/-- IntersectionProductSV: relations contributed by a binary sum have the sum of the two ranges. -/
theorem a3sv_range_biprod_desc {B : Type u} [CommRing B]
    {M N P : ModuleCat.{u} B} (f : M ⟶ P) (g : N ⟶ P) :
    (biprod.desc f g).hom.range = f.hom.range ⊔ g.hom.range := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    rw [biprod.desc_eq]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  · apply sup_le
    · rintro y ⟨x, rfl⟩
      refine ⟨(biprod.inl : M ⟶ M ⊞ N).hom x, ?_⟩
      exact congrArg (fun k : M ⟶ P => k.hom x) (biprod.inl_desc f g)
    · rintro y ⟨x, rfl⟩
      refine ⟨(biprod.inr : N ⟶ M ⊞ N).hom x, ?_⟩
      exact congrArg (fun k : N ⟶ P => k.hom x) (biprod.inr_desc f g)

open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: the quotient presentation of a module-valued spectral term. -/
def a3sv_spectralObjectEQuotientIso {B : Type u} [CommRing B]
    {ι : Type*} [Category ι] (S : Abelian.SpectralObject (ModuleCat.{u} B) ι)
    {i j k l : ι} (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ l) (n : ℤ) :
    S.E f g h (n - 1) n (n + 1) ≅
      ModuleCat.of B (((S.H n).obj (mk₁ (f ≫ g))) ⧸
        (S.cokernelSequenceE f g h (f ≫ g) rfl (n - 1) n (n + 1)).f.hom.range) := by
  let T := S.cokernelSequenceE f g h (f ≫ g) rfl (n - 1) n (n + 1)
  have he := S.cokernelSequenceE_exact f g h (f ≫ g) rfl (n - 1) n (n + 1)
  exact (IsColimit.coconePointUniqueUpToIso he.gIsCokernel (cokernelIsCokernel T.f)) ≪≫
    ModuleCat.cokernelIsoRangeQuotient T.f

open CategoryTheory.ComposableArrows in
set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: a spectral term is a quotient by lower-level classes and the kernel of the map to the upper level. -/
def a3sv_spectralObjectERelationsIso {B : Type u} [CommRing B]
    {ι : Type*} [Category ι] (S : Abelian.SpectralObject (ModuleCat.{u} B) ι)
    {i j k l : ι} (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ l) (n : ℤ) :
    S.E f g h (n - 1) n (n + 1) ≅
      ModuleCat.of B (((S.H n).obj (mk₁ (f ≫ g))) ⧸
        (((S.H n).map (twoδ₂Toδ₁ f g (f ≫ g) rfl)).hom.range ⊔
          ((S.H n).map (twoδ₂Toδ₁ (f ≫ g) h ((f ≫ g) ≫ h) rfl)).hom.ker)) := by
  refine a3sv_spectralObjectEQuotientIso S f g h n ≪≫
    (Submodule.quotEquivOfEq _ _ ?_).toModuleIso
  dsimp only [Abelian.SpectralObject.cokernelSequenceE]
  rw [a3sv_range_biprod_desc]
  congr 1
  exact (S.exact₁ (f ≫ g) h ((f ≫ g) ≫ h) rfl (n - 1) n).moduleCat_range_eq_ker

/-- IntersectionProductSV: quotienting by a source submodule and a kernel computes a quotient inside the image. -/
def a3sv_rangeQuotientEquiv {B : Type u} [CommRing B]
    {M N : Type u} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (f : M →ₗ[B] N) (S : Submodule B M) :
    (M ⧸ (S ⊔ f.ker)) ≃ₗ[B]
      (f.range ⧸ (S.map f).comap f.range.subtype) := by
  let U := (S.map f).comap f.range.subtype
  let q := U.mkQ.comp f.rangeRestrict
  have hk : q.ker = S ⊔ f.ker := by
    ext x
    change U.mkQ (f.rangeRestrict x) = 0 ↔ x ∈ S ⊔ f.ker
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change f x ∈ S.map f ↔ x ∈ S ⊔ f.ker
    exact SetLike.ext_iff.mp (Submodule.comap_map_eq f S) x
  have hf : Function.Surjective f.rangeRestrict := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans
    (q.quotKerEquivOfSurjective (U.mkQ_surjective.comp hf))

open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: a spectral term is the quotient of the upper image by the image from the lower filtration level. -/
def a3sv_spectralObjectEImageIso {B : Type u} [CommRing B]
    {ι : Type*} [Category ι] (S : Abelian.SpectralObject (ModuleCat.{u} B) ι)
    {i j k l : ι} (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ l) (n : ℤ) :
    let a := ((S.H n).map (twoδ₂Toδ₁ f g (f ≫ g) rfl)).hom
    let b := ((S.H n).map (twoδ₂Toδ₁ (f ≫ g) h ((f ≫ g) ≫ h) rfl)).hom
    S.E f g h (n - 1) n (n + 1) ≅
      ModuleCat.of B (b.range ⧸ (a.range.map b).comap b.range.subtype) :=
  a3sv_spectralObjectERelationsIso S f g h n ≪≫
    (a3sv_rangeQuotientEquiv _ _).toModuleIso

open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: the interval cohomology of the spectral object of a filtered complex is mapping-cone cohomology. -/
def a3sv_mappingConeSpectralHomologyIso {B : Type u} [CommRing B]
    {ι : Type*} [Category ι] (F : ι ⥤ CochainComplex (ModuleCat.{u} B) ℤ)
    {i j : ι} (f : i ⟶ j) (n : ℤ) :
    ((((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{u} B)).precomp F).mapHomologicalFunctor
      (HomotopyCategory.homologyFunctor (ModuleCat.{u} B) (ComplexShape.up ℤ) 0)).H n).obj (mk₁ f) ≅
      (CochainComplex.mappingCone (F.map f)).homology n :=
  (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} B) (ComplexShape.up ℤ) n).app _

open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: the direct mapping-cone spectral object is identified
with complex homology without a precomposition comparison. -/
def a3sv_mappingConeDirectHomologyIso {B : Type u} [CommRing B]
    {X Y : CochainComplex (ModuleCat.{u} B) ℤ} (f : X ⟶ Y) (n : ℤ) :
    ((((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{u} B)).mapHomologicalFunctor
      (HomotopyCategory.homologyFunctor (ModuleCat.{u} B)
        (ComplexShape.up ℤ) 0)).H n).obj (mk₁ f)) ≅
      (CochainComplex.mappingCone f).homology n :=
  (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} B)
    (ComplexShape.up ℤ) n).app (CochainComplex.mappingCone f)

/-- IntersectionProductSV: the connecting morphism of the mapping-cone spectral
object is the homology connecting morphism of the canonical cone triangle. -/
theorem a3sv_mappingConeSpectral_delta_eq {B : Type u} [CommRing B]
    {C D E : CochainComplex (ModuleCat.{u} B) ℤ} (f : C ⟶ D) (g : D ⟶ E)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    let S := (HomotopyCategory.spectralObjectMappingCone (ModuleCat.{u} B)).mapHomologicalFunctor
        (HomotopyCategory.homologyFunctor (ModuleCat.{u} B) (ComplexShape.up ℤ) 0)
    S.δ f g n₀ n₁ h =
      (HomotopyCategory.homologyFunctor (ModuleCat.{u} B)
        (ComplexShape.up ℤ) 0).homologySequenceδ
        ((HomotopyCategory.quotient (ModuleCat.{u} B) (ComplexShape.up ℤ)).mapTriangle.obj
          (CochainComplex.mappingConeCompTriangle f g)) n₀ n₁ h := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the mapping-cone connecting morphism factors through
the shifted homology map of the canonical complex-level cone triangle. -/
theorem a3sv_mappingConeSpectral_delta_factorization {B : Type u} [CommRing B]
    {C D E : CochainComplex (ModuleCat.{u} B) ℤ} (f : C ⟶ D) (g : D ⟶ E)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    let X := HomotopyCategory.spectralObjectMappingCone (ModuleCat.{u} B)
    let H := HomotopyCategory.homologyFunctor
      (ModuleCat.{u} B) (ComplexShape.up ℤ) 0
    (X.mapHomologicalFunctor H).δ f g n₀ n₁ h =
      (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} B)
        (ComplexShape.up ℤ) n₀).hom.app (CochainComplex.mappingCone g) ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} B)
        (ComplexShape.up ℤ) 0).shiftMap
          (CochainComplex.mappingConeCompTriangle f g).mor₃ n₀ n₁ (by omega) ≫
      (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} B)
        (ComplexShape.up ℤ) n₁).inv.app (CochainComplex.mappingCone f) := by
  dsimp only
  exact CochainComplex.homologySequenceδ_quotient_mapTriangle_obj
    (CochainComplex.mappingConeCompTriangle f g) n₀ n₁ h

/-- IntersectionProductSV: the canonical comparison between the image of a
one-arrow diagram and the diagram of the mapped arrow is identity on objects. -/
theorem a3sv_mapComposableArrowsObjMk₁Iso_components
    {C : Type v} {D : Type u} [Category C] [Category D] (F : C ⥤ D)
    {X Y : C} (f : X ⟶ Y) :
    (F.mapComposableArrowsObjMk₁Iso f).hom.app 0 = 𝟙 (F.obj X) ∧
      (F.mapComposableArrowsObjMk₁Iso f).hom.app 1 = 𝟙 (F.obj Y) ∧
      (F.mapComposableArrowsObjMk₁Iso f).inv.app 0 = 𝟙 (F.obj X) ∧
    (F.mapComposableArrowsObjMk₁Iso f).inv.app 1 = 𝟙 (F.obj Y) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the cone comparison attached to the canonical
mapped-arrow is the identity chain map. -/
theorem a3sv_mappingConeMappedArrow_eq_id {B : Type} [CommRing B]
    (F : ℤ ⥤ CochainComplex (ModuleCat.{0} B) ℤ)
    {i j : ℤ} (f : i ⟶ j) :
    (HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).map
      (F.mapComposableArrowsObjMk₁Iso f).hom = 𝟙 _ := by
  dsimp [HomotopyCategory.composableArrowsFunctor]
  apply HomologicalComplex.Hom.ext
  funext n
  apply CochainComplex.mappingCone.ext_from (F.map f) (n + 1) n rfl
  · simp [CochainComplex.mappingCone.map]
  · simp [CochainComplex.mappingCone.map]

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the inverse canonical mapped-arrow comparison also
induces the identity chain map on cones. -/
theorem a3sv_mappingConeMappedArrow_inv_eq_id {B : Type} [CommRing B]
    (F : ℤ ⥤ CochainComplex (ModuleCat.{0} B) ℤ)
    {i j : ℤ} (f : i ⟶ j) :
    (HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).map
      (F.mapComposableArrowsObjMk₁Iso f).inv = 𝟙 _ := by
  dsimp [HomotopyCategory.composableArrowsFunctor]
  apply HomologicalComplex.Hom.ext
  funext n
  apply CochainComplex.mappingCone.ext_from (F.map f) (n + 1) n rfl
  · simp [CochainComplex.mappingCone.map]
  · simp [CochainComplex.mappingCone.map]

/-- IntersectionProductSV: mapping a composable pair is compatible with its
two restrictions to one-arrow diagrams. -/
theorem a3sv_mapComposableArrows_restrictions
    {C : Type v} {D : Type u} [Category C] [Category D] (F : C ⥤ D)
    {i j k : C} (f : i ⟶ j) (g : j ⟶ k) :
    (F.mapComposableArrows 1).map
        (ComposableArrows.twoδ₂Toδ₁ f g (f ≫ g) rfl) ≫
        (ComposableArrows.isoMk₁ (Iso.refl (F.obj i)) (Iso.refl (F.obj k))).hom =
      (ComposableArrows.isoMk₁ (Iso.refl (F.obj i)) (Iso.refl (F.obj j))).hom ≫
        ComposableArrows.twoδ₂Toδ₁
          (F.map f) (F.map g) (F.map f ≫ F.map g) rfl ∧
    (F.mapComposableArrows 1).map
        (ComposableArrows.twoδ₁Toδ₀ f g (f ≫ g) rfl) ≫
        (ComposableArrows.isoMk₁ (Iso.refl (F.obj j)) (Iso.refl (F.obj k))).hom =
      (ComposableArrows.isoMk₁ (Iso.refl (F.obj i)) (Iso.refl (F.obj k))).hom ≫
        ComposableArrows.twoδ₁Toδ₀
          (F.map f) (F.map g) (F.map f ≫ F.map g) rfl := by
  constructor <;> apply ComposableArrows.hom_ext₁ <;> simp

/-- IntersectionProductSV: the endpoint restrictions of the mapped two-arrow
comparison agree with the canonical one-arrow comparisons. -/
theorem a3sv_mapComposableArrowsObjMk₂Iso_restrictions
    {C : Type v} {D : Type u} [Category C] [Category D] (F : C ⥤ D)
    {i j k : C} (f : i ⟶ j) (g : j ⟶ k) :
    (F.mapComposableArrowsObjMk₁Iso g).inv ≫
        (ComposableArrows.isoMk₁
          (Iso.refl (F.obj j)) (Iso.refl (F.obj k)) (by simp)).hom =
      (ComposableArrows.functorArrows D 1 2 2 (by omega) (by omega)).map
        (F.mapComposableArrowsObjMk₂Iso f g).hom ∧
    (F.mapComposableArrowsObjMk₁Iso f).inv ≫
        (ComposableArrows.isoMk₁
          (Iso.refl (F.obj i)) (Iso.refl (F.obj j)) (by simp)).hom =
      (ComposableArrows.functorArrows D 0 1 2 (by omega) (by omega)).map
        (F.mapComposableArrowsObjMk₂Iso f g).hom := by
  constructor <;> apply ComposableArrows.hom_ext₁ <;>
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ <;> simp

open CategoryTheory.Pretriangulated CategoryTheory.ComposableArrows in
set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: precomposition changes the spectral triangle only
by the canonical mapped-arrow comparisons. -/
noncomputable def a3sv_spectralObjectPrecompTriangleIso
    {C : Type u} {ι : Type v} {ι' : Type w}
    [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [Category ι] [Category ι']
    (X : CategoryTheory.Triangulated.SpectralObject C ι) (F : ι' ⥤ ι)
    {i j k : ι'} (f : i ⟶ j) (g : j ⟶ k) :
    (X.precomp F).triangle f g ≅ X.triangle (F.map f) (F.map g) := by
  refine Triangle.isoMk _ _
    (X.ω₁.mapIso (isoMk₁ (Iso.refl _) (Iso.refl _)))
    (X.ω₁.mapIso (isoMk₁ (Iso.refl _) (Iso.refl _)))
    (X.ω₁.mapIso (isoMk₁ (Iso.refl _) (Iso.refl _))) ?_ ?_ ?_
  · dsimp
    change X.ω₁.map ((F.mapComposableArrows 1).map _) ≫ _ = _
    simp only [← Functor.map_comp]
    apply congrArg X.ω₁.map
    apply ComposableArrows.hom_ext₁ <;> simp
  · dsimp
    change X.ω₁.map ((F.mapComposableArrows 1).map _) ≫ _ = _
    simp only [← Functor.map_comp]
    apply congrArg X.ω₁.map
    apply ComposableArrows.hom_ext₁ <;> simp
  · have hn := X.δ'.naturality (F.mapComposableArrowsObjMk₂Iso f g).hom
    dsimp [CategoryTheory.Triangulated.SpectralObject.precomp,
      CategoryTheory.Triangulated.SpectralObject.δ] at hn ⊢
    rw [← cancel_epi (X.ω₁.map (F.mapComposableArrowsObjMk₁Iso _).inv)]
    simp only [← Functor.map_comp_assoc, ← Functor.map_comp, Category.assoc,
      Iso.inv_hom_id, Category.id_comp] at hn ⊢
    have hr := a3sv_mapComposableArrowsObjMk₂Iso_restrictions F f g
    rw [hr.1, hr.2]
    simpa [ComposableArrows.functorArrows] using hn.symm

open CategoryTheory.Pretriangulated in
/-- IntersectionProductSV: the connecting morphisms before and after
precomposition correspond under the canonical spectral-triangle isomorphism. -/
theorem a3sv_spectralObjectPrecomp_delta_naturality
    {C : Type u} {A : Type x} {ι : Type v} {ι' : Type w}
    [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [Category A] [Abelian A] [Category ι] [Category ι']
    (X : CategoryTheory.Triangulated.SpectralObject C ι) (F : ι' ⥤ ι)
    (H : C ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]
    {i j k : ι'} (f : i ⟶ j) (g : j ⟶ k)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    let e := a3sv_spectralObjectPrecompTriangleIso X F f g
    (H.shift n₀).map e.hom.hom₃ ≫
        (X.mapHomologicalFunctor H).δ (F.map f) (F.map g) n₀ n₁ h =
      ((X.precomp F).mapHomologicalFunctor H).δ f g n₀ n₁ h ≫
        (H.shift n₁).map e.hom.hom₁ := by
  dsimp only
  exact H.homologySequenceδ_naturality
    (a3sv_spectralObjectPrecompTriangleIso X F f g).hom n₀ n₁ h

open CategoryTheory.Pretriangulated in
/-- IntersectionProductSV: the connecting morphism after precomposition is
conjugate to the original connecting morphism by the spectral-triangle comparison. -/
theorem a3sv_spectralObjectPrecomp_delta_conjugation
    {C : Type u} {A : Type x} {ι : Type v} {ι' : Type w}
    [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [Category A] [Abelian A] [Category ι] [Category ι']
    (X : CategoryTheory.Triangulated.SpectralObject C ι) (F : ι' ⥤ ι)
    (H : C ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]
    {i j k : ι'} (f : i ⟶ j) (g : j ⟶ k)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    let e := a3sv_spectralObjectPrecompTriangleIso X F f g
    ((X.precomp F).mapHomologicalFunctor H).δ f g n₀ n₁ h =
      (H.shift n₀).map e.hom.hom₃ ≫
        (X.mapHomologicalFunctor H).δ (F.map f) (F.map g) n₀ n₁ h ≫
          (H.shift n₁).map e.inv.hom₁ := by
  dsimp only
  have hn := a3sv_spectralObjectPrecomp_delta_naturality X F H f g n₀ n₁ h
  rw [← cancel_mono ((H.shift n₁).map
    (a3sv_spectralObjectPrecompTriangleIso X F f g).hom.hom₁)]
  simpa [Category.assoc, ← Functor.map_comp] using hn.symm

open CategoryTheory.Pretriangulated CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: the endpoint components of the precomposition
triangle comparison are the canonical one-arrow comparisons. -/
theorem a3sv_spectralObjectPrecompTriangleIso_endpoint_components
    {C : Type u} {ι : Type v} {ι' : Type w}
    [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [Category ι] [Category ι']
    (X : CategoryTheory.Triangulated.SpectralObject C ι) (F : ι' ⥤ ι)
    {i j k : ι'} (f : i ⟶ j) (g : j ⟶ k) :
    (a3sv_spectralObjectPrecompTriangleIso X F f g).hom.hom₁ =
        X.ω₁.map (F.mapComposableArrowsObjMk₁Iso f).hom ∧
      (a3sv_spectralObjectPrecompTriangleIso X F f g).hom.hom₃ =
        X.ω₁.map (F.mapComposableArrowsObjMk₁Iso g).hom := by
  constructor <;> apply congrArg X.ω₁.map <;>
    apply ComposableArrows.hom_ext₁ <;> rfl

open CategoryTheory.Pretriangulated CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: the inverse endpoint components of the
precomposition triangle comparison are the inverse one-arrow comparisons. -/
theorem a3sv_spectralObjectPrecompTriangleIso_inverse_endpoint_components
    {C : Type u} {ι : Type v} {ι' : Type w}
    [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [Category ι] [Category ι']
    (X : CategoryTheory.Triangulated.SpectralObject C ι) (F : ι' ⥤ ι)
    {i j k : ι'} (f : i ⟶ j) (g : j ⟶ k) :
    (a3sv_spectralObjectPrecompTriangleIso X F f g).inv.hom₁ =
        X.ω₁.map (F.mapComposableArrowsObjMk₁Iso f).inv ∧
      (a3sv_spectralObjectPrecompTriangleIso X F f g).inv.hom₃ =
        X.ω₁.map (F.mapComposableArrowsObjMk₁Iso g).inv := by
  constructor <;> apply congrArg X.ω₁.map <;>
    apply ComposableArrows.hom_ext₁ <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: inverse homology-factor transport across the
canonical mapped-arrow cone comparison. -/
theorem a3sv_mappingConeMappedArrow_homology_inverse_naturality
    {B : Type} [CommRing B]
    (F : ℤ ⥤ CochainComplex (ModuleCat.{0} B) ℤ)
    {i j : ℤ} (f : i ⟶ j) (n : ℤ) :
    ((HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
      (ComplexShape.up ℤ) n).app
        ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).obj
          ((F.mapComposableArrows 1).obj (ComposableArrows.mk₁ f)))).inv ≫
      ((HomotopyCategory.homologyFunctor (ModuleCat.{0} B)
        (ComplexShape.up ℤ) 0).shift n).map
          ((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{0} B)).ω₁.map
            (F.mapComposableArrowsObjMk₁Iso f).hom) =
    HomologicalComplex.homologyMap
        ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).map
          (F.mapComposableArrowsObjMk₁Iso f).hom) n ≫
      ((HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
        (ComplexShape.up ℤ) n).app (CochainComplex.mappingCone (F.map f))).inv := by
  rw [← cancel_mono ((HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
    (ComplexShape.up ℤ) n).hom.app (CochainComplex.mappingCone (F.map f)))]
  rw [Category.assoc, a3sv_mappingConeMappedArrow_homology_naturality F f n]
  simp only [Functor.comp_obj, Iso.app_inv, HomotopyCategory.composableArrowsFunctor_map, Nat.reduceAdd,
    Fin.zero_eta, Fin.isValue, Functor.mapComposableArrows_obj_obj, ComposableArrows.mk₁_obj, ComposableArrows.Mk₁.obj,
    Fin.mk_one, Functor.mapComposableArrows_obj_map, homOfLE_leOfHom, ComposableArrows.mk₁_map,
    ComposableArrows.Mk₁.map, Functor.mapComposableArrowsObjMk₁Iso_hom_app, Iso.inv_hom_id_app_assoc, Category.assoc,
    Iso.inv_hom_id_app]
  exact (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: homology transports the inverse mapped-arrow
comparison to the inverse cone comparison. -/
theorem a3sv_mappingConeMappedArrow_inv_homology_naturality
    {B : Type} [CommRing B]
    (F : ℤ ⥤ CochainComplex (ModuleCat.{0} B) ℤ)
    {i j : ℤ} (f : i ⟶ j) (n : ℤ) :
    ((HomotopyCategory.homologyFunctor (ModuleCat.{0} B)
      (ComplexShape.up ℤ) 0).shift n).map
        ((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{0} B)).ω₁.map
          (F.mapComposableArrowsObjMk₁Iso f).inv) ≫
      (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
        (ComplexShape.up ℤ) n).hom.app
          ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).obj
            ((F.mapComposableArrows 1).obj (ComposableArrows.mk₁ f))) =
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
      (ComplexShape.up ℤ) n).hom.app (CochainComplex.mappingCone (F.map f)) ≫
      HomologicalComplex.homologyMap
        ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).map
          (F.mapComposableArrowsObjMk₁Iso f).inv) n := by
  exact (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
    (ComplexShape.up ℤ) n).hom.naturality
      ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).map
        (F.mapComposableArrowsObjMk₁Iso f).inv)

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: after the direct cone factor is inverted, inverse
mapped-arrow transport is exactly the induced cone homology map. -/
theorem a3sv_mappingConeMappedArrow_inv_homology_typed
    {B : Type} [CommRing B]
    (F : ℤ ⥤ CochainComplex (ModuleCat.{0} B) ℤ)
    {i j : ℤ} (f : i ⟶ j) (n : ℤ) :
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
      (ComplexShape.up ℤ) n).inv.app (CochainComplex.mappingCone (F.map f)) ≫
    ((HomotopyCategory.homologyFunctor (ModuleCat.{0} B)
      (ComplexShape.up ℤ) 0).shift n).map
        ((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{0} B)).ω₁.map
          (F.mapComposableArrowsObjMk₁Iso f).inv) ≫
      (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
        (ComplexShape.up ℤ) n).hom.app
          ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).obj
            ((F.mapComposableArrows 1).obj (ComposableArrows.mk₁ f))) =
    HomologicalComplex.homologyMap
      ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).map
        (F.mapComposableArrowsObjMk₁Iso f).inv) n := by
  have he := congrArg (fun x =>
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
      (ComplexShape.up ℤ) n).inv.app (CochainComplex.mappingCone (F.map f)) ≫ x)
    (a3sv_mappingConeMappedArrow_inv_homology_naturality F f n)
  simpa only [Category.assoc, Iso.inv_hom_id_app_assoc] using he

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: inverse mapped-arrow transport remains explicit
after the composable-cone connecting map. -/
theorem a3sv_mappingConeMappedArrow_inv_homology_shiftMap
    {B : Type} [CommRing B]
    (F : ℤ ⥤ CochainComplex (ModuleCat.{0} B) ℤ)
    {i j k : ℤ} (f : i ⟶ j) (g : j ⟶ k)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} B)
      (ComplexShape.up ℤ) 0).shiftMap
        (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g)).mor₃
          n₀ n₁ (by omega) ≫
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
      (ComplexShape.up ℤ) n₁).inv.app (CochainComplex.mappingCone (F.map f)) ≫
    ((HomotopyCategory.homologyFunctor (ModuleCat.{0} B)
      (ComplexShape.up ℤ) 0).shift n₁).map
        ((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{0} B)).ω₁.map
          (F.mapComposableArrowsObjMk₁Iso f).inv) ≫
      (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
        (ComplexShape.up ℤ) n₁).hom.app
          ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).obj
            ((F.mapComposableArrows 1).obj (ComposableArrows.mk₁ f))) =
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} B)
      (ComplexShape.up ℤ) 0).shiftMap
        (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g)).mor₃
          n₀ n₁ (by omega) ≫
    HomologicalComplex.homologyMap
      ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).map
        (F.mapComposableArrowsObjMk₁Iso f).inv) n₁ := by
  have he := congrArg (fun x =>
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} B)
      (ComplexShape.up ℤ) 0).shiftMap
        (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g)).mor₃
          n₀ n₁ (by omega) ≫ x)
    (a3sv_mappingConeMappedArrow_inv_homology_typed F f n₁)
  simpa only [Category.assoc] using he

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: inverse endpoint transport is compatible with both
mapped-arrow cone comparisons around a composable-cone connecting map. -/
theorem a3sv_mappingConeMappedArrow_inv_homologyMap
    {B : Type} [CommRing B]
    (F : ℤ ⥤ CochainComplex (ModuleCat.{0} B) ℤ)
    {i j k : ℤ} (f : i ⟶ j) (g : j ⟶ k)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    HomologicalComplex.homologyMap
      ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).map
        (F.mapComposableArrowsObjMk₁Iso g).hom) n₀ ≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} B)
      (ComplexShape.up ℤ) 0).shiftMap
        (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g)).mor₃
          n₀ n₁ (by omega) ≫
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
      (ComplexShape.up ℤ) n₁).inv.app (CochainComplex.mappingCone (F.map f)) ≫
    ((HomotopyCategory.homologyFunctor (ModuleCat.{0} B)
      (ComplexShape.up ℤ) 0).shift n₁).map
        ((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{0} B)).ω₁.map
          (F.mapComposableArrowsObjMk₁Iso f).inv) ≫
      (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
        (ComplexShape.up ℤ) n₁).hom.app
          ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).obj
            ((F.mapComposableArrows 1).obj (ComposableArrows.mk₁ f))) =
    HomologicalComplex.homologyMap
      ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).map
        (F.mapComposableArrowsObjMk₁Iso g).hom) n₀ ≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} B)
      (ComplexShape.up ℤ) 0).shiftMap
        (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g)).mor₃
          n₀ n₁ (by omega) ≫
    HomologicalComplex.homologyMap
      ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).map
        (F.mapComposableArrowsObjMk₁Iso f).inv) n₁ := by
  have he := congrArg (fun x =>
    HomologicalComplex.homologyMap
      ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).map
        (F.mapComposableArrowsObjMk₁Iso g).hom) n₀ ≫ x)
    (a3sv_mappingConeMappedArrow_inv_homology_shiftMap F f g n₀ n₁ h)
  simpa only [Category.assoc] using he

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the full source homology factor preserves inverse
endpoint transport across a composable-cone connecting map. -/
theorem a3sv_mappingConeMappedArrow_inv_homologyFactor
    {B : Type} [CommRing B]
    (F : ℤ ⥤ CochainComplex (ModuleCat.{0} B) ℤ)
    {i j k : ℤ} (f : i ⟶ j) (g : j ⟶ k)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
      (ComplexShape.up ℤ) n₀).hom.app
        ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).obj
          ((F.mapComposableArrows 1).obj (ComposableArrows.mk₁ g))) ≫
    HomologicalComplex.homologyMap
      ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).map
        (F.mapComposableArrowsObjMk₁Iso g).hom) n₀ ≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} B)
      (ComplexShape.up ℤ) 0).shiftMap
        (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g)).mor₃
          n₀ n₁ (by omega) ≫
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
      (ComplexShape.up ℤ) n₁).inv.app (CochainComplex.mappingCone (F.map f)) ≫
    ((HomotopyCategory.homologyFunctor (ModuleCat.{0} B)
      (ComplexShape.up ℤ) 0).shift n₁).map
        ((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{0} B)).ω₁.map
          (F.mapComposableArrowsObjMk₁Iso f).inv) ≫
      (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
        (ComplexShape.up ℤ) n₁).hom.app
          ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).obj
            ((F.mapComposableArrows 1).obj (ComposableArrows.mk₁ f))) =
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
      (ComplexShape.up ℤ) n₀).hom.app
        ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).obj
          ((F.mapComposableArrows 1).obj (ComposableArrows.mk₁ g))) ≫
    HomologicalComplex.homologyMap
      ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).map
        (F.mapComposableArrowsObjMk₁Iso g).hom) n₀ ≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} B)
      (ComplexShape.up ℤ) 0).shiftMap
        (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g)).mor₃
          n₀ n₁ (by omega) ≫
    HomologicalComplex.homologyMap
      ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).map
        (F.mapComposableArrowsObjMk₁Iso f).inv) n₁ := by
  have he := congrArg (fun x =>
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
      (ComplexShape.up ℤ) n₀).hom.app
        ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).obj
          ((F.mapComposableArrows 1).obj (ComposableArrows.mk₁ g))) ≫ x)
    (a3sv_mappingConeMappedArrow_inv_homologyMap F f g n₀ n₁ h)
  simpa only [Category.assoc] using he

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the complex-homology composite underlying the
connecting morphism of a precomposed mapping-cone spectral object. -/
def a3sv_mappingConePrecompHomologyMap {B : Type} [CommRing B]
    (F : ℤ ⥤ CochainComplex (ModuleCat.{0} B) ℤ)
    {i j k : ℤ} (f : i ⟶ j) (g : j ⟶ k)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    let X := HomotopyCategory.spectralObjectMappingCone (ModuleCat.{0} B)
    let H := HomotopyCategory.homologyFunctor
      (ModuleCat.{0} B) (ComplexShape.up ℤ) 0
    ((((X.precomp F).mapHomologicalFunctor H).H n₀).obj (ComposableArrows.mk₁ g) ⟶
      (((X.precomp F).mapHomologicalFunctor H).H n₁).obj (ComposableArrows.mk₁ f)) :=
  (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
    (ComplexShape.up ℤ) n₀).hom.app
      ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).obj
        ((F.mapComposableArrows 1).obj (ComposableArrows.mk₁ g))) ≫
  HomologicalComplex.homologyMap
    ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{0} B)).map
      (F.mapComposableArrowsObjMk₁Iso g).hom) n₀ ≫
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} B)
    (ComplexShape.up ℤ) 0).shiftMap
      (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g)).mor₃
        n₀ n₁ (by omega) ≫
  (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
    (ComplexShape.up ℤ) n₁).inv.app (CochainComplex.mappingCone (F.map f)) ≫
  ((HomotopyCategory.homologyFunctor (ModuleCat.{0} B)
    (ComplexShape.up ℤ) 0).shift n₁).map
    ((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{0} B)).ω₁.map
      (F.mapComposableArrowsObjMk₁Iso f).inv)


end HodgeLean.Adapters
