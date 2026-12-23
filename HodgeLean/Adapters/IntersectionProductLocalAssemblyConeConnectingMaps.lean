module

public import HodgeLean.Adapters.IntersectionProductLocalAssemblyColumnSpectralObject

@[expose] public section

/-! # Local intersection assembly: ConeConnectingMaps

Declarations extracted in their original order from `IntersectionProductLocalAssembly`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeLean.Adapters

universe u v w x

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the connecting morphism of a precomposed
mapping-cone spectral object is its packaged complex-homology map. -/
theorem a3sv_mappingConePrecomp_delta_factorization {B : Type} [CommRing B]
    (F : ℤ ⥤ CochainComplex (ModuleCat.{0} B) ℤ)
    {i j k : ℤ} (f : i ⟶ j) (g : j ⟶ k)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    let X := HomotopyCategory.spectralObjectMappingCone (ModuleCat.{0} B)
    let H := HomotopyCategory.homologyFunctor
      (ModuleCat.{0} B) (ComplexShape.up ℤ) 0
    ((X.precomp F).mapHomologicalFunctor H).δ f g n₀ n₁ h =
      a3sv_mappingConePrecompHomologyMap F f g n₀ n₁ h := by
  dsimp only [a3sv_mappingConePrecompHomologyMap]
  rw [a3sv_spectralObjectPrecomp_delta_conjugation
    (HomotopyCategory.spectralObjectMappingCone (ModuleCat.{0} B)) F
    (HomotopyCategory.homologyFunctor (ModuleCat.{0} B) (ComplexShape.up ℤ) 0)
    f g n₀ n₁ h]
  have hc := a3sv_spectralObjectPrecompTriangleIso_endpoint_components
    (HomotopyCategory.spectralObjectMappingCone (ModuleCat.{0} B)) F f g
  have hi := a3sv_spectralObjectPrecompTriangleIso_inverse_endpoint_components
    (HomotopyCategory.spectralObjectMappingCone (ModuleCat.{0} B)) F f g
  rw [hc.2, hi.1]
  rw [a3sv_mappingConeSpectral_delta_factorization
    (F.map f) (F.map g) n₀ n₁ h]
  have hn := a3sv_mappingConeMappedArrow_homology_naturality F g n₀
  have hn' := congrArg (fun q => q ≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} B)
      (ComplexShape.up ℤ) 0).shiftMap
        (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g)).mor₃
          n₀ n₁ (by omega) ≫
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} B)
      (ComplexShape.up ℤ) n₁).inv.app (CochainComplex.mappingCone (F.map f)) ≫
    ((HomotopyCategory.homologyFunctor (ModuleCat.{0} B)
      (ComplexShape.up ℤ) 0).shift n₁).map
        ((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{0} B)).ω₁.map
          (F.mapComposableArrowsObjMk₁Iso f).inv)) hn
  simpa only [Category.assoc] using hn'

/-- IntersectionProductSV: the total-column spectral connecting morphism is
the packaged cone-homology map for the extended column filtration. -/
theorem a3sv_totalColumn_delta_factorization {B : Type} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{0} B) ℕ) ℕ)
    {i j k : ℤ} (f : i ⟶ j) (g : j ⟶ k)
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (a3sv_totalColumnSpectralObject K).δ f g n₀ n₁ h =
      a3sv_mappingConePrecompHomologyMap
        (a3sv_totalColumnExtendedFunctor K) f g n₀ n₁ h := by
  change (((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{0} B)).precomp
    (a3sv_totalColumnExtendedFunctor K)).mapHomologicalFunctor
      (HomotopyCategory.homologyFunctor (ModuleCat.{0} B)
        (ComplexShape.up ℤ) 0)).δ f g n₀ n₁ h = _
  exact a3sv_mappingConePrecomp_delta_factorization
    (a3sv_totalColumnExtendedFunctor K) f g n₀ n₁ h

/-- IntersectionProductSV: the cone of an injective map computes the homology
of its cokernel complex. -/
def a3sv_mappingConeCokernelHomologyIso {B : Type u} [CommRing B]
    {C D : CochainComplex (ModuleCat.{u} B) ℤ} (f : C ⟶ D) [Mono f] (n : ℤ) :
    (CochainComplex.mappingCone f).homology n ≅ (cokernel f).homology n := by
  let S := ShortComplex.cokernelSequence f
  letI : Mono S.f := (show Mono f from inferInstance)
  have hS : S.ShortExact := { exact := ShortComplex.cokernelSequence_exact f }
  letI := CochainComplex.mappingCone.quasiIso_descShortComplex hS
  let g := HomologicalComplex.homologyMap
    (CochainComplex.mappingCone.descShortComplex S) n
  have hg : IsIso g := (quasiIsoAt_iff_isIso_homologyMap
    (CochainComplex.mappingCone.descShortComplex S) n).mp inferInstance
  exact @asIso _ _ _ _ g hg

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the mapping-cone-to-cokernel homology comparison
is natural for commutative squares of monomorphisms. -/
theorem a3sv_mappingConeCokernelHomologyIso_naturality
    {B : Type u} [CommRing B]
    {C₁ D₁ C₂ D₂ : CochainComplex (ModuleCat.{u} B) ℤ}
    (f₁ : C₁ ⟶ D₁) (f₂ : C₂ ⟶ D₂) [Mono f₁] [Mono f₂]
    (a : C₁ ⟶ C₂) (b : D₁ ⟶ D₂) (h : f₁ ≫ b = a ≫ f₂) (n : ℤ) :
    HomologicalComplex.homologyMap
        (CochainComplex.mappingCone.map f₁ f₂ a b h) n ≫
      (a3sv_mappingConeCokernelHomologyIso f₂ n).hom =
    (a3sv_mappingConeCokernelHomologyIso f₁ n).hom ≫
      HomologicalComplex.homologyMap (cokernel.map f₁ f₂ a b h) n := by
  let S₁ := ShortComplex.cokernelSequence f₁
  let S₂ := ShortComplex.cokernelSequence f₂
  let c := cokernel.map f₁ f₂ a b h
  let φ : S₁ ⟶ S₂ := ShortComplex.homMk a b c h.symm (by
    dsimp [S₁, S₂, c]
    simp)
  have hn := CochainComplex.mappingCone.descShortComplex_naturality φ
  have hh := congrArg (fun k => HomologicalComplex.homologyMap k n) hn
  dsimp only [a3sv_mappingConeCokernelHomologyIso, φ, S₁, S₂, c,
    asIso_hom] at hh ⊢
  simpa [ShortComplex.cokernelSequence, ShortComplex.homMk,
    HomologicalComplex.homologyMap_comp, Category.assoc] using hh

/-- IntersectionProductSV: the cokernels of two composable monomorphisms form
the canonical three-term quotient sequence. -/
def a3sv_cokernelCompShortComplex
    {C : Type u} [Category C] [Abelian C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : ShortComplex C :=
  ShortComplex.mk
    (cokernel.map f (f ≫ g) (𝟙 _) g (by simp))
    (cokernel.map (f ≫ g) g f (𝟙 _) (by simp)) (by
      apply (cancel_epi (cokernel.π f)).mp
      simp [Category.assoc, cokernel.map])

/-- IntersectionProductSV: the canonical quotient sequence of two composable
monomorphisms is short exact. -/
theorem a3sv_cokernelCompShortComplex_shortExact
    {C : Type u} [Category C] [Abelian C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [Mono f] [Mono g] :
    (a3sv_cokernelCompShortComplex f g).ShortExact := by
  have hmono : Mono (a3sv_cokernelCompShortComplex f g).f := by
    dsimp [a3sv_cokernelCompShortComplex]
    apply Abelian.mono_cokernel_map_of_isPullback
    refine IsPullback.of_vert_isIso_mono (fst := f) (snd := 𝟙 _)
      (f := g) (g := f ≫ g) ?_
    exact ⟨by simp⟩
  have hepi : Epi (a3sv_cokernelCompShortComplex f g).g := by
    dsimp [a3sv_cokernelCompShortComplex, cokernel.map]
    apply cokernel.desc_epi
  exact
    { exact := (kernelCokernelCompSequence_exact f g).exact 3 (by omega)
      mono_f := hmono
      epi_g := hepi }

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: a functor preserving cokernels carries the quotient
sequence of composable maps to the quotient sequence of their images. -/
def a3sv_cokernelCompShortComplexMapIso
    {A D : Type*} [Category A] [Abelian A] [Category D] [Abelian D]
    (F : A ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesColimitsOfShape WalkingParallelPair F]
    {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (a3sv_cokernelCompShortComplex f g).map F ≅
      a3sv_cokernelCompShortComplex (F.map f) (F.map g) := by
  let e1 := PreservesCokernel.iso F f
  let e3 := PreservesCokernel.iso F g
  let e2 := PreservesCokernel.iso F (f ≫ g) ≪≫
    cokernel.mapIso (F.map (f ≫ g)) (F.map f ≫ F.map g) (Iso.refl _) (Iso.refl _)
      (by simp)
  have h1 : F.map (cokernel.π f) ≫ e1.hom = cokernel.π (F.map f) :=
    PreservesCokernel.π_iso_hom F f
  have h3 : F.map (cokernel.π g) ≫ e3.hom = cokernel.π (F.map g) :=
    PreservesCokernel.π_iso_hom F g
  have h2 : F.map (cokernel.π (f ≫ g)) ≫ e2.hom =
      cokernel.π (F.map f ≫ F.map g) := by
    dsimp only [e2, Iso.trans_hom, cokernel.mapIso_hom]
    rw [← Category.assoc, PreservesCokernel.π_iso_hom]
    simp
  have hepi {U V : A} (a : U ⟶ V) : Epi (F.map (cokernel.π a)) := by
    have h : Epi (F.map (cokernel.π a) ≫ (PreservesCokernel.iso F a).hom) := by
      rw [PreservesCokernel.π_iso_hom]
      infer_instance
    exact (epi_comp_iff_of_isIso (F.map (cokernel.π a))
      (PreservesCokernel.iso F a).hom).mp h
  letI := hepi f
  letI := hepi (f ≫ g)
  refine ShortComplex.isoMk e1 e2 e3 ?_ ?_
  · apply (cancel_epi (F.map (cokernel.π f))).mp
    change F.map (cokernel.π f) ≫ e1.hom ≫
        (a3sv_cokernelCompShortComplex (F.map f) (F.map g)).f =
      F.map (cokernel.π f) ≫ F.map (a3sv_cokernelCompShortComplex f g).f ≫ e2.hom
    rw [reassoc_of% h1]
    have hs : cokernel.π f ≫ (a3sv_cokernelCompShortComplex f g).f =
        g ≫ cokernel.π (f ≫ g) := by simp [a3sv_cokernelCompShortComplex]
    rw [← Category.assoc (F.map (cokernel.π f)), ← F.map_comp (cokernel.π f) (a3sv_cokernelCompShortComplex f g).f,
      hs, F.map_comp g (cokernel.π (f ≫ g)),
      Category.assoc, h2]
    simp [a3sv_cokernelCompShortComplex]
  · apply (cancel_epi (F.map (cokernel.π (f ≫ g)))).mp
    change F.map (cokernel.π (f ≫ g)) ≫ e2.hom ≫
        (a3sv_cokernelCompShortComplex (F.map f) (F.map g)).g =
      F.map (cokernel.π (f ≫ g)) ≫ F.map (a3sv_cokernelCompShortComplex f g).g ≫ e3.hom
    rw [reassoc_of% h2]
    have hs : cokernel.π (f ≫ g) ≫ (a3sv_cokernelCompShortComplex f g).g =
        cokernel.π g := by simp [a3sv_cokernelCompShortComplex]
    rw [← Category.assoc (F.map (cokernel.π (f ≫ g))), ← F.map_comp (cokernel.π (f ≫ g)) (a3sv_cokernelCompShortComplex f g).g, hs, h3]
    simp [a3sv_cokernelCompShortComplex]

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: representatives in two successive filtration terms
compute the connecting map of their three quotient complexes. -/
theorem a3sv_cokernelComp_delta_representatives
    {D : Type u} [Category D] [Abelian D] {ι : Type*} {c : ComplexShape ι}
    {X Y Z : HomologicalComplex D c} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Mono f] [Mono g] (i j : ι) (hij : c.Rel i j) {A : D}
    (a : A ⟶ (cokernel g).cycles i) (b : A ⟶ (cokernel f).cycles j)
    (z : A ⟶ Z.X i) (y : A ⟶ Y.X j)
    (ha : a ≫ (cokernel g).iCycles i = z ≫ (cokernel.π g).f i)
    (hb : b ≫ (cokernel f).iCycles j = y ≫ (cokernel.π f).f j)
    (hyz : y ≫ g.f j = z ≫ Z.d i j) :
    a ≫ (cokernel g).homologyπ i ≫
        (a3sv_cokernelCompShortComplex_shortExact f g).δ i j hij =
      b ≫ (cokernel f).homologyπ j := by
  let S := a3sv_cokernelCompShortComplex f g
  have hf : (cokernel.π f).f j ≫ S.f.f j =
      g.f j ≫ (cokernel.π (f ≫ g)).f j := by
    have hh : cokernel.π f ≫ S.f = g ≫ cokernel.π (f ≫ g) := by
      dsimp [S, a3sv_cokernelCompShortComplex]
      simp
    exact congrArg (fun t => t.f j) hh
  have hg : (cokernel.π (f ≫ g)).f i ≫ S.g.f i = (cokernel.π g).f i := by
    have hh : cokernel.π (f ≫ g) ≫ S.g = cokernel.π g := by
      dsimp [S, a3sv_cokernelCompShortComplex]
      simp
    exact congrArg (fun t => t.f i) hh
  rw [← Category.assoc]
  apply (a3sv_cokernelCompShortComplex_shortExact f g).δ_eq' i j hij
    (a ≫ (cokernel g).homologyπ i)
    (z ≫ (cokernel.π (f ≫ g)).f i ≫ (cokernel (f ≫ g)).pOpcycles i) b
  · dsimp only [S, a3sv_cokernelCompShortComplex] at hg ⊢
    simp only [Category.assoc, HomologicalComplex.p_opcyclesMap,
      HomologicalComplex.homology_π_ι]
    rw [← Category.assoc a, ha]
    simp only [Category.assoc]
    rw [reassoc_of% hg]
  · dsimp only [S, a3sv_cokernelCompShortComplex] at hf ⊢
    rw [← cancel_mono ((cokernel (f ≫ g)).iCycles j)]
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.opcyclesToCycles_iCycles, HomologicalComplex.p_fromOpcycles]
    rw [← Category.assoc b, hb]
    simp only [Category.assoc]
    rw [hf, (cokernel.π (f ≫ g)).comm i j,
      ← Category.assoc y, hyz]
    simp only [Category.assoc]

/-- IntersectionProductSV: the first map in the composable-cokernel sequence
comes from the canonical map between the corresponding cokernel sequences. -/
def a3sv_cokernelSequenceHomLeft
    {C : Type u} [Category C] [Abelian C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ShortComplex.cokernelSequence f ⟶
      ShortComplex.cokernelSequence (f ≫ g) :=
  ShortComplex.homMk (𝟙 _) g
    (cokernel.map f (f ≫ g) (𝟙 _) g (by simp))
      (by simp [ShortComplex.cokernelSequence])
      (by simp [ShortComplex.cokernelSequence])

/-- IntersectionProductSV: the second map in the composable-cokernel sequence
comes from the canonical map between the corresponding cokernel sequences. -/
def a3sv_cokernelSequenceHomRight
    {C : Type u} [Category C] [Abelian C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ShortComplex.cokernelSequence (f ≫ g) ⟶
      ShortComplex.cokernelSequence g :=
  ShortComplex.homMk f (𝟙 _)
    (cokernel.map (f ≫ g) g f (𝟙 _) (by simp))
      (by simp [ShortComplex.cokernelSequence])
      (by simp [ShortComplex.cokernelSequence])

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the first mapping-cone comparison descends to the
first map of the composable-cokernel short complex. -/
theorem a3sv_mappingConeComp_desc_left {B : Type u} [CommRing B]
    {X Y Z : CochainComplex (ModuleCat.{u} B) ℤ}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (CochainComplex.mappingConeCompTriangle f g).mor₁ ≫
        CochainComplex.mappingCone.descShortComplex
          (ShortComplex.cokernelSequence (f ≫ g)) =
      CochainComplex.mappingCone.descShortComplex
          (ShortComplex.cokernelSequence f) ≫
        (a3sv_cokernelCompShortComplex f g).f := by
  change CochainComplex.mappingCone.map
      (ShortComplex.cokernelSequence f).f
      (ShortComplex.cokernelSequence (f ≫ g)).f
      (a3sv_cokernelSequenceHomLeft f g).τ₁
      (a3sv_cokernelSequenceHomLeft f g).τ₂
      (a3sv_cokernelSequenceHomLeft f g).comm₁₂.symm ≫ _ = _
  exact CochainComplex.mappingCone.descShortComplex_naturality
    (a3sv_cokernelSequenceHomLeft f g)

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the second mapping-cone comparison descends to the
second map of the composable-cokernel short complex. -/
theorem a3sv_mappingConeComp_desc_right {B : Type u} [CommRing B]
    {X Y Z : CochainComplex (ModuleCat.{u} B) ℤ}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (CochainComplex.mappingConeCompTriangle f g).mor₂ ≫
        CochainComplex.mappingCone.descShortComplex
          (ShortComplex.cokernelSequence g) =
      CochainComplex.mappingCone.descShortComplex
          (ShortComplex.cokernelSequence (f ≫ g)) ≫
        (a3sv_cokernelCompShortComplex f g).g := by
  change CochainComplex.mappingCone.map
      (ShortComplex.cokernelSequence (f ≫ g)).f
      (ShortComplex.cokernelSequence g).f
      (a3sv_cokernelSequenceHomRight f g).τ₁
      (a3sv_cokernelSequenceHomRight f g).τ₂
      (a3sv_cokernelSequenceHomRight f g).comm₁₂.symm ≫ _ = _
  exact CochainComplex.mappingCone.descShortComplex_naturality
    (a3sv_cokernelSequenceHomRight f g)

/-- IntersectionProductSV: the third comparison from the cone triangle of two
composable maps to the cone triangle of their cokernel quotient sequence. -/
def a3sv_mappingConeCompCokernelHom₃ {B : Type u} [CommRing B]
    {X Y Z : CochainComplex (ModuleCat.{u} B) ℤ}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    CochainComplex.mappingCone g ⟶
      CochainComplex.mappingCone (a3sv_cokernelCompShortComplex f g).f :=
  CochainComplex.mappingCone.map g (a3sv_cokernelCompShortComplex f g).f
    (cokernel.π f) (cokernel.π (f ≫ g)) (by
      dsimp [a3sv_cokernelCompShortComplex]
      simp)

/-- IntersectionProductSV: the last cone-to-cokernel descent map, typed at the
third object of the composable-cokernel short complex. -/
def a3sv_mappingConeCompCokernelDesc₃ {B : Type u} [CommRing B]
    {X Y Z : CochainComplex (ModuleCat.{u} B) ℤ}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    CochainComplex.mappingCone g ⟶ (a3sv_cokernelCompShortComplex f g).X₃ := by
  change CochainComplex.mappingCone g ⟶ cokernel g
  exact CochainComplex.mappingCone.descShortComplex
    (ShortComplex.cokernelSequence g)

/-- IntersectionProductSV: the first cone-to-cokernel descent map, typed at the
first object of the composable-cokernel short complex. -/
def a3sv_mappingConeCompCokernelDesc₁ {B : Type u} [CommRing B]
    {X Y Z : CochainComplex (ModuleCat.{u} B) ℤ}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    CochainComplex.mappingCone f ⟶ (a3sv_cokernelCompShortComplex f g).X₁ := by
  change CochainComplex.mappingCone f ⟶ cokernel f
  exact CochainComplex.mappingCone.descShortComplex
    (ShortComplex.cokernelSequence f)

/-- IntersectionProductSV: the third cone comparison is induced by the
canonical map from the last cokernel sequence to the quotient short complex. -/
def a3sv_cokernelSequenceHomThird {B : Type u} [CommRing B]
    {X Y Z : CochainComplex (ModuleCat.{u} B) ℤ}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    ShortComplex.cokernelSequence g ⟶ a3sv_cokernelCompShortComplex f g :=
  ShortComplex.homMk (cokernel.π f) (cokernel.π (f ≫ g)) (𝟙 _)
    (by simp [a3sv_cokernelCompShortComplex, ShortComplex.cokernelSequence])
    (by simp [a3sv_cokernelCompShortComplex, ShortComplex.cokernelSequence])

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the third cone comparison followed by the quotient
cone descent is the descent map for the last original cone. -/
theorem a3sv_mappingConeCompCokernelHom₃_desc {B : Type u} [CommRing B]
    {X Y Z : CochainComplex (ModuleCat.{u} B) ℤ}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    a3sv_mappingConeCompCokernelHom₃ f g ≫
        CochainComplex.mappingCone.descShortComplex
          (a3sv_cokernelCompShortComplex f g) =
      CochainComplex.mappingCone.descShortComplex
        (ShortComplex.cokernelSequence g) := by
  change CochainComplex.mappingCone.map
      (ShortComplex.cokernelSequence g).f
      (a3sv_cokernelCompShortComplex f g).f
      (a3sv_cokernelSequenceHomThird f g).τ₁
      (a3sv_cokernelSequenceHomThird f g).τ₂
      (a3sv_cokernelSequenceHomThird f g).comm₁₂.symm ≫ _ = _
  simpa [a3sv_cokernelSequenceHomThird] using
    CochainComplex.mappingCone.descShortComplex_naturality
      (a3sv_cokernelSequenceHomThird f g)

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the chain-level connecting map of a mapping-cone
triangle is the connecting map of the represented short exact sequence after
the cone-to-cokernel homology comparison. -/
theorem a3sv_mappingConeShortExact_delta {B : Type u} [CommRing B]
    (S : ShortComplex (CochainComplex (ModuleCat.{u} B) ℤ))
    (hS : S.ShortExact) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} B)
      (ComplexShape.up ℤ) 0).shiftMap
        (CochainComplex.mappingCone.triangle S.f).mor₃ n₀ n₁ (by omega) =
      HomologicalComplex.homologyMap
          (CochainComplex.mappingCone.descShortComplex S) n₀ ≫
        hS.δ n₀ n₁ h := by
  have ht := CochainComplex.mappingCone.homologySequenceδ_triangleh hS n₀ n₁ h
  rw [CochainComplex.homologySequenceδ_quotient_mapTriangle_obj] at ht
  have hh := congrArg (fun k =>
    (HomotopyCategory.homologyFunctorFactors
      (ModuleCat.{u} B) (ComplexShape.up ℤ) n₀).inv.app _ ≫ k ≫
    (HomotopyCategory.homologyFunctorFactors
      (ModuleCat.{u} B) (ComplexShape.up ℤ) n₁).hom.app _) ht
  dsimp [CochainComplex.mappingCone.triangle] at hh
  dsimp [CochainComplex.mappingCone.triangle]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_app] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the third composable-cone comparison commutes with
the connecting maps of the two cone triangles. -/
theorem a3sv_mappingConeCompCokernelHom₃_comm {B : Type u} [CommRing B]
    {X Y Z : CochainComplex (ModuleCat.{u} B) ℤ}
    (f : X ⟶ Y) (g : Y ⟶ Z) [Mono f] [Mono g] :
    (CochainComplex.mappingConeCompTriangle f g).mor₃ ≫
        (CochainComplex.mappingCone.descShortComplex
          (ShortComplex.cokernelSequence f))⟦1⟧' =
      a3sv_mappingConeCompCokernelHom₃ f g ≫
        (CochainComplex.mappingCone.triangle
          (a3sv_cokernelCompShortComplex f g).f).mor₃ := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply CochainComplex.mappingCone.ext_from _ (n + 1) n rfl
  · simp only [CochainComplex.shiftFunctor_obj_X', Int.reduceNeg, CochainComplex.mappingConeCompTriangle,
    CochainComplex.mappingCone.map, Pretriangulated.Triangle.mk_obj₃, Pretriangulated.Triangle.mk_obj₁,
    Pretriangulated.Triangle.mk_mor₃, Category.assoc, HomologicalComplex.comp_f, CochainComplex.shiftFunctor_map_f',
    CochainComplex.mappingCone.inl_v_triangle_mor₃_f_assoc, CochainComplex.shiftFunctor_obj_X,
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv, Preadditive.neg_comp,
    Category.id_comp, a3sv_cokernelCompShortComplex, a3sv_mappingConeCompCokernelHom₃, coequalizer_as_cokernel,
    CochainComplex.mappingCone.inl_v_desc_f_assoc, CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
    CochainComplex.HomComplex.Cochain.ofHom_v, CochainComplex.mappingCone.inl_v_triangle_mor₃_f, Preadditive.comp_neg,
    Category.comp_id, neg_inj]
    exact CochainComplex.mappingCone.inr_f_descShortComplex_f
      (ShortComplex.cokernelSequence f) (n + 1)
  · simp [CochainComplex.mappingConeCompTriangle,
      a3sv_cokernelCompShortComplex, a3sv_mappingConeCompCokernelHom₃,
      CochainComplex.mappingCone.map]

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the third cone comparison commutes with the
connecting maps when the first endpoint is typed through the quotient short
complex. -/
theorem a3sv_mappingConeCompCokernelHom₃_comm_typed {B : Type u} [CommRing B]
    {X Y Z : CochainComplex (ModuleCat.{u} B) ℤ}
    (f : X ⟶ Y) (g : Y ⟶ Z) [Mono f] [Mono g] :
    (CochainComplex.mappingConeCompTriangle f g).mor₃ ≫
        (a3sv_mappingConeCompCokernelDesc₁ f g)⟦1⟧' =
      a3sv_mappingConeCompCokernelHom₃ f g ≫
        (CochainComplex.mappingCone.triangle
          (a3sv_cokernelCompShortComplex f g).f).mor₃ := by
  exact a3sv_mappingConeCompCokernelHom₃_comm f g

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the connecting morphism of the composable-cone
triangle becomes the connecting morphism of the cokernel short exact sequence
after applying the endpoint cone-to-cokernel maps. -/
theorem a3sv_mappingConeCompCokernel_delta {B : Type u} [CommRing B]
    {X Y Z : CochainComplex (ModuleCat.{u} B) ℤ}
    (f : X ⟶ Y) (g : Y ⟶ Z) [Mono f] [Mono g]
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} B)
      (ComplexShape.up ℤ) 0).shiftMap
        (CochainComplex.mappingConeCompTriangle f g).mor₃ n₀ n₁ (by omega) ≫
      HomologicalComplex.homologyMap
        (a3sv_mappingConeCompCokernelDesc₁ f g) n₁ =
    HomologicalComplex.homologyMap
        (a3sv_mappingConeCompCokernelDesc₃ f g) n₀ ≫
      (a3sv_cokernelCompShortComplex_shortExact f g).δ n₀ n₁ h := by
  subst n₁
  change (HomologicalComplex.homologyFunctor (ModuleCat.{u} B)
      (ComplexShape.up ℤ) 0).shiftMap
        (CochainComplex.mappingConeCompTriangle f g).mor₃ n₀ (n₀ + 1) _ ≫
      ((HomologicalComplex.homologyFunctor (ModuleCat.{u} B)
        (ComplexShape.up ℤ) 0).shift (n₀ + 1)).map
          (a3sv_mappingConeCompCokernelDesc₁ f g) = _
  rw [← Functor.shiftMap_comp]
  rw [a3sv_mappingConeCompCokernelHom₃_comm_typed]
  change (HomologicalComplex.homologyFunctor (ModuleCat.{u} B)
      (ComplexShape.up ℤ) 0).shiftMap
        (a3sv_mappingConeCompCokernelHom₃ f g ≫
          (CochainComplex.mappingCone.triangle
            (a3sv_cokernelCompShortComplex f g).f).mor₃)
        n₀ (n₀ + 1) _ = _
  rw [Functor.shiftMap_comp']
  rw [a3sv_mappingConeShortExact_delta
    (a3sv_cokernelCompShortComplex f g)
    (a3sv_cokernelCompShortComplex_shortExact f g) n₀ (n₀ + 1) rfl]
  change HomologicalComplex.homologyMap
      (a3sv_mappingConeCompCokernelHom₃ f g) n₀ ≫
        HomologicalComplex.homologyMap
          (CochainComplex.mappingCone.descShortComplex
            (a3sv_cokernelCompShortComplex f g)) n₀ ≫
        (a3sv_cokernelCompShortComplex_shortExact f g).δ
          n₀ (n₀ + 1) (by simp) =
      HomologicalComplex.homologyMap
        (a3sv_mappingConeCompCokernelDesc₃ f g) n₀ ≫
        (a3sv_cokernelCompShortComplex_shortExact f g).δ
          n₀ (n₀ + 1) (by simp)
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp,
    a3sv_mappingConeCompCokernelHom₃_desc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the connecting morphism of the direct mapping-cone
spectral object becomes the connecting morphism of the composable-cokernel
short exact sequence. -/
theorem a3sv_mappingConeSpectralCokernel_delta {B : Type u} [CommRing B]
    {X Y Z : CochainComplex (ModuleCat.{u} B) ℤ}
    (f : X ⟶ Y) (g : Y ⟶ Z) [Mono f] [Mono g]
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} B)
      (ComplexShape.up ℤ) n₀).inv.app (CochainComplex.mappingCone g) ≫
      ((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{u} B)).mapHomologicalFunctor
        (HomotopyCategory.homologyFunctor (ModuleCat.{u} B)
          (ComplexShape.up ℤ) 0)).δ f g n₀ n₁ h ≫
      (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} B)
        (ComplexShape.up ℤ) n₁).hom.app (CochainComplex.mappingCone f) ≫
      (a3sv_mappingConeCokernelHomologyIso f n₁).hom =
    (a3sv_mappingConeCokernelHomologyIso g n₀).hom ≫
      (a3sv_cokernelCompShortComplex_shortExact f g).δ n₀ n₁ h := by
  rw [a3sv_mappingConeSpectral_delta_factorization]
  dsimp only [a3sv_mappingConeCokernelHomologyIso, asIso_hom]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  exact a3sv_mappingConeCompCokernel_delta f g n₀ n₁ h

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the filtration connecting map becomes the connecting
map of its quotient short exact sequence under the interval comparisons. -/
theorem a3sv_filtration_quotient_delta {B : Type} [CommRing B]
    (F : ℤ ⥤ CochainComplex (ModuleCat.{0} B) ℤ)
    {i j k : ℤ} (f : i ⟶ j) (g : j ⟶ k)
    [Mono (F.map f)] [Mono (F.map g)]
    (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    let S := ((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{0} B)).precomp F).mapHomologicalFunctor
        (HomotopyCategory.homologyFunctor (ModuleCat.{0} B) (ComplexShape.up ℤ) 0)
    (a3sv_mappingConeSpectralHomologyIso F g n₀).inv ≫
      S.δ f g n₀ n₁ h ≫
      (a3sv_mappingConeSpectralHomologyIso F f n₁).hom ≫
      (a3sv_mappingConeCokernelHomologyIso (F.map f) n₁).hom =
      (a3sv_mappingConeCokernelHomologyIso (F.map g) n₀).hom ≫
        (a3sv_cokernelCompShortComplex_shortExact (F.map f) (F.map g)).δ n₀ n₁ h := by
  dsimp only
  rw [a3sv_mappingConePrecomp_delta_factorization]
  dsimp only [a3sv_mappingConePrecompHomologyMap, a3sv_mappingConeSpectralHomologyIso]
  simp only [Iso.app_inv, Iso.app_hom, Category.assoc]
  rw [reassoc_of% (a3sv_mappingConeMappedArrow_inv_homologyFactor F f g n₀ n₁ h)]
  simp only [a3sv_mappingConeMappedArrow_eq_id, a3sv_mappingConeMappedArrow_inv_eq_id,
    HomologicalComplex.homologyMap_id, Category.id_comp, Category.comp_id,
    Iso.inv_hom_id_app_assoc]
  exact a3sv_mappingConeCompCokernel_delta (F.map f) (F.map g) n₀ n₁ h

/-- IntersectionProductSV: the cone inclusion is invertible when its source complex is zero. -/
theorem a3sv_mappingCone_inr_isIso_of_isZero {B : Type u} [CommRing B]
    {C D : CochainComplex (ModuleCat.{u} B) ℤ} (f : C ⟶ D) (hC : IsZero C) :
    IsIso (CochainComplex.mappingCone.inr f) := by
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro n
  refine ⟨⟨(CochainComplex.mappingCone.snd f).v n n (add_zero n),
    CochainComplex.mappingCone.inr_f_snd_v f n, ?_⟩⟩
  have hz : (CochainComplex.mappingCone.fst f).1.v n (n + 1) rfl = 0 :=
    ((HomologicalComplex.eval (ModuleCat.{u} B) (ComplexShape.up ℤ) (n + 1)).map_isZero hC).eq_of_tgt _ _
  simpa only [hz, zero_comp, zero_add] using
    CochainComplex.mappingCone.id_X f n (n + 1) rfl

open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: each column-filtration spectral page is a quotient of two interval-cohomology images. -/
def a3sv_totalColumnPageImageIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (r : ℤ) (hr : 1 ≤ r) (p q : ℤ) :
    let S := a3sv_totalColumnSpectralObject K
    let f : p - r + 1 ⟶ p := homOfLE (by omega)
    let g : p ⟶ p + 1 := homOfLE (by omega)
    let h : p + 1 ⟶ p + r := homOfLE (by omega)
    let a := ((S.H (-p-q)).map (twoδ₂Toδ₁ f g (f ≫ g) rfl)).hom
    let b := ((S.H (-p-q)).map (twoδ₂Toδ₁ (f ≫ g) h ((f ≫ g) ≫ h) rfl)).hom
    ((a3sv_totalColumnSpectralSequence K).page r hr).X (p,q) ≅
      ModuleCat.of B (b.range ⧸ (a.range.map b).comap b.range.subtype) := by
  let S := a3sv_totalColumnSpectralObject K
  letI := a3sv_homologicalFiltration_hasSpectralSequence S
  exact S.spectralSequencePageXIso a3sv_homologicalFiltrationData r hr (p,q)
    (p-r+1) p (p+1) (p+r) rfl rfl rfl rfl
    (-p-q-1) (-p-q) (-p-q+1) rfl ≪≫
      a3sv_spectralObjectEImageIso S _ _ _ (-p-q)

open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: the first column page is the interval cohomology
between consecutive filtration levels. -/
def a3sv_totalColumnFirstPageIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℤ) :
    ((a3sv_totalColumnSpectralSequence K).page 1).X (p, q) ≅
      ((a3sv_totalColumnSpectralObject K).H (-p - q)).obj
        (mk₁ (homOfLE (show p ≤ p + 1 by omega))) := by
  letI := a3sv_homologicalFiltration_hasSpectralSequence
    (a3sv_totalColumnSpectralObject K)
  letI := a3sv_homologicalFiltration_firstPage
  exact (a3sv_totalColumnSpectralObject K).spectralSequenceFirstPageXIso
    a3sv_homologicalFiltrationData (p, q) p (p + 1) rfl rfl (-p - q) rfl

open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: the first column page is the cohomology of the
quotient between successive extended column complexes. -/
def a3sv_totalColumnFirstPageCokernelIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℤ) :
    let F := (show Monotone Int.toNat from fun _ _ h => Int.toNat_le_toNat h).functor ⋙
      a3sv_totalColumnFunctor K ⋙ ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} B)
    ((a3sv_totalColumnSpectralSequence K).page 1).X (p, q) ≅
      (cokernel (F.map (homOfLE (show p ≤ p + 1 by omega)))).homology (-p - q) := by
  let F := (show Monotone Int.toNat from fun _ _ h => Int.toNat_le_toNat h).functor ⋙
    a3sv_totalColumnFunctor K ⋙ ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} B)
  let hp : p ≤ p + 1 := by omega
  let φ := (a3sv_totalColumnFunctor K).map
    (homOfLE (Int.toNat_le_toNat hp))
  have hm (i : ℕ) : Mono (φ.f i) := by
    apply (ModuleCat.mono_iff_injective _).mpr
    change Function.Injective
      (Submodule.inclusion ((a3sv_totalColumnFiltration K i).monotone
        (Int.toNat_le_toNat hp)))
    exact Submodule.inclusion_injective _
  letI : Mono (F.map (homOfLE hp)) := by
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
  exact a3sv_totalColumnFirstPageIso K p q ≪≫
    a3sv_mappingConeSpectralHomologyIso F (homOfLE hp) (-p - q) ≪≫
    a3sv_mappingConeCokernelHomologyIso (F.map (homOfLE hp)) (-p - q)

open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: interval cohomology starting at a zero filtration level is the homology of the upper level. -/
def a3sv_spectralIntervalFromZeroIso {B : Type u} [CommRing B]
    {ι : Type*} [Category ι] (F : ι ⥤ CochainComplex (ModuleCat.{u} B) ℤ)
    {i j : ι} (f : i ⟶ j) (hF : IsZero (F.obj i)) (n : ℤ) :
    ((((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{u} B)).precomp F).mapHomologicalFunctor
      (HomotopyCategory.homologyFunctor (ModuleCat.{u} B) (ComplexShape.up ℤ) 0)).H n).obj (mk₁ f) ≅
      (F.obj j).homology n := by
  letI := a3sv_mappingCone_inr_isIso_of_isZero (F.map f) hF
  exact a3sv_mappingConeSpectralHomologyIso F f n ≪≫
    (HomologicalComplex.homologyMapIso (asIso (CochainComplex.mappingCone.inr (F.map f))) n).symm

open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: the mapping-cone cohomology identification respects maps of filtration intervals. -/
theorem a3sv_mappingConeSpectralHomologyIso_naturality {B : Type u} [CommRing B]
    {ι : Type*} [Category ι] (F : ι ⥤ CochainComplex (ModuleCat.{u} B) ℤ)
    {i j i' j' : ι} (f : i ⟶ j) (g : i' ⟶ j') (a : mk₁ f ⟶ mk₁ g) (n : ℤ) :
    ((((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{u} B)).precomp F).mapHomologicalFunctor
      (HomotopyCategory.homologyFunctor (ModuleCat.{u} B) (ComplexShape.up ℤ) 0)).H n).map a ≫
        (a3sv_mappingConeSpectralHomologyIso F g n).hom =
      (a3sv_mappingConeSpectralHomologyIso F f n).hom ≫
        HomologicalComplex.homologyMap
          ((HomotopyCategory.composableArrowsFunctor (ModuleCat.{u} B)).map
            ((F.mapComposableArrows 1).map a)) n :=
  (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} B) (ComplexShape.up ℤ) n).hom.naturality _

set_option backward.isDefEq.respectTransparency false in
open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: the interval identification at a zero lower level respects interval morphisms. -/
theorem a3sv_spectralIntervalFromZeroIso_naturality {B : Type u} [CommRing B]
    {ι : Type*} [Category ι] (F : ι ⥤ CochainComplex (ModuleCat.{u} B) ℤ)
    {i j i' j' : ι} (f : i ⟶ j) (g : i' ⟶ j')
    (hf : IsZero (F.obj i)) (hg : IsZero (F.obj i'))
    (a : mk₁ f ⟶ mk₁ g) (n : ℤ) :
    ((((HomotopyCategory.spectralObjectMappingCone (ModuleCat.{u} B)).precomp F).mapHomologicalFunctor
      (HomotopyCategory.homologyFunctor (ModuleCat.{u} B) (ComplexShape.up ℤ) 0)).H n).map a ≫
        (a3sv_spectralIntervalFromZeroIso F g hg n).hom =
      (a3sv_spectralIntervalFromZeroIso F f hf n).hom ≫
        HomologicalComplex.homologyMap (F.map (a.app 1)) n := by
  letI := a3sv_mappingCone_inr_isIso_of_isZero (F.map f) hf
  letI := a3sv_mappingCone_inr_isIso_of_isZero (F.map g) hg
  dsimp only [a3sv_spectralIntervalFromZeroIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, a3sv_mappingConeSpectralHomologyIso_naturality]
  simp only [Category.assoc]
  apply congrArg ((a3sv_mappingConeSpectralHomologyIso F f n).hom ≫ ·)
  apply (cancel_epi (HomologicalComplex.homologyMap
    (CochainComplex.mappingCone.inr (F.map f)) n)).mp
  simp only [← Category.assoc]
  rw [← HomologicalComplex.homologyMap_comp]
  have hinr : CochainComplex.mappingCone.inr (F.map f) ≫
      (HomotopyCategory.composableArrowsFunctor (ModuleCat.{u} B)).map
        ((F.mapComposableArrows 1).map a) =
      F.map (a.app 1) ≫ CochainComplex.mappingCone.inr (F.map g) := by
    exact (CochainComplex.mappingCone.triangleMap _ _ _ _
      (ComposableArrows.naturality' ((F.mapComposableArrows 1).map a) 0 1)).comm₂
  rw [hinr, HomologicalComplex.homologyMap_comp]
  simp

/-- IntersectionProductSV: the initial column filtration complex is zero. -/
theorem a3sv_totalColumnComplex_zero {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) :
    IsZero (a3sv_totalColumnComplex K 0) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.Hom.ext
  funext i
  have hz : IsZero ((a3sv_totalColumnComplex K 0).X i) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    change Subsingleton (a3sv_totalColumnFiltration K i 0)
    rw [(a3sv_totalColumnFiltration_endpoints K i).1]
    infer_instance
  exact hz.eq_of_src _ _

/-- IntersectionProductSV: a bound on columns gives a uniform exhaustive filtration level in every total degree. -/
theorem a3sv_totalColumnFiltration_top_of_bound {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (m p : ℕ) (hmp : m < p) (hK : ∀ a, m < a → IsZero (K.X a)) (i : ℕ) :
    a3sv_totalColumnFiltration K i p = ⊤ := by
  let S := a3sv_totalColumnFiltration K i p
  have hq : ModuleCat.ofHom S.mkQ = 0 := by
    apply HomologicalComplex₂.total.hom_ext
    intro a b hab
    by_cases ha : a < p
    · ext x
      change S.mkQ ((HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) a b i hab).hom x) = 0
      apply (Submodule.Quotient.mk_eq_zero S).mpr
      change _ ∈ ⨆ (a : ℕ) (_ : a < p) (b : ℕ) (h : a + b = i),
        LinearMap.range (HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) a b i h).hom
      exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha
        (Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem hab ⟨x, rfl⟩)))
    · exact ((HomologicalComplex.eval (ModuleCat.{u} B) (ComplexShape.down ℕ) b).map_isZero
        (hK a (by omega))).eq_of_src _ _
  apply Submodule.eq_top_iff'.mpr
  intro x
  exact (Submodule.Quotient.mk_eq_zero S).mp (congrArg (fun f => f.hom x) hq)

/-- IntersectionProductSV: once the filtration index exceeds a total degree,
the corresponding component inclusion is invertible. -/
theorem a3sv_totalColumnInclusion_component_isIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p i : ℕ) (hi : i < p) :
    IsIso ((a3sv_totalColumnInclusion K p).f i) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · exact Subtype.val_injective
  · intro x
    refine ⟨⟨x, ?_⟩, rfl⟩
    have hp : a3sv_totalColumnFiltration K i p = ⊤ := by
      apply le_antisymm le_top
      simpa only [(a3sv_totalColumnFiltration_endpoints K i).2] using
        (a3sv_totalColumnFiltration K i).monotone (Nat.succ_le_iff.mpr hi)
    rw [hp]
    trivial

/-- IntersectionProductSV: degreewise exhaustion makes the filtration
inclusion an isomorphism on homology in that degree. -/
theorem a3sv_totalColumnInclusion_homologyMap_isIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p i : ℕ) (hi : i + 1 < p) :
    IsIso (HomologicalComplex.homologyMap
      (a3sv_totalColumnInclusion K p) i) := by
  rw [← quasiIsoAt_iff_isIso_homologyMap, quasiIsoAt_iff]
  let φ := ((HomologicalComplex.shortComplexFunctor
    (ModuleCat.{u} B) (ComplexShape.down ℕ) i).map
      (a3sv_totalColumnInclusion K p))
  change ShortComplex.QuasiIso φ
  haveI h1 : IsIso φ.τ₁ := by
    dsimp [φ]
    exact a3sv_totalColumnInclusion_component_isIso K p
      ((ComplexShape.down ℕ).prev i) (by
        simp only [ChainComplex.prev]
        omega)
  haveI h2 : IsIso φ.τ₂ := by
    dsimp [φ]
    exact a3sv_totalColumnInclusion_component_isIso K p i (by omega)
  haveI h3 : IsIso φ.τ₃ := by
    dsimp [φ]
    exact a3sv_totalColumnInclusion_component_isIso K p
      ((ComplexShape.down ℕ).next i) (by
        by_cases hz : i = 0
        · subst i
          rw [ChainComplex.next_nat_zero]
          omega
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
          rw [ChainComplex.next_nat_succ]
          omega)
  exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono φ

/-- IntersectionProductSV: beyond the column bound, the filtration inclusion identifies the filtered and total complexes. -/
theorem a3sv_totalColumnInclusion_isIso_of_bound {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (m p : ℕ) (hmp : m < p) (hK : ∀ a, m < a → IsZero (K.X a)) :
    IsIso (a3sv_totalColumnInclusion K p) := by
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro i
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · exact Subtype.val_injective
  · intro x
    refine ⟨⟨x, ?_⟩, rfl⟩
    rw [a3sv_totalColumnFiltration_top_of_bound K m p hmp hK i]
    trivial


end HodgeLean.Adapters
