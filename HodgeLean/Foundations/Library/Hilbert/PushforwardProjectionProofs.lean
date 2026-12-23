module

public import HodgeLean.Foundations.Library.Hilbert.PushforwardProjectionDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Frames.PullbackFrame
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.LocalMorphisms
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorSections
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.InvertibleExactness
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorSectionMaps
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorSectionSheafification
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Proofs for the projection formula of an invertible sheaf -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace HodgeLean.Foundations.Library.Hilbert

namespace PushforwardProjectionProofs

universe u

/-- The projection morphism at `G = f^* M` composed with the tensor comparison of `f^*` is the
unit of `f^* ⊣ f_*` at `M ⊗ L`, up to whiskering the unit at `M` by `L`. -/
theorem pushforwardProjectionMap_unit {X Z : Scheme.{u}} (f : Z ⟶ X) (M L : X.Modules) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ▷ L) ≫
        pushforwardProjectionMap f ((Scheme.Modules.pullback f).obj M) L ≫
          (Scheme.Modules.pushforward f).map
            (Functor.LaxMonoidal.μ (Scheme.Modules.pullback f) M L) =
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (M ⊗ L) := by
  have key : (Scheme.Modules.pullback f).map
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ▷ L) ≫
      ((Functor.Monoidal.μIso (Scheme.Modules.pullback f)
          ((Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj M)) L).inv ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app
          ((Scheme.Modules.pullback f).obj M) ▷ (Scheme.Modules.pullback f).obj L)) ≫
      Functor.LaxMonoidal.μ (Scheme.Modules.pullback f) M L = 𝟙 _ := by
    rw [Functor.Monoidal.μIso_inv]
    simp only [Category.assoc]
    erw [← Functor.OplaxMonoidal.δ_natural_left_assoc, ← comp_whiskerRight_assoc,
      Adjunction.left_triangle_components, id_whiskerRight, Category.id_comp,
      Functor.Monoidal.δ_μ]
  have h1 := (Scheme.Modules.pullbackPushforwardAdjunction f).unit_naturality
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ▷ L)
  simp only [pushforwardProjectionMap, Adjunction.homEquiv_unit, Category.assoc]
  erw [← Category.assoc ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ▷ L), ← h1,
    Category.assoc, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, key,
    CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

#print axioms pushforwardProjectionMap_unit

/-- An invertible projection morphism at `G = f^* O_X` gives the projection formula in the form
compatible with the units of `f^* ⊣ f_*`. -/
theorem pushforwardPullbackUnit_tensor_iso_of_isIso {X Z : Scheme.{u}} (f : Z ⟶ X)
    (L : X.Modules)
    [IsIso (pushforwardProjectionMap f ((Scheme.Modules.pullback f).obj (𝟙_ X.Modules)) L)] :
    ∃ ψ : (Scheme.Modules.pushforward f).obj
          ((Scheme.Modules.pullback f).obj (𝟙_ X.Modules)) ⊗ L ≅
        (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj L),
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (𝟙_ X.Modules) ▷ L) ≫ ψ.hom =
        (λ_ L).hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L := by
  refine ⟨asIso (pushforwardProjectionMap f ((Scheme.Modules.pullback f).obj (𝟙_ X.Modules)) L) ≪≫
    (Scheme.Modules.pushforward f).mapIso
      (Functor.Monoidal.μIso (Scheme.Modules.pullback f) (𝟙_ X.Modules) L) ≪≫
    (Scheme.Modules.pushforward f).mapIso ((Scheme.Modules.pullback f).mapIso (λ_ L)), ?_⟩
  simp only [Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom]
  rw [← Category.assoc (pushforwardProjectionMap _ _ _), ← Category.assoc,
    pushforwardProjectionMap_unit]
  exact (Scheme.Modules.pullbackPushforwardAdjunction f).unit_naturality (λ_ L).hom

#print axioms pushforwardPullbackUnit_tensor_iso_of_isIso

theorem pushforwardPullbackUnit_tensor_hom_aux {X Z : Scheme.{u}} (f : Z ⟶ X)
    (L : X.Modules) :
    ∃ ψ : (Scheme.Modules.pushforward f).obj
          ((Scheme.Modules.pullback f).obj (𝟙_ X.Modules)) ⊗ L ⟶
        (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj L),
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (𝟙_ X.Modules) ▷ L) ≫ ψ =
        (λ_ L).hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L := by
  refine ⟨pushforwardProjectionMap f ((Scheme.Modules.pullback f).obj (𝟙_ X.Modules)) L ≫
    (Scheme.Modules.pushforward f).map
      (Functor.LaxMonoidal.μ (Scheme.Modules.pullback f) (𝟙_ X.Modules) L) ≫
    (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullback f).map (λ_ L).hom), ?_⟩
  rw [← Category.assoc (pushforwardProjectionMap _ _ _), ← Category.assoc,
    pushforwardProjectionMap_unit]
  exact (Scheme.Modules.pullbackPushforwardAdjunction f).unit_naturality (λ_ L).hom

#print axioms pushforwardPullbackUnit_tensor_hom_aux

set_option maxHeartbeats 400000 in
/-- For a closed immersion the unit of `i^* ⊣ i_*` at the structure sheaf is an epimorphism.
The argument is the one of `closedSubscheme_unit_epi_aux`, for an
arbitrary closed immersion. -/
theorem closedImmersion_unit_epi {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (𝟙_ X.Modules)) := by
  let M : X.Modules := 𝟙_ X.Modules
  let N := (Scheme.Modules.pullback i).obj M
  let q : M ⟶ (Scheme.Modules.pushforward i).obj N :=
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M
  let σ : Γ(M, ⊤) := Scheme.Modules.unitSection ⊤
  let b : Γ(N, ⊤) := q.app ⊤ σ
  have hσ : ∀ W : X.Opens, W ≤ ⊤ →
      Function.Bijective fun g : Γ(X, W) =>
        g • (M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op σ : Γ(M, W)) :=
    fun W _ => Scheme.Modules.isFrameOn_unitSection (U := (⊤ : X.Opens)) ⊤ le_top le_top
  apply (Scheme.Modules.Hom.epi_iff_locallySurjective q).mpr
  intro U t x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  have hf := Scheme.Modules.bijective_smul_unit_app_of_bijective_smul i M σ hσ (i ⁻¹ᵁ V)
    (i.preimage_mono le_top)
  obtain ⟨c, hc⟩ := hf.surjective
    (show Γ(N, i ⁻¹ᵁ V) from ((Scheme.Modules.pushforward i).obj N).presheaf.map
      (homOfLE hVU).op t)
  obtain ⟨r, hr⟩ := i.app_surjective V hV c
  refine ⟨V, hVU, hxV, r • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ, ?_⟩
  rw [Scheme.Modules.Hom.app_smul]
  have he : q.app V (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ) =
      N.presheaf.map (homOfLE (le_top : i ⁻¹ᵁ V ≤ ⊤)).op b :=
    (AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res_eta
      i M (le_top : V ≤ ⊤) σ).symm
  rw [he]
  change (i.app V r : Γ(Z, i ⁻¹ᵁ V)) •
      N.presheaf.map (homOfLE (le_top : i ⁻¹ᵁ V ≤ ⊤)).op b =
    ((Scheme.Modules.pushforward i).obj N).presheaf.map (homOfLE hVU).op t
  exact (congrArg (fun z : Γ(Z, i ⁻¹ᵁ V) =>
    z • N.presheaf.map (homOfLE (le_top : i ⁻¹ᵁ V ≤ ⊤)).op b) hr).trans hc

#print axioms closedImmersion_unit_epi

/-- The commutative ring structure on the values of a commutative-ring presheaf viewed as a ring
presheaf (as in NYLL `PresheafPullbackMonoidal`). -/
local instance commRingAt {E : Type u} [SmallCategory E] (T : Eᵒᵖ ⥤ CommRingCat.{u}) (X : Eᵒᵖ) :
    CommRing ((T ⋙ forget₂ CommRingCat RingCat).obj X) :=
  inferInstanceAs (CommRing (T.obj X))

/-- The module structure on the values of a module presheaf over the commutative ring values. -/
local instance moduleAt {E : Type u} [SmallCategory E] (T : Eᵒᵖ ⥤ CommRingCat.{u})
    (M : PresheafOfModules.{u} (T ⋙ forget₂ CommRingCat RingCat)) (X : Eᵒᵖ) :
    Module (T.obj X) (M.obj X) := (M.obj X).isModule

/-- On module presheaves, the unit of the pullback-pushforward adjunction at a tensor product,
followed by the pushforward of the oplax comparison of the pullback, is the tensor product of the
units followed by the lax comparison of the pushforward. -/
theorem presheafPullback_unit_tensor_δ {C D : Type u} [SmallCategory C] [SmallCategory D]
    [Limits.HasFiniteProducts C] [Limits.HasFiniteProducts D] (F : C ⥤ D)
    [Limits.PreservesFiniteProducts F]
    {R : Dᵒᵖ ⥤ CommRingCat.{u}} {S : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ F.op ⋙ R)
    (P Q : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat)) :
    (PresheafOfModules.PullbackMonoidal.adj F φ).unit.app (P ⊗ Q) ≫
        (PresheafOfModules.PullbackMonoidal.pf F φ).map
          (Functor.OplaxMonoidal.δ (PresheafOfModules.PullbackMonoidal.pb F φ) P Q) =
      ((PresheafOfModules.PullbackMonoidal.adj F φ).unit.app P ⊗ₘ
          (PresheafOfModules.PullbackMonoidal.adj F φ).unit.app Q) ≫
        Functor.LaxMonoidal.μ (PresheafOfModules.PullbackMonoidal.pf F φ) _ _ := by
  have h := ((PresheafOfModules.PullbackMonoidal.adj F φ).homEquiv _ _).apply_symm_apply
    (((PresheafOfModules.PullbackMonoidal.adj F φ).unit.app P ⊗ₘ
        (PresheafOfModules.PullbackMonoidal.adj F φ).unit.app Q) ≫
      Functor.LaxMonoidal.μ (PresheafOfModules.PullbackMonoidal.pf F φ) _ _)
  rw [Adjunction.homEquiv_unit] at h
  exact h

/-- On module presheaves, the lax comparison of the pullback sends the tensor product of two
unit sections to the unit section of the tensor product. -/
theorem presheafPullback_μ_unit_tmul {C D : Type u} [SmallCategory C] [SmallCategory D]
    [Limits.HasFiniteProducts C] [Limits.HasFiniteProducts D] (F : C ⥤ D)
    [Limits.PreservesFiniteProducts F]
    {R : Dᵒᵖ ⥤ CommRingCat.{u}} {S : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ F.op ⋙ R)
    (P Q : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat RingCat)) (W : C)
    (x : P.obj (Opposite.op W)) (y : Q.obj (Opposite.op W)) :
    DFunLike.coe
        (α := (((PresheafOfModules.PullbackMonoidal.pb F φ).obj P).obj (Opposite.op (F.obj W)) ⊗
          ((PresheafOfModules.PullbackMonoidal.pb F φ).obj Q).obj (Opposite.op (F.obj W)) :))
        (β := fun _ => ((PresheafOfModules.PullbackMonoidal.pb F φ).obj (P ⊗ Q)).obj
          (Opposite.op (F.obj W)))
        ((Functor.LaxMonoidal.μ (PresheafOfModules.PullbackMonoidal.pb F φ) P Q).app
          (Opposite.op (F.obj W))).hom
        ((show ((PresheafOfModules.PullbackMonoidal.pb F φ).obj P).obj (Opposite.op (F.obj W)) from
            ((PresheafOfModules.PullbackMonoidal.adj F φ).unit.app P).app (Opposite.op W) x) ⊗ₜ[R.obj
              (Opposite.op (F.obj W))]
          (show ((PresheafOfModules.PullbackMonoidal.pb F φ).obj Q).obj (Opposite.op (F.obj W)) from
            ((PresheafOfModules.PullbackMonoidal.adj F φ).unit.app Q).app (Opposite.op W) y)) =
      ((PresheafOfModules.PullbackMonoidal.adj F φ).unit.app (P ⊗ Q)).app (Opposite.op W)
        (x ⊗ₜ[S.obj (Opposite.op W)] y) := by
  have h1 : (((PresheafOfModules.PullbackMonoidal.pf F φ).map
        (Functor.OplaxMonoidal.δ (PresheafOfModules.PullbackMonoidal.pb F φ) P Q)).app
          (Opposite.op W)).hom
        ((((PresheafOfModules.PullbackMonoidal.adj F φ).unit.app (P ⊗ Q)).app
          (Opposite.op W)).hom (x ⊗ₜ[S.obj (Opposite.op W)] y)) =
      ((Functor.LaxMonoidal.μ (PresheafOfModules.PullbackMonoidal.pf F φ) _ _).app
          (Opposite.op W)).hom
        ((((PresheafOfModules.PullbackMonoidal.adj F φ).unit.app P ⊗ₘ
          (PresheafOfModules.PullbackMonoidal.adj F φ).unit.app Q).app (Opposite.op W)).hom
            (x ⊗ₜ[S.obj (Opposite.op W)] y)) :=
    congr($(presheafPullback_unit_tensor_δ F φ P Q).app (Opposite.op W)
      (x ⊗ₜ[S.obj (Opposite.op W)] y))
  replace h1 := h1.trans ((congrArg (fun t => ((Functor.LaxMonoidal.μ
      (PresheafOfModules.PullbackMonoidal.pf F φ) ((PresheafOfModules.PullbackMonoidal.pb F φ).obj P)
      ((PresheafOfModules.PullbackMonoidal.pb F φ).obj Q)).app (Opposite.op W)).hom t)
      (PresheafOfModules.PullbackMonoidal.tensorHom_app_tmul _ _ (Opposite.op W) x y)).trans
    (PresheafOfModules.PullbackMonoidal.pf_μ_app_tmul F φ _ _ W _ _))
  have h2 : ((Functor.LaxMonoidal.μ (PresheafOfModules.PullbackMonoidal.pb F φ) P Q).app
        (Opposite.op (F.obj W))).hom
        (((Functor.OplaxMonoidal.δ (PresheafOfModules.PullbackMonoidal.pb F φ) P Q).app
          (Opposite.op (F.obj W))).hom
          ((((PresheafOfModules.PullbackMonoidal.adj F φ).unit.app (P ⊗ Q)).app
            (Opposite.op W)).hom (x ⊗ₜ[S.obj (Opposite.op W)] y))) =
      (((PresheafOfModules.PullbackMonoidal.adj F φ).unit.app (P ⊗ Q)).app
        (Opposite.op W)).hom (x ⊗ₜ[S.obj (Opposite.op W)] y) :=
    congr($(Functor.Monoidal.δ_μ (PresheafOfModules.PullbackMonoidal.pb F φ) P Q).app
      (Opposite.op (F.obj W))
      ((((PresheafOfModules.PullbackMonoidal.adj F φ).unit.app (P ⊗ Q)).app
        (Opposite.op W)).hom (x ⊗ₜ[S.obj (Opposite.op W)] y)))
  refine (congrArg (fun t => ((Functor.LaxMonoidal.μ (PresheafOfModules.PullbackMonoidal.pb F φ)
    P Q).app (Opposite.op (F.obj W))).hom t) h1).symm.trans ?_
  exact h2

/-- The presheaf pushforward along a morphism of schemes is a right adjoint (as in NYLL
`PullbackMonoidal`). -/
local instance presheafPushforward_isRightAdjoint {X Z : Scheme.{u}} (f : Z ⟶ X) :
    (PresheafOfModules.pushforward.{u} (F := TopologicalSpace.Opens.map f.base)
      f.toRingCatSheafHom.hom).IsRightAdjoint :=
  (PresheafOfModules.PullbackMonoidal.adj (TopologicalSpace.Opens.map f.base) (R := Z.sheaf.obj)
    (S := X.sheaf.obj) f.c).isRightAdjoint

/-- The sheaf pushforward along a morphism of schemes is a right adjoint. -/
local instance sheafPushforward_isRightAdjoint {X Z : Scheme.{u}} (f : Z ⟶ X) :
    (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint

/-- Naturality of the sheafification unit on sections. -/
theorem sheafify_map_unit_apply {X : Scheme.{u}} {P P' : X.PresheafOfModules} (g : P ⟶ P')
    (V : X.Opens) (z : P.obj (Opposite.op V)) :
    Scheme.Modules.Hom.app ((Scheme.Modules.sheafify X).map g) V
        (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app P).app
          (Opposite.op V) z) =
      ((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app P').app
        (Opposite.op V) (g.app (Opposite.op V) z) := by
  have h := (SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.naturality g
  exact (congr($(h.symm).app (Opposite.op V) z) :)

/-- The sheaf pullback unit after the sheafification unit, carried by the comparison of
sheafification with pullback, is the presheaf pullback unit followed by the sheafification unit
on the source. -/
theorem sheafificationCompPullback_unit_apply {X Z : Scheme.{u}} (f : Z ⟶ X)
    (P : X.PresheafOfModules) (V : X.Opens) (x : P.obj (Opposite.op V)) :
    Scheme.Modules.Hom.app
        (M := (Scheme.Modules.pullback f).obj ((Scheme.Modules.sheafify X).obj P))
        (N := (Scheme.Modules.sheafify Z).obj ((Scheme.Modules.pullback₀ f).obj P))
        ((SheafOfModules.sheafificationCompPullback f.toRingCatSheafHom).hom.app P) (f ⁻¹ᵁ V)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          ((Scheme.Modules.sheafify X).obj P)).app V
        (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app P).app
          (Opposite.op V) x)) =
      ((SheafOfModules.sheafifyAdj Z.sheaf.obj Z.ringCatSheaf.property).unit.app
          ((Scheme.Modules.pullback₀ f).obj P)).app (Opposite.op (f ⁻¹ᵁ V))
        (((PresheafOfModules.PullbackMonoidal.adj (TopologicalSpace.Opens.map f.base) (R := Z.sheaf.obj)
          (S := X.sheaf.obj) f.c).unit.app P).app (Opposite.op V) x) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).comp
      (SheafOfModules.pullbackPushforwardAdjunction f.toRingCatSheafHom))
    ((PresheafOfModules.pullbackPushforwardAdjunction f.toRingCatSheafHom.hom).comp
      (PresheafOfModules.sheafificationAdjunction (R₀ := Z.ringCatSheaf.obj)
        (𝟙 Z.ringCatSheaf.obj))) P
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app] at h
  have h' := congr($(h).app (Opposite.op V) x)
  simp only [PresheafOfModules.comp_app, ConcreteCategory.comp_apply] at h'
  exact h'

/-- Naturality of the unit of `f^* ⊣ f_*` on sections. -/
theorem pullbackUnit_app_naturality_apply {X Z : Scheme.{u}} (f : Z ⟶ X) {A A' : X.Modules}
    (φ : A' ⟶ A) {V : X.Opens} (a : Γ(A', V)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app A).app V (φ.app V a) =
      ((Scheme.Modules.pullback f).map φ).app (f ⁻¹ᵁ V)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app A').app V a) := by
  have h := congrArg (fun ψ => ψ.app V a)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality φ)
  simp only [Functor.id_map, Functor.comp_map, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply] at h
  exact h

/-- The tensor section formula for the pullback unit transports along morphisms of modules. -/
theorem pullback_unit_tensorSections_of_hom {X Z : Scheme.{u}} (f : Z ⟶ X)
    {A B A' B' : X.Modules} (φ : A' ⟶ A) (ψ : B' ⟶ B) {V : X.Opens} (a' : Γ(A', V))
    (b' : Γ(B', V))
    (h : ((Scheme.Modules.pushforward f).map
        (Functor.LaxMonoidal.μ (Scheme.Modules.pullback f) A' B')).app V
      (Scheme.Modules.tensorSections (L := (Scheme.Modules.pullback f).obj A')
        (M := (Scheme.Modules.pullback f).obj B') (U := f ⁻¹ᵁ V)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app A').app V a')
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app B').app V b')) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (A' ⊗ B')).app V
        (Scheme.Modules.tensorSections a' b')) :
    ((Scheme.Modules.pushforward f).map
        (Functor.LaxMonoidal.μ (Scheme.Modules.pullback f) A B)).app V
      (Scheme.Modules.tensorSections (L := (Scheme.Modules.pullback f).obj A)
        (M := (Scheme.Modules.pullback f).obj B) (U := f ⁻¹ᵁ V)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app A).app V (φ.app V a'))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app B).app V (ψ.app V b'))) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (A ⊗ B)).app V
        (Scheme.Modules.tensorSections (φ.app V a') (ψ.app V b')) := by
  rw [pullbackUnit_app_naturality_apply f φ a', pullbackUnit_app_naturality_apply f ψ b']
  erw [← Scheme.Modules.tensorHom_app_tensorSections ((Scheme.Modules.pullback f).map φ)
    ((Scheme.Modules.pullback f).map ψ) (U := f ⁻¹ᵁ V)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app A').app V a')
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app B').app V b')]
  erw [← Scheme.Modules.tensorHom_app_tensorSections φ ψ a' b']
  have hn := congrArg (fun χ => χ.app (f ⁻¹ᵁ V)
      (Scheme.Modules.tensorSections (L := (Scheme.Modules.pullback f).obj A')
        (M := (Scheme.Modules.pullback f).obj B') (U := f ⁻¹ᵁ V)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app A').app V a')
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app B').app V b')))
    (Functor.LaxMonoidal.μ_natural (Scheme.Modules.pullback f) φ ψ)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hn
  rw [Scheme.Modules.pushforward_map_app]
  erw [hn]
  have h' : ((Functor.LaxMonoidal.μ (Scheme.Modules.pullback f) A' B')).app (f ⁻¹ᵁ V)
      (Scheme.Modules.tensorSections (L := (Scheme.Modules.pullback f).obj A')
        (M := (Scheme.Modules.pullback f).obj B') (U := f ⁻¹ᵁ V)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app A').app V a')
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app B').app V b')) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (A' ⊗ B')).app V
        (Scheme.Modules.tensorSections a' b') := h
  erw [h']
  exact (pullbackUnit_app_naturality_apply f (φ ⊗ₘ ψ) (Scheme.Modules.tensorSections a' b')).symm

set_option maxHeartbeats 400000 in
/-- The tensor section formula for the pullback unit at sheafified presheaves and
sheafification-unit sections. -/
theorem pullback_unit_tensorSections_sheafify {X Z : Scheme.{u}} (f : Z ⟶ X)
    (P Q : X.PresheafOfModules) {V : X.Opens} (x : P.obj (Opposite.op V))
    (y : Q.obj (Opposite.op V)) :
    ((Scheme.Modules.pushforward f).map
        (Functor.LaxMonoidal.μ (Scheme.Modules.pullback f) ((Scheme.Modules.sheafify X).obj P)
          ((Scheme.Modules.sheafify X).obj Q))).app V
      (Scheme.Modules.tensorSections
        (L := (Scheme.Modules.pullback f).obj ((Scheme.Modules.sheafify X).obj P))
        (M := (Scheme.Modules.pullback f).obj ((Scheme.Modules.sheafify X).obj Q)) (U := f ⁻¹ᵁ V)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          ((Scheme.Modules.sheafify X).obj P)).app V
          (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app P).app
            (Opposite.op V) x))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          ((Scheme.Modules.sheafify X).obj Q)).app V
          (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app Q).app
            (Opposite.op V) y))) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          ((Scheme.Modules.sheafify X).obj P ⊗ (Scheme.Modules.sheafify X).obj Q)).app V
        (Scheme.Modules.tensorSections
          (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app P).app
            (Opposite.op V) x)
          (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app Q).app
            (Opposite.op V) y)) := by
  haveI : MorphismProperty.ContainsIdentities (C := X.PresheafOfModules)
      (SheafOfModules.presheafW (Opens.grothendieckTopology X) X.sheaf.obj) :=
    MorphismProperty.ContainsIdentities.inverseImage
      (P := (Opens.grothendieckTopology X).W (A := AddCommGrpCat.{u}))
      (PresheafOfModules.toPresheaf (X.sheaf.obj ⋙ forget₂ CommRingCat RingCat))
  letI := SheafOfModules.presheafW_isMonoidal
    (J := Opens.grothendieckTopology X) X.sheaf.obj X.ringCatSheaf.property
  let e := SheafOfModules.sheafificationCompPullback f.toRingCatSheafHom
  have hμ : Functor.LaxMonoidal.μ (Scheme.Modules.pullback f) ((Scheme.Modules.sheafify X).obj P)
        ((Scheme.Modules.sheafify X).obj Q) =
      MonoidalCategoryStruct.tensorHom (C := Z.Modules) (e.hom.app P) (e.hom.app Q) ≫
        (Functor.LaxMonoidal.μ (Scheme.Modules.sheafify Z) ((Scheme.Modules.pullback₀ f).obj P)
            ((Scheme.Modules.pullback₀ f).obj Q) ≫
          (Scheme.Modules.sheafify Z).map (Functor.LaxMonoidal.μ (Scheme.Modules.pullback₀ f) P Q)) ≫
        (e.inv.app (P ⊗ Q) : (Scheme.Modules.sheafify Z).obj ((Scheme.Modules.pullback₀ f).obj
          (P ⊗ Q)) ⟶ (Scheme.Modules.pullback f).obj ((Scheme.Modules.sheafify X).obj (P ⊗ Q))) ≫
          (Scheme.Modules.pullback f).map
            (Functor.OplaxMonoidal.δ (Scheme.Modules.sheafify X) P Q) :=
    Localization.Monoidal.functorMonoidalOfComp_μ (Scheme.Modules.sheafify X)
      (SheafOfModules.presheafW (Opens.grothendieckTopology X) X.sheaf.obj)
      (Scheme.Modules.pullback f) (Scheme.Modules.pullback₀ f ⋙ Scheme.Modules.sheafify Z) P Q
  have hinv : ∀ z, Scheme.Modules.Hom.app
      (M := (Scheme.Modules.sheafify Z).obj ((Scheme.Modules.pullback₀ f).obj (P ⊗ Q)))
      (N := (Scheme.Modules.pullback f).obj ((Scheme.Modules.sheafify X).obj (P ⊗ Q)))
      (e.inv.app (P ⊗ Q)) (f ⁻¹ᵁ V)
      (Scheme.Modules.Hom.app
        (M := (Scheme.Modules.pullback f).obj ((Scheme.Modules.sheafify X).obj (P ⊗ Q)))
        (N := (Scheme.Modules.sheafify Z).obj ((Scheme.Modules.pullback₀ f).obj (P ⊗ Q)))
        (e.hom.app (P ⊗ Q)) (f ⁻¹ᵁ V) z) = z := fun z =>
    (congr($(e.hom_inv_id_app (P ⊗ Q)).val.app (Opposite.op (f ⁻¹ᵁ V)) z) :)
  have hδ : Scheme.Modules.Hom.app (Functor.OplaxMonoidal.δ (Scheme.Modules.sheafify X) P Q) V
      (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app (P ⊗ Q)).app
        (Opposite.op V) (x ⊗ₜ[Γ(X, V)] y)) =
      Scheme.Modules.tensorSections
        (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app P).app
          (Opposite.op V) x)
        (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app Q).app
          (Opposite.op V) y) := by
    rw [← Scheme.Modules.sheafify_mu_app_tensorSections P Q x y]
    exact (congr($(Functor.Monoidal.μ_δ (Scheme.Modules.sheafify X) P Q).val.app (Opposite.op V)
      (Scheme.Modules.tensorSections
        (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app P).app
          (Opposite.op V) x)
        (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app Q).app
          (Opposite.op V) y))) :)
  rw [Scheme.Modules.pushforward_map_app, hμ]
  have s1 := Scheme.Modules.tensorHom_app_tensorSections (X := Z)
    (e.hom.app P : (Scheme.Modules.pullback f).obj ((Scheme.Modules.sheafify X).obj P) ⟶
      (Scheme.Modules.sheafify Z).obj ((Scheme.Modules.pullback₀ f).obj P))
    (e.hom.app Q : (Scheme.Modules.pullback f).obj ((Scheme.Modules.sheafify X).obj Q) ⟶
      (Scheme.Modules.sheafify Z).obj ((Scheme.Modules.pullback₀ f).obj Q)) (U := f ⁻¹ᵁ V)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
      ((Scheme.Modules.sheafify X).obj P)).app V
      (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app P).app
        (Opposite.op V) x))
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
      ((Scheme.Modules.sheafify X).obj Q)).app V
      (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app Q).app
        (Opposite.op V) y))
  have s2 := congrArg₂ (Scheme.Modules.tensorSections
      (L := (Scheme.Modules.sheafify Z).obj ((Scheme.Modules.pullback₀ f).obj P))
      (M := (Scheme.Modules.sheafify Z).obj ((Scheme.Modules.pullback₀ f).obj Q)) (U := f ⁻¹ᵁ V))
    (sheafificationCompPullback_unit_apply f P V x) (sheafificationCompPullback_unit_apply f Q V y)
  have s3 := Scheme.Modules.sheafify_mu_app_tensorSections ((Scheme.Modules.pullback₀ f).obj P)
    ((Scheme.Modules.pullback₀ f).obj Q) (U := f ⁻¹ᵁ V)
    (((PresheafOfModules.PullbackMonoidal.adj (TopologicalSpace.Opens.map f.base)
      (R := Z.sheaf.obj) (S := X.sheaf.obj) f.c).unit.app P).app (Opposite.op V) x)
    (((PresheafOfModules.PullbackMonoidal.adj (TopologicalSpace.Opens.map f.base)
      (R := Z.sheaf.obj) (S := X.sheaf.obj) f.c).unit.app Q).app (Opposite.op V) y)
  have s5 := presheafPullback_μ_unit_tmul (TopologicalSpace.Opens.map f.base) (R := Z.sheaf.obj)
    (S := X.sheaf.obj) f.c P Q V x y
  have s6 := sheafificationCompPullback_unit_apply f (P ⊗ Q) V (x ⊗ₜ[Γ(X, V)] y)
  have s8 := pullbackUnit_app_naturality_apply f
    (Functor.OplaxMonoidal.δ (Scheme.Modules.sheafify X) P Q)
    (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app (P ⊗ Q)).app
      (Opposite.op V) (x ⊗ₜ[Γ(X, V)] y))
  exact (congrArg (fun z => Scheme.Modules.Hom.app ((Scheme.Modules.pullback f).map
      (Functor.OplaxMonoidal.δ (Scheme.Modules.sheafify X) P Q)) (f ⁻¹ᵁ V)
    (Scheme.Modules.Hom.app
      (M := (Scheme.Modules.sheafify Z).obj ((Scheme.Modules.pullback₀ f).obj (P ⊗ Q)))
      (N := (Scheme.Modules.pullback f).obj ((Scheme.Modules.sheafify X).obj (P ⊗ Q)))
      (e.inv.app (P ⊗ Q)) (f ⁻¹ᵁ V)
      (Scheme.Modules.Hom.app ((Scheme.Modules.sheafify Z).map
          (Functor.LaxMonoidal.μ (Scheme.Modules.pullback₀ f) P Q)) (f ⁻¹ᵁ V)
        (Scheme.Modules.Hom.app (Functor.LaxMonoidal.μ (Scheme.Modules.sheafify Z)
            ((Scheme.Modules.pullback₀ f).obj P) ((Scheme.Modules.pullback₀ f).obj Q)) (f ⁻¹ᵁ V)
          z)))) (s1.trans s2)).trans
    ((congrArg (fun z => Scheme.Modules.Hom.app ((Scheme.Modules.pullback f).map
      (Functor.OplaxMonoidal.δ (Scheme.Modules.sheafify X) P Q)) (f ⁻¹ᵁ V)
    (Scheme.Modules.Hom.app
      (M := (Scheme.Modules.sheafify Z).obj ((Scheme.Modules.pullback₀ f).obj (P ⊗ Q)))
      (N := (Scheme.Modules.pullback f).obj ((Scheme.Modules.sheafify X).obj (P ⊗ Q)))
      (e.inv.app (P ⊗ Q)) (f ⁻¹ᵁ V)
      (Scheme.Modules.Hom.app ((Scheme.Modules.sheafify Z).map
          (Functor.LaxMonoidal.μ (Scheme.Modules.pullback₀ f) P Q)) (f ⁻¹ᵁ V) z))) s3).trans
    ((congrArg (fun z => Scheme.Modules.Hom.app ((Scheme.Modules.pullback f).map
      (Functor.OplaxMonoidal.δ (Scheme.Modules.sheafify X) P Q)) (f ⁻¹ᵁ V)
    (Scheme.Modules.Hom.app
      (M := (Scheme.Modules.sheafify Z).obj ((Scheme.Modules.pullback₀ f).obj (P ⊗ Q)))
      (N := (Scheme.Modules.pullback f).obj ((Scheme.Modules.sheafify X).obj (P ⊗ Q)))
      (e.inv.app (P ⊗ Q)) (f ⁻¹ᵁ V) z))
      ((sheafify_map_unit_apply (Functor.LaxMonoidal.μ (Scheme.Modules.pullback₀ f) P Q)
        (f ⁻¹ᵁ V) _).trans
        ((congrArg (fun w => ((SheafOfModules.sheafifyAdj Z.sheaf.obj Z.ringCatSheaf.property).unit.app
          ((Scheme.Modules.pullback₀ f).obj (P ⊗ Q))).app (Opposite.op (f ⁻¹ᵁ V)) w) s5).trans
          s6.symm))).trans
    ((congrArg (fun z => Scheme.Modules.Hom.app ((Scheme.Modules.pullback f).map
      (Functor.OplaxMonoidal.δ (Scheme.Modules.sheafify X) P Q)) (f ⁻¹ᵁ V) z) (hinv _)).trans
    (s8.symm.trans (congrArg (fun w => ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
      ((Scheme.Modules.sheafify X).obj P ⊗ (Scheme.Modules.sheafify X).obj Q)).app V w) hδ)))))

theorem pullback_unit_tensorSections_aux {X Z : Scheme.{u}} (f : Z ⟶ X) (A B : X.Modules)
    {V : X.Opens} (a : Γ(A, V)) (b : Γ(B, V)) :
    ((Scheme.Modules.pushforward f).map
        (Functor.LaxMonoidal.μ (Scheme.Modules.pullback f) A B)).app V
      (Scheme.Modules.tensorSections (L := (Scheme.Modules.pullback f).obj A)
        (M := (Scheme.Modules.pullback f).obj B) (U := f ⁻¹ᵁ V)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app A).app V a)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app B).app V b)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (A ⊗ B)).app V
        (Scheme.Modules.tensorSections a b) := by
  let adjX := SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property
  let ιX := SheafOfModules.toPMod (J := Opens.grothendieckTopology X) X.sheaf.obj
    X.ringCatSheaf.property
  have hc : ∀ (N : X.Modules) (n : Γ(N, V)),
      Scheme.Modules.Hom.app (M := (Scheme.Modules.sheafify X).obj (ιX.obj N)) (N := N)
        (adjX.counit.app N) V ((adjX.unit.app (ιX.obj N)).app (Opposite.op V) n) = n :=
    fun N n => (congr($(adjX.right_triangle_components N).app (Opposite.op V) n) :)
  have key := pullback_unit_tensorSections_of_hom f (adjX.counit.app A) (adjX.counit.app B)
    ((adjX.unit.app (ιX.obj A)).app (Opposite.op V) a)
    ((adjX.unit.app (ιX.obj B)).app (Opposite.op V) b)
    (pullback_unit_tensorSections_sheafify f (ιX.obj A) (ιX.obj B) a b)
  rw [hc A a, hc B b] at key
  exact key

#print axioms pullback_unit_tensorSections_aux

/-- The unit of the restriction adjunction of an open `U` is bijective on sections over opens
inside `U`. -/
theorem restrictUnit_app_bijective {X : Scheme.{u}} (L : X.Modules) (U : X.Opens) {W : X.Opens}
    (hW : W ≤ U) :
    Function.Bijective (((Scheme.Modules.restrictAdjunction U.ι).unit.app L).app W) := by
  have heq : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W :=
    (Scheme.Hom.image_preimage_eq_opensRange_inf U.ι W).trans
      (by rw [Scheme.Opens.opensRange_ι]; exact inf_eq_right.mpr hW)
  rw [Scheme.Modules.restrictAdjunction_unit_app_app]
  have hh : homOfLE (U.ι.image_preimage_le W) = eqToHom heq := Subsingleton.elim _ _
  rw [hh]
  exact ConcreteCategory.bijective_of_isIso (L.presheaf.mapIso (eqToIso heq).op).hom

/-- The restriction of the unit of the restriction adjunction is an isomorphism. -/
theorem isIso_restrict_restrictUnit {X : Scheme.{u}} (L : X.Modules) (U : X.Opens) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map
      ((Scheme.Modules.restrictAdjunction U.ι).unit.app L)) := by
  have h := (Scheme.Modules.restrictAdjunction U.ι).left_triangle_components L
  haveI : IsIso ((Scheme.Modules.restrictFunctor U.ι).map
      ((Scheme.Modules.restrictAdjunction U.ι).unit.app L) ≫
      (Scheme.Modules.restrictAdjunction U.ι).counit.app
        ((Scheme.Modules.restrictFunctor U.ι).obj L)) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_right _
    ((Scheme.Modules.restrictAdjunction U.ι).counit.app ((Scheme.Modules.restrictFunctor U.ι).obj L))

/-- After pullback along `f`, the unit of the restriction adjunction of `U` is bijective on
sections over opens inside `f ⁻¹ᵁ U`. -/
theorem pullback_restrictUnit_app_bijective {X Z : Scheme.{u}} (f : Z ⟶ X) (L : X.Modules)
    (U : X.Opens) {W' : Z.Opens} (hW' : W' ≤ f ⁻¹ᵁ U) :
    Function.Bijective (((Scheme.Modules.pullback f).map
      ((Scheme.Modules.restrictAdjunction U.ι).unit.app L)).app W') := by
  let u := (Scheme.Modules.restrictAdjunction U.ι).unit.app L
  let φ := (Scheme.Modules.pullback f).map u
  have hfact : (f ⁻¹ᵁ U).ι ≫ f = (f ∣_ U) ≫ U.ι := (morphismRestrict_ι f U).symm
  let e : Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback (f ⁻¹ᵁ U).ι ≅
      Scheme.Modules.pullback U.ι ⋙ Scheme.Modules.pullback (f ∣_ U) :=
    Scheme.Modules.pullbackComp _ _ ≪≫ Scheme.Modules.pullbackCongr hfact ≪≫
      (Scheme.Modules.pullbackComp _ _).symm
  have hu : IsIso ((Scheme.Modules.pullback U.ι).map u) :=
    (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback U.ι) u).mp
      (isIso_restrict_restrictUnit L U)
  have h1 : IsIso ((Scheme.Modules.pullback U.ι ⋙ Scheme.Modules.pullback (f ∣_ U)).map u) := by
    change IsIso ((Scheme.Modules.pullback (f ∣_ U)).map ((Scheme.Modules.pullback U.ι).map u))
    infer_instance
  have hC : IsIso ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).map φ) :=
    (NatIso.isIso_map_iff e u).mpr h1
  have h2 : IsIso ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map φ) :=
    (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι) φ).mpr hC
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app] at h2
  have h3 : IsIso (φ.app ((f ⁻¹ᵁ U).ι ''ᵁ ((f ⁻¹ᵁ U).ι ⁻¹ᵁ W'))) := h2 ((f ⁻¹ᵁ U).ι ⁻¹ᵁ W')
  have heq : (f ⁻¹ᵁ U).ι ''ᵁ ((f ⁻¹ᵁ U).ι ⁻¹ᵁ W') = W' :=
    (Scheme.Hom.image_preimage_eq_opensRange_inf (f ⁻¹ᵁ U).ι W').trans
      (by rw [Scheme.Opens.opensRange_ι]; exact inf_eq_right.mpr hW')
  rw [heq] at h3
  exact ConcreteCategory.bijective_of_isIso (φ.app W')

theorem pullback_isFrameOn_aux {X Z : Scheme.{u}} (f : Z ⟶ X) {L : X.Modules} {U W : X.Opens}
    {s : Γ(L, U)} (hs : Scheme.Modules.IsFrameOn s W) :
    Scheme.Modules.IsFrameOn (M := (Scheme.Modules.pullback f).obj L) (U := f ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app U s) (f ⁻¹ᵁ W) := by
  intro W' hW'U hW'W
  let u := (Scheme.Modules.restrictAdjunction U.ι).unit.app L
  let Lt : X.Modules :=
    (Scheme.Modules.pushforward U.ι).obj ((Scheme.Modules.restrictFunctor U.ι).obj L)
  let φ := (Scheme.Modules.pullback f).map u
  have hle : U.ι ⁻¹ᵁ (⊤ : X.Opens) ≤ U.ι ⁻¹ᵁ U := by
    rw [Scheme.Opens.ι_preimage_self]; exact le_top
  let st : Γ(Lt, ⊤) :=
    ((Scheme.Modules.restrictFunctor U.ι).obj L).presheaf.map (homOfLE hle).op (u.app U s)
  have K1 : Lt.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op st = u.app U s := by
    change ((Scheme.Modules.restrictFunctor U.ι).obj L).presheaf.map
        (homOfLE (U.ι.preimage_mono (le_top : U ≤ ⊤))).op
        (((Scheme.Modules.restrictFunctor U.ι).obj L).presheaf.map (homOfLE hle).op
          (u.app U s)) = u.app U s
    refine (AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res_res
      ((Scheme.Modules.restrictFunctor U.ι).obj L) hle (U.ι.preimage_mono (le_top : U ≤ ⊤))
      (u.app U s)).trans ?_
    have e : (homOfLE ((U.ι.preimage_mono (le_top : U ≤ ⊤)).trans hle)).op =
        𝟙 (Opposite.op (U.ι ⁻¹ᵁ U)) := rfl
    change ((Scheme.Modules.restrictFunctor U.ι).obj L).presheaf.map
      (homOfLE ((U.ι.preimage_mono (le_top : U ≤ ⊤)).trans hle)).op (u.app U s) = _
    rw [e, CategoryTheory.Functor.map_id]
    rfl
  have hσ : ∀ W'' : X.Opens, W'' ≤ W ⊓ U →
      Function.Bijective fun g : Γ(X, W'') =>
        g • (Lt.presheaf.map (homOfLE (le_top : W'' ≤ ⊤)).op st : Γ(Lt, W'')) := by
    intro W'' hW''
    have hW''U : W'' ≤ U := hW''.trans inf_le_right
    have hr : Lt.presheaf.map (homOfLE (le_top : W'' ≤ ⊤)).op st =
        u.app W'' (L.presheaf.map (homOfLE hW''U).op s) := by
      refine (AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res_res
        Lt (le_top : U ≤ ⊤) hW''U st).symm.trans ?_
      refine (congrArg (fun z : Γ(Lt, U) => Lt.presheaf.map (homOfLE hW''U).op z) K1).trans ?_
      exact (AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.app_res
        u hW''U s).symm
    rw [hr]
    have hfun : (fun g : Γ(X, W'') => g • u.app W'' (L.presheaf.map (homOfLE hW''U).op s)) =
        (u.app W'') ∘ (fun g : Γ(X, W'') => g • L.presheaf.map (homOfLE hW''U).op s) :=
      funext fun g => (Scheme.Modules.Hom.app_smul u g _).symm
    rw [hfun]
    exact (restrictUnit_app_bijective L U hW''U).comp (hs hW''U (hW''.trans inf_le_left))
  have hW'V : W' ≤ f ⁻¹ᵁ (W ⊓ U) := le_inf hW'W hW'U
  have hN := Scheme.Modules.bijective_smul_unit_app_of_bijective_smul f Lt st hσ W' hW'V
  have hnat : φ.app (f ⁻¹ᵁ U) (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app U s) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app Lt).app U (u.app U s) := by
    have h := congrArg (fun ψ => ψ.app U s)
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality u)
    simp only [Functor.id_map, Functor.comp_map, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply] at h
    exact h.symm
  have hval : φ.app W' (((Scheme.Modules.pullback f).obj L).presheaf.map (homOfLE hW'U).op
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app U s)) =
      ((Scheme.Modules.pullback f).obj Lt).presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app Lt).app ⊤ st) := by
    refine (AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.app_res
      φ hW'U _).trans ?_
    rw [hnat, ← K1]
    have he := AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res_eta
      f Lt (le_top : U ≤ ⊤) st
    refine (congrArg (fun z : Γ((Scheme.Modules.pullback f).obj Lt, f ⁻¹ᵁ U) =>
      ((Scheme.Modules.pullback f).obj Lt).presheaf.map (homOfLE hW'U).op z) he.symm).trans ?_
    exact AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res_res
      ((Scheme.Modules.pullback f).obj Lt) (f.preimage_mono (le_top : U ≤ ⊤)) hW'U _
  have hcomp : (φ.app W') ∘ (fun g : Γ(Z, W') => g •
        (((Scheme.Modules.pullback f).obj L).presheaf.map (homOfLE hW'U).op
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app U s) :
            Γ((Scheme.Modules.pullback f).obj L, W'))) =
      fun g : Γ(Z, W') => g •
        (((Scheme.Modules.pullback f).obj Lt).presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app Lt).app ⊤ st) :
            Γ((Scheme.Modules.pullback f).obj Lt, W')) := by
    funext g
    simp only [Function.comp_apply]
    rw [Scheme.Modules.Hom.app_smul, hval]
  exact ((pullback_restrictUnit_app_bijective f L U hW'U).of_comp_iff' _).mp (hcomp ▸ hN)

#print axioms pullback_isFrameOn_aux

/-- The projection morphism sends `m ⊗ s` to `m ⊗ f^* s` on sections. -/
theorem pushforwardProjectionMap_app_tensorSections {X Z : Scheme.{u}} (f : Z ⟶ X)
    (G : Z.Modules) (L : X.Modules) {V : X.Opens} (m : Γ(G, f ⁻¹ᵁ V)) (s : Γ(L, V)) :
    (pushforwardProjectionMap f G L).app V
        (Scheme.Modules.tensorSections (L := (Scheme.Modules.pushforward f).obj G) (M := L)
          (U := V) m s) =
      Scheme.Modules.tensorSections (L := G) (M := (Scheme.Modules.pullback f).obj L)
        (U := f ⁻¹ᵁ V) m (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app V s) := by
  have htri : ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app G).app (f ⁻¹ᵁ V)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pushforward f).obj G)).app V m) = m := by
    have h := congrArg (fun φ => (φ.app V) m)
      ((Scheme.Modules.pullbackPushforwardAdjunction f).right_triangle_components G)
    simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
      ConcreteCategory.comp_apply] at h
    exact h
  rw [pushforwardProjectionMap, Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply,
    ← pullback_unit_tensorSections_aux f ((Scheme.Modules.pushforward f).obj G) L m s]
  have hc : ∀ {A B C : Z.Modules} (g₁ : A ⟶ B) (g₂ : B ⟶ C)
      (y : Γ((Scheme.Modules.pushforward f).obj A, V)),
      ((Scheme.Modules.pushforward f).map g₂).app V
          (((Scheme.Modules.pushforward f).map g₁).app V y) =
        ((Scheme.Modules.pushforward f).map (g₁ ≫ g₂)).app V y := by
    intro A B C g₁ g₂ y
    rw [CategoryTheory.Functor.map_comp, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  refine (hc _ _ _).trans ?_
  simp only [Functor.Monoidal.μIso_inv, Functor.Monoidal.μ_δ_assoc]
  change ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app G ▷
      (Scheme.Modules.pullback f).obj L).app (f ⁻¹ᵁ V) _ = _
  refine (Scheme.Modules.whiskerRight_app_tensorSections
    ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app G)
    ((Scheme.Modules.pullback f).obj L) _ _).trans ?_
  exact congrArg (fun z : Γ(G, f ⁻¹ᵁ V) => Scheme.Modules.tensorSections (M := (Scheme.Modules.pullback f).obj L) z
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app V s)) htri

#print axioms pushforwardProjectionMap_app_tensorSections

theorem pushforwardProjectionMap_isIso_aux {X Z : Scheme.{u}} (f : Z ⟶ X) (G : Z.Modules)
    (L : X.Modules) (hL : L.IsInvertible) :
    IsIso (pushforwardProjectionMap f G L) := by
  obtain ⟨U, s, hs, hcover⟩ := hL.exists_frame_cover
  refine Scheme.Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top _ U hcover fun x V hV => ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  have h1 := (hs x).bijective_tensorSections ((Scheme.Modules.pushforward f).obj G) hV hV
  have h2 := (pullback_isFrameOn_aux f (hs x)).bijective_tensorSections G
    (f.preimage_mono hV) (f.preimage_mono hV)
  have heq : (⇑(ConcreteCategory.hom ((pushforwardProjectionMap f G L).app V))) ∘
      (fun m : Γ((Scheme.Modules.pushforward f).obj G, V) =>
        Scheme.Modules.tensorSections m (L.presheaf.map (homOfLE hV).op (s x))) =
      (fun m : Γ(G, f ⁻¹ᵁ V) =>
        Scheme.Modules.tensorSections m (((Scheme.Modules.pullback f).obj L).presheaf.map
          (homOfLE (f.preimage_mono hV)).op
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app (U x) (s x)))) := by
    funext m
    simp only [Function.comp_apply]
    refine (pushforwardProjectionMap_app_tensorSections f G L (V := V) m _).trans ?_
    congr 1
    exact (AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_bijective_smul_unit_app_of_bijective_smul.AlgebraicGeometry.Scheme.Modules.FramePullback.res_eta
      f L hV (s x)).symm
  exact (Function.Bijective.of_comp_iff _ h1).1 (heq ▸ h2)

#print axioms pushforwardProjectionMap_isIso_aux

theorem pushforwardPullbackUnit_tensor_iso_aux {X Z : Scheme.{u}} (f : Z ⟶ X)
    (L : X.Modules) (hL : L.IsInvertible) :
    ∃ ψ : (Scheme.Modules.pushforward f).obj
          ((Scheme.Modules.pullback f).obj (𝟙_ X.Modules)) ⊗ L ≅
        (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj L),
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (𝟙_ X.Modules) ▷ L) ≫ ψ.hom =
        (λ_ L).hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L := by
  haveI := pushforwardProjectionMap_isIso_aux f ((Scheme.Modules.pullback f).obj (𝟙_ X.Modules))
    L hL
  exact pushforwardPullbackUnit_tensor_iso_of_isIso f L

#print axioms pushforwardPullbackUnit_tensor_iso_aux

theorem closedImmersion_unit_tensor_isIso_aux {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (L : X.Modules) (hL : L.IsInvertible)
    (ψ : (Scheme.Modules.pushforward i).obj
          ((Scheme.Modules.pullback i).obj (𝟙_ X.Modules)) ⊗ L ⟶
        (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj L))
    (hψ : ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (𝟙_ X.Modules) ▷ L) ≫ ψ =
        (λ_ L).hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L) :
    IsIso ψ := by
  haveI := closedImmersion_unit_epi i
  haveI : Epi ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (𝟙_ X.Modules) ▷ L) :=
    Functor.map_epi (tensorRight L)
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (𝟙_ X.Modules))
  obtain ⟨ψ₀, hψ₀⟩ := pushforwardPullbackUnit_tensor_iso_aux i L hL
  have h : ψ = ψ₀.hom := (cancel_epi _).1 (hψ.trans hψ₀.symm)
  rw [h]
  infer_instance

#print axioms closedImmersion_unit_tensor_isIso_aux

end PushforwardProjectionProofs

end HodgeLean.Foundations.Library.Hilbert
