module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.ClosedSubschemeSerreVanishing
public import HodgeLean.Foundations.Library.Hilbert.ClosedSubschemeSerreVanishingProofs
public import HodgeLean.Foundations.Library.Hilbert.PushforwardProjection
public import HodgeLean.Foundations.Library.Hilbert.PushforwardProjectionProofs
public import HodgeLean.Foundations.Library.BaseChange.SectionUnitOnOpens
public import HodgeLean.Foundations.Program.G32Native.PairedConormalGlobalSectionLift
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentImage
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.FiniteType.FiniteTypeKernel
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.InvertibleExactness
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Exactness
public import HodgeLean.Foundations.Library.BaseChange.AffinePushforwardLocalization
public import HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeChartTensor

/-! # Generic steps for the closed restriction statements C1, C2 of B6c

Filled generic steps used by the bodies of `projectiveFlattening_closedRestriction_surjective_aux`
and `projectiveFlattening_closedRestriction_kernel_aux`:

* `twist_sections_surjective_eventually_of_finite`: for a finite morphism `ι : W ⟶ ℙⁿ_R`, `R`
  Noetherian, and an epimorphism `φ : G ⟶ H` of quasi-coherent `𝒪_W`-modules with `G` of finite
  type, the global sections of `φ ⊗ ι^* 𝒪(d)` are surjective for `d ≫ 0` (Serre vanishing for the
  coherent kernel, `finite_twist_HSucc_subsingleton`, and the Čech lifting of global sections,
  `paired_global_sections_surjective_of_cech_h1`);
* `unit_app_surjective_of_twistIso`, `unit_app_eq_zero_of_twistIso`: the unit of `a^* ⊣ a_*` at
  `F ≅ G ⊗ N`, `N` invertible, read through the unit at `G` tensored with `N` (projection map
  `pushforwardProjectionMap_unit`, invertible for invertible `N`);
* `closedImmersion_unit_epi_of_isQuasicoherent`: along a closed immersion the unit
  `M ⟶ f_* f^* M` of a quasi-coherent module is an epimorphism (on an affine open `U` the chart
  tensor coordinates `pushforwardBaseChangeMap_affineChartTensor` identify the sections of
  `f^* M` over `f⁻¹ U` with `Γ(f⁻¹ U) ⊗_{Γ(U)} Γ(M, U)`, and `Γ(U) ⟶ Γ(f⁻¹ U)` is onto);
* bookkeeping for section units along an equality of opens and for the submodule `I • ⊤` under
  morphisms of modules.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveFlatteningClosedUnitSteps

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-- High twists of an epimorphism of quasi-coherent modules on a scheme finite over `ℙⁿ_R` are
surjective on global sections: the kernel is coherent, Serre vanishing kills its first Čech
cohomology on the pulled-back standard cover, and the long exact sequence lifts every global
section. Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Ch. III, Thm. 5.2(b) (Serre
vanishing) and Ch. III, Thm. 4.5 (Čech cohomology of quasi-coherent sheaves), citation not checked
against the text. -/
theorem twist_sections_surjective_eventually_of_finite
    {R : Type} [CommRing R] [IsNoetherianRing R] {n : ℕ} {W : Scheme.{0}}
    (ι : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) [IsFinite ι]
    {G H : W.Modules} [G.IsQuasicoherent] [G.IsFiniteType] [H.IsQuasicoherent]
    (φ : G ⟶ H) (hφ : Epi φ) :
    ∃ c : ℕ, ∀ d ≥ c, Function.Surjective
      ((φ ▷ (Scheme.Modules.pullback ι).obj
        ((ProjSpace.twistingSheaf R n).tensorPow d)).app ⊤) := by
  have := hφ
  have : IsLocallyNoetherian W :=
    LocallyOfFiniteType.isLocallyNoetherian (ι ≫ ProjSpace.π R n)
  have : (kernel φ).IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_kernel_native (X := W) φ
  have : (kernel φ).IsFiniteType :=
    SheafOfModules.isFiniteType_kernel_on_locallyNoetherian (X := W) φ
  obtain ⟨c, hc⟩ := finite_twist_HSucc_subsingleton ι (kernel φ)
  refine ⟨c, fun d hd => ?_⟩
  let N := (Scheme.Modules.pullback ι).obj ((ProjSpace.twistingSheaf R n).tensorPow d)
  let S : ShortComplex W.Modules := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_kernel φ
      mono_f := inferInstance
      epi_g := inferInstance }
  let T : ShortComplex W.Modules := S.map (tensorRight N)
  have hT : T.ShortExact :=
    (ClosedSubschemeSerreVanishingProofs.pullback_twist_isInvertible ι d).shortExact_tensorRight
      S hS
  have : T.X₂.IsQuasicoherent := ClosedSubschemeSerreVanishingProofs.twist_isQuasicoherent ι G d
  have : T.X₃.IsQuasicoherent := ClosedSubschemeSerreVanishingProofs.twist_isQuasicoherent ι H d
  have : IsSeparated (ι ≫ ProjSpace.π R n) := inferInstance
  have : Subsingleton ((Scheme.Modules.toOModulePresheaf (ι ≫ ProjSpace.π R n) T.X₁).HSucc
      (ProjSpace.stdCoverPullback ι) 0) := hc d hd 0
  exact HodgeLean.Foundations.Program.G32Native.paired_global_sections_surjective_of_cech_h1
    (ι ≫ ProjSpace.π R n) (ProjSpace.stdCoverPullback ι) T hT

/-- The map on sections of an isomorphism of modules is surjective. -/
theorem iso_app_surjective {X : Scheme.{u}} {A B : X.Modules} (e : A ≅ B) (U : X.Opens) :
    Function.Surjective (e.hom.app U) :=
  (ConcreteCategory.bijective_of_isIso (e.hom.app U)).2

/-- The map on sections of an isomorphism of modules is injective. -/
theorem iso_app_injective {X : Scheme.{u}} {A B : X.Modules} (e : A ≅ B) (U : X.Opens) :
    Function.Injective (e.hom.app U) :=
  (ConcreteCategory.bijective_of_isIso (e.hom.app U)).1

/-- A section sent to `0` by an isomorphism of modules is `0`. -/
theorem app_eq_zero_of_iso {X : Scheme.{u}} {A B : X.Modules} (e : A ≅ B) (U : X.Opens)
    (x : Γ(A, U)) (h : e.hom.app U x = 0) : x = 0 :=
  iso_app_injective e U (h.trans (map_zero _).symm)

/-- Surjectivity on sections is stable under composition of morphisms of modules. -/
theorem app_surjective_comp {X : Scheme.{u}} {A B C : X.Modules} (φ : A ⟶ B) (ψ : B ⟶ C)
    (U : X.Opens) (hφ : Function.Surjective (φ.app U)) (hψ : Function.Surjective (ψ.app U)) :
    Function.Surjective ((φ ≫ ψ).app U) := by
  rw [Scheme.Modules.Hom.comp_app]
  exact hψ.comp hφ

/-- Restriction along an inequality of opens that is an equality is surjective. -/
theorem presheaf_map_surjective_of_le {X : Scheme.{u}} (M : X.Modules) {V V' : X.Opens}
    (h : V ≤ V') (h' : V' ≤ V) : Function.Surjective (M.presheaf.map (homOfLE h).op) := by
  obtain rfl : V = V' := le_antisymm h h'
  have e : homOfLE h = 𝟙 V := rfl
  rw [e, op_id, M.presheaf.map_id]
  exact fun x => ⟨x, rfl⟩

/-- Restriction along an inequality of opens that is an equality is injective. -/
theorem presheaf_map_injective_of_le {X : Scheme.{u}} (M : X.Modules) {V V' : X.Opens}
    (h : V ≤ V') (h' : V' ≤ V) : Function.Injective (M.presheaf.map (homOfLE h).op) := by
  obtain rfl : V = V' := le_antisymm h h'
  have e : homOfLE h = 𝟙 V := rfl
  rw [e, op_id, M.presheaf.map_id]
  exact fun _ _ hxy => hxy

/-- The section unit on a pair of opens `V = f⁻¹ U` is surjective once the unit is surjective on
sections over `U`. -/
theorem sectionUnitOn_surjective_of_unit {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) (h' : f ⁻¹ᵁ U ≤ V)
    (hs : Function.Surjective
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U)) :
    Function.Surjective (HodgeLean.Foundations.Library.BaseChange.sectionUnitOn f M U V h) :=
  (presheaf_map_surjective_of_le ((Scheme.Modules.pullback f).obj M) h h').comp hs

/-- A section killed by the section unit on a pair of opens `V = f⁻¹ U` is killed by the unit
on sections over `U`. -/
theorem unit_app_eq_zero_of_sectionUnitOn {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) (h' : f ⁻¹ᵁ U ≤ V) (s : Γ(M, U))
    (hs : HodgeLean.Foundations.Library.BaseChange.sectionUnitOn f M U V h s = 0) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s = 0 :=
  presheaf_map_injective_of_le ((Scheme.Modules.pullback f).obj M) h h'
    (hs.trans (map_zero _).symm)

/-- Surjectivity on sections over `⊤` gives surjectivity on sections over any open equal to `⊤`. -/
theorem app_surjective_of_eq_top {X : Scheme.{u}} {A B : X.Modules} (φ : A ⟶ B) {U : X.Opens}
    (hU : U = ⊤) (h : Function.Surjective (φ.app ⊤)) : Function.Surjective (φ.app U) := by
  subst hU
  exact h

/-- The unit at `F ≅ G ⊗ N` through the unit at `G` tensored with `N`: the unit at `G ⊗ N` is
the unit at `G` tensored with `N` followed by the projection map and the tensor comparison of
the pullback, both invertible for invertible `N`, and the unit is natural in the module. -/
theorem unit_eq_of_twistIso {Y Y' : Scheme.{u}} (a : Y' ⟶ Y) {F G N : Y.Modules}
    (ε : F ≅ G ⊗ N) :
    (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app F =
      ε.hom ≫ ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G ▷ N) ≫
        pushforwardProjectionMap a ((Scheme.Modules.pullback a).obj G) N ≫
          (Scheme.Modules.pushforward a).map
            (Functor.LaxMonoidal.μ (Scheme.Modules.pullback a) G N) ≫
            (Scheme.Modules.pushforward a).map ((Scheme.Modules.pullback a).map ε.inv) := by
  have h1 := PushforwardProjectionProofs.pushforwardProjectionMap_unit a G N
  have h2 : (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app F =
      ε.hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app (G ⊗ N) ≫
        (Scheme.Modules.pushforward a).map ((Scheme.Modules.pullback a).map ε.inv) := by
    rw [← (Scheme.Modules.pullbackPushforwardAdjunction a).unit_naturality_assoc ε.hom,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  rw [h2, ← h1]
  simp only [Category.assoc]

/-- Surjectivity of the unit on sections passes from `G` tensored with an invertible `N` to any
`F ≅ G ⊗ N`. -/
theorem unit_app_surjective_of_twistIso {Y Y' : Scheme.{u}} (a : Y' ⟶ Y)
    {F G N : Y.Modules} (hN : N.IsInvertible) (ε : F ≅ G ⊗ N) (U : Y.Opens)
    (h : Function.Surjective
      (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G ▷ N).app U)) :
    Function.Surjective (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app F).app U) := by
  have := pushforwardProjectionMap_isIso a ((Scheme.Modules.pullback a).obj G) N hN
  rw [unit_eq_of_twistIso a ε]
  refine app_surjective_comp _ _ U (iso_app_surjective ε U) ?_
  refine app_surjective_comp _ _ U h ?_
  refine app_surjective_comp _ _ U
    (iso_app_surjective (asIso (pushforwardProjectionMap a ((Scheme.Modules.pullback a).obj G) N))
      U) ?_
  refine app_surjective_comp _ _ U
    (iso_app_surjective ((Scheme.Modules.pushforward a).mapIso
      (Functor.Monoidal.μIso (Scheme.Modules.pullback a) G N)) U) ?_
  exact iso_app_surjective ((Scheme.Modules.pushforward a).mapIso
    ((Scheme.Modules.pullback a).mapIso ε.symm)) U

/-- A section of `F ≅ G ⊗ N` killed by the unit at `F` is carried to a section of `G ⊗ N` killed
by the unit at `G` tensored with `N`. -/
theorem unit_app_eq_zero_of_twistIso {Y Y' : Scheme.{u}} (a : Y' ⟶ Y)
    {F G N : Y.Modules} (hN : N.IsInvertible) (ε : F ≅ G ⊗ N) (U : Y.Opens) (s : Γ(F, U))
    (hs : ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app F).app U s = 0) :
    (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G ▷ N).app U)
      (ε.hom.app U s) = 0 := by
  have := pushforwardProjectionMap_isIso a ((Scheme.Modules.pullback a).obj G) N hN
  rw [unit_eq_of_twistIso a ε] at hs
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hs
  exact app_eq_zero_of_iso
    (asIso (pushforwardProjectionMap a ((Scheme.Modules.pullback a).obj G) N)) U _
    (app_eq_zero_of_iso ((Scheme.Modules.pushforward a).mapIso
      (Functor.Monoidal.μIso (Scheme.Modules.pullback a) G N)) U _
      (app_eq_zero_of_iso ((Scheme.Modules.pushforward a).mapIso
        ((Scheme.Modules.pullback a).mapIso ε.symm)) U _ hs))

/-- A morphism of modules on `S` carries `I • Γ(M, ⊤)` into `I • Γ(M', ⊤)`. -/
theorem app_mem_smul_top {S : Scheme.{u}} {M M' : S.Modules} (ψ : M ⟶ M')
    (I : Ideal Γ(S, ⊤)) (x : Γ(M, ⊤)) (hx : x ∈ I • (⊤ : Submodule Γ(S, ⊤) Γ(M, ⊤))) :
    ψ.app ⊤ x ∈ I • (⊤ : Submodule Γ(S, ⊤) Γ(M', ⊤)) := by
  refine Submodule.smul_induction_on
    (p := fun y => ψ.app ⊤ y ∈ I • (⊤ : Submodule Γ(S, ⊤) Γ(M', ⊤))) hx
    (fun r hr m _ => ?_) (fun y z hy hz => ?_)
  · rw [Scheme.Modules.Hom.app_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [map_add]
    exact Submodule.add_mem _ hy hz

#print axioms twist_sections_surjective_eventually_of_finite
#print axioms unit_eq_of_twistIso
#print axioms unit_app_surjective_of_twistIso
#print axioms unit_app_eq_zero_of_twistIso
#print axioms app_mem_smul_top

/-- The unit on sections over `U` is surjective once the section unit on `V = f⁻¹ U` is. -/
theorem unit_app_surjective_of_sectionUnitOn {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) (h' : f ⁻¹ᵁ U ≤ V)
    (hs : Function.Surjective (HodgeLean.Foundations.Library.BaseChange.sectionUnitOn f M U V h)) :
    Function.Surjective (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U) := by
  intro t
  obtain ⟨s, hst⟩ := hs (((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE h).op t)
  refine ⟨s, presheaf_map_injective_of_le ((Scheme.Modules.pullback f).obj M) h h' ?_⟩
  exact hst

/-- If `A ⟶ B` is surjective, every element of `B ⊗_A P` is a pure tensor `1 ⊗ s`. -/
theorem one_tmul_surjective {A B P : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup P] [Module A P] (hsurj : Function.Surjective (algebraMap A B))
    (z : B ⊗[A] P) : ∃ s : P, (1 : B) ⊗ₜ[A] s = z := by
  induction z using TensorProduct.inductionOn with
  | tmul r m =>
    obtain ⟨c, rfl⟩ := hsurj r
    refine ⟨c • m, ?_⟩
    rw [← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨s₁, rfl⟩ := h₁
    obtain ⟨s₂, rfl⟩ := h₂
    exact ⟨s₁ + s₂, TensorProduct.tmul_add _ _ _⟩

/-- Along a closed immersion, the unit at a quasi-coherent module (read through the pushforward
along the identity) is surjective on sections over every affine open: in the chart tensor
coordinates the section unit is `s ↦ 1 ⊗ s` on `Γ(f⁻¹ U) ⊗_{Γ(U)} Γ(M, U)`, and `Γ(U) ⟶ Γ(f⁻¹ U)`
is onto. -/
theorem closedImmersion_unit_app_surjective_of_affine {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsClosedImmersion f] (M : Y.Modules) [M.IsQuasicoherent] (U : Y.affineOpens) :
    Function.Surjective
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pushforward (𝟙 Y)).obj M)).app U.1) := by
  have hqc : ((Scheme.Modules.pushforward (𝟙 Y)).obj M).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_affinePushforward (𝟙 Y) M
  have w : 𝟙 X ≫ f = f ≫ 𝟙 Y := by rw [Category.id_comp, Category.comp_id]
  let : Algebra Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1) := (f.appLE U.1 (f ⁻¹ᵁ U.1) le_rfl).hom.toAlgebra
  have hle : f.appLE U.1 (f ⁻¹ᵁ U.1) le_rfl = f.app U.1 := Scheme.Hom.appLE_eq_app f
  have hf' : Function.Surjective (f.appLE U.1 (f ⁻¹ᵁ U.1) le_rfl) := by
    rw [hle]
    exact f.app_surjective U.1 U.2
  have hsurj : Function.Surjective (algebraMap Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1)) := hf'
  obtain ⟨e, he, -⟩ :=
    HodgeLean.Foundations.Library.BaseChange.pushforwardBaseChangeMap_affineChartTensor
      (𝟙 Y) (𝟙 X) f f w M hqc U ⟨f ⁻¹ᵁ U.1, IsAffineOpen.preimage U.2 f⟩ le_rfl
  refine unit_app_surjective_of_sectionUnitOn f _ U.1 (f ⁻¹ᵁ U.1) le_rfl le_rfl fun t => ?_
  obtain ⟨s, hs⟩ := one_tmul_surjective hsurj (e.symm t)
  exact ⟨s, (he s).symm.trans ((congrArg e hs).trans (e.apply_symm_apply t))⟩

/-- Along a closed immersion `f`, the unit `M ⟶ f_* f^* M` is an epimorphism for every
quasi-coherent `M`: on an affine open `Spec A` of `Y` with preimage `Spec A/I` it is
`M̃ ⟶ (M ⊗_A A/I)~`, which is onto. Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Ch. II,
Prop. 5.2(e) (`f^* M̃ = (M ⊗_A B)~` for `Spec B ⟶ Spec A`) and Ch. II, Cor. 5.10 (closed subschemes
of `Spec A` are `Spec A/I`), citation not checked against the text. -/
theorem closedImmersion_unit_epi_of_isQuasicoherent {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsClosedImmersion f] (M : Y.Modules) [M.IsQuasicoherent] :
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) := by
  have hepi : Epi ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
      ((Scheme.Modules.pushforward (𝟙 Y)).obj M)) := by
    apply (Scheme.Modules.Hom.epi_iff_locallySurjective _).mpr
    intro U t x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
    obtain ⟨s, hs⟩ := closedImmersion_unit_app_surjective_of_affine f M ⟨V, hV⟩
      (((Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj
        ((Scheme.Modules.pushforward (𝟙 Y)).obj M))).presheaf.map (homOfLE hVU).op t)
    exact ⟨V, hVU, hxV, s, hs⟩
  let ι : M ≅ (Scheme.Modules.pushforward (𝟙 Y)).obj M :=
    ((Scheme.Modules.pushforwardId Y).app M).symm
  have heq : (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M =
      ι.hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pushforward (𝟙 Y)).obj M) ≫
        (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullback f).map ι.inv) := by
    rw [← (Scheme.Modules.pullbackPushforwardAdjunction f).unit_naturality_assoc ι.hom,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [heq]
  infer_instance

#print axioms unit_app_surjective_of_sectionUnitOn
#print axioms one_tmul_surjective
#print axioms closedImmersion_unit_app_surjective_of_affine
#print axioms closedImmersion_unit_epi_of_isQuasicoherent

end ProjectiveFlatteningClosedUnitSteps

end HodgeLean.Foundations.Library.Hilbert
