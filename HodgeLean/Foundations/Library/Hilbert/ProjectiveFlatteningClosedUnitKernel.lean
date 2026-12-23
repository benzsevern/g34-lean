module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningClosedUnitSteps
public import HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeChartTensorProofs
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.Monoidal
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorSections
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorSectionNaturality
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.FiniteFreeSections
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.LocalMorphisms
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Generic steps for the kernel of the closed-immersion unit (U2 of B6c)

Filled generic steps for the body of
`ProjectiveFlatteningClosedUnitProofs.closedImmersion_unit_kernel_generation_aux`:

* `smulHom r M`: multiplication by a global function `r` as an endomorphism of a module, with its
  behaviour under morphisms (`smulHom_comp`), right whiskering (`smulHom_whiskerRight`, through the
  left unitor) and pushforward (`pushforward_map_smulHom`);
* `generatorSum p T G : ⨁_{j ∈ T} G ⟶ G`, `(mⱼ) ↦ Σ p^♯(fⱼ) mⱼ`, for a finite set `T` of global
  functions on the base; it is killed by the unit of a closed base change when `T` lies in
  `ker(Γ(S) → Γ(S'))` (`generatorSum_comp_unit_eq_zero`), and its image in `G ⊗ N` lies in
  `I • Γ(G ⊗ N)` (`generatorSum_whiskerRight_app_mem`);
* `exists_sum_of_unit_app_eq_zero` (step (i) of the B6c closed restriction note): over an affine
  open `W`, a section killed by the unit is `Σ p^♯(fⱼ) cⱼ` for generators `fⱼ` of
  `I = ker(Γ(S) → Γ(S'))`: in the chart tensor coordinates the unit is `s ↦ 1 ⊗ s` on
  `Γ(X', a⁻¹ W) ⊗_{Γ(W)} Γ(G, W) ≅ Γ(S') ⊗_{Γ(S)} Γ(G, W) ≅ Γ(G, W) / I Γ(G, W)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Hilbert

namespace ProjectiveFlatteningClosedUnitKernel

attribute [local instance] Abelian.hasFiniteBiproducts

universe u

/-- The restriction of a global function to an open subset. -/
def globalRes {X : Scheme.{u}} (r : Γ(X, ⊤)) (U : X.Opens) : Γ(X, U) :=
  X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op r

/-- Restricting a restricted global function along an inclusion of opens. -/
theorem map_globalRes {X : Scheme.{u}} (r : Γ(X, ⊤)) {U V : X.Opens} (i : U ⟶ V) :
    X.presheaf.map i.op (globalRes r V) = globalRes r U :=
  (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE le_top : V ⟶ ⊤).op i.op) r).symm

/-- The restriction of a global function to `⊤` is the function itself. -/
theorem globalRes_top {X : Scheme.{u}} (r : Γ(X, ⊤)) : globalRes r ⊤ = r :=
  ConcreteCategory.congr_hom (X.presheaf.map_id (Opposite.op ⊤)) r

/-- The restriction of a pulled-back global function to the preimage of `⊤`. -/
theorem globalRes_preimage_top {X Y : Scheme.{u}} (f : X ⟶ Y) (r : Γ(Y, ⊤)) :
    globalRes (f.appTop r) (f ⁻¹ᵁ ⊤) = f.appTop r :=
  globalRes_top (f.appTop r)

/-- Pulling back a restricted global function. -/
theorem app_globalRes {X Y : Scheme.{u}} (f : Y ⟶ X) (r : Γ(X, ⊤)) (U : X.Opens) :
    f.app U (globalRes r U) = globalRes (f.appTop r) (f ⁻¹ᵁ U) :=
  ConcreteCategory.congr_hom (f.naturality (homOfLE le_top : U ⟶ ⊤).op) r

/-- Multiplication by a restricted global function commutes with the scalar action. -/
theorem globalRes_smul_comm {X : Scheme.{u}} (r : Γ(X, ⊤)) (M : X.Modules) (U : X.Opens)
    (c : Γ(X, U)) (m : Γ(M, U)) : globalRes r U • c • m = c • globalRes r U • m := by
  rw [smul_smul, smul_smul, mul_comm]

/-- Multiplication by a restricted global function commutes with restriction. -/
theorem map_globalRes_smul {X : Scheme.{u}} (r : Γ(X, ⊤)) (M : X.Modules) {U V : X.Opens}
    (i : U ⟶ V) (m : Γ(M, V)) :
    M.presheaf.map i.op (globalRes r V • m) = globalRes r U • M.presheaf.map i.op m := by
  rw [Scheme.Modules.map_smul, map_globalRes]

/-- Multiplication by a global function, as an endomorphism of a module. -/
def smulHom {X : Scheme.{u}} (r : Γ(X, ⊤)) (M : X.Modules) : M ⟶ M :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        (DistribSMul.toAddMonoidHom Γ(M, U.unop) (globalRes r U.unop))
      naturality := fun {U V} i => by
        ext m
        exact (map_globalRes_smul r M i.unop m).symm }
    (fun U c m => globalRes_smul_comm r M U.unop c m)⟩

/-- Sections of `smulHom r M`. -/
theorem smulHom_app {X : Scheme.{u}} (r : Γ(X, ⊤)) (M : X.Modules) (U : X.Opens)
    (m : Γ(M, U)) : (smulHom r M).app U m = globalRes r U • m :=
  rfl

/-- Morphisms of modules commute with multiplication by a global function. -/
theorem smulHom_comp {X : Scheme.{u}} (r : Γ(X, ⊤)) {M N : X.Modules} (φ : M ⟶ N) :
    smulHom r M ≫ φ = φ ≫ smulHom r N := by
  ext U m
  change φ.app U ((smulHom r M).app U m) = (smulHom r N).app U (φ.app U m)
  rw [smulHom_app, smulHom_app, Scheme.Modules.Hom.app_smul]

/-- Multiplication by `0`. -/
theorem smulHom_zero {X : Scheme.{u}} (M : X.Modules) : smulHom (0 : Γ(X, ⊤)) M = 0 := by
  ext U m
  change globalRes (0 : Γ(X, ⊤)) U • m = 0
  rw [globalRes, map_zero, zero_smul]

/-- Multiplication by a global function through the left unitor and the unit module. -/
theorem smulHom_eq_leftUnitor {X : Scheme.{u}} (r : Γ(X, ⊤)) (M : X.Modules) :
    smulHom r M = (λ_ M).inv ≫ smulHom r (𝟙_ X.Modules) ▷ M ≫ (λ_ M).hom := by
  ext U m
  have h1 : (λ_ M).inv.app U m =
      Scheme.Modules.tensorSections (Scheme.Modules.unitSection U) m := by
    apply ProjectiveFlatteningClosedUnitSteps.iso_app_injective (λ_ M) U
    refine (congrArg (fun φ => φ.app U m) (λ_ M).inv_hom_id).trans ?_
    exact ((Scheme.Modules.leftUnitor_hom_app_tensorSections (1 : Γ(X, U)) m).trans
      (one_smul _ m)).symm
  have h2 : (smulHom r (𝟙_ X.Modules)).app U (Scheme.Modules.unitSection U) =
      (globalRes r U : Γ(X, U)) :=
    Scheme.Modules.smul_unitSection (globalRes r U)
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, h1, Scheme.Modules.whiskerRight_app_tensorSections, h2]
  exact (Scheme.Modules.leftUnitor_hom_app_tensorSections (globalRes r U) m).symm

/-- Right whiskering of multiplication by a global function. -/
theorem smulHom_whiskerRight {X : Scheme.{u}} (r : Γ(X, ⊤)) (M N : X.Modules) :
    smulHom r M ▷ N = smulHom r (M ⊗ N) := by
  rw [smulHom_eq_leftUnitor r M, smulHom_eq_leftUnitor r (M ⊗ N), comp_whiskerRight,
    comp_whiskerRight, leftUnitor_inv_whiskerRight, leftUnitor_whiskerRight, whiskerRight_tensor]
  simp only [Category.assoc]

/-- Pushing forward multiplication by a pulled-back global function. -/
theorem pushforward_map_smulHom {X Y : Scheme.{u}} (f : X ⟶ Y) (r : Γ(Y, ⊤)) (M : X.Modules) :
    (Scheme.Modules.pushforward f).map (smulHom (f.appTop r) M) =
      smulHom r ((Scheme.Modules.pushforward f).obj M) := by
  ext U m
  let m' : Γ(M, f ⁻¹ᵁ U) := m
  exact (congrArg (fun c : Γ(X, f ⁻¹ᵁ U) => c • m') (app_globalRes f r U)).symm

/-- Multiplication by a global function that pulls back to `0` vanishes on a pushforward. -/
theorem smulHom_pushforward_eq_zero {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules)
    (r : Γ(Y, ⊤)) (hr : f.appTop r = 0) :
    smulHom r ((Scheme.Modules.pushforward f).obj M) = 0 := by
  rw [← pushforward_map_smulHom, hr, smulHom_zero, Functor.map_zero]

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts in
/-- Tensoring on the right with a module is additive (it is a left adjoint). -/
theorem tensorRight_additive {X : Scheme.{u}} (N : X.Modules) : (tensorRight N).Additive :=
  Functor.additive_of_preservesBinaryBiproducts _

/-- Sections of a finite sum of morphisms of modules. -/
theorem sum_app_apply {X : Scheme.{u}} {M N : X.Modules} {ι : Type*} (s : Finset ι)
    (f : ι → (M ⟶ N)) (U : X.Opens) (m : Γ(M, U)) :
    (∑ i ∈ s, f i).app U m = ∑ i ∈ s, (f i).app U m :=
  map_sum (AddMonoidHom.mk' (fun φ : M ⟶ N => φ.app U m) fun _ _ => rfl) f s

/-- An element of `(f₁, …, f_k) • M` is `Σ fⱼ cⱼ`. -/
theorem exists_sum_of_mem_span_smul_top {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (T : Finset R) (x : M)
    (hx : x ∈ Submodule.span R (T : Set R) • (⊤ : Submodule R M)) :
    ∃ c : T → M, ∑ j : T, (j : R) • c j = x := by
  refine Submodule.smul_induction_on (p := fun y => ∃ c : T → M, ∑ j : T, (j : R) • c j = y)
    hx (fun r hr m _ => ?_) (fun y z hy hz => ?_)
  · obtain ⟨f, hf⟩ := Submodule.mem_span_finset'.mp hr
    refine ⟨fun j => f j • m, ?_⟩
    rw [← hf, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_eq_mul, mul_comm]
  · obtain ⟨c, rfl⟩ := hy
    obtain ⟨d, rfl⟩ := hz
    exact ⟨c + d, by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]⟩

/-- The morphism `⨁_{j ∈ T} G ⟶ G`, `(mⱼ) ↦ Σ p^♯(fⱼ) mⱼ`, for a finite set `T` of global
functions on the base. -/
def generatorSum {X S : Scheme.{u}} (p : X ⟶ S) (T : Finset Γ(S, ⊤)) (G : X.Modules) :
    (⨁ fun _ : T => G) ⟶ G :=
  ∑ j : T, biproduct.π (fun _ : T => G) j ≫ smulHom (p.appTop j) G

/-- Sections of `generatorSum` on a family of sections. -/
theorem generatorSum_app_symm {X S : Scheme.{u}} (p : X ⟶ S) (T : Finset Γ(S, ⊤))
    (G : X.Modules) (V : X.Opens) (c : T → Γ(G, V)) :
    (generatorSum p T G).app V
        ((Scheme.Modules.biproductSectionsEquiv T (fun _ : T => G) V).symm c) =
      ∑ j : T, globalRes (p.appTop j) V • c j := by
  rw [generatorSum, sum_app_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, smulHom_app,
    ← Scheme.Modules.biproductSectionsEquiv_apply, LinearEquiv.apply_symm_apply]

/-- `generatorSum` is killed by the unit of a closed base change once `T` lies in
`ker(Γ(S) → Γ(S'))`. -/
theorem generatorSum_comp_unit_eq_zero {X X' S S' : Scheme.{u}} (a : X' ⟶ X) (p : X ⟶ S)
    (p' : X' ⟶ S') (g : S' ⟶ S) (hsq : IsPullback a p' p g) (T : Finset Γ(S, ⊤))
    (hT : ∀ j : T, (j : Γ(S, ⊤)) ∈ RingHom.ker (g.appLE ⊤ ⊤ g.preimage_top.ge).hom)
    (G : X.Modules) :
    generatorSum p T G ≫ (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G = 0 := by
  have happ : g.appLE ⊤ ⊤ g.preimage_top.ge = g.app ⊤ := g.appLE_eq_app
  rw [generatorSum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : g.appTop (j : Γ(S, ⊤)) = 0 :=
    (ConcreteCategory.congr_hom happ.symm (j : Γ(S, ⊤))).trans (RingHom.mem_ker.mp (hT j))
  have hw : a.appTop (p.appTop (j : Γ(S, ⊤))) = p'.appTop (g.appTop (j : Γ(S, ⊤))) :=
    ConcreteCategory.congr_hom (congrArg (fun f => Scheme.Hom.appTop f) hsq.w) (j : Γ(S, ⊤))
  have hzero : a.appTop (p.appTop (j : Γ(S, ⊤))) = 0 := by
    rw [hw, hj, map_zero]
  have h0 : (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G ≫
      smulHom (p.appTop (j : Γ(S, ⊤)))
        ((Scheme.Modules.pushforward a).obj ((Scheme.Modules.pullback a).obj G)) = 0 := by
    rw [smulHom_pushforward_eq_zero a _ _ hzero, comp_zero]
  rw [Category.assoc, smulHom_comp]
  exact (congrArg (fun ψ => biproduct.π (fun _ : T => G) j ≫ ψ) h0).trans comp_zero

/-- The image of `generatorSum ▷ N` lies in `I • Γ(G ⊗ N)` once `T ⊆ I`. -/
theorem generatorSum_whiskerRight_app_mem {X S : Scheme.{u}} (p : X ⟶ S) (T : Finset Γ(S, ⊤))
    (I : Ideal Γ(S, ⊤)) (hT : ∀ j : T, (j : Γ(S, ⊤)) ∈ I) (G N : X.Modules)
    (x : Γ((⨁ fun _ : T => G) ⊗ N, p ⁻¹ᵁ ⊤)) :
    (generatorSum p T G ▷ N).app (p ⁻¹ᵁ ⊤) x ∈
      I • (⊤ : Submodule Γ(S, ⊤) Γ((Scheme.Modules.pushforward p).obj (G ⊗ N), ⊤)) := by
  have : (tensorRight N).Additive := tensorRight_additive N
  have hsum : generatorSum p T G ▷ N =
      ∑ j : T, biproduct.π (fun _ : T => G) j ▷ N ≫ smulHom (p.appTop j) (G ⊗ N) := by
    refine (Functor.map_sum (tensorRight N)
      (fun j : T => biproduct.π (fun _ : T => G) j ≫ smulHom (p.appTop j) G)
      Finset.univ).trans (Finset.sum_congr rfl fun j _ => ?_)
    change (biproduct.π (fun _ : T => G) j ≫ smulHom (p.appTop j) G) ▷ N = _
    rw [comp_whiskerRight, smulHom_whiskerRight]
  let x' : Γ((Scheme.Modules.pushforward p).obj ((⨁ fun _ : T => G) ⊗ N), ⊤) := x
  change ((Scheme.Modules.pushforward p).map (generatorSum p T G ▷ N)).app ⊤ x' ∈ _
  rw [hsum, Functor.map_sum, sum_app_apply]
  refine sum_mem fun j _ => ?_
  rw [Functor.map_comp, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    pushforward_map_smulHom, smulHom_app, globalRes_top]
  exact Submodule.smul_mem_smul (hT j) Submodule.mem_top

/-- Step (i): over an affine open `W`, a section killed by the unit of the base change `a` of a
closed immersion `g : S' ⟶ S` into an affine scheme is `Σ p^♯(fⱼ) cⱼ`, for generators `fⱼ` of
`I = ker(Γ(S) → Γ(S'))`: in the chart tensor coordinates the unit is `s ↦ 1 ⊗ s` on
`Γ(X', a⁻¹ W) ⊗_{Γ(W)} Γ(G, W) ≅ Γ(S') ⊗_{Γ(S)} Γ(G, W) ≅ Γ(G, W) / I Γ(G, W)`.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Ch. II, Prop. 5.2(e) (`f^* M̃ = (M ⊗_A B)~`)
and Atiyah–Macdonald, Introduction to Commutative Algebra (1969), Ch. 2, Exercise 2.2
(`A/I ⊗_A M ≅ M/IM`), citation not checked against the text. -/
theorem exists_sum_of_unit_app_eq_zero
    {X X' S S' : Scheme.{u}} (a : X' ⟶ X) (p : X ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S)
    [IsAffine S] [IsClosedImmersion g] (hsq : IsPullback a p' p g)
    (G : X.Modules) [G.IsQuasicoherent] (T : Finset Γ(S, ⊤))
    (hT : Submodule.span Γ(S, ⊤) (T : Set Γ(S, ⊤)) =
      RingHom.ker (g.appLE ⊤ ⊤ g.preimage_top.ge).hom)
    (W : X.Opens) (hW : IsAffineOpen W) (s : Γ(G, W))
    (hs : ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G).app W s = 0) :
    ∃ c : T → Γ(G, W), ∑ j : T, globalRes (p.appTop j) W • c j = s := by
  have : IsAffine S' := isAffine_of_isAffineHom g
  have : IsClosedImmersion a :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq.flip inferInstance
  have hg : (⊤ : S'.Opens) ≤ g ⁻¹ᵁ ⊤ := g.preimage_top.ge
  have hpW : W ≤ p ⁻¹ᵁ ⊤ := le_top
  have hp'W : a ⁻¹ᵁ W ≤ p' ⁻¹ᵁ ⊤ := le_top
  have hUY : a ⁻¹ᵁ W = a ⁻¹ᵁ W ⊓ p' ⁻¹ᵁ ⊤ := (inf_of_le_left hp'W).symm
  let R := Γ(S, ⊤)
  let R' := Γ(S', ⊤)
  let B := Γ(X, W)
  let B' := Γ(X', a ⁻¹ᵁ W)
  let : Algebra R R' := (g.appLE ⊤ ⊤ hg).hom.toAlgebra
  let : Algebra R B := (p.appLE ⊤ W hpW).hom.toAlgebra
  let : Algebra B B' := (a.appLE W (a ⁻¹ᵁ W) le_rfl).hom.toAlgebra
  let : Algebra R' B' := (p'.appLE ⊤ (a ⁻¹ᵁ W) hp'W).hom.toAlgebra
  let : Algebra R B' := ((algebraMap R' B').comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' B' := IsScalarTower.of_algebraMap_eq' rfl
  have hpush : IsPushout (p.appLE ⊤ W hpW) (g.appLE ⊤ ⊤ hg) (a.appLE W (a ⁻¹ᵁ W) le_rfl)
      (p'.appLE ⊤ (a ⁻¹ᵁ W) hp'W) :=
    (isIso_pushoutSection_iff hsq hg hpW hUY).mp
      (isIso_pushoutSection_of_isAffineOpen hsq hg hpW hUY (isAffineOpen_top S)
        (isAffineOpen_top S') hW)
  have : IsScalarTower R B B' := IsScalarTower.of_algebraMap_eq' (by
    exact congrArg CommRingCat.Hom.hom hpush.w.symm)
  have : Algebra.IsPushout R R' B B' := CommRingCat.isPushout_iff_isPushout.mp hpush.flip
  let : Module R Γ(G, W) := Module.compHom Γ(G, W) (p.appLE ⊤ W hpW).hom
  have : IsScalarTower R B Γ(G, W) := IsScalarTower.of_compHom R B Γ(G, W)
  have hsu : HodgeLean.Foundations.Library.BaseChange.sectionUnitOn a G W (a ⁻¹ᵁ W) le_rfl s =
      0 :=
    (congrArg (fun y => ((Scheme.Modules.pullback a).obj G).presheaf.map
      (homOfLE (le_rfl : a ⁻¹ᵁ W ≤ a ⁻¹ᵁ W)).op y) hs).trans (map_zero _)
  have h0 : (1 : B') ⊗ₜ[B] s = 0 := by
    apply (HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeChartTensorProofs.chartTensorEquiv
      a G W hW (a ⁻¹ᵁ W) (hW.preimage a) le_rfl).injective
    exact Eq.trans
      (HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeChartTensorProofs.chartTensorEquiv_one_tmul
        a G W hW (a ⁻¹ᵁ W) (hW.preimage a) le_rfl s) (hsu.trans (map_zero _).symm)
  have h3 : (1 : R') ⊗ₜ[R] s = 0 := by
    rw [← Algebra.IsPushout.cancelBaseChange_tmul R R' B B' Γ(G, W) s, h0, map_zero]
  have hg' : Function.Surjective (g.appLE ⊤ ⊤ hg) := by
    rw [show g.appLE ⊤ ⊤ hg = g.app ⊤ from g.appLE_eq_app]
    exact g.app_surjective ⊤ (isAffineOpen_top S)
  have hsurj : Function.Surjective (Algebra.ofId R R') := hg'
  let e₄ := Ideal.quotientKerAlgEquivOfSurjective hsurj
  let e₅ := TensorProduct.congr e₄.symm.toLinearEquiv (LinearEquiv.refl R Γ(G, W))
  have he₅ : e₅ ((1 : R') ⊗ₜ[R] s) =
      (1 : R ⧸ RingHom.ker (Algebra.ofId R R')) ⊗ₜ[R] s := by
    rw [TensorProduct.congr_tmul, AlgEquiv.toLinearEquiv_apply, map_one, LinearEquiv.refl_apply]
  have h5 : (Submodule.Quotient.mk s :
      Γ(G, W) ⧸ RingHom.ker (Algebra.ofId R R') • (⊤ : Submodule R Γ(G, W))) = 0 := by
    rw [← TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (RingHom.ker (Algebra.ofId R R')) s,
      ← he₅, h3, map_zero, map_zero]
  have hmem : s ∈ RingHom.ker (Algebra.ofId R R') • (⊤ : Submodule R Γ(G, W)) :=
    (Submodule.Quotient.mk_eq_zero _).mp h5
  have hK : RingHom.ker (Algebra.ofId R R') = Submodule.span Γ(S, ⊤) (T : Set Γ(S, ⊤)) := by
    rw [hT]
    exact Ideal.ext fun x => Iff.rfl
  rw [hK] at hmem
  obtain ⟨c, hc⟩ := exists_sum_of_mem_span_smul_top T s hmem
  exact ⟨c, hc⟩

#print axioms smulHom_whiskerRight
#print axioms generatorSum_app_symm
#print axioms generatorSum_comp_unit_eq_zero
#print axioms generatorSum_whiskerRight_app_mem
#print axioms exists_sum_of_unit_app_eq_zero

end ProjectiveFlatteningClosedUnitKernel

end HodgeLean.Foundations.Library.Hilbert
