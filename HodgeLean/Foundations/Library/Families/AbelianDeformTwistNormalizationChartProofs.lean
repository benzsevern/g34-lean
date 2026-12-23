module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistNormalizationFormulaProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformTwistNormalizationStepsProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportAffine

/-! The per-chart identity `ChartTranslationIdentity` behind the translation formula of piece 16c
(unit 16, SM.b). On an affine open `V₀` of the closed fibre, the derivation `d = δ(·) • m` lifts
to the point `Spec(Γ(V₀) ⊕ M) → G` that is the product of the base point with the dual-number
point of `v` pushed along `ε ↦ m`; dividing by the base point leaves the unit lift of
`b ↦ v(b) • m`, which is the translated chart coordinate of `d`. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTwistNormalizationChartProofs

open AbelianDeformAffineCoordinatesProofs
open AbelianDeformPolarisation (Lie tangentPoint epsilonSection)
open AbelianDeformTwistNormalizationFormulaProofs (ChartTranslationIdentity)

universe u

local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local macro "fibreGroup[" G:term ", " L:term ", " h:term "]" : term =>
  `(@CommGrp.mk _ _ _ _ (Over.mk ($G).hom) ($L).grpObjOverMk $h)

/-- Sections pulled back along `γ` after `q` are the sections pulled back along `γ ≫ q`. -/
private theorem appLE_app_apply {X Y Z : Scheme.{u}} (γ : X ⟶ Y) (q : Y ⟶ Z) (P : X ⟶ Z)
    (hP : γ ≫ q = P) {V : Z.Opens} {T : X.Opens} (hγ : T ≤ γ ⁻¹ᵁ (q ⁻¹ᵁ V))
    (hPV : T ≤ P ⁻¹ᵁ V) (y : Γ(Z, V)) :
    (γ.appLE (q ⁻¹ᵁ V) T hγ).hom ((q.app V).hom y) = (P.appLE V T hPV).hom y := by
  subst hP
  rw [Scheme.Hom.app_eq_appLE]
  exact congrArg (fun f => f.hom y) (Scheme.Hom.appLE_comp_appLE γ q V (q ⁻¹ᵁ V) T le_rfl hγ)

/-- Two-step composition of `appLE` maps, applied to a section. -/
private theorem appLE_appLE_apply {X Y Z : Scheme.{u}} (γ : X ⟶ Y) (q : Y ⟶ Z) {V : Z.Opens}
    {W : Y.Opens} {T : X.Opens} (hq : W ≤ q ⁻¹ᵁ V) (hγ : T ≤ γ ⁻¹ᵁ W)
    (h : T ≤ (γ ≫ q) ⁻¹ᵁ V) (y : Γ(Z, V)) :
    (γ.appLE W T hγ).hom ((q.appLE V W hq).hom y) = ((γ ≫ q).appLE V T h).hom y :=
  congrArg (fun f => f.hom y) (Scheme.Hom.appLE_comp_appLE γ q V W T hq hγ)

/-- A point `Spec φ ≫ P` of an open `U`, read on sections over `U` through `ΓSpecIso`, is `φ`
after the point `P`. -/
private theorem gammaSpecIso_specMap_comp_appLE {R S : CommRingCat.{u}} {Y : Scheme.{u}}
    (φ : R ⟶ S) (P : Spec R ⟶ Y) {U : Y.Opens} (hP : ⊤ ≤ P ⁻¹ᵁ U)
    (hPφ : ⊤ ≤ (Spec.map φ ≫ P) ⁻¹ᵁ U) (y : Γ(Y, U)) :
    (Scheme.ΓSpecIso S).hom.hom (((Spec.map φ ≫ P).appLE U ⊤ hPφ).hom y) =
      φ.hom ((Scheme.ΓSpecIso R).hom.hom ((P.appLE U ⊤ hP).hom y)) := by
  have h2 : (⊤ : (Spec S).Opens) ≤ Spec.map φ ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have hcomp : (Spec.map φ ≫ P).appLE U ⊤ hPφ = P.appLE U ⊤ hP ≫ (Spec.map φ).appLE ⊤ ⊤ h2 :=
    (Scheme.Hom.appLE_comp_appLE _ _ U ⊤ ⊤ hP h2).symm
  have hspec : (Spec.map φ).appLE ⊤ ⊤ h2 = (Spec.map φ).appTop := Scheme.Hom.appLE_eq_app _
  have key : (Spec.map φ ≫ P).appLE U ⊤ hPφ ≫ (Scheme.ΓSpecIso S).hom =
      P.appLE U ⊤ hP ≫ (Scheme.ΓSpecIso R).hom ≫ φ := by
    rw [hcomp, hspec, Category.assoc, Scheme.ΓSpecIso_naturality]
  exact congrArg (fun f => f.hom y) key

/-- The dual-number generator `epsilonSection`, pulled back along a point `γ` whose second
component is `Spec ψ`, is `ψ ε`. -/
private theorem gammaSpecIso_appLE_epsilonSection {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) {R : CommRingCat.{u}}
    (γ : Spec R ⟶ pullback X.hom (SquareZero.toBase k k))
    (ψ : CommRingCat.of (TrivSqZeroExt k k) ⟶ R)
    (hγ : γ ≫ pullback.snd X.hom (SquareZero.toBase k k) = Spec.map ψ)
    (W : (pullback X.hom (SquareZero.toBase k k)).Opens) (hW : ⊤ ≤ γ ⁻¹ᵁ W) :
    (Scheme.ΓSpecIso R).hom.hom ((γ.appLE W ⊤ hW).hom (epsilonSection X W)) =
      ψ.hom (TrivSqZeroExt.inr 1) := by
  have hT : (⊤ : (Spec R).Opens) ≤ γ ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have h1 : (γ.appLE W ⊤ hW).hom (epsilonSection X W) =
      (γ.appLE ⊤ ⊤ hT).hom ((pullback.snd X.hom (SquareZero.toBase k k)).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).inv.hom
          (TrivSqZeroExt.inr 1))) :=
    congrArg (fun f => f.hom ((pullback.snd X.hom (SquareZero.toBase k k)).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).inv.hom
          (TrivSqZeroExt.inr 1))))
      (Scheme.Hom.map_appLE γ hW (homOfLE (le_top : W ≤ ⊤)).op)
  have h2 : γ.appLE ⊤ ⊤ hT = γ.appTop := Scheme.Hom.appLE_eq_app _
  have h3 : γ.appTop.hom ((pullback.snd X.hom (SquareZero.toBase k k)).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).inv.hom
          (TrivSqZeroExt.inr 1))) =
      (Spec.map ψ).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).inv.hom
          (TrivSqZeroExt.inr 1)) :=
    congrArg (fun g => g.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).inv.hom
          (TrivSqZeroExt.inr 1))) hγ
  rw [h1, h2, h3]
  exact (congrArg (fun f => f.hom ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).inv.hom
      (TrivSqZeroExt.inr 1))) (Scheme.ΓSpecIso_naturality ψ)).trans
    (congrArg ψ.hom (congrArg (fun f => f.hom (TrivSqZeroExt.inr (1 : k)))
      (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).inv_hom_id))

/-- The translated chart coordinate `D` of `d` is characterised by its unit lift: if the base
point times `Ψ` is the lift of `d`, then `Ψ` is the unit lift of `D`. -/
private theorem translatedAffineChartCoordinates_lift_eq_of_mul
    {k A B C M : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing C] [AddCommGroup M]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra C A] [IsScalarTower k C A]
    [Module k M] [Module A M] [Module C M] [IsScalarTower k A M]
    [IsScalarTower k C M] [IsScalarTower C A M]
    (G : CommGrp (Over (Spec (CommRingCat.of k))))
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left]
    (ε : B →ₐ[k] k) (hj : letI := commGroupOfPoints (affineOver k A) G
      affineOverMap ((Algebra.ofId k A).comp ε) ≫ j = 1)
    (src : affineOver k C ⟶ G.X) (d : Derivation k C M) :
    letI e := (Algebra.ofId k A).comp ε
    letI : Algebra B A := e.toRingHom.toAlgebra
    letI : IsScalarTower k B A := IsScalarTower.of_algHom e
    letI : Module B M := Module.compHom M e.toRingHom
    letI : IsScalarTower B A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    letI : IsScalarTower k B M := IsScalarTower.to₁₂₄ k B A M
    letI : Module Aᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite A).symm.toRingHom
    letI : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
    letI : IsScalarTower k Aᵐᵒᵖ M := ⟨fun r a x => by
      change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
      exact smul_assoc r (MulOpposite.unop a) x⟩
    letI := commGroupOfPoints (affineOver k (TrivSqZeroExt A M)) G
    ∀ D : Derivation k B M, D = translatedAffineChartCoordinates G j ε hj src d →
    ∀ Ψ : affineOver k (TrivSqZeroExt A M) ⟶ G.X,
      (affineOverMap (TrivSqZeroExt.inlAlgHom k A M) ≫
          affineOverMap (IsScalarTower.toAlgHom k C A) ≫ src) * Ψ =
        affineOverMap (derivationToSquareZero (A := A) d) ≫ src →
      affineOverMap (derivationToSquareZero (A := A) D) ≫ j = Ψ := by
  intro D hDdef Ψ hΨ
  let e := (Algebra.ofId k A).comp ε
  letI : Algebra B A := e.toRingHom.toAlgebra
  letI : IsScalarTower k B A := IsScalarTower.of_algHom e
  letI : Module B M := Module.compHom M e.toRingHom
  letI : IsScalarTower B A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower k B M := IsScalarTower.to₁₂₄ k B A M
  letI : Module Aᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite A).symm.toRingHom
  letI : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
  letI : IsScalarTower k Aᵐᵒᵖ M := ⟨fun r a x => by
    change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
    exact smul_assoc r (MulOpposite.unop a) x⟩
  letI := commGroupOfPoints (affineOver k (TrivSqZeroExt A M)) G
  let b := affineOverMap (IsScalarTower.toAlgHom k C A) ≫ src
  have hD : (translatedDerivationLiftsEquiv G (M := M) b j hj D).val =
      (affineChartDerivationLift (A := A) src d).val := by
    rw [hDdef]
    exact congrArg Subtype.val ((translatedDerivationLiftsEquiv G (M := M) b j hj).apply_symm_apply _)
  have hD' : (affineOverMap (TrivSqZeroExt.inlAlgHom k A M) ≫ b) *
      (affineOverMap (derivationToSquareZero (A := A) D) ≫ j) =
      affineOverMap (derivationToSquareZero (A := A) d) ≫ src := hD
  exact mul_left_cancel (hD'.trans hΨ.symm)

set_option hygiene false in
local notation "ℓA" => Γ((fibreGroup[G, L, hcomm]).X.left, V₀)
set_option hygiene false in
local notation "ℓB" => Γ((fibreGroup[G, L, hcomm]).X.left, U)
set_option hygiene false in
local notation "ℓM" => (Γ((fibreGroup[G, L, hcomm]).X.left, V₀) ⊗[k] I)
set_option hygiene false in
local notation "ℓT" => TrivSqZeroExt Γ((fibreGroup[G, L, hcomm]).X.left, V₀)
  (Γ((fibreGroup[G, L, hcomm]).X.left, V₀) ⊗[k] I)
set_option hygiene false in
local notation "ℓt" => SquareZero.toBase k k
set_option hygiene false in
local notation "ℓx" => ⟨(tangentPoint G L v).val, (tangentPoint G L v).property.1⟩
set_option hygiene false in
local notation "ℓsrc" => affineOpenOver (fibreGroup[G, L, hcomm]).X hV₀
set_option hygiene false in
local notation "ℓj" => affineOpenOver (fibreGroup[G, L, hcomm]).X hU
set_option hygiene false in
local notation "ℓr" => (affineOverMap (TrivSqZeroExt.inlAlgHom k ℓA ℓM) ≫
  affineOverMap (IsScalarTower.toAlgHom k ℓA ℓA) ≫ ℓsrc)

/-- Right translation by the dual-number point of `v`, after the point `(P₁, Spec ψ)` of
`G ×ₖ Spec k[ε]`, is the point `P₂` of `V₀` whose sections are `P₁^* f + ψ(ε) · P₁^* (δ f)`. -/
private theorem pullbackLift_mulRight_eq {k : Type u} [Field k]
    (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom) (v : Lie G L)
    {V₀ : G.left.Opens} (hV₀ : IsAffineOpen V₀) (δ : Γ(G.left, V₀) → Γ(G.left, V₀))
    (hδ : AbelianDeformInvariantDifferentials.IsTranslationDerivative G L v V₀ δ)
    {R : CommRingCat.{u}} (P₁ P₂ : Spec R ⟶ G.left) (ψ : CommRingCat.of (TrivSqZeroExt k k) ⟶ R)
    (hcond : P₁ ≫ G.hom = Spec.map ψ ≫ ℓt) (hP₁ : ⊤ ≤ P₁ ⁻¹ᵁ V₀) (hP₂ : ⊤ ≤ P₂ ⁻¹ᵁ V₀)
    (h : ∀ y, (Scheme.ΓSpecIso R).hom.hom ((P₂.appLE V₀ ⊤ hP₂).hom y) =
      (Scheme.ΓSpecIso R).hom.hom ((P₁.appLE V₀ ⊤ hP₁).hom y) +
        ψ.hom (TrivSqZeroExt.inr 1) * (Scheme.ΓSpecIso R).hom.hom ((P₁.appLE V₀ ⊤ hP₁).hom (δ y))) :
    pullback.lift P₁ (Spec.map ψ) hcond ≫ L.mulRight ℓt ℓx = P₂ := by
  obtain ⟨hW, hδf⟩ := hδ
  let γ := pullback.lift P₁ (Spec.map ψ) hcond
  have hγf : γ ≫ pullback.fst G.hom ℓt = P₁ := pullback.lift_fst _ _ _
  have hγs : γ ≫ pullback.snd G.hom ℓt = Spec.map ψ := pullback.lift_snd _ _ _
  have hγW : (⊤ : (Spec R).Opens) ≤ γ ⁻¹ᵁ (pullback.fst G.hom ℓt ⁻¹ᵁ V₀) := by
    intro y _
    have h' : y ∈ (γ ≫ pullback.fst G.hom ℓt) ⁻¹ᵁ V₀ := by
      rw [hγf]
      exact hP₁ trivial
    exact h'
  have h₁ : ⊤ ≤ (γ ≫ L.mulRight ℓt ℓx) ⁻¹ᵁ V₀ := fun y hy => hW (hγW hy)
  refine AbelianDeformInvariantDifferentialsSupportAffine.hom_ext_of_appLE hV₀ h₁ hP₂ ?_
  rw [← cancel_mono (Scheme.ΓSpecIso R).hom]
  refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
  change (Scheme.ΓSpecIso R).hom.hom (((γ ≫ L.mulRight ℓt ℓx).appLE V₀ ⊤ h₁).hom y) =
    (Scheme.ΓSpecIso R).hom.hom ((P₂.appLE V₀ ⊤ hP₂).hom y)
  rw [h y, ← appLE_appLE_apply γ (L.mulRight ℓt ℓx) hW hγW h₁ y, hδf y]
  simp only [map_add, map_mul]
  rw [appLE_app_apply γ (pullback.fst G.hom ℓt) P₁ hγf hγW hP₁ y,
    appLE_app_apply γ (pullback.fst G.hom ℓt) P₁ hγf hγW hP₁ (δ y),
    gammaSpecIso_appLE_epsilonSection G γ ψ hγs _ hγW]

/-- The product of two points of the closed fibre, the second one `q` followed by a dual-number
point `x`, is the point `(a, q)` of `G ×ₖ Spec k[ε]` followed by right translation by `x`. -/
private theorem pointMul_left_eq_pullbackLift_mulRight {k : Type u} [Field k]
    (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom)
    (hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk G.hom))
    {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of k))
    (a b : Over.mk t' ⟶ (fibreGroup[G, L, hcomm]).X)
    (q : T ⟶ Spec (CommRingCat.of (TrivSqZeroExt k k)))
    (x : SchemeHomOver (SquareZero.toBase k k) G.hom) (hb : b.left = q ≫ x.1)
    (hcond : a.left ≫ G.hom = q ≫ SquareZero.toBase k k) :
    letI := commGroupOfPoints (Over.mk t') (fibreGroup[G, L, hcomm])
    (a * b).left = pullback.lift a.left q hcond ≫ L.mulRight (SquareZero.toBase k k) x := by
  letI := commGroupOfPoints (Over.mk t') (fibreGroup[G, L, hcomm])
  let γ := pullback.lift a.left q hcond
  have hγs : γ ≫ pullback.snd G.hom (SquareZero.toBase k k) = q := pullback.lift_snd _ _ _
  have hγt : γ ≫ pullback.snd G.hom (SquareZero.toBase k k) ≫ SquareZero.toBase k k = t' := by
    rw [← Category.assoc, hγs, ← hcond]
    exact Over.w a
  have hnat := L.mul_natural (pullback.snd G.hom (SquareZero.toBase k k) ≫ SquareZero.toBase k k)
    t' γ hγt (L.fstPoint (SquareZero.toBase k k)) (L.sndPoint (SquareZero.toBase k k) x)
  have hA : schemeHomOverComp γ hγt (L.fstPoint (SquareZero.toBase k k)) =
      overHomToSchemeHomOver a :=
    Subtype.ext (pullback.lift_fst _ _ _)
  have hB : schemeHomOverComp γ hγt (L.sndPoint (SquareZero.toBase k k) x) =
      overHomToSchemeHomOver b := by
    apply Subtype.ext
    change γ ≫ pullback.snd G.hom (SquareZero.toBase k k) ≫ x.1 = b.left
    rw [hb, ← Category.assoc, hγs]
  rw [hA, hB] at hnat
  exact (congrArg Subtype.val (L.overHomToSchemeHomOver_mul t' a b)).trans
    (congrArg Subtype.val hnat).symm

/-- Multiplication by the image of the dual-number generator gives the derivation term. -/
private theorem squareZero_add_generator_mul {A M : Type u} [CommRing A] [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] (x : TrivSqZeroExt A M) (y a : A) (m n : M)
    (hx : x = TrivSqZeroExt.inr m) (hn : n = MulOpposite.op a • m) :
    (⟨y, n⟩ : TrivSqZeroExt A M) = TrivSqZeroExt.inl y + x * TrivSqZeroExt.inl a := by
  rw [hx, TrivSqZeroExt.inr_mul_inl, ← hn]
  exact (TrivSqZeroExt.inl_fst_add_inr_snd_eq ⟨y, n⟩).symm

/-- A section formula for two algebra maps also holds for the induced chart points. -/
private theorem appLE_chartPoint_add_mul {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (X : Over (Spec (CommRingCat.of k))) {V : X.left.Opens} (hV : IsAffineOpen V)
    (g₁ g₂ : letI := sectionAlg X.hom V; Γ(X.left, V) →ₐ[k] R)
    (P₁ P₂ : Spec (CommRingCat.of R) ⟶ X.left)
    (h₁ : P₁ = (letI := sectionAlg X.hom V; (affineOverMap g₁ ≫ affineOpenOver X hV).left))
    (h₂ : P₂ = (letI := sectionAlg X.hom V; (affineOverMap g₂ ≫ affineOpenOver X hV).left))
    (hP₁ : ⊤ ≤ P₁ ⁻¹ᵁ V) (hP₂ : ⊤ ≤ P₂ ⁻¹ᵁ V)
    (δ : Γ(X.left, V) → Γ(X.left, V)) (c : R)
    (h : ∀ y, g₂ y = g₁ y + c * g₁ (δ y)) (y : Γ(X.left, V)) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom ((P₂.appLE V ⊤ hP₂).hom y) =
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom ((P₁.appLE V ⊤ hP₁).hom y) +
        c * (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom ((P₁.appLE V ⊤ hP₁).hom (δ y)) := by
  letI := sectionAlg X.hom V
  have hval₁ := (AbelianDeformTwistNormalization.appLE_chartPoint X hV g₁ P₁ h₁).2 hP₁
  have hval₂ := (AbelianDeformTwistNormalization.appLE_chartPoint X hV g₂ P₂ h₂).2 hP₂
  exact (hval₂ y).trans ((h y).trans (congrArg₂ (fun a b : R => a + c * b)
    (hval₁ y) (hval₁ (δ y))).symm)

set_option maxHeartbeats 400000 in
/-- The per-chart identity of piece 16c: on an affine open `V₀` of the closed fibre, the
translated chart coordinates of `d = δ(·) • m`, for a translation derivative `δ` of `v`, are
`b ↦ v(b) • m`. Used by `AbelianDeformTwistNormalizationProofs` (body of the generator cochain
comparison on translation representatives). -/
theorem chartTranslationIdentity {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (I : Ideal S) (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom)
    (hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk G.hom))
    {U : (fibreGroup[G, L, hcomm]).X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      Γ((fibreGroup[G, L, hcomm]).X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) (fibreGroup[G, L, hcomm])
        affineOverMap ((Algebra.ofId k A).comp ε) ≫
          affineOpenOver (fibreGroup[G, L, hcomm]).X hU = 1)
    (v : Lie G L) : ChartTranslationIdentity I G L hcomm hU ε hunit v := by
  intro V₀ hV₀ δ hδ m d hd b
  letI iU : Algebra k ℓB := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
  letI iV : Algebra k ℓA := sectionAlg (fibreGroup[G, L, hcomm]).X.hom V₀
  -- the instances of `translatedAffineChartCoordinates` at `A = C = Γ(V₀)`, `B = Γ(U)`
  let e := (Algebra.ofId k ℓA).comp ε
  letI : Algebra ℓB ℓA := e.toRingHom.toAlgebra
  letI : IsScalarTower k ℓB ℓA := IsScalarTower.of_algHom e
  letI bModule : Module ℓB ℓM := Module.compHom ℓM e.toRingHom
  -- pin the action of `Γ(U)` to `bModule` (the left tensor factor gives a second one)
  letI : SMul ℓB ℓM := bModule.toDistribMulAction.toMulAction.toSMul
  letI : IsScalarTower ℓB ℓA ℓM := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower k ℓB ℓM := IsScalarTower.to₁₂₄ k ℓB ℓA ℓM
  letI opModule : Module (ℓA)ᵐᵒᵖ ℓM :=
    Module.compHom ℓM (RingEquiv.toOpposite ℓA).symm.toRingHom
  -- pin the opposite action to `opModule` (the left tensor factor gives a second one)
  letI : SMul (ℓA)ᵐᵒᵖ ℓM := opModule.toDistribMulAction.toMulAction.toSMul
  letI : IsCentralScalar ℓA ℓM := ⟨fun _ _ => rfl⟩
  letI : IsScalarTower k (ℓA)ᵐᵒᵖ ℓM := ⟨fun r a x => by
    change (r • MulOpposite.unop a) • x = r • MulOpposite.unop a • x
    exact smul_assoc r (MulOpposite.unop a) x⟩
  let D := translatedAffineChartCoordinates (fibreGroup[G, L, hcomm]) ℓj ε (hunit ℓA) ℓsrc d
  have hDdef : D =
      translatedAffineChartCoordinates (fibreGroup[G, L, hcomm]) ℓj ε (hunit ℓA) ℓsrc d := rfl
  show D b = _
  clear_value D
  letI := commGroupOfPoints (affineOver k ℓT) (fibreGroup[G, L, hcomm])
  -- the dual-number point of `v`, pushed along `ε ↦ m`
  let ψ : TrivSqZeroExt k k →ₐ[k] ℓT :=
    splitSquareZeroMap (Algebra.ofId k ℓA) (LinearMap.toSpanSingleton k ℓM m) (fun a c => by
      rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul,
        mul_smul, Algebra.ofId_apply, algebraMap_smul])
  have hψ1 : ψ (TrivSqZeroExt.inr 1) = TrivSqZeroExt.inr m :=
    TrivSqZeroExt.ext (map_zero (Algebra.ofId k ℓA)) (one_smul k m)
  let Ψ : affineOver k ℓT ⟶ (fibreGroup[G, L, hcomm]).X :=
    affineOverMap ψ ≫ Over.homMk (U := affineOver k (TrivSqZeroExt k k))
      (V := (fibreGroup[G, L, hcomm]).X) (tangentPoint G L v).val (tangentPoint G L v).property.1
  -- the base point lands in `V₀` and reads `inl` on sections
  let g₁ : ℓA →ₐ[k] ℓT :=
    (TrivSqZeroExt.inlAlgHom k ℓA ℓM).comp (IsScalarTower.toAlgHom k ℓA ℓA)
  let r := ℓr
  have hr : r.left = (affineOverMap g₁ ≫ ℓsrc).left := by
    show (ℓr).left = (affineOverMap g₁ ≫ ℓsrc).left
    rw [← Category.assoc, ← affineOverMap_comp]
  have hP₁ : ⊤ ≤ r.left ⁻¹ᵁ V₀ :=
    (AbelianDeformTwistNormalization.appLE_chartPoint (fibreGroup[G, L, hcomm]).X hV₀ g₁ r.left hr).1
  -- the point `γ = (base point, Spec ψ)` of `G ×ₖ Spec k[ε]`
  let φ := CommRingCat.ofHom ψ.toRingHom
  have hcond : r.left ≫ G.hom = Spec.map φ ≫ ℓt :=
    (Over.w r).trans (Over.w (affineOverMap ψ)).symm
  let g₂ := derivationToSquareZero (A := ℓA) d
  let p₂ := affineOverMap g₂ ≫ ℓsrc
  have hP₂ : ⊤ ≤ p₂.left ⁻¹ᵁ V₀ :=
    (AbelianDeformTwistNormalization.appLE_chartPoint (fibreGroup[G, L, hcomm]).X hV₀
      g₂ p₂.left rfl).1
  -- on sections over `V₀`: the lift of `d` is `inl f + ψ(ε) · inl (δ f)`
  have hcomb : ∀ y : ℓA, g₂ y = g₁ y + φ.hom (TrivSqZeroExt.inr 1) * g₁ (δ y) := by
    intro y
    exact squareZero_add_generator_mul (φ.hom (TrivSqZeroExt.inr 1)) y (δ y) m (d y)
      hψ1 ((hd y).trans (IsCentralScalar.op_smul_eq_smul (δ y) m).symm)
  -- the base point times `Ψ` is the lift of `d`
  have hmain : r * Ψ = p₂ := by
    apply Over.OverMorphism.ext
    refine (pointMul_left_eq_pullbackLift_mulRight G L hcomm (affineOver k ℓT).hom r Ψ
      (Spec.map φ) ℓx rfl hcond).trans ?_
    refine pullbackLift_mulRight_eq G L v hV₀ δ hδ r.left p₂.left φ hcond hP₁ hP₂ ?_
    intro y
    exact appLE_chartPoint_add_mul (fibreGroup[G, L, hcomm]).X hV₀ g₁ g₂
      r.left p₂.left hr rfl hP₁ hP₂ δ (φ.hom (TrivSqZeroExt.inr 1)) (fun z => hcomb z) y
  -- cancel the base point, then read the unit lift on sections over `U`
  have hcancel : affineOverMap (derivationToSquareZero (A := ℓA) D) ≫ ℓj = Ψ :=
    translatedAffineChartCoordinates_lift_eq_of_mul (fibreGroup[G, L, hcomm]) ℓj ε (hunit ℓA) ℓsrc d
      D hDdef Ψ hmain
  have hX : Ψ.left = (affineOverMap (derivationToSquareZero (A := ℓA) D) ≫ ℓj).left :=
    congrArg (fun a => a.left) hcancel.symm
  obtain ⟨hpvU, hval⟩ := AbelianDeformTwistNormalization.appLE_chartPoint
    (fibreGroup[G, L, hcomm]).X hU (derivationToSquareZero (A := ℓA) D) Ψ.left hX
  have h1 := hval hpvU b
  have h2 := gammaSpecIso_specMap_comp_appLE (CommRingCat.ofHom ψ.toRingHom)
    (tangentPoint G L v).val
    (AbelianDeformTwistNormalization.AbelianDeformTwistNormalizationStepsProofs.top_le_tangentPoint_preimage
      G L hcomm hU ε hunit v) hpvU b
  exact congrArg TrivSqZeroExt.snd (h1.symm.trans h2)

#print axioms chartTranslationIdentity

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTwistNormalizationChartProofs
