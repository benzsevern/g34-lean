module

public import HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocusDefs
public import HodgeLean.Foundations.Library.Families.WeilModuliDefs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_FramedPolarisedAbelianScheme

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap

local notation "SpecR(" R ")" => Spec (CommRingCat.of R)
local notation "spec(" a ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom a))
local notation "Retained(" q ", " s ")" => {w // q w s ≠ 0}

/-- The unit followed by the sixteen ordered level sections of the framed eightfold.
Source: G34 v1.5, §2.1, and FLT at 6e837e75 (2026), Definition `FramedPolarisedAbelianScheme`. -/
def orderedMark {S : Type} [CommRing S] {N n : ℕ}
    (F : FramedPolarisedAbelianScheme 8 N n S) : Fin 17 → (SpecR(S) ⟶ F.A) :=
  Fin.cases (F.L.one (𝟙 _)).1 (fun i ↦ (F.P i).1)

/-- A3's detecting enlargement, the normalized degree entries and the seventeen ambient
sections, realized on their respective pivot charts.
Source: G34 v1.5, §2.1. -/
structure A3MarkedPivots {R R₀ W₀ : Type} [CommRing R] [CommRing R₀] [Algebra ℂ R] [Algebra ℂ R₀]
    (N : ℕ) (a₀ : R →ₐ[ℂ] R₀) (q : W₀ → R →ₐ[ℂ] ℂ) (q₀ : W₀ → R₀ →ₐ[ℂ] ℂ)
    (w₀ : W₀) where
  evaluationsOver : EvaluationsOver a₀ q q₀
  detects : ∀ r, (∀ w, q₀ w r = 0) → r = 0
  degreeRows : ℕ
  degreeColumns : ℕ
  B : Fin degreeRows → Fin degreeColumns → R₀
  BAt : W₀ → Fin degreeRows → Fin degreeColumns → ℂ
  eval_B : ∀ w j l, q₀ w (B j l) = BAt w j l
  c : Fin 17 → Fin (N + 1)
  v : W₀ → Fin 17 → Fin (N + 1) → ℂ
  pivot_ne : ∀ w j, v w j (c j) ≠ 0
  u : Fin 17 → Fin (N + 1) → R₀
  u_pivot : ∀ j, u j (c j) = 1
  eval_u : ∀ w j i, q₀ w (u j i) = v w j i / v w j (c j)
  chart : ∀ j, HomogeneousLocalization.Away
    (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R₀) (MvPolynomial.X (c j)) →ₐ[R₀] R₀
  chart_u : ∀ j i, chart j (ProjSpace.ratio R₀ N (c j) i) = u j i
  η : Fin 17 → (SpecR(R₀) ⟶ Product (degreeProjectiveSpace N) (coefficientSpec R₀))
  η_section : ∀ j, η j ≫ pullback.snd (degreeProjectiveSpace N).hom (coefficientSpec R₀).hom = 𝟙 _
  η_chart : ∀ j,
    η j ≫ pullback.fst (degreeProjectiveSpace N).hom (coefficientSpec R₀).hom =
      spec(chart j) ≫ Proj.awayι _ (MvPolynomial.X (c j)) (ProjSpace.X_mem_one R₀ N (c j))
        one_pos ≫ ProjSpace.map ℂ R₀ N
  p : W₀ → Fin 17 → (SpecR(ℂ) ⟶ (degreeProjectiveSpace N).left)
  η_at : ∀ w j, spec(q₀ w) ≫ η j ≫
    pullback.fst (degreeProjectiveSpace N).hom (coefficientSpec R₀).hom = p w j

/-- A7's ideal, restricted ambient sections and embedded test isomorphisms on the common
principal open. The framed carrier at (b) is identified with the tautological subscheme.
`e` is A7's isomorphism transported through that identification.
Source: G34 v1.5, §2.1 and §6, Theorem `thm:transfer`. -/
structure A7MarkedEmbeddedFibres {R R₀ W₀ : Type} [CommRing R] [CommRing R₀]
    [Algebra ℂ R] [Algebra ℂ R₀] {N n : ℕ}
    {a₀ : R →ₐ[ℂ] R₀} {q : W₀ → R →ₐ[ℂ] ℂ} {q₀ : W₀ → R₀ →ₐ[ℂ] ℂ} {w₀ : W₀}
    (A3 : A3MarkedPivots N a₀ q q₀ w₀) (s : R₀)
    (q_s : Retained(q₀, s) → Localization.Away s →ₐ[ℂ] ℂ)
    (F_S : FramedPolarisedAbelianScheme 8 N n (Localization.Away s))
    (F : Retained(q₀, s) → FramedPolarisedAbelianScheme 8 N n ℂ) where
  centre : q₀ w₀ s ≠ 0
  evaluationsOver : EvaluationsOver (IsScalarTower.toAlgHom ℂ R₀ (Localization.Away s))
    (fun w ↦ q₀ w.val) q_s
  detects : ∀ r, (∀ w, q_s w r = 0) → r = 0
  J : (Product (degreeProjectiveSpace N) (coefficientSpec (Localization.Away s))).IdealSheafData
  model : F_S.A ≅ J.subscheme
  model_base : model.hom ≫ J.subschemeι ≫
    pullback.snd (degreeProjectiveSpace N).hom (coefficientSpec (Localization.Away s)).hom = F_S.f
  model_proj : model.hom ≫ J.subschemeι ≫
    pullback.fst (degreeProjectiveSpace N).hom (coefficientSpec (Localization.Away s)).hom =
      F_S.frame.toProj ≫ ProjSpace.map ℂ (Localization.Away s) N
  flat : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace N).hom
    (coefficientSpec (Localization.Away s)).hom)
  comap : ∀ w, J.comap (productMap (degreeProjectiveSpace N) (coefficientSpecMap (q_s w))) =
    (pullback.lift (F w).frame.toProj ((F w).f) (by
      change (F w).frame.toProj ≫ ProjSpace.π ℂ N =
        (F w).f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))
      rw [(F w).frame.toProj_π, show CommRingCat.ofHom (algebraMap ℂ ℂ) =
        𝟙 (CommRingCat.of ℂ) from rfl, Spec.map_id, Category.comp_id])).ker
  η : Fin 17 → (SpecR(Localization.Away s) ⟶
    Product (degreeProjectiveSpace N) (coefficientSpec (Localization.Away s)))
  η_section : ∀ j, η j ≫ pullback.snd (degreeProjectiveSpace N).hom
    (coefficientSpec (Localization.Away s)).hom = 𝟙 _
  η_restricted : ∀ j, η j ≫ productMap (degreeProjectiveSpace N)
    (coefficientSpecMap (IsScalarTower.toAlgHom ℂ R₀ (Localization.Away s))) =
      spec(IsScalarTower.toAlgHom ℂ R₀ (Localization.Away s)) ≫ A3.η j
  e : ∀ w, (F w).A ≅ pullback F_S.f (spec(q_s w))
  e_over : ∀ w, (e w).hom ≫ pullback.snd F_S.f (spec(q_s w)) = (F w).f
  e_embedded : ∀ w,
    letI : Algebra (Localization.Away s) ℂ := (q_s w).toRingHom.toAlgebra
    (e w).hom ≫ pullback.fst F_S.f (spec(q_s w)) ≫ F_S.frame.toProj =
      (F w).frame.toProj ≫ ProjSpace.map (Localization.Away s) ℂ N
  e_marks : ∀ w j, orderedMark (F w) j ≫ (e w).hom ≫ pullback.fst F_S.f (spec(q_s w)) ≫
    model.hom ≫ J.subschemeι = spec(q_s w) ≫ η j

/-- A framed base change on a specified morphism. The polarized clause gives the
cartesian square, the group law, and all sixteen level incidences. The global line
isomorphism compares the ordered sections themselves.
Source: FLT at 6e837e75 (2026), Definition `FramedPolarisedAbelianScheme.IsPullback` and
Theorem `ProjPresentation.exists_baseChange_of_isPullback`. -/
structure FramedBaseChangeAlong {S T : Type} [CommRing S] [CommRing T] {N n : ℕ}
    (φ : S →+* T) (F_S : FramedPolarisedAbelianScheme 8 N n S)
    (F_T : FramedPolarisedAbelianScheme 8 N n T) (j : F_T.A ⟶ F_S.A) : Prop where
  polarized : IsLocalPullbackHom (Spec.map (CommRingCat.ofHom φ))
    F_S.toPolarisedAbelianScheme F_T.toPolarisedAbelianScheme j
  unit : orderedMark F_T 0 ≫ j = Spec.map (CommRingCat.ofHom φ) ≫ orderedMark F_S 0
  sections : ∃ e : (Scheme.Modules.pullback j).obj F_S.pol ≅ F_T.pol,
    ∀ i, e.hom.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
      F_S.pol).app ⊤ (F_S.frame.σ i)) = F_T.frame.σ i
  embedded :
    letI : Algebra S T := φ.toAlgebra
    F_T.frame.toProj ≫ ProjSpace.map S T N = j ≫ F_S.frame.toProj

#print axioms orderedMark
#print axioms A3MarkedPivots
#print axioms A7MarkedEmbeddedFibres
#print axioms FramedBaseChangeAlong

end HodgeLean.Foundations.Library.Hilbert.EmbeddedFramedLocus.CTrimJointMap
