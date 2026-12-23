module

public import HodgeLean.Foundations.Library.Analytic.GAGALineGlobalSections
public import HodgeLean.Foundations.Library.Families.ThetaAppellHumbertClassification
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifiedMatchingPullback
import HodgeLean.Foundations.LefschetzOneOne.GagaGlobalScalarComparison

/-! # Global sections in the coordinates of the translated factor -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open HodgeLean.Foundations.AutomorphyLineBundle HodgeLean.Foundations.Program
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne
open HodgeLean.Foundations.Library.Analytic
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

/-- A locally trivial invertible module as a line, retaining the original module.
Source: Stacks Project, Tag 01CR. -/
@[expose] def lineOfInvertible {A : Scheme} {L : A.Modules} (hL : L.IsInvertible) : Line A where
  module := L
  trivial x := by
    obtain ⟨W, hx, ⟨e⟩⟩ := hL.exists_trivialization x
    exact ⟨W, hx, ⟨(Scheme.Modules.restrictFunctorIsoPullback W.ι).app _ ≪≫ e⟩⟩

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

local instance analytificationOpensContinuous :
    (Opens.map (analyticToZariski X)).IsContinuous
      (Opens.grothendieckTopology X.left)
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint X))) :=
  Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map (analyticToZariski X))
    (coverPreserving_opens_map (analyticToZariski X))

local instance analytificationOpensFinal : (Opens.map (analyticToZariski X)).Final := by
  constructor
  intro U
  let t : StructuredArrow U (Opens.map (analyticToZariski X)) :=
    .mk (Y := ⊤) (homOfLE le_top)
  have ht : IsTerminal t :=
    { lift := fun P ↦ StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _)
      uniq := by
        intros
        apply StructuredArrow.hom_ext
        apply Subsingleton.elim }
  exact isConnected_of_isTerminal _ ht

attribute [local instance]
  StageTwo.AnalyticDescent.AnalytifiedMatchingPullback.matchingPushforwardIsRightAdjoint

private abbrev sectionUnit (L : X.left.Modules) :=
  ((SheafOfModules.pullbackPushforwardAdjunction (analytificationRingMap X)).unit.app L).val.app (op ⊤)

/-- The analytification of a global section is its image under the unit of the adjunction between
module pullback and pushforward along the analytification map. Source: Serre, Géométrie algébrique
et géométrie analytique (1956), §3, no. 9 (citation not checked against the text); Mathlib
`SheafOfModules.pullbackPushforwardAdjunction`. -/
theorem analytifyGlobalSection_eq_unit (L : X.left.Modules) (s : Γ(L, ⊤)) :
    analytifyGlobalSection X L s =
      ((SheafOfModules.pullbackPushforwardAdjunction (analytificationRingMap X)).unit.app L).val.app
        (op ⊤) s := by
  let φ := analytificationRingMap X
  let adj := SheafOfModules.pullbackPushforwardAdjunction φ
  let F := analytifyModules X
  let G := SheafOfModules.pushforward φ
  let e := trivialAnalyticComparison X
  let f := globalSectionMorph X.left.ringCatSheaf L s
  let g := e.inv ≫ F.map f
  let unitAt := adj.unit.app (SheafOfModules.unit X.left.ringCatSheaf)
  have he : unitAt ≫ G.map e.hom =
      SheafOfModules.unitToPushforwardObjUnit φ :=
    (adj.homEquiv_unit _ _ e.hom).symm.trans
      (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit φ)
  have hcomp : G.map e.hom ≫ G.map g = G.map (F.map f) := by
    calc
      _ = G.map (e.hom ≫ g) := (G.map_comp _ _).symm
      _ = _ := congrArg G.map (e.hom_inv_id_assoc (F.map f))
  have hnat : f ≫ adj.unit.app L = unitAt ≫ G.map (F.map f) := adj.unit.naturality f
  have hmap : unitAt ≫ (G.map e.hom ≫ G.map g) = unitAt ≫ G.map (F.map f) :=
    congrArg (fun m : G.obj (F.obj (trivialLine X.left).module) ⟶ G.obj (F.obj L) ↦ unitAt ≫ m) hcomp
  have hecomp : (unitAt ≫ G.map e.hom) ≫ G.map g =
      SheafOfModules.unitToPushforwardObjUnit φ ≫ G.map g :=
    congrArg (fun m : SheafOfModules.unit X.left.ringCatSheaf ⟶ G.obj (trivialAnalyticLine X).module ↦
      m ≫ G.map g) he
  have h := hnat.trans (hmap.symm.trans
    ((Category.assoc unitAt (G.map e.hom) (G.map g)).symm.trans hecomp))
  have htop := congrArg (fun m : SheafOfModules.unit X.left.ringCatSheaf ⟶ G.obj (F.obj L) ↦
    m.val.app (op ⊤) (1 : Γ(X.left, ⊤))) h
  change sectionUnit X L (f.val.app (op ⊤) (1 : Γ(X.left, ⊤))) =
    g.val.app (op ⊤) ((SheafOfModules.unitToPushforwardObjUnit φ).val.app (op ⊤)
      (1 : Γ(X.left, ⊤))) at htop
  have hf1 : f.val.app (op ⊤) (1 : Γ(X.left, ⊤)) = s :=
    globalSectionMorph_top_one X.left.ringCatSheaf L s
  have hu1 : (SheafOfModules.unitToPushforwardObjUnit φ).val.app (op ⊤)
      (1 : Γ(X.left, ⊤)) = (1 : (analyticRing X).obj.obj (op ⊤)) :=
    (SheafOfModules.unitToPushforwardObjUnit_val_app_apply φ _).trans ((φ.hom.app _).hom.map_one)
  rw [hf1, hu1] at htop
  exact htop.symm

/-- Analytification of global sections preserves addition.
Source: Serre, Géométrie algébrique et géométrie analytique (1956), §3, no. 9,
via the sheaf-module adjunction unit. -/
theorem analytifyGlobalSection_add (L : X.left.Modules) (s t : Γ(L, ⊤)) :
    analytifyGlobalSection X L (s + t) =
      analytifyGlobalSection X L s + analytifyGlobalSection X L t := by
  simp only [analytifyGlobalSection_eq_unit]
  exact (sectionUnit X L).hom.map_add s t

private def holomorphicScalarAtTop (c : Γ(X.left, ⊤)) : (analyticRing X).obj.obj (op ⊤) :=
  regularToHolomorphic X ⊤ c

private theorem analytifyGlobalSection_smul_regular (L : X.left.Modules)
    (c : Γ(X.left, ⊤)) (s : Γ(L, ⊤)) :
    analytifyGlobalSection X L (c • s) =
      holomorphicScalarAtTop X c • analytifyGlobalSection X L s := by
  rw [analytifyGlobalSection_eq_unit, analytifyGlobalSection_eq_unit]
  exact (sectionUnit X L).hom.map_smul c s

/-- The complex points over a Zariski open, with their analytic open structure. -/
abbrev complexPointOpen (W : X.left.Opens) : Opens (ComplexPoint X) :=
  (Opens.map (analyticToZariski X)).obj W

/-- An algebraic coefficient of a restricted global section becomes the evaluated holomorphic
coefficient of its analytification on the same open.
Source: Serre, *Géométrie algébrique et géométrie analytique* (1956), §2, no. 9
(checked against source). -/
theorem analytifyGlobalSection_restrict_smul (L : X.left.Modules) (W : X.left.Opens)
    (c : Γ(X.left, W)) (s t : Γ(L, ⊤))
    (h : c • L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s =
      L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op t) :
    ∃ g : (analyticRing X).obj.obj (op (complexPointOpen X W)),
      (∀ x : complexPointOpen X W,
        (show (HodgeLean.Foundations.Analytic.f4_analytification X).atlas.holSubring
          (complexPointOpen X W : Set (ComplexPoint X)) from g).val x = Point.evaluate W c x.val) ∧
      g • ((analytifyModules X).obj L).val.map
          (homOfLE (le_top : complexPointOpen X W ≤ ⊤)).op (analytifyGlobalSection X L s) =
        ((analytifyModules X).obj L).val.map
          (homOfLE (le_top : complexPointOpen X W ≤ ⊤)).op (analytifyGlobalSection X L t) := by
  let φ := analytificationRingMap X
  let eta := (SheafOfModules.pullbackPushforwardAdjunction φ).unit.app L
  let g : (analyticRing X).obj.obj (op (complexPointOpen X W)) := φ.hom.app (op W) c
  let res := ((analytifyModules X).obj L).val.map
    (homOfLE (le_top : complexPointOpen X W ≤ ⊤)).op
  let etaW : Γ(L, W) → ((analytifyModules X).obj L).val.obj (op (complexPointOpen X W)) :=
    eta.val.app (op W)
  have hnat (v : Γ(L, ⊤)) :
      etaW (L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op v) =
        res (analytifyGlobalSection X L v) := by
    have hn := PresheafOfModules.naturality_apply eta.val (homOfLE (le_top : W ≤ ⊤)).op v
    exact hn.trans (congrArg (fun a ↦ res a) (analytifyGlobalSection_eq_unit X L v).symm)
  refine ⟨g, fun _ ↦ rfl, ?_⟩
  change g • res (analytifyGlobalSection X L s) = res (analytifyGlobalSection X L t)
  let sW : Γ(L, W) := L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s
  have hlin : etaW (c • sW) = g • etaW sW :=
    (eta.val.app (op W)).hom.map_smul c sW
  have hres : g • res (analytifyGlobalSection X L s) = g • etaW sW :=
    congrArg (fun v : ((analytifyModules X).obj L).val.obj (op (complexPointOpen X W)) ↦
      g • v) (hnat s).symm
  exact hres.trans (hlin.symm.trans ((congrArg etaW h).trans (hnat t)))

variable {X} (u : MarkedUniformization X)
  (Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)) (k : ℕ)
  (a : b5_V (Fin u.rank → ℤ) u.filtration)

local notation "Λ" => (Fin u.rank → ℤ)
local notation "V" => (b5_V (Fin u.rank → ℤ) u.filtration)

private def globalFactorEquiv :
    u.factorSectionsOn Q k a ⊤ ≃ₗ[ℂ] b5_sections Λ u.filtration u.weightOne Q k where
  toFun s := ⟨fun z ↦ s.val ⟨z, trivial⟩, by
    obtain ⟨G, hG, hvalue⟩ := s.property.1
    refine ⟨?_, fun l z ↦ s.property.2 l ⟨z, trivial⟩⟩
    have h : (fun z : V ↦ s.val ⟨z, trivial⟩) = G := funext fun z ↦ hvalue ⟨z, trivial⟩
    rw [h]
    exact differentiableOn_univ.mp (fun z _ ↦ hG z trivial)⟩
  invFun s := ⟨fun z ↦ s.val z.val, ⟨s.val, s.property.1.differentiableOn, fun _ ↦ rfl⟩,
    fun l z ↦ s.property.2 l z.val⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def sectionMapOfFactor {L : X.left.Modules} (h : HasFactorCoordinates X L u Q k a) :
    Scheme.Modules.sectionModuleOverBase X.hom L ⊤ →ₗ[ℂ] b5_sections Λ u.filtration u.weightOne Q k where
  toFun s := globalFactorEquiv u Q k a (h.sections ⊤ (analytifyGlobalSection X L s))
  map_add' s t := by
    let s₀ : Γ(L, ⊤) := s
    let t₀ : Γ(L, ⊤) := t
    change globalFactorEquiv u Q k a (h.sections ⊤ (analytifyGlobalSection X L (s₀ + t₀))) = _
    rw [analytifyGlobalSection_add X L s₀ t₀, map_add, map_add]
  map_smul' c s := by
    apply Subtype.ext
    funext z
    let r := globalAlgebraicConstant X c
    let sA := analytifyGlobalSection X L s
    have hscalar : analytifyGlobalSection X L (c • s) =
        holomorphicScalarAtTop X r • sA := by
      change analytifyGlobalSection X L
        ((X.hom.constToPresheaf.app (op ⊤)).hom c • (show Γ(L, ⊤) from s)) = _
      have hr : (X.hom.constToPresheaf.app (op ⊤)).hom c = r := by
        have ha : X.hom.appLE ⊤ ⊤ le_top = X.hom.appTop := X.hom.appLE_eq_app
        exact congrArg (fun f : Γ(Spec ↧ℂ, ⊤) ⟶ Γ(X.left, ⊤) ↦
          f ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) ha
      rw [hr]
      exact analytifyGlobalSection_smul_regular X L r s
    change (h.sections ⊤ (analytifyGlobalSection X L (c • s))).val ⟨z, trivial⟩ =
      c * (h.sections ⊤ sA).val ⟨z, trivial⟩
    rw [hscalar, h.smul]
    change Point.evaluate ⊤ r (u.cover (z + a)) * (h.sections ⊤ sA).val ⟨z, trivial⟩ = _
    rw [globalAlgebraicConstant_evaluate]

/-- The global algebraic section comparison uses the prescribed factor coordinates.
The scalar action is the one induced by the structural complex base map.
Source: Serre, *Géométrie algébrique et géométrie analytique* (1956), §3, no. 12, Thm. 1
in degree zero, and Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004),
§§2.2 and 3.1 (checked against source). -/
theorem sections_of_translatedFactor (hGAGA : GAGALineGlobalSectionSurjectivity)
    {L : X.left.Modules} (hL : L.IsInvertible) (h : HasFactorCoordinates X L u Q k a) :
    ∃ t : Scheme.Modules.sectionModuleOverBase X.hom L ⊤ ≃ₗ[ℂ] b5_sections Λ u.filtration u.weightOne Q k,
      ∀ (s : Scheme.Modules.sectionModuleOverBase X.hom L ⊤) (z : V),
        (t s).val z = (h.sections ⊤ (analytifyGlobalSection X L s)).val ⟨z, trivial⟩ := by
  let M := lineOfInvertible hL
  have hb : Function.Bijective (sectionMapOfFactor u Q k a h) :=
    (globalFactorEquiv u Q k a).bijective.comp ((h.sections ⊤).bijective.comp
      ⟨analytifyGlobalSection_line_injective X M, hGAGA X M⟩)
  exact ⟨LinearEquiv.ofBijective _ hb, fun _ _ ↦ rfl⟩

end HodgeLean.Foundations.Library.Families.ThetaAmpleComparison

#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.sections_of_translatedFactor
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.analytifyGlobalSection_restrict_smul
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.analytifyGlobalSection_add
#print axioms HodgeLean.Foundations.Library.Families.ThetaAmpleComparison.analytifyGlobalSection_eq_unit
