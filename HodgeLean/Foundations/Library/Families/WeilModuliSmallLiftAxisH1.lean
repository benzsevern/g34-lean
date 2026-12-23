module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1Proofs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected

/-! # Čech coboundaries for the identity-axis comparison

The comparison takes an explicit Čech class to structure sheaf cohomology. The axis
criterion uses smoothness, properness and geometrically connected fibres over an affine
base open. These are inputs to the square-zero line comparison.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1

open WeilModuliSmallLiftRosatiRigid

/-- The fixed-cover comparison is natural under preimage of covers and detects coboundaries.
Source: Stacks Project (2026), Lemmas 20.11.2–3 (Tags 01EQ, 0B8R) and 20.24.1 (Tag 02FU). -/
theorem structureCechH1_comparison : StructureCechH1Comparison.{u} :=
  structureCechH1_comparison_aux

/-- On the affine base `W.toScheme`, the two identity axes detect degree-one classes.
Source: Stacks Project (2026), Lemmas 36.23.1 (Tag 0FLQ) and 36.32.6 (Tag 0E0L). -/
theorem structureH1_identityAxes_jointlyInjective {B A : Scheme.{0}}
    (f : A ⟶ B) [Smooth f] [IsProper f] [GeometricallyConnected f]
    (e : B ⟶ A) (he : e ≫ f = 𝟙 B) (W : B.Opens) (hW : IsAffineOpen W) :
    Function.Injective (structureH1AxisRestrictions f e he W) :=
  structureH1_identityAxes_jointlyInjective_aux f e he W hW

private theorem restrictSection_restrictSection {X : Scheme.{u}} {T V U : X.Opens}
    (h : T ≤ V) (k : V ≤ U) (s : Γ(X, U)) :
    restrictSection h (restrictSection k s) = restrictSection (h.trans k) s := by
  change (X.presheaf.map (homOfLE h).op) ((X.presheaf.map (homOfLE k).op) s) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- A difference of local sections satisfies the Čech cocycle equation. -/
theorem isStructureCechCocycle_of_coboundary {X : Scheme.{u}} {I : Type u}
    {U : I → X.Opens} {z : OneCochain U} (h : IsStructureCechCoboundary U z) :
    IsStructureCechCocycle U z := by
  obtain ⟨s, hs⟩ := h
  intro a b c
  rw [hs a b, hs b c, hs a c, map_sub, map_sub, map_sub]
  simp only [restrictSection_restrictSection]
  abel

private theorem app_restrictSection {X X₀ : Scheme.{u}} (r : X₀ ⟶ X) {V U : X.Opens}
    (h : V ≤ U) (s : Γ(X, U)) :
    (r.app V).hom (restrictSection h s) =
      restrictSection (show r ⁻¹ᵁ V ≤ r ⁻¹ᵁ U from (Opens.map r.base).monotone h)
        ((r.app U).hom s) :=
  congrArg (fun g : Γ(X, U) ⟶ Γ(X₀, r ⁻¹ᵁ V) => g s) (r.naturality (homOfLE h).op)

/-- If global functions lift along `r`, an ordinary primitive for an ideal-valued
cochain can be corrected to a primitive in the ideal on the same cover. -/
theorem isIdealCoboundary_of_section_differences {X X₀ : Scheme.{u}} (r : X₀ ⟶ X)
    (hr : Function.Surjective r.appTop) {I : Type u} (U : I → X.Opens) (hU : iSup U = ⊤)
    (z : OneCochain U) (hz : ∀ a b, (r.app (U a ⊓ U b)).hom (z a b) = 0)
    (s : ∀ a, Γ(X, U a))
    (hs : ∀ a b, z a b = restrictSection inf_le_right (s b) - restrictSection inf_le_left (s a)) :
    IsIdealCoboundary r U z := by
  let V : I → X₀.Opens := fun a => r ⁻¹ᵁ U a
  have hV : iSup V = ⊤ := by
    change (⨆ a, r ⁻¹ᵁ U a) = ⊤
    rw [← Scheme.Hom.preimage_iSup, hU]
    rfl
  let t (a : I) : Γ(X₀, V a) := (r.app (U a)).hom (s a)
  have ht : TopCat.Presheaf.IsCompatible X₀.presheaf V t := by
    intro a b
    change restrictSection (V := V a ⊓ V b) inf_le_left (t a) =
      restrictSection inf_le_right (t b)
    have h := hz a b
    rw [hs a b, map_sub, app_restrictSection, app_restrictSection, sub_eq_zero] at h
    exact h.symm
  obtain ⟨g, hg, _⟩ := X₀.sheaf.existsUnique_gluing' V ⊤
    (fun _ => homOfLE le_top) (by rw [hV]) t ht
  obtain ⟨g', hg'⟩ := hr g
  refine ⟨fun a => s a - restrictSection le_top g', ?_, ?_⟩
  · intro a
    rw [map_sub, app_restrictSection, show (r.app ⊤).hom g' = g from hg']
    change t a - restrictSection (V := V a) (U := ⊤) le_top g = 0
    exact sub_eq_zero.mpr (hg a).symm
  · intro a b
    rw [hs a b, map_sub, map_sub, restrictSection_restrictSection,
      restrictSection_restrictSection]
    abel

/-- On an affine base open, functions on the reduced family come from the reduced base,
so they lift along the restriction of `r`. -/
theorem appTop_surjective_restrictOver {B B₀ X X₀ : Scheme.{u}}
    (σ : B₀ ⟶ B) [IsClosedImmersion σ] (p : X ⟶ B) (p₀ : X₀ ⟶ B₀)
    [Smooth p₀] [IsProper p₀] [GeometricallyConnected p₀]
    (r : X₀ ⟶ X) (w : r ≫ p = p₀ ≫ σ) (W : B.Opens) (hW : IsAffineOpen W) :
    Function.Surjective (restrictOver r w W).appTop := by
  let rW : (p₀ ⁻¹ᵁ (σ ⁻¹ᵁ W)).toScheme ⟶ (p ⁻¹ᵁ W).toScheme := restrictOver r w W
  let pW := p ∣_ W
  let p₀W := p₀ ∣_ (σ ⁻¹ᵁ W)
  let σW := σ ∣_ W
  have hp : pW ≫ W.ι = (p ⁻¹ᵁ W).ι ≫ p := morphismRestrict_ι p W
  have hrW : rW ≫ (p ⁻¹ᵁ W).ι = (p₀ ⁻¹ᵁ (σ ⁻¹ᵁ W)).ι ≫ r := restrictOver_ι r w W
  have hl : (rW ≫ pW) ≫ W.ι = (p₀ ⁻¹ᵁ (σ ⁻¹ᵁ W)).ι ≫ p₀ ≫ σ := by
    rw [Category.assoc, hp, ← Category.assoc, hrW, Category.assoc, w]
  have hr : (p₀W ≫ σW) ≫ W.ι = (p₀ ⁻¹ᵁ (σ ⁻¹ᵁ W)).ι ≫ p₀ ≫ σ := by
    simp only [Category.assoc, p₀W, σW, morphismRestrict_ι, morphismRestrict_ι_assoc]
  have hw : rW ≫ pW = p₀W ≫ σW := (cancel_mono W.ι).mp (hl.trans hr.symm)
  haveI : IsAffine W.toScheme := hW
  haveI : IsClosedImmersion σW :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (isPullback_morphismRestrict σ W).flip inferInstance
  haveI : GeometricallyIntegral p₀W :=
    geometricallyIntegral_of_smooth_of_geometricallyConnected p₀W
  have hp₀ :=
    bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected p₀W ⊤
  intro v
  obtain ⟨u, hu⟩ := hp₀.2 v
  obtain ⟨t, ht⟩ := σW.app_surjective ⊤ (isAffineOpen_top W.toScheme) u
  have happ : pW.appTop ≫ rW.appTop = σW.appTop ≫ p₀W.appTop := by
    simpa only [Scheme.Hom.comp_appTop] using
      congrArg (fun k : (p₀ ⁻¹ᵁ (σ ⁻¹ᵁ W)).toScheme ⟶ W.toScheme => k.appTop) hw
  have happly : rW.appTop.hom (pW.appTop.hom t) = p₀W.appTop.hom (σW.appTop.hom t) :=
    congrArg (fun k : Γ(W.toScheme, ⊤) ⟶ Γ((p₀ ⁻¹ᵁ (σ ⁻¹ᵁ W)).toScheme, ⊤) => k.hom t) happ
  have ht' : σW.appTop.hom t = u := ht
  have hu' : p₀W.appTop.hom u = v := hu
  exact ⟨pW.appTop t, happly.trans ((congrArg p₀W.appTop.hom ht').trans hu')⟩

#print axioms isIdealCoboundary_of_section_differences
#print axioms appTop_surjective_restrictOver
#print axioms structureCechH1_comparison
#print axioms structureH1_identityAxes_jointlyInjective

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1
