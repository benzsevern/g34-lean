module

public import HodgeLean.Foundations.Library.Families.AbelianDeformIdealCechSteps
public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs

/-! Body for the naturality of the closed-fibre comparison of ideal Čech cohomology
(piece 17a) under ideal Čech pullbacks.

Route: by the lift clause of `idealCech_homology_equiv_closedFibre_tensor`, every class of
the source is a sum of classes of cycles with components `y_s · a`, `y_s` a lift of a
closed-fibre cycle `z`; the ideal pullback sends such a cycle to the cycle with components
`h^*(y_{chart ∘ s}) · a` (`component_apply`, `h ≫ g = g'`), and `h^* y` lifts the
closed-fibre pullback of `z` (`h₀ ≫ φ ≫ i = φ' ≫ i' ≫ h`, matching charts). The
representative clause for both comparisons then gives the square on generators. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open Stacks.CategoryTheory.CechComplex (inter)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformIdealCechSteps

open AbelianDeformCohomology (structureCech structureSections CechPullback)
open AbelianDeformLine (idealCech idealPresheaf IdealCechPullback)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

variable {k R' R : Type u} [Field k] [CommRing R'] [CommRing R] [Algebra k R'] [Algebra k R]

/-- Two restrictions in a row are the restriction along the composite. -/
private theorem appLE_apply_appLE_eq {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {u : X ⟶ Z}
    (hc : f ≫ g = u) {U : Z.Opens} {V : Y.Opens} {T : X.Opens} (e₁ : V ≤ g ⁻¹ᵁ U)
    (e₂ : T ≤ f ⁻¹ᵁ V) (e : T ≤ u ⁻¹ᵁ U) (y : Γ(Z, U)) :
    (f.appLE V T e₂).hom ((g.appLE U V e₁).hom y) = (u.appLE U T e).hom y := by
  subst hc
  exact congrArg (fun q => q.hom y) (Scheme.Hom.appLE_comp_appLE f g U V T e₁ e₂)

/-- Restrictions along the two sides of a commuting square agree. -/
private theorem appLE_appLE_apply_eq {X Y W Z : Scheme.{u}} {f₁ : X ⟶ Y} {g₁ : Y ⟶ Z}
    {f₂ : X ⟶ W} {g₂ : W ⟶ Z} (hc : f₁ ≫ g₁ = f₂ ≫ g₂) {U : Z.Opens} {V₁ : Y.Opens}
    {V₂ : W.Opens} {T : X.Opens} (e₁ : V₁ ≤ g₁ ⁻¹ᵁ U) (e₂ : T ≤ f₁ ⁻¹ᵁ V₁)
    (e₃ : V₂ ≤ g₂ ⁻¹ᵁ U) (e₄ : T ≤ f₂ ⁻¹ᵁ V₂) (y : Γ(Z, U)) :
    (f₁.appLE V₁ T e₂).hom ((g₁.appLE U V₁ e₁).hom y) =
      (f₂.appLE V₂ T e₄).hom ((g₂.appLE U V₂ e₃).hom y) := by
  have e : T ≤ (f₂ ≫ g₂) ⁻¹ᵁ U := e₄.trans ((TopologicalSpace.Opens.map f₂.base).map (homOfLE e₃)).le
  exact (appLE_apply_appLE_eq hc e₁ e₂ e y).trans (appLE_apply_appLE_eq rfl e₃ e₄ e y).symm

theorem idealCech_homology_equiv_closedFibre_tensor_naturality_aux
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X Y X' Y' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (g : Y ⟶ Spec (CommRingCat.of R')) [Flat g]
    (i : X ⟶ Y) (hi : IsPullback i f g σ[(π : R' →+* R)])
    (X₀ : Over (Spec (CommRingCat.of k))) (φ : X₀.left ⟶ X)
    (hφ : IsPullback φ X₀.hom f σ[(ρ : R →+* k)])
    (K : Y.OrderedAffineCover)
    (hAff : ∀ {m : ℕ} (s : Fin (m + 1) → K.ι), IsAffineOpen (inter K.U s))
    (K₀ : X₀.left.OrderedAffineCover) (e : K₀.ι ≃ K.ι)
    (hpre : ∀ a, K₀.U a = (φ ≫ i) ⁻¹ᵁ K.U (e a))
    (g' : Y' ⟶ Spec (CommRingCat.of R')) (i' : X' ⟶ Y')
    (X₀' : Over (Spec (CommRingCat.of k))) (φ' : X₀'.left ⟶ X')
    (K' : Y'.OrderedAffineCover) (K₀' : X₀'.left.OrderedAffineCover) (e' : K₀'.ι ≃ K'.ι)
    (hpre' : ∀ a, K₀'.U a = (φ' ≫ i') ⁻¹ᵁ K'.U (e' a))
    {h : Y' ⟶ Y} (hg : h ≫ g = g') (F : IdealCechPullback i i' h K K')
    {h₀ : X₀' ⟶ X₀} (hh₀ : h₀.left ≫ φ ≫ i = φ' ≫ i' ≫ h)
    (F₀ : CechPullback h₀ K₀ K₀') (hchart : ∀ a, e (F₀.chart a) = F.chart (e' a))
    (n : ℕ) :
    letI : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
    ∀ (Θ : (idealCech i K).homology n ≃ₗ[ℤ]
        (structureCech X₀ K₀).homology n ⊗[k] RingHom.ker (π : R' →+* R))
      (Θ' : (idealCech i' K').homology n ≃ₗ[ℤ]
        (structureCech X₀' K₀').homology n ⊗[k] RingHom.ker (π : R' →+* R)),
      (∀ (z : (structureCech X₀ K₀).cycles n) (w : (idealCech i K).cycles n)
          (a : RingHom.ker (π : R' →+* R))
          (y : ∀ s : Fin (n + 1) → K₀.ι, Γ(Y, inter K.U (e ∘ s))),
          (∀ s, ((φ ≫ i).appLE (inter K.U (e ∘ s)) (inter K₀.U s) (by
              rw [funext hpre,
                AbelianDeformUnpolarized.AbelianDeformTangentCoordinates.preimage_inter]
              exact le_rfl)).hom (y s) =
            (cechπ K₀.U (structureSections X₀) n s).hom
              (((structureCech X₀ K₀).iCycles n).hom z)) →
          (∀ s, ((cechπ K.U (idealPresheaf i) n (e ∘ s)).hom
              (((idealCech i K).iCycles n).hom w)).val =
            letI := sectionAlg g (inter K.U (e ∘ s))
            y s * algebraMap R' Γ(Y, inter K.U (e ∘ s)) (a : R')) →
          Θ (((idealCech i K).homologyπ n).hom w) =
            ((structureCech X₀ K₀).homologyπ n).hom z ⊗ₜ[k] a) →
      (∀ (z : (structureCech X₀' K₀').cycles n) (w : (idealCech i' K').cycles n)
          (a : RingHom.ker (π : R' →+* R))
          (y : ∀ s : Fin (n + 1) → K₀'.ι, Γ(Y', inter K'.U (e' ∘ s))),
          (∀ s, ((φ' ≫ i').appLE (inter K'.U (e' ∘ s)) (inter K₀'.U s) (by
              rw [funext hpre',
                AbelianDeformUnpolarized.AbelianDeformTangentCoordinates.preimage_inter]
              exact le_rfl)).hom (y s) =
            (cechπ K₀'.U (structureSections X₀') n s).hom
              (((structureCech X₀' K₀').iCycles n).hom z)) →
          (∀ s, ((cechπ K'.U (idealPresheaf i') n (e' ∘ s)).hom
              (((idealCech i' K').iCycles n).hom w)).val =
            letI := sectionAlg g' (inter K'.U (e' ∘ s))
            y s * algebraMap R' Γ(Y', inter K'.U (e' ∘ s)) (a : R')) →
          Θ' (((idealCech i' K').homologyπ n).hom w) =
            ((structureCech X₀' K₀').homologyπ n).hom z ⊗ₜ[k] a) →
      ∀ x, Θ' (F.onH n x) = TensorProduct.map (F₀.onH n) LinearMap.id (Θ x) := by
  let _ : Module k (RingHom.ker (π : R' →+* R)) := Module.compHom _ (algebraMap k R')
  intro Θ Θ' hΘ hΘ' x
  obtain ⟨-, -, hlift⟩ := idealCech_homology_equiv_closedFibre_tensor π ρ hsmall f g i hi X₀ φ hφ
    K hAff K₀ e hpre n
  have hfun : ∀ s : Fin (n + 1) → K₀'.ι, e ∘ (F₀.chart ∘ s) = F.chart ∘ (e' ∘ s) :=
    fun s => funext fun t => hchart (s t)
  have hle : ∀ s : Fin (n + 1) → K₀'.ι,
      inter K'.U (e' ∘ s) ≤ h ⁻¹ᵁ inter K.U (e ∘ (F₀.chart ∘ s)) := fun s => by
    rw [hfun s]
    exact F.tupleMapsTo n (e' ∘ s)
  have key : ∀ (t t' : Fin (n + 1) → K.ι), t = t' → ∀ (V : Y'.Opens)
      (p : V ≤ h ⁻¹ᵁ inter K.U t) (p' : V ≤ h ⁻¹ᵁ inter K.U t') (c : (idealCech i K).X n),
      (h.appLE (inter K.U t) V p).hom ((cechπ K.U (idealPresheaf i) n t).hom c).val =
        (h.appLE (inter K.U t') V p').hom ((cechπ K.U (idealPresheaf i) n t').hom c).val := by
    rintro t _ rfl V p p' c
    rfl
  have hc₁ : (φ' ≫ i') ≫ h = h₀.left ≫ φ ≫ i := (Category.assoc _ _ _).trans hh₀.symm
  suffices H : ∀ t, Θ' (F.onH n (Θ.symm t)) = TensorProduct.map (F₀.onH n) LinearMap.id t by
    have hx := H (Θ x)
    rwa [LinearEquiv.symm_apply_apply] at hx
  intro t
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul m a =>
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective ((structureCech X₀ K₀).homologyπ n)).mp
      inferInstance m
    obtain rfl : ((structureCech X₀ K₀).homologyπ n).hom z = m := hz
    obtain ⟨y, w, hy, hw⟩ := hlift z a
    have hsymm : Θ.symm (((structureCech X₀ K₀).homologyπ n).hom z ⊗ₜ[k] a) =
        ((idealCech i K).homologyπ n).hom w :=
      (Θ.symm_apply_eq).mpr (hΘ z w a y hy hw).symm
    have e₁ : F.onH n (((idealCech i K).homologyπ n).hom w) =
        ((idealCech i' K').homologyπ n).hom ((HomologicalComplex.cyclesMap F.cochain n).hom w) :=
      ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality F.cochain n) w
    have e₂ : F₀.onH n (((structureCech X₀ K₀).homologyπ n).hom z) =
        ((structureCech X₀' K₀').homologyπ n).hom
          ((HomologicalComplex.cyclesMap F₀.cochain n).hom z) :=
      ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality F₀.cochain n) z
    rw [hsymm, e₁, TensorProduct.map_tmul, LinearMap.id_apply, e₂]
    refine hΘ' _ _ a (fun s => (h.appLE (inter K.U (e ∘ (F₀.chart ∘ s))) (inter K'.U (e' ∘ s))
      (hle s)).hom (y (F₀.chart ∘ s))) (fun s => ?_) (fun s => ?_)
    · have hzc : ((structureCech X₀' K₀').iCycles n).hom
          ((HomologicalComplex.cyclesMap F₀.cochain n).hom z) =
          (F₀.cochain.f n).hom (((structureCech X₀ K₀).iCycles n).hom z) :=
        ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i F₀.cochain n) z
      rw [hzc, F₀.component_apply, ← hy (F₀.chart ∘ s)]
      exact appLE_appLE_apply_eq hc₁ _ _ _ _ _
    · have hwc : ((idealCech i' K').iCycles n).hom
          ((HomologicalComplex.cyclesMap F.cochain n).hom w) =
          (F.cochain.f n).hom (((idealCech i K).iCycles n).hom w) :=
        ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i F.cochain n) w
      rw [hwc, F.component_apply]
      refine (key _ _ (hfun s).symm _ _ (hle s) _).trans ?_
      rw [hw (F₀.chart ∘ s), map_mul]
      congr 1
      exact appLE_apply_appLE_eq hg le_top (hle s) le_top
        ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom (a : R'))

end HodgeLean.Foundations.Library.Families.AbelianDeformIdealCechSteps
