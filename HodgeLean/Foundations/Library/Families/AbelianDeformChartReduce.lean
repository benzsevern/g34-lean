module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs
import HodgeLean.Ported.Hironaka.Scheme.Smooth.StandardChart

/-! Reduction morphisms on the subopens of a lifted chart. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGluing.ChartLift

universe u

variable {R' R : Type u} [CommRing R'] [CommRing R]
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)

variable {π : R' →+* R} {U : X.Opens} (C : ChartLift f π U)

/-- The reduction morphism from a subopen to its corresponding lifted open.
Source: Stacks Project, Lemma 26.3.5 (Tag 01HI, checked against source). -/
def reduceOpen {W : X.Opens} (h : W ≤ U) :
    (W : Scheme.{u}) ⟶ (C.liftOpen ⟨W, h⟩ : Scheme.{u}) :=
  IsOpenImmersion.lift (C.liftOpen ⟨W, h⟩).ι (X.homOfLE h ≫ C.lift.reduction) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, SetLike.mem_coe, Scheme.Hom.comp_apply]
    change X.homOfLE h x ∈ C.lift.reduction ⁻¹ᵁ C.liftOpen ⟨W, h⟩
    rw [C.liftOpen_reduce]
    change (X.homOfLE h ≫ U.ι) x ∈ W
    rw [Scheme.homOfLE_ι]
    exact x.property)

/-- Composing open reduction with the lifted inclusion recovers chart reduction on the subopen.
Source: Stacks Project, Lemma 26.3.5 (Tag 01HI, checked against source). -/
theorem reduceOpen_ι {W : X.Opens} (h : W ≤ U) :
    C.reduceOpen h ≫ (C.liftOpen ⟨W, h⟩).ι = X.homOfLE h ≫ C.lift.reduction :=
  IsOpenImmersion.lift_fac _ _ _

/-- The reduction square over the base is a pullback on each subopen.
Source: Stacks Project, Lemma 26.17.3 (Tag 01JR, checked against source). -/
theorem reduceOpen_isPullback {W : X.Opens} (h : W ≤ U) :
    IsPullback (C.reduceOpen h) (W.ι ≫ f) ((C.liftOpen ⟨W, h⟩).ι ≫ C.lift.g) σ[π] := by
  have H := IsOpenImmersion.isPullback (C.reduceOpen h) (X.homOfLE h)
    (C.liftOpen ⟨W, h⟩).ι C.lift.reduction (C.reduceOpen_ι h).symm (by
      rw [Scheme.Opens.opensRange_ι, C.liftOpen_reduce, Scheme.opensRange_homOfLE])
  simpa only [Scheme.homOfLE_ι_assoc] using H.paste_vert C.lift.pullback

/-- The map on global sections of open reduction agrees with reduction on sections.
Source: Stacks Project, Example 26.3.2 and Lemma 26.3.5 (Tags 01HF and 01HI,
checked against source). -/
theorem reduceOpen_appTop {W : X.Opens} (h : W ≤ U) :
    (C.reduceOpen h).appTop ≫ W.topIso.hom =
      (C.liftOpen ⟨W, h⟩).topIso.hom ≫ C.reduce h := by
  let V := C.liftOpen ⟨W, h⟩
  have hv := ι_appLE_top_eq_topIso_inv V V.ι_preimage_self.ge
  have hcomp :
      V.ι.appLE V ⊤ V.ι_preimage_self.ge ≫ (C.reduceOpen h).appTop =
        (X.homOfLE h ≫ C.lift.reduction).appLE V ⊤
          (by rw [Scheme.Hom.comp_preimage, C.liftOpen_reduce, ← Scheme.Hom.comp_preimage,
                   Scheme.homOfLE_ι, Scheme.Opens.ι_preimage_self]) := by
    let ρ := C.reduceOpen h
    have hρ : ρ.appTop = ρ.appLE ⊤ ⊤ le_top := Scheme.Hom.app_eq_appLE ρ
    have hm (a b : (W : Scheme.{u}) ⟶ C.lift.Y) (e : a = b)
        (ha : ⊤ ≤ a ⁻¹ᵁ V) (hb : ⊤ ≤ b ⁻¹ᵁ V) :
        a.appLE V ⊤ ha = b.appLE V ⊤ hb := by
      subst b
      rfl
    calc
      _ = V.ι.appLE V ⊤ V.ι_preimage_self.ge ≫ ρ.appLE ⊤ ⊤ le_top :=
        congrArg (V.ι.appLE V ⊤ V.ι_preimage_self.ge ≫ ·) hρ
      _ = (ρ ≫ V.ι).appLE V ⊤ _ :=
        Scheme.Hom.appLE_comp_appLE ρ V.ι V ⊤ ⊤ V.ι_preimage_self.ge le_top
      _ = _ := hm _ _ (C.reduceOpen_ι h) _ _
  rw [← cancel_epi V.topIso.inv]
  change _ = V.topIso.inv ≫ V.topIso.hom ≫
    (X.homOfLE h ≫ C.lift.reduction).appLE V ⊤ _ ≫ W.topIso.hom
  rw [Iso.inv_hom_id_assoc, ← Category.assoc, ← hv, hcomp]

#print axioms reduceOpen
#print axioms reduceOpen_ι
#print axioms reduceOpen_isPullback
#print axioms reduceOpen_appTop

end HodgeLean.Foundations.Library.Families.AbelianDeformGluing.ChartLift
