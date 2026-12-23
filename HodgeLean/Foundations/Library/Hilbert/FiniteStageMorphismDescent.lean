module
-- shake: keep-all

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.RingTheory.Adjoin.FG

/-! # Morphisms from an affine scheme descend to a finitely generated stage

PAPER: weil-qsqrt3-v1.5.tex l.357 (relative Hilbert schemes, citing Voisin II §3.3.2 pp.90-94).
Paper silent; standard source Grothendieck, EGA IV₃ (Publ. IHÉS 28, 1966), §8.8, Thm. 8.8.2 (a
morphism from a limit of qcqs schemes with affine transition maps to a scheme locally of finite
presentation factors through a stage), and Stacks Project Tag 01ZC; citation not checked against the
text.

An `R`-algebra `A` is the filtered colimit of its finitely generated `R`-subalgebras. This file
builds exactly that colimit cocone once (`fgSubalgebraDiagram`, `fgSubalgebraCocone`,
`isColimitFgSubalgebraCocone`) and feeds its `Spec` (a cofiltered limit of affine schemes) to
Mathlib's `Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`. Results:

* `exists_fg_subalgebra_comp_eq`: an `R`-morphism `Spec A ⟶ X`, with `X` locally of finite
  presentation over `Spec R`, factors through `Spec A₀` for a finitely generated `R`-subalgebra
  `A₀ ⊆ A`;
* `exists_fg_subalgebra_comp_eq₂`: the same for two morphisms at one stage;
* `exists_finiteType_stage_comp_eq₂`: the scheme form for an affine `T` over `Spec R` (no algebra
  instance on `Γ(T, ⊤)` in the statement), as used by the U6b descent body.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Hilbert

namespace FiniteStageMorphismDescent

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The finitely generated `R`-subalgebras of `A`, ordered by inclusion. -/
abbrev FGSubalgebraIndex : Type u := {B : Subalgebra R A // B.FG}

instance : IsDirectedOrder (FGSubalgebraIndex R A) where
  directed B C := ⟨⟨B.1 ⊔ C.1, B.2.sup C.2⟩, (le_sup_left : B.1 ≤ B.1 ⊔ C.1),
    (le_sup_right : C.1 ≤ B.1 ⊔ C.1)⟩

instance : Nonempty (FGSubalgebraIndex R A) := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩

/-- The directed system of finitely generated `R`-subalgebras of `A` in `CommRingCat`. -/
def fgSubalgebraDiagram : FGSubalgebraIndex R A ⥤ CommRingCat.{u} where
  obj B := CommRingCat.of B.1
  map h := CommRingCat.ofHom (Subalgebra.inclusion (leOfHom h)).toRingHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `A` as a cocone over its finitely generated `R`-subalgebras. -/
def fgSubalgebraCocone : Cocone (fgSubalgebraDiagram R A) where
  pt := CommRingCat.of A
  ι :=
    { app B := CommRingCat.ofHom (algebraMap B.1 A)
      naturality _ _ _ := rfl }

/-- `A` is the filtered colimit of its finitely generated `R`-subalgebras. -/
def isColimitFgSubalgebraCocone : IsColimit (fgSubalgebraCocone R A) :=
  isColimitOfReflects (forget CommRingCat.{u}) <| Types.FilteredColimit.isColimitOf' _ _
    (fun (x : A) ↦ ⟨⟨Algebra.adjoin R {x}, ⟨({x} : Finset A), by rw [Finset.coe_singleton]⟩⟩,
      ⟨x, Algebra.subset_adjoin rfl⟩, rfl⟩)
    (fun i x y hxy ↦ ⟨i, 𝟙 i,
      congrArg _ (Subtype.val_injective (a₁ := x) (a₂ := y) hxy)⟩)

/-- An `R`-morphism from `Spec A` to a scheme locally of finite presentation over `Spec R` factors
through `Spec A₀` for a finitely generated `R`-subalgebra `A₀ ⊆ A`.
Source: Grothendieck, EGA IV₃ (Publ. IHÉS 28, 1966), §8.8, Thm. 8.8.2 (morphisms from a limit of
qcqs schemes with affine transition maps into a scheme locally of finite presentation factor
through a stage), here for `A` the directed union of its finitely generated `R`-subalgebras;
Stacks Project Tag 01ZC; citation not checked against the text. -/
theorem exists_fg_subalgebra_comp_eq {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation f]
    (a : Spec (CommRingCat.of A) ⟶ X)
    (ha : a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    ∃ A₀ : Subalgebra R A, A₀.FG ∧ ∃ g : Spec (CommRingCat.of A₀) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap A₀ A)) ≫ g = a ∧
        g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A₀)) := by
  let D : (FGSubalgebraIndex R A)ᵒᵖ ⥤ Scheme.{u} := (fgSubalgebraDiagram R A).op ⋙ Scheme.Spec
  let c : Cone D := Scheme.Spec.mapCone (fgSubalgebraCocone R A).op
  have hc : IsLimit c := isLimitOfPreserves Scheme.Spec (isColimitFgSubalgebraCocone R A).op
  let t : D ⟶ (Functor.const _).obj (Spec (CommRingCat.of R)) :=
    { app B := Spec.map (CommRingCat.ofHom (algebraMap R B.unop.1))
      naturality B C h := by
        change Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (leOfHom h.unop)).toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R C.unop.1)) =
          Spec.map (CommRingCat.ofHom (algebraMap R B.unop.1)) ≫ 𝟙 _
        rw [Category.comp_id, ← Spec.map_comp]
        rfl }
  have hta : c.π ≫ t = (Functor.const _).map (a ≫ f) := by
    refine NatTrans.ext (funext fun B ↦ ?_)
    change Spec.map (CommRingCat.ofHom (algebraMap B.unop.1 A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R B.unop.1)) = a ≫ f
    rw [ha, ← Spec.map_comp]
    rfl
  have _ {i j : (FGSubalgebraIndex R A)ᵒᵖ} (h : i ⟶ j) : IsAffineHom (D.map h) := by
    change IsAffineHom (Spec.map _)
    infer_instance
  have _ (i : (FGSubalgebraIndex R A)ᵒᵖ) : CompactSpace (D.obj i) := by
    change CompactSpace (Spec _)
    infer_instance
  have _ (i : (FGSubalgebraIndex R A)ᵒᵖ) : QuasiSeparatedSpace (D.obj i) := by
    change QuasiSeparatedSpace (Spec _)
    infer_instance
  obtain ⟨B, g, hg, hg'⟩ :=
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation D t f c hc a hta
  exact ⟨B.unop.1, B.unop.2, g, hg, hg'⟩

/-- Two `R`-morphisms from `Spec A` to a scheme locally of finite presentation over `Spec R`
factor through `Spec A₀` for one finitely generated `R`-subalgebra `A₀ ⊆ A`.
Source: Grothendieck, EGA IV₃ (Publ. IHÉS 28, 1966), §8.8, Thm. 8.8.2, applied to each morphism
and a common larger stage (the system is directed); citation not checked against the text. -/
theorem exists_fg_subalgebra_comp_eq₂ {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation f]
    (a₁ a₂ : Spec (CommRingCat.of A) ⟶ X)
    (ha₁ : a₁ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (ha₂ : a₂ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    ∃ A₀ : Subalgebra R A, A₀.FG ∧ ∃ g₁ g₂ : Spec (CommRingCat.of A₀) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap A₀ A)) ≫ g₁ = a₁ ∧
      Spec.map (CommRingCat.ofHom (algebraMap A₀ A)) ≫ g₂ = a₂ ∧
      g₁ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A₀)) ∧
      g₂ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A₀)) := by
  obtain ⟨B₁, hB₁, g₁, hg₁, hg₁'⟩ := exists_fg_subalgebra_comp_eq f a₁ ha₁
  obtain ⟨B₂, hB₂, g₂, hg₂, hg₂'⟩ := exists_fg_subalgebra_comp_eq f a₂ ha₂
  let i₁ : CommRingCat.of B₁ ⟶ CommRingCat.of ↥(B₁ ⊔ B₂) :=
    CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : B₁ ≤ B₁ ⊔ B₂)).toRingHom
  let i₂ : CommRingCat.of B₂ ⟶ CommRingCat.of ↥(B₁ ⊔ B₂) :=
    CommRingCat.ofHom (Subalgebra.inclusion (le_sup_right : B₂ ≤ B₁ ⊔ B₂)).toRingHom
  refine ⟨B₁ ⊔ B₂, hB₁.sup hB₂, Spec.map i₁ ≫ g₁, Spec.map i₂ ≫ g₂, ?_, ?_, ?_, ?_⟩
  · rw [← hg₁, ← Category.assoc, ← Spec.map_comp]
    rfl
  · rw [← hg₂, ← Category.assoc, ← Spec.map_comp]
    rfl
  · rw [Category.assoc, hg₁', ← Spec.map_comp]
    rfl
  · rw [Category.assoc, hg₂', ← Spec.map_comp]
    rfl

/-- Two morphisms over `Spec R` from an affine scheme `T` to a scheme locally of finite
presentation over `Spec R` factor through one affine stage `Spec A₀ ⟶ Spec R` with `A₀` of finite
type over `R`.
Source: Grothendieck, EGA IV₃ (Publ. IHÉS 28, 1966), §8.8, Thm. 8.8.2, for `T = Spec Γ(T, ⊤)`
and the finitely generated subalgebras of `Γ(T, ⊤)`; citation not checked against the text. -/
theorem exists_finiteType_stage_comp_eq₂ {R : Type u} [CommRing R] {X T : Scheme.{u}}
    [IsAffine T] (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation f]
    (s : T ⟶ Spec (CommRingCat.of R)) (a₁ a₂ : T ⟶ X) (ha₁ : a₁ ≫ f = s) (ha₂ : a₂ ≫ f = s) :
    ∃ (A₀ : CommRingCat.{u}) (φ : CommRingCat.of R ⟶ A₀), φ.hom.FiniteType ∧
      ∃ (p : T ⟶ Spec A₀) (g₁ g₂ : Spec A₀ ⟶ X), p ≫ Spec.map φ = s ∧ p ≫ g₁ = a₁ ∧
        p ≫ g₂ = a₂ ∧ g₁ ≫ f = Spec.map φ ∧ g₂ ≫ f = Spec.map φ := by
  let ψ : CommRingCat.of R ⟶ Γ(T, ⊤) := Spec.preimage (T.isoSpec.inv ≫ s)
  letI : Algebra R Γ(T, ⊤) := ψ.hom.toAlgebra
  have hψ : Spec.map (CommRingCat.ofHom (algebraMap R Γ(T, ⊤))) = T.isoSpec.inv ≫ s :=
    Spec.map_preimage _
  obtain ⟨B, hB, g₁, g₂, hg₁, hg₂, hg₁', hg₂'⟩ :=
    exists_fg_subalgebra_comp_eq₂ (A := Γ(T, ⊤)) f (T.isoSpec.inv ≫ a₁) (T.isoSpec.inv ≫ a₂)
      (by rw [Category.assoc, ha₁, hψ]) (by rw [Category.assoc, ha₂, hψ])
  have hft : (algebraMap R B).FiniteType := by
    letI : Algebra.FiniteType R B := (Subalgebra.fg_iff_finiteType B).mp hB
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  refine ⟨CommRingCat.of B, CommRingCat.ofHom (algebraMap R B), hft,
    T.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap B Γ(T, ⊤))), g₁, g₂, ?_, ?_, ?_,
    hg₁', hg₂'⟩
  · rw [Category.assoc, ← Spec.map_comp]
    change T.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(T, ⊤))) = s
    rw [hψ, Iso.hom_inv_id_assoc]
  · rw [Category.assoc, hg₁, Iso.hom_inv_id_assoc]
  · rw [Category.assoc, hg₂, Iso.hom_inv_id_assoc]

end FiniteStageMorphismDescent

#print axioms FiniteStageMorphismDescent.exists_fg_subalgebra_comp_eq
#print axioms FiniteStageMorphismDescent.exists_fg_subalgebra_comp_eq₂
#print axioms FiniteStageMorphismDescent.exists_finiteType_stage_comp_eq₂

end HodgeLean.Foundations.Library.Hilbert
