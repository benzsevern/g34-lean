module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStructureDefs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycle

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftRosatiRigid

open WeilModuliSmallLiftStructure

/-- Restriction of a section along an inclusion of opens.
Source: NYLL at 21896ca9, `Scheme.Modules.GlueOfCocycle.rO`, ported in `GlueOfCocycle.lean`. -/
abbrev restrictSection {X : Scheme.{u}} {V U : X.Opens} (h : V ≤ U) :
    Γ(X, U) →+* Γ(X, V) :=
  AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.rO h

/-- Čech 1-cochains of functions for the indicated open family.
Source: Stacks Project (2026), Definition 20.9.1 (Tag 01ED) and the ordered product
formula preceding it (checked against source). -/
abbrev OneCochain {X : Scheme.{u}} {I : Type u} (U : I → X.Opens) :=
  ∀ a b, Γ(X, U a ⊓ U b)

/-- The additive cocycle identity with values in the ideal of the immersion.
Source: Stacks Project (2026), Eq. 20.9.0.1 (Tag 01ED) in degree one and Lemma 37.4.1
(Tag 0C6R) for the first-order ideal (checked against source). -/
def IsIdealCocycle {X X₀ : Scheme.{u}} (r : X₀ ⟶ X) {I : Type u}
    (U : I → X.Opens) (z : OneCochain U) : Prop :=
  (∀ a b, (r.app (U a ⊓ U b)).hom (z a b) = 0) ∧
  ∀ a b c,
    restrictSection (V := U a ⊓ U b ⊓ U c) inf_le_left (z a b) +
        restrictSection (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (z b c) =
      restrictSection (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (z a c)

/-- An additive coboundary with values in the ideal of the immersion.
Source: Stacks Project (2026), Eq. 20.9.0.1 (Tag 01ED) in degree zero and Lemma 37.4.1
(Tag 0C6R) for the first-order ideal (checked against source). -/
def IsIdealCoboundary {X X₀ : Scheme.{u}} (r : X₀ ⟶ X) {I : Type u}
    (U : I → X.Opens) (z : OneCochain U) : Prop :=
  ∃ s : ∀ a, Γ(X, U a), (∀ a, (r.app (U a)).hom (s a) = 0) ∧
    ∀ a b, z a b = restrictSection inf_le_right (s b) - restrictSection inf_le_left (s a)

/-- Pull back a cochain along a scheme morphism using the inverse-image cover.
Source: Stacks Project (2026), Definition 20.9.1 (Tag 01ED) and the ordered product
formula preceding it (checked against source), with Mathlib at fc4f59e5, `Scheme.Hom.app`. -/
def pullbackOneCochain {X Y : Scheme.{u}} (g : Y ⟶ X) {I : Type u}
    {U : I → X.Opens} (z : OneCochain U) : OneCochain (fun a => g ⁻¹ᵁ U a) :=
  fun a b => (g.app (U a ⊓ U b)).hom (z a b)

/-- Transport a reduced isomorphism around a commuting square of schemes.
Source: Mathlib at fc4f59e5, `Scheme.Modules.pullbackComp` and `Scheme.Modules.pullbackCongr`. -/
noncomputable def pullbackReducedLineIso {X X₀ Y Y₀ : Scheme.{u}}
    {r : X₀ ⟶ X} {s : Y₀ ⟶ Y} {a : Y ⟶ X} {a₀ : Y₀ ⟶ X₀}
    (h : s ≫ a = a₀ ≫ r) {M N : X.Modules}
    (ered : (Scheme.Modules.pullback r).obj M ≅ (Scheme.Modules.pullback r).obj N) :
    (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback a).obj M) ≅
      (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback a).obj N) :=
  let comparison (L : X.Modules) :=
    (Scheme.Modules.pullbackComp s a).app L ≪≫ (Scheme.Modules.pullbackCongr h).app L ≪≫
      ((Scheme.Modules.pullbackComp a₀ r).app L).symm
  comparison M ≪≫ (Scheme.Modules.pullback a₀).mapIso ered ≪≫ (comparison N).symm

/-- Restrict an over-base morphism to the preimages of one base open.
Source: Mathlib at fc4f59e5, `Scheme.Hom.resLE`. -/
def restrictOver {S X Y : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S} (a : X ⟶ Y)
    (ha : a ≫ g = f) (U : S.Opens) : (f ⁻¹ᵁ U).toScheme ⟶ (g ⁻¹ᵁ U).toScheme :=
  a.resLE _ _ (by rw [← Scheme.Hom.comp_preimage, ha])

/-- The restricted morphism commutes with the inclusions of the inverse-image opens.
Source: Mathlib at fc4f59e5, `Scheme.Hom.resLE_comp_ι`. -/
@[reassoc]
theorem restrictOver_ι {S X Y : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S} (a : X ⟶ Y)
    (ha : a ≫ g = f) (U : S.Opens) :
    restrictOver a ha U ≫ (g ⁻¹ᵁ U).ι = (f ⁻¹ᵁ U).ι ≫ a :=
  Scheme.Hom.resLE_comp_ι ..

/-- The left identity axis is a morphism over the base.
Source: Mathlib at fc4f59e5, `pullback.lift_fst`, for the axis built using the section equation. -/
theorem identityLeftAxis_over {A B : Scheme.{0}} (f : A ⟶ B) (e : B ⟶ A)
    (he : e ≫ f = 𝟙 B) :
    identityLeftAxis f e he ≫ pullback.fst f f ≫ f = f := by
  simp only [identityLeftAxis, pullback.lift_fst_assoc, Category.id_comp]

/-- The right identity axis is a morphism over the base.
Source: Mathlib at fc4f59e5, `pullback.lift_fst`, followed by the section equation. -/
theorem identityRightAxis_over {A B : Scheme.{0}} (f : A ⟶ B) (e : B ⟶ A)
    (he : e ≫ f = 𝟙 B) :
    identityRightAxis f e he ≫ pullback.fst f f ≫ f = f := by
  simp only [identityRightAxis, pullback.lift_fst_assoc, Category.assoc, he, Category.comp_id]

/-- The map on the fiber squares over a base change of the family.
Source: Mathlib at fc4f59e5, `CategoryTheory.Limits.pullback.map`, applied using `hc.w`. -/
abbrev productReduction {B B₀ A A₀ : Scheme.{0}} {f : A ⟶ B} {f₀ : A₀ ⟶ B₀}
    {σ : B₀ ⟶ B} {c : A₀ ⟶ A} (hc : IsPullback c f₀ f σ) :
    pullback f₀ f₀ ⟶ pullback f f :=
  pullback.map f₀ f₀ f f c c σ hc.w.symm hc.w.symm

/-- The map on the fiber squares commutes with the first projections.
Source: Mathlib at fc4f59e5, `pullback.lift_fst`. -/
@[reassoc]
theorem productReduction_fst {B B₀ A A₀ : Scheme.{0}} {f : A ⟶ B} {f₀ : A₀ ⟶ B₀}
    {σ : B₀ ⟶ B} {c : A₀ ⟶ A} (hc : IsPullback c f₀ f σ) :
    productReduction hc ≫ pullback.fst f f = pullback.fst f₀ f₀ ≫ c :=
  pullback.lift_fst ..

/-- The map on the fiber squares commutes with the second projections.
Source: Mathlib at fc4f59e5, `pullback.lift_snd`. -/
@[reassoc]
theorem productReduction_snd {B B₀ A A₀ : Scheme.{0}} {f : A ⟶ B} {f₀ : A₀ ⟶ B₀}
    {σ : B₀ ⟶ B} {c : A₀ ⟶ A} (hc : IsPullback c f₀ f σ) :
    productReduction hc ≫ pullback.snd f f = pullback.snd f₀ f₀ ≫ c :=
  pullback.lift_snd ..

/-- The map on the fiber squares lies over the given map of bases.
Source: Mathlib at fc4f59e5, `pullback.lift_fst` and `CommSq.w` for the base square. -/
theorem productReduction_over {B B₀ A A₀ : Scheme.{0}} {f : A ⟶ B} {f₀ : A₀ ⟶ B₀}
    {σ : B₀ ⟶ B} {c : A₀ ⟶ A} (hc : IsPullback c f₀ f σ) :
    productReduction hc ≫ pullback.fst f f ≫ f = (pullback.fst f₀ f₀ ≫ f₀) ≫ σ := by
  simp only [productReduction_fst_assoc, Category.assoc, hc.w]

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftRosatiRigid
