module

public import HodgeLean.Foundations.Library.Families.StructureCechProductDefs

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace HodgeLean.Foundations.Library.Families.StructureCechProduct

variable {S X Y P : Scheme.{u}} [IsAffine S]
variable (N : Type u) [AddCommGroup N] [Module Γ(S, ⊤) N]

/-- Sections of the pullback of the module associated to `N` on an affine chart.
Source: Stacks Project (2026), Lemma 36.23.1 (Tag 0FLQ), for the affine tensor model. -/
abbrev CoefficientSections (f : X ⟶ S) (U : X.Opens) :=
  RelativeSections f U ⊗[Γ(S, ⊤)] N

/-- Restriction on the tensor model of sections.
Source: Stacks Project (2026), Section 20.9 (Tag 01ED), for the Čech restriction maps. -/
def restrictCoefficient (f : X ⟶ S) {U V : X.Opens} (h : V ≤ U) :
    CoefficientSections N f U →ₗ[Γ(S, ⊤)] CoefficientSections N f V :=
  ((OModulePresheaf.unit (f ≫ S.isoSpec.hom)).res h).rTensor N

/-- Multiplication of a tensor-model section by a function on its chart.
Source: Stacks Project (2026), Lemma 36.23.1 (Tag 0FLQ), for the affine tensor model. -/
def multiplyCoefficient (f : X ⟶ S) {U : X.Opens} (s : Γ(X, U)) :
    CoefficientSections N f U →ₗ[Γ(S, ⊤)] CoefficientSections N f U := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (f ≫ S.isoSpec.hom) U
  exact (LinearMap.mulLeft Γ(S, ⊤) s).rTensor N

/-- Pullback of a tensor-model section along a map over the affine base.
Source: Stacks Project (2026), Lemma 36.23.1 (Tag 0FLQ), for the affine tensor model. -/
def pullbackCoefficient (f : X ⟶ S) (g : Y ⟶ S) (w : Y ⟶ X) (hw : w ≫ f = g)
    {U : X.Opens} {V : Y.Opens} (h : V ≤ w ⁻¹ᵁ U) :
    CoefficientSections N f U →ₗ[Γ(S, ⊤)] CoefficientSections N g V := by
  let F := f ≫ S.isoSpec.hom
  let G := g ≫ S.isoSpec.hom
  letI := Scheme.TwoAffineOpenCover.algebraOfHom F U
  letI := Scheme.TwoAffineOpenCover.algebraOfHom G V
  have hF : U ≤ F ⁻¹ᵁ ⊤ := by
    rw [TopologicalSpace.Opens.map_top]
    exact le_top
  have hG : V ≤ G ⁻¹ᵁ ⊤ := by
    rw [TopologicalSpace.Opens.map_top]
    exact le_top
  have hcomp : w ≫ F = G :=
    (Category.assoc w f S.isoSpec.hom).symm.trans (congrArg (· ≫ S.isoSpec.hom) hw)
  have appCongr {a b : Y ⟶ Spec (CommRingCat.of Γ(S, ⊤))} (hab : a = b)
      (ha : V ≤ a ⁻¹ᵁ ⊤) (hb : V ≤ b ⁻¹ᵁ ⊤) : a.appLE ⊤ V ha = b.appLE ⊤ V hb := by
    subst b
    rfl
  have happ : F.appLE ⊤ U hF ≫ w.appLE U V h = G.appLE ⊤ V hG :=
    (Scheme.Hom.appLE_comp_appLE w F ⊤ U V hF h).trans (appCongr hcomp _ hG)
  let pull : Γ(X, U) →ₐ[Γ(S, ⊤)] Γ(Y, V) :=
    { toRingHom := (w.appLE U V h).hom
      commutes' := fun r => by
        let r' := (Scheme.ΓSpecIso (CommRingCat.of Γ(S, ⊤))).inv.hom r
        change (F.appLE ⊤ U hF ≫ w.appLE U V h).hom r' = (G.appLE ⊤ V hG).hom r'
        exact congrArg (fun φ ↦ φ.hom r') happ }
  exact pull.toLinearMap.rTensor N

/-- Degree-one cochains with module coefficients, indexed by all chart pairs.
Source: Stacks Project (2026), Section 20.9 (Tag 01ED). -/
abbrev CoefficientOneCochain {I : Type u} (f : X ⟶ S) (U : I → X.Opens) :=
  ∀ a b, CoefficientSections N f (U a ⊓ U b)

/-- The cocycle equation on each triple intersection.
Source: Stacks Project (2026), Section 20.9 (Tag 01ED). -/
def IsCoefficientCocycle {I : Type u} (f : X ⟶ S) (U : I → X.Opens)
    (z : CoefficientOneCochain N f U) : Prop :=
  ∀ a b c,
    restrictCoefficient N f (V := U a ⊓ U b ⊓ U c) inf_le_left (z a b) +
        restrictCoefficient N f (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (z b c) =
      restrictCoefficient N f (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (z a c)

/-- A coboundary is the difference of two local sections on each overlap.
Source: Stacks Project (2026), Section 20.9 (Tag 01ED). -/
def IsCoefficientCoboundary {I : Type u} (f : X ⟶ S) (U : I → X.Opens)
    (z : CoefficientOneCochain N f U) : Prop :=
  ∃ s : ∀ a, CoefficientSections N f (U a),
    ∀ a b, z a b = restrictCoefficient N f inf_le_right (s b) -
      restrictCoefficient N f inf_le_left (s a)

/-- The two external products of a coefficient cochain and a structure section.
Under the universal degree-zero condition, their unit insertions generate cocycles
modulo coboundaries.
Source: Stacks Project (2026), Lemmas 36.23.1 and 36.32.6 (Tags 0FLQ and 0E0L). -/
def CoefficientCechProductDegreeOne
    (f : X ⟶ S) (g : Y ⟶ S) (p : P ⟶ X) (q : P ⟶ Y) (comm : p ≫ f = q ≫ g)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (M : P.OrderedAffineCover)
    (left : M.ι → K.ι) (right : M.ι → L.ι)
    (hleft : ∀ a, M.U a ≤ p ⁻¹ᵁ K.U (left a))
    (hright : ∀ a, M.U a ≤ q ⁻¹ᵁ L.U (right a)) : Prop :=
  let R := Γ(S, ⊤)
  ∃ (cupLeft : CoefficientOneCochain N f K.U ⊗[R] RelativeSections g ⊤ →ₗ[R]
        CoefficientOneCochain N (p ≫ f) M.U)
    (cupRight : RelativeSections f ⊤ ⊗[R] CoefficientOneCochain N g L.U →ₗ[R]
        CoefficientOneCochain N (p ≫ f) M.U),
    (∀ x s a b, cupLeft (x ⊗ₜ[R] s) a b =
      multiplyCoefficient N (p ≫ f) ((q.appLE ⊤ (M.U a ⊓ M.U b) le_top).hom s)
        (pullbackCoefficient N f (p ≫ f) p rfl (inf_le_inf (hleft a) (hleft b))
          (x (left a) (left b)))) ∧
    (∀ s y a b, cupRight (s ⊗ₜ[R] y) a b =
      multiplyCoefficient N (p ≫ f) ((p.appLE ⊤ (M.U a ⊓ M.U b) le_top).hom s)
        (pullbackCoefficient N g (p ≫ f) q comm.symm (inf_le_inf (hright a) (hright b))
          (y (right a) (right b)))) ∧
    (∀ x s, IsCoefficientCocycle N f K.U x →
      IsCoefficientCocycle N (p ≫ f) M.U (cupLeft (x ⊗ₜ[R] s))) ∧
    (∀ s y, IsCoefficientCocycle N g L.U y →
      IsCoefficientCocycle N (p ≫ f) M.U (cupRight (s ⊗ₜ[R] y))) ∧
    (∀ x s, IsCoefficientCoboundary N f K.U x →
      IsCoefficientCoboundary N (p ≫ f) M.U (cupLeft (x ⊗ₜ[R] s))) ∧
    (∀ s y, IsCoefficientCoboundary N g L.U y →
      IsCoefficientCoboundary N (p ≫ f) M.U (cupRight (s ⊗ₜ[R] y))) ∧
    ((∀ {T : Scheme.{u}} (t : T ⟶ S), Function.Bijective (pullback.snd f t).appTop) →
      (∀ {T : Scheme.{u}} (t : T ⟶ S), Function.Bijective (pullback.snd g t).appTop) →
      ∀ z : CoefficientOneCochain N (p ≫ f) M.U, IsCoefficientCocycle N (p ≫ f) M.U z →
        ∃ x : CoefficientOneCochain N f K.U, ∃ y : CoefficientOneCochain N g L.U,
          IsCoefficientCocycle N f K.U x ∧ IsCoefficientCocycle N g L.U y ∧
            IsCoefficientCoboundary N (p ≫ f) M.U
              (z - (cupLeft (x ⊗ₜ[R] (1 : Γ(Y, ⊤))) + cupRight ((1 : Γ(X, ⊤)) ⊗ₜ[R] y))))

#print axioms CoefficientSections
#print axioms restrictCoefficient
#print axioms multiplyCoefficient
#print axioms pullbackCoefficient
#print axioms CoefficientOneCochain
#print axioms IsCoefficientCocycle
#print axioms IsCoefficientCoboundary
#print axioms CoefficientCechProductDegreeOne

end HodgeLean.Foundations.Library.Families.StructureCechProduct
