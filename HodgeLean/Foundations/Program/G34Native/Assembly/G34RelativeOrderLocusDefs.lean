module

public import HodgeLean.Foundations.Library.Families.LabelledWeilOrderDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliA2WU0
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame

/-! # Natural additive labels on the auxiliary torsion -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra
open HodgeLean.Foundations.Library.Families
namespace HodgeLean.Foundations.Program.G34Native

open WeilModuli G34PaperModuliA2W

local notation "O" => QuadraticAlgebra ℤ (-3) 0
local notation "spec(" f ")" => Spec.map (CommRingCat.ofHom f)

variable {S E B : Type} [CommRing S] [CommRing E] [CommRing B]
variable [Algebra ℂ S] [Algebra ℂ E] [Algebra ℂ B]
variable {n : ℕ} {V : Scheme.{0}}

/-- An additive natural endomorphism of the torsion functor over a test scheme.
Source: G34 v1.5, §2.1 (TeX line 150); FLT at 6e837e75 (2026),
Thm. `RelativeGroupLaw.exists_grpObj_schemeKer_eq`. -/
structure TorsionEnd (X : PolarisedAbelianScheme 8 (g34N + 1) n S) (N : ℕ)
    (s : V ⟶ Spec (CommRingCat.of S)) where
  map : ∀ {T : Scheme.{0}} (t : T ⟶ V),
    X.L.torsionSubset (t ≫ s) N → X.L.torsionSubset (t ≫ s) N
  map_mul : ∀ {T : Scheme.{0}} (t : T ⟶ V) (a b c : X.L.torsionSubset (t ≫ s) N),
    c.1 = X.L.mul (t ≫ s) a.1 b.1 → (map t c).1 = X.L.mul (t ≫ s) (map t a).1 (map t b).1
  natural : ∀ {T T' : Scheme.{0}} (t : T ⟶ V) (u : T' ⟶ T)
    (a : X.L.torsionSubset (t ≫ s) N) (b : X.L.torsionSubset ((u ≫ t) ≫ s) N),
    b.1.1 = u ≫ a.1.1 → (map (u ≫ t) b).1.1 = u ≫ (map t a).1.1

/-- The affine label scheme represents additive endomorphisms of the auxiliary
torsion, with reindexing over every test scheme.
Source: G34 v1.5, §2.1 (TeX line 150); FLT at 6e837e75 (2026),
Thm. `RelativeGroupLaw.exists_grpObj_schemeKer_eq`. -/
structure TorsionLabelParameter (X : PolarisedAbelianScheme 8 (g34N + 1) n S) (N : ℕ)
    (p : S →ₐ[ℂ] E) where
  label : ∀ {V : Scheme.{0}} (s : V ⟶ Spec (CommRingCat.of S)),
    SchemeHomOver s (spec(p.toRingHom)) ≃ TorsionEnd X N s
  natural : ∀ {V V' T : Scheme.{0}} (s : V ⟶ Spec (CommRingCat.of S)) (u : V' ⟶ V)
    (e : SchemeHomOver s (spec(p.toRingHom))) (e' : SchemeHomOver (u ≫ s) (spec(p.toRingHom)))
    (t : T ⟶ V') (a : X.L.torsionSubset ((t ≫ u) ≫ s) N) (b : X.L.torsionSubset (t ≫ u ≫ s) N),
    e'.1 = u ≫ e.1 → b.1.1 = a.1.1 →
      ((label (u ≫ s) e').map t b).1.1 = ((label s e).map (t ≫ u) a).1.1

/-- Label compatibility on every affine test of a represented Weil action.
Source: G34 v1.5, Definition 2.1 and §2.1 (TeX lines 140 and 150). -/
def IsGeneratorRestriction {X : PolarisedAbelianScheme 8 (g34N + 1) n S} {N : ℕ}
    {p : S →ₐ[ℂ] E} (L : TorsionLabelParameter X N p) (ρ : E →ₐ[ℂ] B)
    (pt : ∀ (C : Type) [CommRing C] (r : S →+* C) (Y : PolarisedAbelianScheme 8 (g34N + 1) n C),
      PolarisedAbelianScheme.IsPullback r X Y → WeilStructure O star 4 Y →
        SchemeHomOver (spec(r)) (spec((ρ.comp p).toRingHom))) : Prop :=
  ∀ (C : Type) [CommRing C] (r : S →+* C) (Y : PolarisedAbelianScheme 8 (g34N + 1) n C)
    (hY : PolarisedAbelianScheme.IsPullback r X Y) (w : WeilStructure O star 4 Y),
    ∃ c : Y.A ⟶ X.A, SatisfyingUniversalFamily.IsLocalPullbackHom (spec(r)) X Y c ∧
      ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of C))
        (a : Y.L.torsionSubset t N) (b : X.L.torsionSubset (t ≫ spec(r)) N),
        b.1.1 = a.1.1 ≫ c →
          ((L.label (spec(r)) ⟨(pt C r Y hY w).1 ≫ spec(ρ.toRingHom), by
            rw [Category.assoc, ← Spec.map_comp]
            exact (pt C r Y hY w).2⟩).map t b).1.1 = a.1.1 ≫ w.act ⟨0, 1⟩ ≫ c

/-- The quotient sends each Weil action to the label of its designated generator.
Source: G34 v1.5, Definition 2.1 and §2.1 (TeX lines 140 and 150). -/
structure TorsionLabelsOn (X : PolarisedAbelianScheme 8 (g34N + 1) n S) (N : ℕ)
    {p : S →ₐ[ℂ] E} {ρ : E →ₐ[ℂ] B}
    (Z : LabelledWeilOrder.OrderLocus X 4 p ρ) where
  parameter : TorsionLabelParameter X N p
  restricts : IsGeneratorRestriction parameter ρ Z.point

#print axioms TorsionEnd
#print axioms TorsionLabelParameter
#print axioms IsGeneratorRestriction
#print axioms TorsionLabelsOn

end HodgeLean.Foundations.Program.G34Native
