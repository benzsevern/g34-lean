module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningCoherenceProofs

/-! # Finiteness inputs for the fibrewise comparison of high-twist sections

Two inputs of the body of `projectiveFlattening_compareOfFibreIsos` (unit U1f of the H-hilb
split):

* `pullback_isFiniteType_of_isQuasicoherent`: the pullback of a quasicoherent module of finite
  type along any morphism of schemes is of finite type;
* `projectiveFlatteningSections_coherent`: over a locally Noetherian base, the high-twist
  section sheaf `projectiveFlatteningSections n J d` (a direct image along a projective
  morphism) is quasicoherent of finite type.

Scope: these are the finiteness statements only; the fibre criterion itself is
`AlgebraicGeometry.Scheme.Modules.isIso_of_geometricFibres_of_locallyFree`. Nothing here is
specific to G34.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- The pullback of a quasicoherent module of finite type along any morphism of schemes is of finite
type: a local surjection from a finite free module pulls back to one. Source: Stacks Project (2026),
Chapter 17 (Sheaves of Modules), section on finite type modules, the lemma that pullback preserves
finite type, citation not checked against the text; EGA 0_I (1971), §5.2.4, citation not checked
against the text. -/
theorem pullback_isFiniteType_of_isQuasicoherent {X Y : Scheme.{0}} (f : X ⟶ Y)
    (M : Y.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ((Scheme.Modules.pullback f).obj M).IsFiniteType :=
  ProjectiveFlatteningCoherenceProofs.pullback_isFiniteType_of_isQuasicoherent_aux f M

/-- The pullback along the identity of a quasicoherent module of finite type is of finite
type. -/
example {Y : Scheme.{0}} (M : Y.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ((Scheme.Modules.pullback (𝟙 Y)).obj M).IsFiniteType :=
  pullback_isFiniteType_of_isQuasicoherent (𝟙 Y) M

#print axioms pullback_isFiniteType_of_isQuasicoherent

/-- Over a locally Noetherian base `S`, the sections sheaf of the `d`-th twist on the closed
subscheme `J` of projective space over `S` is quasicoherent of finite type (direct image of a
coherent module along a projective morphism). Source: Hartshorne, Algebraic Geometry, GTM 52 (1977),
Ch. III Theorem 8.8(b), citation not checked against the text; EGA III_1, Théorème 3.2.1, citation
not checked against the text; Nitsure, Construction of Hilbert and Quot Schemes,
arXiv:math/0504590v1 (2005), §4 Theorem 4.3. -/
theorem projectiveFlatteningSections_coherent (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (d : ℕ) :
    (projectiveFlatteningSections n J d).IsQuasicoherent ∧
      (projectiveFlatteningSections n J d).IsFiniteType :=
  ProjectiveFlatteningCoherenceProofs.projectiveFlatteningSections_coherent_aux n J d

/-- The finite type half of `projectiveFlatteningSections_coherent`. -/
example (n : ℕ) {S : Over (Spec ↧ℂ)} [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (d : ℕ) :
    (projectiveFlatteningSections n J d).IsFiniteType :=
  (projectiveFlatteningSections_coherent n J d).2

#print axioms projectiveFlatteningSections_coherent

end HodgeLean.Foundations.Library.Hilbert
