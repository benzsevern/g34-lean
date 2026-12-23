module

public import HodgeLean.Adapters.AbelianHodgeDischarge
public import HodgeLean.RealDefs.F1569
public import HodgeLean.Adapters.AbelianHomPullbackDegrees
public import HodgeLean.Adapters.CycleClassPullbackSpan

@[expose] public section

/-! # Quadratic Weil transport data

The parameter `d > 0` specifies the field `ℚ[u]/(u²+d)`; neither its action nor its
norm quotient is replaced by the Eisenstein specialization.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open scoped CategoryTheory.MonObj
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
open HodgeLean.Foundations.Symplectic HodgeLean.Foundations.HermitianForm

namespace HodgeLean.Foundations.AbelianVariety.QuadraticWeilTransport

/-- An actual complex abelian variety with a quadratic action and a degree-two class.
Source: QS3, §2, Definition 2.1; QI, §2; `wtr_Variety`. -/
structure Variety (d : ℚ) where
  X : Over (Spec ↧ℂ)
  [grp : GrpObj X]
  [comm : IsCommMonObj X]
  [integral : IsIntegral X.left]
  [smooth : Smooth X.hom]
  [projective : IsProjective X.hom]
  W : letI := (torusCohomology_cupProductOf X).finite
    HodgeBlocks.WeilAction
      (abelianVarietyCohomologyOf (finiteBetti_abelian X) (spec_bettiDeRhamIso_abelian X)
        (hodgeDecomposition_of_abelian X) (torusCohomology_cupProductOf X)).weight1 d
  pol : HQ X 2

attribute [instance] Variety.grp Variety.comm Variety.integral Variety.smooth Variety.projective

example {d : ℚ} (P : Variety d) : HQ P.X 2 := P.pol

/-- Polarized Weil-type data in dimension `2n`, with the actual Rosati and positivity conditions.
Source: QS3, §2, Definition 2.1; van Geemen, LNM 1594, §5.2; `wtr_PolarizedWeil`. -/
structure Polarized {d : ℚ} (n : ℕ) (P : Variety d) where
  dim_eq : dim P.X.left = 2 * n
  isWeilType : letI := (torusCohomology_cupProductOf P.X).finite; P.W.IsWeilType
  nondegenerate : IsNondegenerate (polarizationVec (torusCohomology_cupProductOf P.X) P.pol)
  rosati : letI := (torusCohomology_cupProductOf P.X).finite
    IsRosatiSkew (polarizationVec (torusCohomology_cupProductOf P.X) P.pol) P.W.J
  positive : PolarizationPositive (finiteBetti_abelian P.X) (spec_bettiDeRhamIso_abelian P.X)
    (hodgeDecomposition_of_abelian P.X) (torusCohomology_cupProductOf P.X) nondegenerate

example {d : ℚ} (P : Variety d) (h : Polarized 2 P) : dim P.X.left = 4 := h.dim_eq

/-- The existing determinant class in the existing quadratic norm quotient.
Source: van Geemen, LNM 1594, §5; `weilDatumClass`. -/
def discriminant {d : ℚ} [Fact (∀ r : ℚ, r ^ 2 ≠ -d + 0 * r)]
    {n : ℕ} {P : Variety d} (h : Polarized n P) :
    ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-d) 0) :=
  weilDatumClass (finiteBetti_abelian P.X) (spec_bettiDeRhamIso_abelian P.X)
    (hodgeDecomposition_of_abelian P.X) (torusCohomology_cupProductOf P.X) P.W
    h.nondegenerate h.rosati

example {d : ℚ} [Fact (∀ r : ℚ, r ^ 2 ≠ -d + 0 * r)] {P : Variety d}
    (h : Polarized 2 P) : ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-d) 0) := discriminant h

/-- The actual rational Weil subspace, reindexed to middle degree using the dimension theorem.
Source: Weil, Abelian varieties and the Hodge ring (1977); `weilClassOf`;
`two_mul_finrank_vs_inf_h10_eq`. -/
def weilSpace {d : ℚ} (hd : 0 < d) {n : ℕ} {P : Variety d}
    (h : Polarized n P) : Submodule ℚ (HQ P.X (2 * n)) := by
  letI := (torusCohomology_cupProductOf P.X).finite
  have he := two_mul_finrank_vs_inf_h10_eq (finiteBetti_abelian P.X)
    (spec_bettiDeRhamIso_abelian P.X) (hodgeDecomposition_of_abelian P.X)
    (torusCohomology_cupProductOf P.X) hd P.W h.isWeilType
  exact (weilClassOf (finiteBetti_abelian P.X) (spec_bettiDeRhamIso_abelian P.X)
    (hodgeDecomposition_of_abelian P.X) (torusCohomology_cupProductOf P.X) P.W h.isWeilType).map
      (HQ.castEquiv P.X (he.trans h.dim_eq)).toLinearMap

example {d : ℚ} (hd : 0 < d) {n : ℕ} {P : Variety d}
    (h : Polarized n P) : Submodule ℚ (HQ P.X (2 * n)) := weilSpace hd h

/-- A specified polarized K-linear isogeny, retaining the underlying scheme map.
Source: QS3/QI, Lemma 2.2; TT, §2.5; `g32t_KIsog`. -/
structure Isogeny {d : ℚ} (P Q : Variety d) where
  hom : P.X ⟶ Q.X
  mon : IsMonHom hom
  isogeny : ccm2_IsogenyOnPoints hom
  intertwines : letI := (torusCohomology_cupProductOf P.X).finite
    letI := (torusCohomology_cupProductOf Q.X).finite
    ∀ x, homPullback hom 1 (Q.W.J x) = P.W.J (homPullback hom 1 x)
  scale : ℚ
  scale_pos : 0 < scale
  polarization : homPullback hom 2 Q.pol = scale • P.pol

example {d : ℚ} {P Q : Variety d} (f : Isogeny P Q) : 0 < f.scale := f.scale_pos

/-- A positive multiplication quasi-inverse, without a quadratic-action assumption on its map.
Source: Mumford, Abelian Varieties, §4; `qinv_Witness`, `qderiv_witness`. -/
structure QuasiInverse {d : ℚ} {P Q : Variety d} (f : Isogeny P Q) where
  hom : Q.X ⟶ P.X
  mon : IsMonHom hom
  isogeny : ccm2_IsogenyOnPoints hom
  multiplier : ℕ
  positive : 0 < multiplier
  comp : hom ≫ f.hom = 𝟙 Q.X ^ (multiplier : ℤ)

example {d : ℚ} {P Q : Variety d} {f : Isogeny P Q} (g : QuasiInverse f) :
    g.multiplier ≠ 0 := Nat.ne_of_gt g.positive

end HodgeLean.Foundations.AbelianVariety.QuadraticWeilTransport
