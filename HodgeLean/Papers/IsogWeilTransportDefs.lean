module

public import HodgeLean.Papers.WeilTransferDefs

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped CategoryTheory.MonObj
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations

namespace HodgeLean.Papers.IsogWeilTransportDefs

/-- The Weil codimension determined by the action on the holomorphic piece.
Source: G32 v0.16, §2, Definition 2.1; van Geemen, LNM 1594 (1994), §5.2. -/
def weilCodim (P : g32t_Sixfold) : ℕ :=
  let T := torusCohomology_cupProductOf P.X
  letI := T.finite
  Module.finrank ℂ ↥(P.W.Vs ⊓
    (abelianVarietyCohomologyOf (finiteBetti_abelian P.X)
      (spec_bettiDeRhamIso_abelian P.X) (hodgeDecomposition_of_abelian P.X) T).weight1.H (1, 0))

/-- The Weil subspace in the cohomological degree attached to the action.
Source: G32 v0.16, §2, Lemma 2.2; van Geemen, LNM 1594 (1994), §5.2. -/
def weilPlane (P : g32t_Sixfold)
    (hW : letI := (torusCohomology_cupProductOf P.X).finite; P.W.IsWeilType) :
    Submodule ℚ (HQ P.X (2 * weilCodim P)) :=
  weilClassOf (finiteBetti_abelian P.X) (spec_bettiDeRhamIso_abelian P.X)
    (hodgeDecomposition_of_abelian P.X) (torusCohomology_cupProductOf P.X) P.W hW

example (P : g32t_Sixfold) (hP : wtr_PolarizedWeil 3 P) : weilCodim P = 3 := by
  have h := two_mul_finrank_vs_inf_h10_eq (finiteBetti_abelian P.X)
    (spec_bettiDeRhamIso_abelian P.X) (hodgeDecomposition_of_abelian P.X)
    (torusCohomology_cupProductOf P.X) (by norm_num : (0 : ℚ) < 3) P.W hP.isWeilType
  change 2 * weilCodim P = _ at h
  rw [hP.dim_eq] at h
  omega

end HodgeLean.Papers.IsogWeilTransportDefs
