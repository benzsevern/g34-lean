module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicMarkedDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34FibrePASDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorDefs

/-! # The exact graph fibre, group law, ordered level and cubic line for Joint -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.Foundations
open HodgeLean.Foundations.Library.Analytic
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj
open HodgeLean.Foundations.Library.Families.WeilAnalyticGenerator
open HodgeLean.Foundations.Program.G34Native.BoundaryPeriodTorus
open scoped ContDiff Manifold

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

open G34PaperHmwc G34PaperModuliA2W

local notation "X[" m "]" => g32t_Sixfold.X (wtr_UniversalFamily.univ boundary_g34_universalFamily m)
local notation "CSpec" => Spec (CommRingCat.of ℂ)
local notation "Cover" => ((Fin 4 ⊕ Fin 4) → ℂ)

/-- The point of the existing graph fibre represented by a lift in graph coordinates.
Source: G34 v1.5, §2.1 (subsec:moduli) and §6 (fibres over the ball, TeX line 371),
checked against source. The quotient and theta map are those of `retainedCubicMarkImage`. -/
abbrev jointGraphPoint (m : wtr_Domain 4) (v : Cover) : ComplexPoint X[m] :=
  theta m (QuotientAddGroup.mk ((filtration m).mkQ (graphQuotientLift v)))

example (m : wtr_Domain 4) : jointGraphPoint m 0 = theta m 0 := by
  have h : (filtration m).mkQ (graphQuotientLift 0) = 0 :=
    (congrArg (filtration m).mkQ graphQuotientLift.map_zero).trans (filtration m).mkQ.map_zero
  exact (congrArg (fun q ↦ theta m (QuotientAddGroup.mk q)) h).trans
    (congrArg (theta m) (QuotientAddGroup.mk_zero _))

/-- The ordered division points on the graph scheme, in the order of the retained marks.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150), checked against source for the
fixed lattice with level. -/
abbrev jointGraphLevel (m : wtr_Domain 4) (n : ℕ) :
    Fin 16 → SchemeHomOver (𝟙 CSpec) X[m].hom :=
  fun i ↦ overHomToSchemeHomOver (jointGraphPoint m (retainedCubicMarkLift n m i.succ))

example (m : wtr_Domain 4) : jointGraphLevel m 3 0 =
    overHomToSchemeHomOver (jointGraphPoint m (retainedCubicMarkLift 3 m 1)) := rfl

/-- The hyperplane pullback from the centre of the cubic chart on this graph scheme.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150), checked against source for the
polarized fibres. The pullback is the line in `MarkedFibres.cubic`. -/
abbrev jointGraphCubicLine (m : wtr_Domain 4) : X[m].left.Modules :=
  (Scheme.Modules.pullback (retainedCubicImmersion (b := m) ⟨m, (graphCubeFrameAt m).center_mem⟩)).obj
    (ProjSpace.twistingSheaf ℂ (graphCubeFrameAt m).n)

example :
    let m : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
    jointGraphCubicLine m =
      (Scheme.Modules.pullback (retainedCubicImmersion (b := m) ⟨m, (graphCubeFrameAt m).center_mem⟩)).obj
        (ProjSpace.twistingSheaf ℂ (graphCubeFrameAt m).n) := rfl

/-- The three FLT polarization inputs for the chosen cubic pullback.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150) and §6 (lem:locus, TeX lines
352–357), checked against source for the polarized fibres and projective setting. -/
structure JointGraphCubicProperties (m : wtr_Domain 4) : Prop where
  invertible : Scheme.Modules.IsInvertible (jointGraphCubicLine m)
  veryAmple : Scheme.Modules.ClosedImmersionBySections (jointGraphCubicLine m) X[m].hom
  rank : ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : ℂ →+* k),
    Scheme.Modules.geomFibreH0Finrank X[m].hom (jointGraphCubicLine m) k sk = g34N + 1

example (m : wtr_Domain 4) (h : JointGraphCubicProperties m) :
    Scheme.Modules.geomFibreH0Finrank X[m].hom (jointGraphCubicLine m) ℂ (RingHom.id ℂ) = g34N + 1 :=
  h.rank ℂ (RingHom.id ℂ)

/-- The FLT object uses the actual graph group law, the fixed level and the actual cubic line.
Source: G34 v1.5, §2.1 (subsec:moduli, TeX line 150) and §6 (fibres over the ball,
TeX line 371), checked against source. -/
abbrev jointGraphPolarisedFibre (m : wtr_Domain 4) (n : ℕ)
    (hLevel : IsLevelBasis (relativeGroupLawOfGrpObj ℂ X[m].hom) 8 n (jointGraphLevel m n))
    (hCubic : JointGraphCubicProperties m) : PolarisedAbelianScheme 8 (g34N + 1) n ℂ :=
  polarisedAbelianSchemeOfGrpObj X[m].hom (g34Fibre_topologicalKrullDim m) (g34N + 1) n
    (jointGraphLevel m n) hLevel (jointGraphCubicLine m)
    hCubic.invertible hCubic.veryAmple hCubic.rank

example (m : wtr_Domain 4) (n : ℕ)
    (hLevel : IsLevelBasis (relativeGroupLawOfGrpObj ℂ X[m].hom) 8 n (jointGraphLevel m n))
    (hCubic : JointGraphCubicProperties m) :
    (jointGraphPolarisedFibre m n hLevel hCubic).pol = jointGraphCubicLine m := rfl

/-- The original integral root action on a lift, expressed again in graph coordinates.
Source: G34 v1.5, Definition 2.1 (def:weiltype, TeX lines 139–141), checked against
source. The integral operator is the `weil_period_omega` used in `weil_period_fibre`. -/
abbrev jointGraphRootLift (m : wtr_Domain 4) (v : Cover) : Cover :=
  graphQuotientCoordinates m (b2_cplxMap weil_period_omega.toAddMonoidHom (graphQuotientLift v))

example (m : wtr_Domain 4) : jointGraphRootLift m 0 = 0 := by
  change graphQuotientCoordinates m (b2_cplxMap weil_period_omega.toAddMonoidHom (graphQuotientLift 0)) = 0
  rw [map_zero, map_zero, map_zero]

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

#print axioms HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.jointGraphPoint
#print axioms HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.jointGraphLevel
#print axioms HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.jointGraphCubicLine
#print axioms HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.JointGraphCubicProperties
#print axioms HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.jointGraphPolarisedFibre
#print axioms HodgeLean.Foundations.Program.G34Native.G34RetainedCubic.jointGraphRootLift
