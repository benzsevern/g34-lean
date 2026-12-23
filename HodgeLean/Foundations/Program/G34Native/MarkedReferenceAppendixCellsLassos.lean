module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells
public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianCellLassosDefs

/-! # Explicit Appendix A cells: the lasso readout through the anchor comparison

The statements of this module have bodies. They sit above `MarkedReferenceMeridianCellLassosDefs`
(and so above `MarkedReferencePrymCoordinatesDefs`), while the explicit cells and their statements
(`MarkedReferenceAppendixCells{Defs,Proofs,}`) sit below the coordinates:

- `puncturedMove_eq_puncturedMoveAt`: the endpoint punctured move is `puncturedMoveAt`;
- `referencePuncturedMove_eq`: the anchor-dependent comparison is `referenceMove` for every anchor at
  the standard radius over the reference parameter;
- `appendix_base_classes_readout`, `appendix_cells_lasso`: with the canonical rebase
  `appendixRebase`, the explicit classes and the arcs of every `AppendixCells` read exactly
  `poweredAppendixClasses`.
-/

public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs
open HodgeLean.Foundations.WeilHermitian

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells

open MarkedFullBaseGlobalSheet (centreCover centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedReferencePrymEndpoint (anchor boundaryAnchor)

local notation "e" => markedRootPlumbingExponent
local notation "C₀" => markedPrintedCover printedCoverBase
local notation "Cref" => centreCover referenceParameter
local notation "Data" => MarkedDiagonalIntegralData
  (markedRootPlumbingChart markedRootPlumbingExponent)
  (markedRootPlumbingSelector markedRootPlumbingExponent)

/-- At the standard radius and the reference boundary anchor, the anchor slit is `referenceSlit`.
Source: `MarkedReferencePrymEndpoint.anchor` and `referenceSlit`. -/
theorem anchor_eq_referenceSlit (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter) : anchor D = referenceSlit := by
  apply Subtype.ext
  funext j
  change (D.radius : ℂ) * (boundaryAnchor D).val j =
    (markedRootPlumbingRadius : ℂ) * referenceParameter.val j
  rw [hr, href]

/-- The punctured move of `MarkedReferencePrymEndpoint` is `puncturedMoveAt`, its restatement
below the Appendix A coordinates (same body).
Source: `MarkedReferencePrymEndpoint.puncturedMove` and `puncturedMoveAt`. -/
theorem puncturedMove_eq_puncturedMoveAt (t : marked_smoothing_domain (markedRootPlumbingChart e)) :
    MarkedReferencePrymEndpoint.puncturedMove t = puncturedMoveAt t :=
  rfl

example (t : marked_smoothing_domain (markedRootPlumbingChart e)) (y : (C₀).puncturedBase) :
    MarkedReferencePrymEndpoint.puncturedMove t y = puncturedMoveAt t y :=
  congrArg (fun m ↦ m y) (puncturedMove_eq_puncturedMoveAt t)

private theorem puncturedMove_heq {t t' : marked_smoothing_domain (markedRootPlumbingChart e)}
    (h : t = t') :
    HEq (MarkedReferencePrymEndpoint.puncturedMove t) (puncturedMoveAt t') := by
  subst h
  exact heq_of_eq (puncturedMove_eq_puncturedMoveAt t)

/-- The anchor-dependent punctured comparison is `referenceMove`, for every anchor at the standard
radius over the reference parameter.
Source: `MarkedReferenceMeridianGeometry.referencePuncturedMove` and `referenceMove`. -/
theorem referencePuncturedMove_eq (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter) :
    MarkedReferenceMeridianGeometry.referencePuncturedMove D hr href = referenceMove := by
  have ha := anchor_eq_referenceSlit D hr href
  apply eq_of_heq
  unfold MarkedReferenceMeridianGeometry.referencePuncturedMove referenceMove
  refine HEq.trans ?_ ((puncturedMove_heq ha).trans ?_)
  · first
      | exact eqRec_heq _ _
      | exact cast_heq _ _
      | exact (eqRec_heq_iff_heq).2 HEq.rfl
  · first
      | exact (eqRec_heq _ _).symm
      | exact (cast_heq _ _).symm
      | exact (heq_eqRec_iff_heq).2 HEq.rfl

example (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter) :
    MarkedReferenceMeridianGeometry.referencePuncturedMove D hr href appendixBasepoint =
      centreInfinity referenceParameter := by
  rw [referencePuncturedMove_eq D hr href]
  exact referenceMove.apply_symm_apply _

private theorem conj_refl_cast {Y : Type} [TopologicalSpace Y] {c z : Y} (hz : z = c)
    (y : Path.Homotopic.Quotient z z) :
    FundamentalGroup.fromPath
      (((Path.Homotopic.Quotient.mk ((Path.refl c).cast rfl hz)).trans y).trans
        (Path.Homotopic.Quotient.mk ((Path.refl c).cast rfl hz)).symm) =
      FundamentalGroup.fromPath (y.cast hz.symm hz.symm) := by
  subst hz
  change FundamentalGroup.fromPath
      (((Path.Homotopic.Quotient.refl z).trans y).trans (Path.Homotopic.Quotient.refl z)) =
    FundamentalGroup.fromPath (y.cast rfl rfl)
  rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.cast_rfl_rfl]

private theorem map_symm_cast (q : FundamentalGroup (Cref).puncturedBase
      (centreInfinity referenceParameter)) (h : referenceMove appendixBasepoint =
      centreInfinity referenceParameter) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.cast (FundamentalGroup.toPath
      (FundamentalGroup.map (⟨referenceMove, referenceMove.continuous⟩ :
        C((C₀).puncturedBase, (Cref).puncturedBase))
        appendixBasepoint (FundamentalGroup.map (⟨referenceMove.symm, referenceMove.symm.continuous⟩ :
            C((Cref).puncturedBase, (C₀).puncturedBase))
          (centreInfinity referenceParameter) q))) h.symm h.symm) = q := by
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (X := (Cref).puncturedBase)
    (x₀ := centreInfinity referenceParameter) (x₁ := centreInfinity referenceParameter)
    (FundamentalGroup.toPath q)
  have hq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = q := by rw [hγ]
  subst hq
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.cast (Path.Homotopic.Quotient.mk
      ((γ.map referenceMove.symm.continuous).map referenceMove.continuous)) h.symm h.symm) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  exact (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk_cast
      ((γ.map referenceMove.symm.continuous).map referenceMove.continuous) h.symm h.symm)).symm.trans
    (congrArg (fun p ↦ FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      (Path.ext (funext fun t ↦ referenceMove.apply_symm_apply (γ t))))

private theorem lasso_of_eq (m : (C₀).puncturedBase ≃ₜ (Cref).puncturedBase)
    (hm : m = referenceMove)
    (q : FundamentalGroup (Cref).puncturedBase (centreInfinity referenceParameter)) :
    FundamentalGroup.fromPath (((appendixRebase m hm).trans
      ((FundamentalGroup.map ⟨m, m.continuous⟩ appendixBasepoint
        (FundamentalGroup.map (⟨referenceMove.symm, referenceMove.symm.continuous⟩ :
          C((Cref).puncturedBase, (C₀).puncturedBase))
          (centreInfinity referenceParameter) q)).asHom)).trans (appendixRebase m hm).symm) = q := by
  subst hm
  have h : referenceMove appendixBasepoint = centreInfinity referenceParameter :=
    referenceMove.apply_symm_apply _
  exact (conj_refl_cast h _).trans (map_symm_cast q h)

/-- With the canonical rebase, the explicit based classes read exactly the powered Appendix lassos
through the anchor comparison.
Source: G34 v1.5, Appendix A; `appendixBaseClasses` and `referencePuncturedMove_eq`. -/
theorem appendix_base_classes_readout (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter) (i : Fin 20) :
    let m := MarkedReferenceMeridianGeometry.referencePuncturedMove D hr href
    let rebase := appendixRebase m (referencePuncturedMove_eq D hr href)
    FundamentalGroup.fromPath ((rebase.trans
      ((FundamentalGroup.map ⟨m, m.continuous⟩ appendixBasepoint
        (appendixBaseClasses i)).asHom)).trans rebase.symm) =
      poweredAppendixClasses i :=
  lasso_of_eq _ (referencePuncturedMove_eq D hr href) (poweredAppendixClasses i)

/-- With the canonical rebase, the consecutive arcs of every explicit Appendix cell family read
exactly the powered Appendix lassos through the anchor comparison: no rebase choice remains.
Source: G34 v1.5, Appendix A; `PeripheralBaseCells.arc_class`, `appendixBaseClasses` and
`referencePuncturedMove_eq`. -/
theorem appendix_cells_lasso (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter) (A : AppendixCells) (i : Fin 20) :
    let m := MarkedReferenceMeridianGeometry.referencePuncturedMove D hr href
    let rebase := appendixRebase m (referencePuncturedMove_eq D hr href)
    let loop := (A.base.arc i).trans (A.base.arc (finRotate 20 i)).symm
    FundamentalGroup.fromPath ((rebase.trans
      ((FundamentalGroup.map ⟨m, m.continuous⟩ appendixBasepoint
        (FundamentalGroup.fromPath ⟦loop⟧)).asHom)).trans rebase.symm) =
      poweredAppendixClasses i := by
  intro m rebase loop
  exact (congrArg (fun x ↦ FundamentalGroup.fromPath ((rebase.trans
    ((FundamentalGroup.map ⟨m, m.continuous⟩ appendixBasepoint x).asHom)).trans rebase.symm))
    (A.base.arc_class i)).trans (appendix_base_classes_readout D hr href i)

example (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter) (A : AppendixCells) :
    let m := MarkedReferenceMeridianGeometry.referencePuncturedMove D hr href
    let rebase := appendixRebase m (referencePuncturedMove_eq D hr href)
    FundamentalGroup.fromPath ((rebase.trans
      ((FundamentalGroup.map ⟨m, m.continuous⟩ appendixBasepoint
        (FundamentalGroup.fromPath ⟦(A.base.arc 2).trans (A.base.arc 3).symm⟧)).asHom)).trans
          rebase.symm) =
      poweredAppendixClasses 2 :=
  appendix_cells_lasso D hr href A 2

#print axioms puncturedMove_eq_puncturedMoveAt
#print axioms referencePuncturedMove_eq
#print axioms appendix_base_classes_readout
#print axioms appendix_cells_lasso

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceAppendixCells
