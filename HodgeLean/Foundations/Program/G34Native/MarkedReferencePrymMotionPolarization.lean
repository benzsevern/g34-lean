module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMotion
public import HodgeLean.Foundations.Program.G34Native.FactorCurvePairingRows
public import HodgeLean.Foundations.Program.G34Native.FactorCurveRowsSpan

/-! # Functoriality of the factor polarization under a compact lift

Implication from preservation of the curve intersection form by the period marking of an equivariant
compact lift to preservation of the factor polarization by its character pullback
`MarkedReferencePrymMotion.transport`. This is the algebraic half of FM-5a; the geometric half (the
actual endpoint lift has degree `+1`) is `MarkedReferencePrymEndpoint.endpointLift_intersection`. -/

@[expose] public section

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMotion

local notation "Geo" => markedPrintedGeometricPrymFamily
local notation "F" => markedPrintedGeometricPrymFamily.toPrymFamily
set_option quotPrecheck false in
local notation "E[" a "]" =>
  polarizationForm (torusCohomology_cupProductOf (g32t_Sixfold.X (g34h_PrymFamily.fiber F a)))
    (g34h_PrymFamily.nondegenerate F a)

set_option maxHeartbeats 400000 in
/-- The character pullback sends the intersection row of a target period to the intersection
row of its preimage, once the period marking preserves the intersection forms.
Source: `transport_apply` and `CurveFactorData.pairingColumn_period`; Birkenhake–Lange,
Complex Abelian Varieties, 2nd ed. (2004), §§4.1–4.2, 12.1. -/
theorem transport_pairingColumn {a b : PrintedCoverIndex}
    (E : ((Geo).cover a).C ≃ₜ ((Geo).cover b).C)
    (hE : ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x)
    (hint : ∀ x y : b3_periodLattice ℂ ((Geo).cover a).C,
      ((Geo).factor b).intersection (retainedCoverPeriodMark E x) (retainedCoverPeriodMark E y) =
        ((Geo).factor a).intersection x y)
    (y : ((Geo).factor b).lattice ((Geo).cover b)) :
    transport E hE (((Geo).factor b).pairingColumn ((Geo).cover b) y) =
      ((Geo).factor a).pairingColumn ((Geo).cover a) ((factorMark E hE).symm y) := by
  let m := factorMark E hE
  apply (((Geo).factor a).h1 ((Geo).cover a)).injective
  apply AddMonoidHom.ext
  intro l
  have hy : (m (m.symm y)).val = y.val := congrArg Subtype.val (m.apply_symm_apply y)
  calc
    _ = ((Geo).factor b).h1 ((Geo).cover b)
          (((Geo).factor b).pairingColumn ((Geo).cover b) y) (m l) :=
      transport_apply E hE _ l
    _ = (((Geo).factor b).intersection y.val (m l).val : ℚ) :=
      ((Geo).factor b).pairingColumn_period ((Geo).cover b) y (m l)
    _ = (((Geo).factor b).intersection (m (m.symm y)).val (m l).val : ℚ) :=
      congrArg (fun z ↦ (((Geo).factor b).intersection z (m l).val : ℚ)) hy.symm
    _ = (((Geo).factor a).intersection (m.symm y).val l.val : ℚ) :=
      congrArg (fun n : ℤ ↦ (n : ℚ)) (hint (m.symm y).val l.val)
    _ = _ := (((Geo).factor a).pairingColumn_period ((Geo).cover a) (m.symm y) l).symm

set_option maxHeartbeats 400000 in
/-- Generic form: a rational pullback of factor characters that is dual to an isometric marking of
the saturated period lattices preserves the factor polarizations.
Source: `CurveFactorData.pairingColumn_period`, `CurveFactorData.pairingColumn_polarization` and
`CurveFactorData.pairingColumns_span`; Birkenhake–Lange, Complex Abelian Varieties, 2nd ed.
(2004), §§4.1–4.2, 5.3, 12.1. -/
theorem pullback_polarization_of_intersection {G : Type} [Group G] [Fintype G] {r : ℕ}
    {CA CB : GaloisCurveCover G r} (A : CurveFactorData CA) (B : CurveFactorData CB)
    (m : A.lattice CA ≃+ B.lattice CB)
    (T : HQ (B.fiber CB).X 1 ≃ₗ[ℚ] HQ (A.fiber CA).X 1)
    (hT : ∀ x l, A.h1 CA (T x) l = B.h1 CB x (m l))
    (hint : ∀ l l' : A.lattice CA, B.intersection (m l).val (m l').val = A.intersection l.val l'.val)
    (u v : HQ (B.fiber CB).X 1) :
    polarizationForm (η := (B.fiber CB).pol) (torusCohomology_cupProductOf (B.fiber CB).X)
        (B.nondegenerate CB) u v =
      polarizationForm (η := (A.fiber CA).pol) (torusCohomology_cupProductOf (A.fiber CA).X)
        (A.nondegenerate CA) (T u) (T v) := by
  let EA := polarizationForm (η := (A.fiber CA).pol) (torusCohomology_cupProductOf (A.fiber CA).X)
    (A.nondegenerate CA)
  let EB := polarizationForm (η := (B.fiber CB).pol) (torusCohomology_cupProductOf (B.fiber CB).X)
    (B.nondegenerate CB)
  let R : LinearMap.BilinForm ℚ (HQ (B.fiber CB).X 1) := EA.compl₁₂ T.toLinearMap T.toLinearMap
  have hcol (y : B.lattice CB) : T (B.pairingColumn CB y) = A.pairingColumn CA (m.symm y) := by
    apply (A.h1 CA).injective
    apply AddMonoidHom.ext
    intro l
    have hy : (m (m.symm y)).val = y.val := congrArg Subtype.val (m.apply_symm_apply y)
    calc
      _ = B.h1 CB (B.pairingColumn CB y) (m l) := hT _ l
      _ = (B.intersection y.val (m l).val : ℚ) := B.pairingColumn_period CB y (m l)
      _ = (B.intersection (m (m.symm y)).val (m l).val : ℚ) :=
        congrArg (fun z ↦ (B.intersection z (m l).val : ℚ)) hy.symm
      _ = (A.intersection (m.symm y).val l.val : ℚ) :=
        congrArg (fun n : ℤ ↦ (n : ℚ)) (hint (m.symm y) l)
      _ = _ := (A.pairingColumn_period CA (m.symm y) l).symm
  have hcols (x y : B.lattice CB) :
      EB (B.pairingColumns CB x) (B.pairingColumns CB y) =
        R (B.pairingColumns CB x) (B.pairingColumns CB y) := by
    have hx : (m (m.symm x)).val = x.val := congrArg Subtype.val (m.apply_symm_apply x)
    have hy : (m (m.symm y)).val = y.val := congrArg Subtype.val (m.apply_symm_apply y)
    have hxy : B.intersection x.val y.val = A.intersection (m.symm x).val (m.symm y).val :=
      (congrArg₂ (fun p q ↦ B.intersection p q) hx hy).symm.trans (hint (m.symm x) (m.symm y))
    calc
      EB (B.pairingColumns CB x) (B.pairingColumns CB y) = (B.intersection x.val y.val : ℚ) :=
        B.pairingColumn_polarization CB x y
      _ = (A.intersection (m.symm x).val (m.symm y).val : ℚ) :=
        congrArg (fun n : ℤ ↦ (n : ℚ)) hxy
      _ = EA (A.pairingColumn CA (m.symm x)) (A.pairingColumn CA (m.symm y)) :=
        (A.pairingColumn_polarization CA (m.symm x) (m.symm y)).symm
      _ = EA (T (B.pairingColumn CB x)) (T (B.pairingColumn CB y)) :=
        (congrArg₂ (fun p q ↦ EA p q) (hcol x) (hcol y)).symm
  have hspan := B.pairingColumns_span CB
  have hrow (x : B.lattice CB) : EB (B.pairingColumns CB x) = R (B.pairingColumns CB x) :=
    LinearMap.ext_on_range hspan (fun y ↦ hcols x y)
  have hform : EB = R := LinearMap.ext_on_range hspan hrow
  exact LinearMap.congr_fun₂ hform u v

set_option maxHeartbeats 400000 in
/-- Character pullback along an equivariant compact lift whose period marking preserves the
curve intersection forms preserves the factor polarizations.
Source: `pullback_polarization_of_intersection` and `transport_apply`; Birkenhake–Lange, Complex
Abelian Varieties, 2nd ed. (2004), §§4.1–4.2, 5.3, 12.1. -/
theorem transport_polarization_of_intersection {a b : PrintedCoverIndex}
    (E : ((Geo).cover a).C ≃ₜ ((Geo).cover b).C)
    (hE : ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x)
    (hint : ∀ x y : b3_periodLattice ℂ ((Geo).cover a).C,
      ((Geo).factor b).intersection (retainedCoverPeriodMark E x) (retainedCoverPeriodMark E y) =
        ((Geo).factor a).intersection x y)
    (u v : HQ (g34h_PrymFamily.fiber F b).X 1) :
    E[b] u v = E[a] (transport E hE u) (transport E hE v) :=
  pullback_polarization_of_intersection ((Geo).factor a) ((Geo).factor b) (factorMark E hE)
    (transport E hE) (transport_apply E hE) (fun l l' ↦ hint l.val l'.val) u v

example {a b : PrintedCoverIndex}
    (E : ((Geo).cover a).C ≃ₜ ((Geo).cover b).C)
    (hE : ∀ (g : PrintedReflectionGroup) x, E (g • x) = g • E x)
    (hint : ∀ x y : b3_periodLattice ℂ ((Geo).cover a).C,
      ((Geo).factor b).intersection (retainedCoverPeriodMark E x) (retainedCoverPeriodMark E y) =
        ((Geo).factor a).intersection x y)
    (u : HQ (g34h_PrymFamily.fiber F b).X 1) :
    E[b] u u = E[a] (transport E hE u) (transport E hE u) :=
  transport_polarization_of_intersection E hE hint u u

#print axioms pullback_polarization_of_intersection
#print axioms transport_polarization_of_intersection

end HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMotion
