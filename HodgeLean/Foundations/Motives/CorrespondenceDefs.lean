module

public import HodgeLean.Adapters.IntersectionProductChowRing
public import HodgeLean.Adapters.ChowCorrespondence
public import HodgeLean.Adapters.CupProductOf
public import HodgeLean.Adapters.GagaMapsProofs

@[expose] public section

/-! # Absolute rational correspondences

The grading is an image subgroup of the actual total Chow quotient. Operations use
representatives; their representative laws are separate foundational obligations.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Motives
set_option maxRecDepth 4000
set_option maxHeartbeats 200000

/-- The quotient map from actual rational cycles.
Source: Fulton, Intersection Theory, second edition, §1.3; `a3i_ChowTotal`. -/
def cycleQuotient (X : Scheme) [IsLocallyNoetherian X] :
    AlgebraicCycle X ℚ →+ a3i_ChowTotal X := QuotientAddGroup.mk' _

example (X : Scheme) [IsLocallyNoetherian X] (c : AlgebraicCycle X ℚ) :
    cycleQuotient X (-c) = -cycleQuotient X c := map_neg _ _

/-- The integer codimension piece; a negative codimension gives the zero subgroup.
Source: Fulton, Intersection Theory, second edition, §§1.3, 8.3. -/
def chowPiece (X : Scheme) [IsLocallyNoetherian X] (p : ℤ) :
    AddSubgroup (a3i_ChowTotal X) :=
  if (0 : ℤ) ≤ p then (a3i_codimCycles X ℚ p.toNat).map (cycleQuotient X) else ⊥

example (X : Scheme) [IsLocallyNoetherian X] : chowPiece X (-1 : ℤ) = ⊥ := by
  simp only [chowPiece, show ¬ (0 : ℤ) ≤ -1 by omega, ↓reduceIte]

/-- Degree `r` correspondences have codimension `dim X + r` on `X × Y`.
The dimension is an explicit index; theorem premises identify it with scheme dimension.
Source: Fulton, Intersection Theory, second edition, §16.1; Scholl, Classical motives, §1. -/
abbrev Correspondence (X Y : Over (Spec ↧ℂ))
    [IsLocallyNoetherian (gagam_product X Y).left] (dimX : ℕ) (r : ℤ) :=
  chowPiece (gagam_product X Y).left ((dimX : ℤ) + r)

example (X Y : Over (Spec ↧ℂ)) [IsLocallyNoetherian (gagam_product X Y).left]
    (n : ℕ) (r : ℤ) : AddCommGroup (Correspondence X Y n r) := inferInstance

/-- Flat pullback on representatives in the total Chow quotient.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
def flat (X Y : Over (Spec ↧ℂ)) [IsLocallyNoetherian X.left]
    [IsLocallyNoetherian Y.left] (f : X ⟶ Y) (a : a3i_ChowTotal Y.left) :
    a3i_ChowTotal X.left :=
  cycleQuotient X.left (ccm3_flatPullback f.left a.out)

example (X Y : Over (Spec ↧ℂ)) [IsLocallyNoetherian X.left]
    [IsLocallyNoetherian Y.left] (f : X ⟶ Y) (a : a3i_ChowTotal Y.left) :
    flat X Y f a = cycleQuotient X.left (ccm3_flatPullback f.left a.out) := rfl

/-- Proper pushforward on representatives in the total Chow quotient.
Source: Fulton, Intersection Theory, second edition, §1.4. -/
def push (X Y : Over (Spec ↧ℂ)) [IsLocallyNoetherian X.left]
    [IsLocallyNoetherian Y.left] (f : X ⟶ Y) [QuasiCompact f.left]
    (a : a3i_ChowTotal X.left) : a3i_ChowTotal Y.left :=
  cycleQuotient Y.left (a1p_pushforward f.left a.out)

example (X Y : Over (Spec ↧ℂ)) [IsLocallyNoetherian X.left]
    [IsLocallyNoetherian Y.left] (f : X ⟶ Y) [QuasiCompact f.left]
    (a : a3i_ChowTotal X.left) :
    push X Y f a = cycleQuotient Y.left (a1p_pushforward f.left a.out) := rfl

/-- Chow action `p₂*(p₁* a · Γ)`, using the moving-representative product.
Source: Fulton, Intersection Theory, second edition, §16.1. -/
def chowAction (X Y : Over (Spec ↧ℂ)) [IsLocallyNoetherian X.left]
    [IsLocallyNoetherian Y.left] [IsLocallyNoetherian (gagam_product X Y).left]
    [QuasiCompact (CartesianMonoidalCategory.snd X Y).left]
    (Γ : a3i_ChowTotal (gagam_product X Y).left) (a : a3i_ChowTotal X.left) :
    a3i_ChowTotal Y.left :=
  @push (gagam_product X Y) Y _ _ (CartesianMonoidalCategory.snd X Y)
    ‹QuasiCompact (CartesianMonoidalCategory.snd X Y).left›
    (a3i_chowMul _ (flat (gagam_product X Y) X (CartesianMonoidalCategory.fst X Y) a) Γ)

example (X Y : Over (Spec ↧ℂ)) [IsLocallyNoetherian X.left]
    [IsLocallyNoetherian Y.left] [IsLocallyNoetherian (gagam_product X Y).left]
    [QuasiCompact (CartesianMonoidalCategory.snd X Y).left]
    (Γ : a3i_ChowTotal (gagam_product X Y).left) (a : a3i_ChowTotal X.left) :
    a3i_ChowTotal Y.left := chowAction X Y Γ a

/-- Composition `p₁₃*(p₁₂* Γ · p₂₃* Δ)` through the actual triple product.
Source: Fulton, Intersection Theory, second edition, §16.1; de Cataldo–Migliorini, §2.3. -/
def compose (X Y Z : Over (Spec ↧ℂ))
    [IsLocallyNoetherian (gagam_product X Y).left]
    [IsLocallyNoetherian (gagam_product Y Z).left]
    [IsLocallyNoetherian (gagam_product X Z).left]
    [IsLocallyNoetherian (gagam_product (gagam_product X Y) Z).left]
    [QuasiCompact (a2_p13 X Y Z).left]
    (Γ : a3i_ChowTotal (gagam_product X Y).left)
    (Δ : a3i_ChowTotal (gagam_product Y Z).left) :
    a3i_ChowTotal (gagam_product X Z).left :=
  push (gagam_product (gagam_product X Y) Z) (gagam_product X Z) (a2_p13 X Y Z) (a3i_chowMul _
    (flat (gagam_product (gagam_product X Y) Z) (gagam_product X Y)
      (CartesianMonoidalCategory.fst (gagam_product X Y) Z) Γ)
    (flat (gagam_product (gagam_product X Y) Z) (gagam_product Y Z) (a2_p23 X Y Z) Δ))

example (X Y Z : Over (Spec ↧ℂ)) :
    a2_p23 X Y Z ≫ CartesianMonoidalCategory.snd Y Z =
      CartesianMonoidalCategory.snd (gagam_product X Y) Z :=
  CartesianMonoidalCategory.lift_snd _ _

/-- The diagonal as a class in the actual total Chow quotient.
Source: Fulton, Intersection Theory, second edition, §16.1. -/
def diagonal (X : Over (Spec ↧ℂ)) [IrreducibleSpace X.left]
    [IsLocallyNoetherian (gagam_product X X).left] :
    a3i_ChowTotal (gagam_product X X).left := cycleQuotient _ (a2_graphCorr (𝟙 X))

example (X : Over (Spec ↧ℂ)) [IrreducibleSpace X.left] :
    a2_graphCorr (𝟙 X) ((a2_graph (𝟙 X)).left (genericPoint X.left)) = (1 : ℚ) := by
  classical
  simp [a2_graphCorr]

/-- Realization of a representative, with descent reserved for a foundational statement.
Source: Fulton, Intersection Theory, second edition, §19.1; `ccm3_cycleClass`. -/
def realize (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (p : ℕ) (a : a3i_ChowTotal X.left) : HQ X (2 * p) :=
  ccm3_cycleClass X p a.out

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (p : ℕ) (a : a3i_ChowTotal X.left) : HQ X (2 * p) :=
  realize X p a

/-- Top-degree trace selected by normalization on actual point classes.
Existence and uniqueness at the dimension index are foundational obligations.
Source: Fulton, Intersection Theory, second edition, §19.1; Hatcher, Algebraic Topology, §3.3. -/
def trace (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (n : ℕ) : HQ X (2 * n) →ₗ[ℚ] ℚ :=
  Classical.epsilon fun t : HQ X (2 * n) →ₗ[ℚ] ℚ =>
    ∀ (x : X.left) (hx : Order.coheight x = n), t (cycleComponentSheafClass X x hx) = (1 : ℚ)

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (n : ℕ) (a : HQ X (2 * n)) :
    trace X n ((2 : ℚ) • a) = (2 : ℚ) * trace X n a := map_smul _ _ _

/-- The rational cup-trace pairing in complementary even degrees.
Source: Fulton, Intersection Theory, second edition, §19.1; Hatcher, Algebraic Topology, §3.3. -/
def pairing (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (n p q : ℕ) (h : p + q = n)
    (a : HQ X (2 * p)) (b : HQ X (2 * q)) : ℚ :=
  trace X n ((cupProductOf X).cup (by omega) a b)

example (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (n p q : ℕ) (h : p + q = n)
    (a : HQ X (2 * p)) (b : HQ X (2 * q)) :
    pairing X n p q h a b = trace X n ((cupProductOf X).cup (by omega) a b) := rfl

/-- Integration is selected by the adjoint cup-pairing equation, with the dimension shift explicit.
Source: Fulton, Intersection Theory, second edition, §19.1; Scholl, Classical motives, §1. -/
def gysin {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (nX nY p q : ℕ) (hq : q ≤ nY) (hd : p + nY = q + nX)
    (a : HQ X (2 * p)) : HQ Y (2 * q) :=
  Classical.epsilon fun b : HQ Y (2 * q) =>
    ∀ c : HQ Y (2 * (nY - q)),
      pairing Y nY q (nY - q) (by omega) b c =
        pairing X nX p (nY - q) (by omega) a (homPullback f (2 * (nY - q)) c)

example {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (nX nY p q : ℕ) (hq : q ≤ nY) (hd : p + nY = q + nX)
    (a : HQ X (2 * p)) : HQ Y (2 * q) := gysin f nX nY p q hq hd a

/-- Cohomological correspondence action, literally pullback, cup and integration.
Here `c = dim X + r` and `p + c = q + dim X`, so the output is `H^(2q)(Y)(q)`
for an input in `H^(2p)(X)(p)` and a degree `r = q-p` correspondence.
Source: Fulton, Intersection Theory, second edition, §16.1 and §19.1. -/
def cohomAction (X Y : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q c : ℕ) (hq : q ≤ nY) (hd : p + c = q + nX)
    (Γ : a3i_ChowTotal (gagam_product X Y).left) (a : HQ X (2 * p)) : HQ Y (2 * q) :=
  gysin (X := gagam_product X Y) (Y := Y) (CartesianMonoidalCategory.snd X Y) (nX + nY) nY (p + c) q hq (by omega)
    ((cupProductOf (gagam_product X Y)).cup (by omega)
      (homPullback (X := X) (Y := gagam_product X Y) (CartesianMonoidalCategory.fst X Y) (2 * p) a)
      (realize (gagam_product X Y) c Γ))

example (X Y : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q c : ℕ) (hq : q ≤ nY) (hd : p + c = q + nX)
    (Γ : a3i_ChowTotal (gagam_product X Y).left) (a : HQ X (2 * p)) : HQ Y (2 * q) :=
  cohomAction X Y nX nY p q c hq hd Γ a

/-- An actual even cohomology class with an explicit integer Tate index.
This records the index; it does not introduce a new Hodge structure.
Source: Scholl, Classical motives, §1, Tate twists and cohomological realization. -/
structure TateEven (X : Over (Spec ↧ℂ)) (p : ℕ) (t : ℤ) where
  /-- Underlying rational class in cohomological degree `2*p`.
  Source: Scholl, Classical motives, §1. -/
  val : HQ X (2 * p)

example (X : Over (Spec ↧ℂ)) (p : ℕ) (t : ℤ) (a : HQ X (2 * p)) :
    (TateEven.mk a : TateEven X p t).val = a := rfl

/-- The correspondence action carries Tate index `t` to `t+r`, where `q=p+r`.
Source: Fulton, Intersection Theory, second edition, §16.1; Scholl, Classical motives, §1. -/
def twistedAction (X Y : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q c : ℕ) (hq : q ≤ nY) (hd : p + c = q + nX)
    (r t : ℤ) (_hr : (q : ℤ) = (p : ℤ) + r)
    (Γ : a3i_ChowTotal (gagam_product X Y).left) (a : TateEven X p t) :
    TateEven Y q (t + r) := ⟨cohomAction X Y nX nY p q c hq hd Γ a.val⟩

example (X Y : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q c : ℕ) (hq : q ≤ nY) (hd : p + c = q + nX)
    (r t : ℤ) (hr : (q : ℤ) = (p : ℤ) + r)
    (Γ : a3i_ChowTotal (gagam_product X Y).left) (a : TateEven X p t) :
    (twistedAction X Y nX nY p q c hq hd r t hr Γ a).val =
      cohomAction X Y nX nY p q c hq hd Γ a.val := rfl

end HodgeLean.Foundations.Motives
