module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs

/-! Relative derivation cochains and local comparison maps for a morphism of deformations. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformMorphism

open AbelianDeformGluing

-- Products of opens carry the pointwise order used to form tuple intersections.
attribute [local instance 1100] Preorder.smallCategory

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom
local notation "inter" => Stacks.CategoryTheory.CechComplex.inter
local notation "interπ" => Stacks.CategoryTheory.CechComplex.interπ
local notation "interLift" => Stacks.CategoryTheory.CechComplex.interLift
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

variable {S : Type u} [CommRing S]
variable {X Y : Scheme.{u}}
variable {p : X ⟶ Spec (CommRingCat.of S)} {q : Y ⟶ Spec (CommRingCat.of S)}
variable (m : X ⟶ Y) (hm : m ≫ q = p)
variable (I : Type u) [AddCommGroup I] [Module S I]

/-- Pullback of sections as a map of base algebras.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def pullSections {W : X.Opens} {V : Y.Opens} (h : W ≤ m ⁻¹ᵁ V) :
    letI := sectionAlg q V
    letI := sectionAlg p W
    Γ(Y, V) →ₐ[S] Γ(X, W) :=
  letI := sectionAlg q V
  letI := sectionAlg p W
  { (m.appLE V W h).hom with
    commutes' := fun a => by
      have hcomp : q.appLE ⊤ V le_top ≫ m.appLE V W h = p.appLE ⊤ W le_top :=
        (Scheme.Hom.appLE_comp_appLE m q ⊤ V W le_top h).trans (by subst p; rfl)
      exact congrArg (fun b : Γ(Spec (CommRingCat.of S), ⊤) ⟶ Γ(X, W) =>
        b.hom ((Scheme.ΓSpecIso (.of S)).inv.hom a)) hcomp }

/-- An affine pair of opens on which to evaluate a derivation along the morphism.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure AffinePair (U : X.Opens × Y.Opens) where
  source : X.Opens
  target : Y.Opens
  le_source : source ≤ U.1
  le_target : target ≤ U.2
  affine_source : IsAffineOpen source
  affine_target : IsAffineOpen target
  le_preimage : source ≤ m ⁻¹ᵁ target

/-- The Leibniz equation over the reduced map, with values in the square-zero
coefficient on its source.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def derivationsAlongAt {W : X.Opens} {V : Y.Opens} (h : W ≤ m ⁻¹ᵁ V) :
    letI := sectionAlg p W
    letI := sectionAlg q V
    Submodule S (Γ(Y, V) →ₗ[S] (Γ(X, W) ⊗[S] I)) :=
  letI := sectionAlg p W
  letI := sectionAlg q V
  { carrier := {D | ∀ a b, D (a * b) =
      (m.appLE V W h).hom a • D b + (m.appLE V W h).hom b • D a}
    zero_mem' := by intros; simp
    add_mem' := fun {D E} hD hE a b => by
      let pull := (m.appLE V W h).hom
      change D (a * b) + E (a * b) = pull a • (D b + E b) + pull b • (D a + E a)
      rw [hD a b, hE a b, smul_add, smul_add, add_add_add_comm]
    smul_mem' := fun s {D} hD a b => by
      change s • D (a * b) = _
      simp only [LinearMap.smul_apply, hD a b, smul_add]
      rw [smul_comm s, smul_comm s] }

/-- Compatible derivations along the morphism on all affine subpairs.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def derivationsAlongOn (U : X.Opens × Y.Opens) :
    Submodule S (∀ P : AffinePair m U, derivationsAlongAt (p := p) (q := q) m I P.le_preimage) where
  carrier := {D | ∀ (P Q : AffinePair m U) (s : P.source ≤ Q.source) (t : P.target ≤ Q.target)
    (a : Γ(Y, Q.target)),
    restrictIdealCoefficient p I s ((D Q).val a) = (D P).val (sectionRes q t a)}
  zero_mem' := by intros; simp
  add_mem' := fun hD hE P Q s t a => by
    change restrictIdealCoefficient p I s (_ + _) = _ + _
    rw [map_add, hD P Q s t a, hE P Q s t a]
  smul_mem' := fun r _ hD P Q s t a => by
    change restrictIdealCoefficient p I s (r • _) = r • _
    rw [map_smul, hD P Q s t a]

/-- Restrict derivations along a morphism in source and target opens.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def restrictDerivationsAlong {U V : X.Opens × Y.Opens} (e : V ≤ U) :
    derivationsAlongOn (p := p) (q := q) m I U →ₗ[S]
      derivationsAlongOn (p := p) (q := q) m I V where
  toFun D := ⟨fun P => D.val
      { P with le_source := P.le_source.trans e.1, le_target := P.le_target.trans e.2 },
    fun P Q s t a => D.property
      { P with le_source := P.le_source.trans e.1, le_target := P.le_target.trans e.2 }
      { Q with le_source := Q.le_source.trans e.1, le_target := Q.le_target.trans e.2 } s t a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficient presheaf on pairs of source and target opens.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def derivationsAlongPresheaf : (X.Opens × Y.Opens)ᵒᵖ ⥤ ModuleCat.{u} S where
  obj U := ModuleCat.of S (derivationsAlongOn (p := p) (q := q) m I U.unop)
  map {U V} e :=
    let inc := @Quiver.Hom.unop _ (Preorder.smallCategory (X.Opens × Y.Opens)).toQuiver U V e
    ModuleCat.ofHom (restrictDerivationsAlong m I (leOfHom inc))
  map_id _ := rfl
  map_comp _ _ := rfl

variable {K : X.OrderedAffineCover} {J : Y.OrderedAffineCover}

/-- A common source refinement with the choice of source chart and target chart
above each member of the cover.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure MorphismCover (K : X.OrderedAffineCover) (J : Y.OrderedAffineCover) where
  cover : X.OrderedAffineCover
  source : Refinement cover K
  target : cover.ι → J.ι
  le_preimage : ∀ i, cover.U i ≤ m ⁻¹ᵁ J.U (target i)

variable (F : MorphismCover m K J)

variable {m} in
/-- Paired opens used by the comparison complex. The source component uses the
refinement open and the target component uses its chosen target chart.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
abbrev MorphismCover.opens (i : F.cover.ι) : X.Opens × Y.Opens :=
  (F.cover.U i, J.U (F.target i))

/-- The Čech complex for relative derivations along the morphism.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
abbrev morphismCech :=
  (cechComplexFunctor F.opens).obj (derivationsAlongPresheaf (p := p) (q := q) m I)

variable {m} in
/-- The source intersection sits in the intersection of the refined source charts.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def MorphismCover.refinedTupleLE {n : ℕ} (s : Fin n → F.cover.ι) :
    (inter F.opens s).1 ≤ inter F.cover.U s :=
  leOfHom (interLift F.cover.U fun i => homOfLE (leOfHom (interπ F.opens s i)).1)

variable {m} in
/-- The target intersection sits in the intersection of the selected target charts.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def MorphismCover.targetTupleLE {n : ℕ} (s : Fin n → F.cover.ι) :
    (inter F.opens s).2 ≤ inter J.U (F.target ∘ s) :=
  leOfHom (interLift J.U fun i => homOfLE (leOfHom (interπ F.opens s i)).2)

/-- The two coefficient maps into the comparison complex, retaining their
component formulas. The source map precomposes with the reduced section map.
The target map applies the reduced section map to the ring factor of the tensor.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure ComparisonMaps where
  source : derivationCech p I K ⟶ morphismCech (p := p) (q := q) m I F
  target : derivationCech q I J ⟶ morphismCech (p := p) (q := q) m I F
  source_apply : ∀ (n : ℕ) (s : Fin (n + 1) → F.cover.ι)
      (P : AffinePair m (inter F.opens s)) (z : (derivationCech p I K).X n)
      (a : Γ(Y, P.target)),
    let C := derivationsAlongPresheaf (p := p) (q := q) m I
    let D := (cechπ F.cover.U (derivationPresheaf p I) n s).hom
      ((Refinement.mapCochains p I F.source n).hom z)
    (((cechπ F.opens C n s).hom ((source.f n).hom z)).val P).val a =
      D.val ⟨P.source, P.le_source.trans (F.refinedTupleLE s), P.affine_source⟩
        ((m.appLE P.target P.source P.le_preimage).hom a)
  target_apply : ∀ (n : ℕ) (s : Fin (n + 1) → F.cover.ι)
      (P : AffinePair m (inter F.opens s)) (z : (derivationCech q I J).X n)
      (a : Γ(Y, P.target)),
    letI := sectionAlg p P.source
    letI := sectionAlg q P.target
    let C := derivationsAlongPresheaf (p := p) (q := q) m I
    let D := (cechπ J.U (derivationPresheaf q I) n (F.target ∘ s)).hom z
    (((cechπ F.opens C n s).hom ((target.f n).hom z)).val P).val a =
      TensorProduct.map (pullSections m hm P.le_preimage).toLinearMap LinearMap.id
        (D.val ⟨P.target, P.le_target.trans (F.targetTupleLE s), P.affine_target⟩ a)

variable {R' R : Type u} [CommRing R'] [CommRing R]
variable {π : R' →+* R}
variable {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
variable (A : LiftAtlas π f K) (B : LiftAtlas π g J)

local notation "CM" => morphismCech
  (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π) F

/-- Local lifted section maps on each paired chart, compatible with restrictions,
the base, and the marked reduction.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure LocalMaps where
  app : ∀ i (W : X.Opens) (V : Y.Opens) (hW : W ≤ F.cover.U i)
      (hV : V ≤ J.U (F.target i)) (_ : W ≤ m ⁻¹ᵁ V),
      B.ring (F.target i) hV ⟶ A.ring (F.source.index i) (hW.trans (F.source.le_open i))
  overBase : ∀ i W V hW hV hmWV,
    (B.chart (F.target i)).lift.g.appLE ⊤ ((B.chart (F.target i)).liftOpen ⟨V, hV⟩) le_top ≫
        app i W V hW hV hmWV =
      (A.chart (F.source.index i)).lift.g.appLE ⊤
        ((A.chart (F.source.index i)).liftOpen ⟨W, hW.trans (F.source.le_open i)⟩) le_top
  reduce : ∀ i W V hW hV hmWV,
    app i W V hW hV hmWV ≫ (A.chart (F.source.index i)).reduce (hW.trans (F.source.le_open i)) =
      (B.chart (F.target i)).reduce hV ≫ m.appLE V W hmWV
  restrict : ∀ i W₁ W₂ V₁ V₂ (s : W₁ ≤ W₂) (t : V₁ ≤ V₂) hW hV hm₁ hm₂,
    app i W₂ V₂ hW hV hm₂ ≫ A.res (F.source.index i) s (hW.trans (F.source.le_open i)) =
      B.res (F.target i) t hV ≫ app i W₁ V₁ (s.trans hW) (t.trans hV) hm₁

variable {m F A B}

/-- The signed pairwise discrepancy of the local maps. The sign is the local
pullback after the target transition minus the source transition after the other
local pullback.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def LocalMaps.RepresentsDefect (a : LocalMaps m F A B) (e : A.Transitions) (d : B.Transitions)
    (b : (CM).X 1) : Prop :=
  ∀ (s : Fin 2 → F.cover.ι) (P : AffinePair m (inter F.opens s))
    (x : B.ring (F.target (s 1)) (P.le_target.trans (leOfHom (interπ F.opens s 1)).2)),
    let hi := P.le_source.trans (leOfHom (interπ F.opens s 0)).1
    let hj := P.le_source.trans (leOfHom (interπ F.opens s 1)).1
    let ki := P.le_target.trans (leOfHom (interπ F.opens s 0)).2
    let kj := P.le_target.trans (leOfHom (interπ F.opens s 1)).2
    let D := (cechπ F.opens (derivationsAlongPresheaf
      (p := f ≫ σ[π]) (q := g ≫ σ[π]) m (RingHom.ker π)) 1 s).hom b
    (a.app (s 0) P.source P.target hi ki P.le_preimage).hom
        ((d.app (F.target (s 0)) (F.target (s 1)) P.target ki kj).hom x) -
      (e.app (F.source.index (s 0)) (F.source.index (s 1)) P.source
        (hi.trans (F.source.le_open (s 0))) (hj.trans (F.source.le_open (s 1)))).hom
        ((a.app (s 1) P.source P.target hj kj P.le_preimage).hom x) =
      (A.idealSections (F.source.index (s 0)) P.source (hi.trans (F.source.le_open (s 0)))
        P.affine_source).coeff ((D.val P).val (((B.chart (F.target (s 1))).reduce kj).hom x))

/-- A map over the larger base commuting with both markings.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure MarkedMorphism (m : X ⟶ Y) (LX : MarkedSmoothLift f π) (LY : MarkedSmoothLift g π) where
  hom : LX.Y ⟶ LY.Y
  overBase : hom ≫ LY.g = LX.g
  reduce : LX.reduction ≫ hom = m ≫ LY.reduction

end HodgeLean.Foundations.Library.Families.AbelianDeformMorphism
