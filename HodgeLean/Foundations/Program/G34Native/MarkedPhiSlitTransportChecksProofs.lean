module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiSlitTransport
public import HodgeLean.Foundations.Program.G34Native.MarkedLeafBraid
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiIntertwine
public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedLogarithms

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiFullBasePieces
public import HodgeLean.Foundations.Program.G34Native.MarkedRootPlumbingDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiPaperScopeDefs

import HodgeLean.Foundations.Program.G34Native.MarkedPhiPaperPieceClosure

noncomputable section
open CategoryTheory
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.MarkedPhiSlitTransportChecksProofs

local notation "Index" => (Fin 4 ⊕ Fin 4)
local notation "Braid" => (FundamentalGroup _
  (marked_plumbing_configuration marked_plumbing_basepoint))

public theorem matrix_eq_of_cycle_displacements
    {K : Type*} [Field K] (ι : ParabolicK →+* K) (R : Braid →* Matrix Index Index K)
    (hfixed : ∀ j i, Matrix.toLin' (R (markedPhiPositiveBraid j))
      (Pi.basisFun K Index (Sum.inl i)) = Pi.basisFun K Index (Sum.inl i))
    (hslide : ∀ j i, Matrix.toLin' (R (markedPhiPositiveBraid j))
        (Pi.basisFun K Index (Sum.inr i)) - Pi.basisFun K Index (Sum.inr i) =
      ∑ k : Fin 4, ι (g34b_X j k i) • Pi.basisFun K Index (Sum.inl k)) :
    ∀ j, R (markedPhiPositiveBraid j) = 1 + (g34b_N j).map ι := by
  intro j
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  have h := marked_plumbing_positive_matrix_of_cycles ι (LinearEquiv.refl K (Index → K))
    (fun j ↦ Matrix.toLin' (R (markedPhiPositiveBraid j))) hfixed hslide j x
  change Matrix.toLin' (R (markedPhiPositiveBraid j)) x = _ at h
  rw [h]
  have hblock : (g34b_N j).map ι =
      Matrix.fromBlocks 0 ((g34b_X j).map ι) 0 0 := by
    simp only [g34b_N, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero ι)]
  rw [hblock]
  simp only [Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, add_zero]

section

variable {W : TopologicalSpace.Opens (Fin 17 → ℂ)}
    {s : marked_smoothing_domain W → PrintedCoverIndex}
    (D : MarkedDiagonalIntegralData W s)
    (c : Fin 17 → ℕ) (rev : Bool)
    (f : C(boundary_punctured 17, {q : marked_plumbing_neighborhood // ∀ j, q.val j ≠ 0}))
    (hbase : f (boundary_cover 17 (fun _ ↦ D.reference)) = marked_plumbing_basepoint)

local notation "refPoint" => (boundary_cover 17 (fun _ ↦ D.reference))
local notation "braidMap" => (markedPhiBoundaryBraid f hbase)
local notation "meridian" => (fun j ↦ braidMap (FundamentalGroup.fromPath
  (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j))))
-- The two chart comparisons supply `hflat` and `hmodel`.
@[expose] public section

def complexTransportFunctor {B : Type*} [TopologicalSpace B]
    (L : d1_LocalSystem B) : FundamentalGroupoid B ⥤ ModuleCat ℂ where
  obj b := ModuleCat.of ℂ (ℂ ⊗[ℚ] L.functor.obj b)
  map a := ModuleCat.ofHom ((L.functor.map a).hom.baseChange ℂ)
  map_id b := by
    apply ModuleCat.hom_ext
    change (L.functor.map (𝟙 b)).hom.baseChange ℂ = LinearMap.id
    calc
      _ = ((𝟙 (L.functor.obj b) : L.functor.obj b ⟶ L.functor.obj b).hom).baseChange ℂ :=
        congrArg (fun a : L.functor.obj b ⟶ L.functor.obj b ↦ a.hom.baseChange ℂ)
          (L.functor.map_id b)
      _ = LinearMap.id := LinearMap.baseChange_id
  map_comp a d := by
    apply ModuleCat.hom_ext
    simp only [Functor.map_comp, ModuleCat.hom_ofHom, ModuleCat.hom_comp, LinearMap.baseChange_comp]

end

private theorem inverse_action_of_matrix_identity
    {V G : Type*} [AddCommGroup V] [Module ℚ V] [Group G]
    (T : Module.End ℚ V)
    (J : (Index → ℂ) →ₗ[ℂ] (ℂ ⊗[ℚ] V))
    (A : G →* Matrix Index Index ℂ) (g : G)
    (hbased : T.baseChange ℂ ∘ₗ J = J ∘ₗ Matrix.toLin' (A g⁻¹))
    (hinv : A g⁻¹ = 1 - (A g - 1)) :
    T.baseChange ℂ ∘ₗ J = J ∘ₗ (1 - Matrix.toLin' (A g - 1)) := by
  rw [hinv, map_sub, Matrix.toLin'_one] at hbased
  exact hbased

section

variable (R : Braid →* Matrix Index Index ParabolicK)
local notation "ρ" =>
  (MonoidHom.comp (RingHom.toMonoidHom
    (RingHom.mapMatrix hp_embed : Matrix Index Index ParabolicK →+* Matrix Index Index ℂ)) R)

set_option maxHeartbeats 400000 in
private theorem markedPhiPathCompositeCheck
    (M P : FundamentalGroupoid (boundary_punctured 17) ⥤ ModuleCat ℂ)
    (piece : MorphismProperty (FundamentalGroupoid (boundary_punctured 17)))
    (hpieces : ∀ {b d : boundary_punctured 17} (p : Path.Homotopic.Quotient b d),
      piece.multiplicativeClosure (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p))
    (F : ∀ b, M.obj (FundamentalGroupoid.mk b) ⟶ (complexTransportFunctor D.variation.L).obj (FundamentalGroupoid.mk b))
    (G : ∀ b, P.obj (FundamentalGroupoid.mk b) ⟶ M.obj (FundamentalGroupoid.mk b))
    (CycleM CycleP : boundary_punctured 17 → ModuleCat ℂ)
    (cyclesM : ∀ b, CycleM b ⟶ M.obj (FundamentalGroupoid.mk b))
    (cyclesP : ∀ b, CycleP b ⟶ P.obj (FundamentalGroupoid.mk b))
    (hspanM : ∀ b, Epi (cyclesM b))
    (hspanP : ∀ b, Epi (cyclesP b))
    (hF : ∀ (b d : boundary_punctured 17) (p : Path.Homotopic.Quotient b d), piece (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p) →
      let a : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d := p
      cyclesM b ≫ (F b ≫ (complexTransportFunctor D.variation.L).map a) = cyclesM b ≫ (M.map a ≫ F d))
    (hG : ∀ (b d : boundary_punctured 17) (p : Path.Homotopic.Quotient b d), piece (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p) →
      let a : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d := p
      cyclesP b ≫ (G b ≫ M.map a) = cyclesP b ≫ (P.map a ≫ G d))
    (pmark : (Index → ℂ) →ₗ[ℂ] P.obj (FundamentalGroupoid.mk refPoint))
    (m : (Index → ℂ) ≃ₗ[ℂ] M.obj (FundamentalGroupoid.mk refPoint))
    (hm : (G refPoint).hom ∘ₗ pmark = m.toLinearMap)
    (hP : ∀ g : FundamentalGroup (boundary_punctured 17) refPoint,
      (P.map (FundamentalGroup.toPath g)).hom ∘ₗ pmark =
        pmark ∘ₗ Matrix.toLin' (ρ (braidMap g)⁻¹))
    (hpower : ∀ (b : boundary_punctured 17),
      (∀ k : Fin 17, ‖b.val k‖ = ‖(refPoint).val k‖) →
      ∀ k : Fin 17,
        (f b).val.val k =
          (let u := b.val k / (refPoint).val k
           if rev then starRingEnd ℂ u else u) ^ c k)
    (hc : ∀ j, 0 < c j)
    (hfixed : ∀ j i, Matrix.toLin' (R (markedPhiPositiveBraid j))
      (Pi.basisFun ParabolicK Index (Sum.inl i)) = Pi.basisFun ParabolicK Index (Sum.inl i))
    (hslide : ∀ j i, Matrix.toLin' (R (markedPhiPositiveBraid j))
        (Pi.basisFun ParabolicK Index (Sum.inr i)) - Pi.basisFun ParabolicK Index (Sum.inr i) =
      ∑ k : Fin 4, g34b_X j k i • Pi.basisFun ParabolicK Index (Sum.inl k))
    (i : (Index → ℂ) ≃ₗ[ℂ] (marked_diagonal_operator D).eigenspace (2 * hp_embed g34b_ω + 1))
    (hmark : (F refPoint).hom ∘ₗ m.toLinearMap =
      (Module.End.eigenspace (marked_diagonal_operator D) (2 * hp_embed g34b_ω + 1)).subtype
        ∘ₗ i.toLinearMap)
    (hsq : ∀ j, ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1) ^ 2 = 0) :
    ∀ j, ρ (meridian j) - 1 = g34b_Mlog hp_embed (if rev then -1 else 1) c j := by
  let Jmark := (Module.End.eigenspace (marked_diagonal_operator D)
    (2 * hp_embed g34b_ω + 1)).subtype ∘ₗ i.toLinearMap
  let Tmark := fun j ↦ (boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap
  have hbased : ∀ g : FundamentalGroup (boundary_punctured 17) refPoint,
      (D.variation.L.transport (FundamentalGroup.toPath g)).toLinearMap.baseChange ℂ ∘ₗ
        ((F refPoint).hom ∘ₗ m.toLinearMap) =
      ((F refPoint).hom ∘ₗ m.toLinearMap) ∘ₗ Matrix.toLin' (ρ (braidMap g)⁻¹) := by
    refine based_inverse_action_of_flat_comparison D.variation.L M refPoint
      (fun g ↦ ρ (braidMap g)⁻¹) m (fun b ↦ (F b).hom) (hflat := ?_) (hmodel := ?_)
    · intro b d q
      have h := path_comparison_of_chart_pieces (complexTransportFunctor D.variation.L) M piece F CycleM cyclesM hspanM hF q (hpieces q)
      exact congrArg (fun t ↦ t.hom) h
    · intro g
      have h := path_comparison_of_chart_pieces M P piece G CycleP cyclesP hspanP hG
        (FundamentalGroup.toPath g) (hpieces (FundamentalGroup.toPath g))
      have h' := congrArg (fun t ↦ t.hom) h
      simp only [ModuleCat.hom_comp] at h'
      calc
        _ = (M.map (FundamentalGroup.toPath g)).hom ∘ₗ ((G refPoint).hom ∘ₗ pmark) := by
          rw [hm]
        _ = (G refPoint).hom ∘ₗ ((P.map (FundamentalGroup.toPath g)).hom ∘ₗ pmark) := by
          rw [← LinearMap.comp_assoc, h', LinearMap.comp_assoc]
        _ = _ := by rw [hP, ← LinearMap.comp_assoc, hm]
  change (F refPoint).hom ∘ₗ m.toLinearMap = Jmark at hmark
  have horiented (j : Fin 17) :
      meridian j = (if rev then (markedPhiPositiveBraid j)⁻¹ else markedPhiPositiveBraid j) ^ c j :=
    marked_plumbing_signed_meridian (fun _ ↦ D.reference) c rev f hbase hpower j
  have hpositive : ∀ j, ρ (markedPhiPositiveBraid j) = 1 + (g34b_N j).map hp_embed := by
    intro j
    change hp_embed.mapMatrix (R (markedPhiPositiveBraid j)) = _
    rw [matrix_eq_of_cycle_displacements (RingHom.id ParabolicK) R hfixed hslide j,
      map_add, map_one] <;> rfl
  have hact : ∀ j, (Tmark j).baseChange ℂ ∘ₗ Jmark =
      Jmark ∘ₗ (1 - Matrix.toLin' (ρ (meridian j) - 1)) := by
    intro j
    have hN : (g34b_N j).map hp_embed * (g34b_N j).map hp_embed = 0 := by
      change hp_embed.mapMatrix (g34b_N j) * hp_embed.mapMatrix (g34b_N j) = 0
      rw [← map_mul, g34b_h1 j j, map_zero]
    have hinc : ρ (meridian j) - 1 =
        ((if rev then (-1 : ℤ) else 1) * (c j : ℤ)) • (g34b_N j).map hp_embed :=
      (congrArg (fun b ↦ ρ b - 1) (horiented j)).trans
        (oriented_pow_sub_one_of_sq_zero ρ (markedPhiPositiveBraid j) _ (hpositive j) hN (c j) rev)
    have hρsq : (ρ (meridian j) - 1) * (ρ (meridian j) - 1) = 0 := by
      rw [hinc, smul_mul_assoc, mul_smul_comm, hN, smul_zero, smul_zero]
    have hinvSub : ρ (meridian j)⁻¹ - 1 = -(ρ (meridian j) - 1) := by
      simpa only [↓reduceIte, Nat.cast_one, mul_one, neg_one_zsmul, pow_one] using
        oriented_pow_sub_one_of_sq_zero ρ (meridian j) (ρ (meridian j) - 1)
          (by abel) hρsq 1 true
    have hinv : ρ (meridian j)⁻¹ = 1 - (ρ (meridian j) - 1) := by
      rw [← sub_add_cancel (ρ (meridian j)⁻¹) 1, hinvSub]
      abel
    let q := Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j)
    let g : FundamentalGroup (boundary_punctured 17) refPoint := FundamentalGroup.fromPath q
    have hj : (Tmark j).baseChange ℂ ∘ₗ Jmark =
        Jmark ∘ₗ Matrix.toLin' (ρ (meridian j)⁻¹) := by
      apply LinearMap.ext
      intro x
      have hx := LinearMap.congr_fun (hbased g) x
      change (Tmark j).baseChange ℂ ((F refPoint).hom (m x)) =
        (F refPoint).hom (m (Matrix.toLin' (ρ (meridian j)⁻¹) x)) at hx
      have hJ (y : Index → ℂ) : (F refPoint).hom (m y) = Jmark y :=
        LinearMap.congr_fun hmark y
      change (Tmark j).baseChange ℂ (Jmark x) =
        Jmark (Matrix.toLin' (ρ (meridian j)⁻¹) x)
      rw [← hJ x, ← hJ (Matrix.toLin' (ρ (meridian j)⁻¹) x)]
      exact hx
    exact inverse_action_of_matrix_identity (Tmark j) Jmark ρ (meridian j) hj hinv
  have hlog := fun j ↦ marked_transport_log_of_inverse_action (Tmark j) Jmark _ (hsq j) (hact := hact j)
  exact (marked_smoothing_oriented_printed_logarithms D.variation D.weight_one D.effective
    D.reference (marked_diagonal_operator D) i ρ markedPhiPositiveBraid meridian c hc rev
    (hpositive := hpositive) (horiented := horiented) (fun j ↦ ⟨2, hsq j⟩) hlog).2.2.1

end

open MarkedPaperBase (rootPolydisc)
open MarkedPhiPaperScope (rootInclusion paperPiece paperPiece_closure_aux)

local notation "returnBraid" =>
  (fun j : Fin 17 ↦ markedPhiPositiveBraid j ^ markedRootPlumbingHurwitzPeriod j)
local notation "ReturnGroup" => Subgroup.closure (Set.range returnBraid)
set_option quotPrecheck false in
local notation "firstReturn" =>
  (fun j : Fin 17 ↦ (⟨returnBraid j, Subgroup.subset_closure ⟨j, rfl⟩⟩ : ReturnGroup))

set_option hygiene false in
local notation "liftBraid" =>
  (fun g : FundamentalGroup (boundary_punctured 17) refPoint ↦
    (⟨braidMap g, hreturns g⟩ : ReturnGroup))
local notation "returnMeridian" => (fun j ↦ liftBraid (FundamentalGroup.fromPath
  (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j))))

variable (R : ReturnGroup →* Matrix Index Index ParabolicK)
local notation "ρ" =>
  (MonoidHom.comp (RingHom.toMonoidHom
    (RingHom.mapMatrix hp_embed : Matrix Index Index ParabolicK →+* Matrix Index Index ℂ)) R)

-- Restrict the chart-piece comparisons to the radius of the local chart.
public theorem markedPhiPrintedPathComposite_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : MarkedCompactTotal.PrintedFibreMonodromyAgreement)
    (hreturns : ∀ g : FundamentalGroup (boundary_punctured 17) refPoint,
      braidMap g ∈ ReturnGroup)
    (r : ℝ) (hr1 : r ≤ 1) (href : ∀ k, ‖(refPoint).val k‖ < r)
    (M P : FundamentalGroupoid (boundary_punctured 17) ⥤ ModuleCat ℂ)
    (F : ∀ b, M.obj (FundamentalGroupoid.mk b) ⟶ (complexTransportFunctor D.variation.L).obj (FundamentalGroupoid.mk b))
    (G : ∀ b, P.obj (FundamentalGroupoid.mk b) ⟶ M.obj (FundamentalGroupoid.mk b))
    (CycleM CycleP : boundary_punctured 17 → ModuleCat ℂ)
    (cyclesM : ∀ b, CycleM b ⟶ M.obj (FundamentalGroupoid.mk b))
    (cyclesP : ∀ b, CycleP b ⟶ P.obj (FundamentalGroupoid.mk b))
    (hspanM : ∀ w : rootPolydisc 17 r, Epi (cyclesM (rootInclusion hr1 w)))
    (hspanP : ∀ w : rootPolydisc 17 r, Epi (cyclesP (rootInclusion hr1 w)))
    (hF : ∀ (w w' : rootPolydisc 17 r)
      (p : Path.Homotopic.Quotient (rootInclusion hr1 w) (rootInclusion hr1 w')),
      MarkedPhiFullBasePieces.piece
        (show FundamentalGroupoid.mk (rootInclusion hr1 w) ⟶
          FundamentalGroupoid.mk (rootInclusion hr1 w') from p) →
      let a : FundamentalGroupoid.mk (rootInclusion hr1 w) ⟶
        FundamentalGroupoid.mk (rootInclusion hr1 w') := p
      cyclesM (rootInclusion hr1 w) ≫
          (F (rootInclusion hr1 w) ≫ (complexTransportFunctor D.variation.L).map a) =
        cyclesM (rootInclusion hr1 w) ≫ (M.map a ≫ F (rootInclusion hr1 w')))
    (hG : ∀ (w w' : rootPolydisc 17 r)
      (p : Path.Homotopic.Quotient (rootInclusion hr1 w) (rootInclusion hr1 w')),
      MarkedPhiFullBasePieces.piece
        (show FundamentalGroupoid.mk (rootInclusion hr1 w) ⟶
          FundamentalGroupoid.mk (rootInclusion hr1 w') from p) →
      let a : FundamentalGroupoid.mk (rootInclusion hr1 w) ⟶
        FundamentalGroupoid.mk (rootInclusion hr1 w') := p
      cyclesP (rootInclusion hr1 w) ≫ (G (rootInclusion hr1 w) ≫ M.map a) =
        cyclesP (rootInclusion hr1 w) ≫ (P.map a ≫ G (rootInclusion hr1 w')))
    (pmark : (Index → ℂ) →ₗ[ℂ] P.obj (FundamentalGroupoid.mk refPoint))
    (m : (Index → ℂ) ≃ₗ[ℂ] M.obj (FundamentalGroupoid.mk refPoint))
    (hm : (G refPoint).hom ∘ₗ pmark = m.toLinearMap)
    (hP : ∀ g : FundamentalGroup (boundary_punctured 17) refPoint,
      (P.map (FundamentalGroup.toPath g)).hom ∘ₗ pmark =
        pmark ∘ₗ Matrix.toLin' (ρ (liftBraid g)⁻¹))
    (hpower : ∀ w : rootPolydisc 17 r,
      (∀ k : Fin 17, ‖(rootInclusion hr1 w).val k‖ = ‖(refPoint).val k‖) →
      ∀ k : Fin 17,
        (f (rootInclusion hr1 w)).val.val k =
          (let u := (rootInclusion hr1 w).val k / (refPoint).val k
           if rev then starRingEnd ℂ u else u) ^ (markedRootPlumbingHurwitzPeriod k * c k))
    (hc : ∀ j, 0 < c j)
    (hfixed :
      (∀ j i, Matrix.toLin' (R (firstReturn j))
        (Pi.basisFun ParabolicK Index (Sum.inl i)) = Pi.basisFun ParabolicK Index (Sum.inl i)) ∧
      R (firstReturn 2)
        (Sum.inl 1) (Sum.inr 1) = (3 : ParabolicK))
    (hslide : ∀ j i, Matrix.toLin' (R (firstReturn j))
        (Pi.basisFun ParabolicK Index (Sum.inr i)) - Pi.basisFun ParabolicK Index (Sum.inr i) =
      ∑ k : Fin 4, g34b_X j k i • Pi.basisFun ParabolicK Index (Sum.inl k))
    (i : (Index → ℂ) ≃ₗ[ℂ] (marked_diagonal_operator D).eigenspace (2 * hp_embed g34b_ω + 1))
    (hmark : (F refPoint).hom ∘ₗ m.toLinearMap =
      (Module.End.eigenspace (marked_diagonal_operator D) (2 * hp_embed g34b_ω + 1)).subtype
        ∘ₗ i.toLinearMap)
    (hsq : ∀ j, ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1) ^ 2 = 0) :
    ∀ j, ρ (returnMeridian j) - 1 = g34b_Mlog hp_embed (if rev then -1 else 1) c j := by
  intro j
  have hbraid := marked_plumbing_signed_meridian (fun _ ↦ D.reference)
    (fun k ↦ markedRootPlumbingHurwitzPeriod k * c k) rev f hbase (by
      intro b hb
      let w : rootPolydisc 17 r := ⟨b.val, fun k ↦
        ⟨(b.property k).1, (hb k).trans_lt (href k)⟩⟩
      have hw : rootInclusion hr1 w = b := Subtype.ext rfl
      simpa only [hw] using hpower w (fun k ↦ (congrArg (fun q : boundary_punctured 17 ↦
        ‖q.val k‖) hw).trans (hb k))) j
  have hlift : returnMeridian j =
      (if rev then (firstReturn j)⁻¹ else firstReturn j) ^ c j := by
    refine Subtype.ext (hbraid.trans ?_)
    rw [pow_mul]
    cases rev <;>
      simp only [Bool.false_eq_true, Bool.true_eq, ite_false, ite_true,
        Subgroup.coe_pow, Subgroup.coe_inv, inv_pow]
  have hfirst : R (firstReturn j) = 1 + g34b_N j := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    have hslide' : ∀ k i, Matrix.toLin' (R (firstReturn k))
        (Pi.basisFun ParabolicK Index (Sum.inr i)) - Pi.basisFun ParabolicK Index (Sum.inr i) =
        ∑ l : Fin 4, (RingHom.id ParabolicK) (g34b_X k l i) •
          Pi.basisFun ParabolicK Index (Sum.inl l) := hslide
    have h := marked_plumbing_positive_matrix_of_cycles (RingHom.id ParabolicK)
      (LinearEquiv.refl ParabolicK (Index → ParabolicK))
      (fun k ↦ Matrix.toLin' (R (firstReturn k))) hfixed.1 hslide' j x
    change Matrix.toLin' (R (firstReturn j)) x = _ at h
    rw [h]
    have hmap : (g34b_X j).map (RingHom.id ParabolicK) = g34b_X j := by
      exact Matrix.ext (fun _ _ ↦ rfl)
    rw [hmap]
    simp only [g34b_N, Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, add_zero]
  have hpositive : ρ (firstReturn j) = 1 + (g34b_N j).map hp_embed := by
    change hp_embed.mapMatrix (R (firstReturn j)) = 1 + hp_embed.mapMatrix (g34b_N j)
    rw [hfirst, map_add, map_one]
  have hN : (g34b_N j).map hp_embed * (g34b_N j).map hp_embed = 0 := by
    change hp_embed.mapMatrix (g34b_N j) * hp_embed.mapMatrix (g34b_N j) = 0
    rw [← map_mul, g34b_h1 j j, map_zero]
  rw [hlift]
  simpa only [g34b_Mlog, Int.cast_smul_eq_zsmul ℂ] using
    oriented_pow_sub_one_of_sq_zero ρ (firstReturn j) _ hpositive hN (c j) rev

#print axioms markedPhiPrintedPathComposite_aux

local notation "rho(" R ")" => (hp_embed.mapMatrix.toMonoidHom.comp R)
set_option quotPrecheck false in
local notation "returnLoop(" g ", " h ")" => (⟨braidMap g, h g⟩ : ReturnGroup)
local notation "boundaryLoop" => (fun j ↦ FundamentalGroup.fromPath
  (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D.reference) j)))
set_option quotPrecheck false in
local notation "markedInclusion(" i ")" =>
  ((Module.End.eigenspace (marked_diagonal_operator D) (2 * hp_embed g34b_ω + 1)).subtype
    ∘ₗ LinearEquiv.toLinearMap i)

set_option maxHeartbeats 400000 in
/-- A marked path lifts the returning model displacement to the inverse transport logarithm.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A. -/
public theorem markedPhiActualInverseLog
    (r : ℝ) (hr1 : r ≤ 1) (href : ∀ k, ‖(refPoint).val k‖ < r)
    (M P : FundamentalGroupoid (boundary_punctured 17) ⥤ ModuleCat ℂ)
    (F : ∀ b, M.obj (FundamentalGroupoid.mk b) ⟶
      (complexTransportFunctor D.variation.L).obj (FundamentalGroupoid.mk b))
    (G : ∀ b, P.obj (FundamentalGroupoid.mk b) ⟶ M.obj (FundamentalGroupoid.mk b))
    (CycleM CycleP : boundary_punctured 17 → ModuleCat ℂ)
    (cyclesM : ∀ b, CycleM b ⟶ M.obj (FundamentalGroupoid.mk b))
    (cyclesP : ∀ b, CycleP b ⟶ P.obj (FundamentalGroupoid.mk b))
    (hspanM : ∀ w : rootPolydisc 17 r, Epi (cyclesM (rootInclusion hr1 w)))
    (hspanP : ∀ w : rootPolydisc 17 r, Epi (cyclesP (rootInclusion hr1 w)))
    (hF : ∀ (w w' : rootPolydisc 17 r)
      (p : Path.Homotopic.Quotient (rootInclusion hr1 w) (rootInclusion hr1 w')),
      MarkedPhiFullBasePieces.piece
        (show FundamentalGroupoid.mk (rootInclusion hr1 w) ⟶
          FundamentalGroupoid.mk (rootInclusion hr1 w') from p) →
      let a : FundamentalGroupoid.mk (rootInclusion hr1 w) ⟶
        FundamentalGroupoid.mk (rootInclusion hr1 w') := p
      cyclesM (rootInclusion hr1 w) ≫
          (F (rootInclusion hr1 w) ≫ (complexTransportFunctor D.variation.L).map a) =
        cyclesM (rootInclusion hr1 w) ≫ (M.map a ≫ F (rootInclusion hr1 w')))
    (hG : ∀ (w w' : rootPolydisc 17 r)
      (p : Path.Homotopic.Quotient (rootInclusion hr1 w) (rootInclusion hr1 w')),
      MarkedPhiFullBasePieces.piece
        (show FundamentalGroupoid.mk (rootInclusion hr1 w) ⟶
          FundamentalGroupoid.mk (rootInclusion hr1 w') from p) →
      let a : FundamentalGroupoid.mk (rootInclusion hr1 w) ⟶
        FundamentalGroupoid.mk (rootInclusion hr1 w') := p
      cyclesP (rootInclusion hr1 w) ≫ (G (rootInclusion hr1 w) ≫ M.map a) =
        cyclesP (rootInclusion hr1 w) ≫ (P.map a ≫ G (rootInclusion hr1 w')))
    (pmark : (Index → ℂ) →ₗ[ℂ] P.obj (FundamentalGroupoid.mk refPoint))
    (m : (Index → ℂ) ≃ₗ[ℂ] M.obj (FundamentalGroupoid.mk refPoint))
    (hcolumns : (G refPoint).hom ∘ₗ pmark = m.toLinearMap)
    (hβ : ∀ g, braidMap g ∈ ReturnGroup)
    (hP : ∀ g : FundamentalGroup (boundary_punctured 17) refPoint,
      (P.map (FundamentalGroup.toPath g)).hom ∘ₗ pmark =
        pmark ∘ₗ Matrix.toLin' (rho(R) (returnLoop(g, hβ))⁻¹))
    (i : (Index → ℂ) ≃ₗ[ℂ] (marked_diagonal_operator D).eigenspace (2 * hp_embed g34b_ω + 1))
    (hmark : (F refPoint).hom ∘ₗ m.toLinearMap =
      (Module.End.eigenspace (marked_diagonal_operator D) (2 * hp_embed g34b_ω + 1)).subtype
        ∘ₗ i.toLinearMap)
    (hsq : ∀ j,
      ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1) ^ 2 = 0)
    (hdisp : ∀ j, rho(R) (returnLoop(boundaryLoop j, hβ)) - 1 =
      g34b_Mlog hp_embed (if rev then -1 else 1) c j) :
    ∀ j, (e1_monodromyLog
      (boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap).baseChange ℂ
        ∘ₗ markedInclusion(i) =
      -(markedInclusion(i) ∘ₗ Matrix.toLin'
        (g34b_Mlog hp_embed (if rev then -1 else 1) c j)) := by
  let w₀ : rootPolydisc 17 r := ⟨(refPoint).val, fun k ↦ ⟨((refPoint).property k).1, href k⟩⟩
  have hflat : ∀ g : FundamentalGroup (boundary_punctured 17) refPoint,
      (D.variation.L.transport (FundamentalGroup.toPath g)).toLinearMap.baseChange ℂ ∘ₗ
          (F refPoint).hom =
        (F refPoint).hom ∘ₗ (M.map (FundamentalGroup.toPath g)).hom := by
    intro g
    have h := path_comparison_of_chart_pieces (complexTransportFunctor D.variation.L) M
      (paperPiece r) F (fun b ↦ M.obj (FundamentalGroupoid.mk b)) (fun b ↦ 𝟙 _)
      (fun _ ↦ inferInstance) (hpiece := fun x y q hq ↦ by
        haveI : Epi (cyclesM x) := hspanM ⟨x.val, hq.2.1⟩
        have h := (cancel_epi (cyclesM x)).1 (hF ⟨x.val, hq.2.1⟩ ⟨y.val, hq.2.2⟩ q hq.1)
        intro _
        exact (Category.id_comp _).trans (h.trans (Category.id_comp _).symm))
      (FundamentalGroup.toPath g) (paperPiece_closure_aux r hr1 w₀ w₀ (FundamentalGroup.toPath g))
    exact congrArg (fun t ↦ t.hom) h
  have hmodel : ∀ g : FundamentalGroup (boundary_punctured 17) refPoint,
      (M.map (FundamentalGroup.toPath g)).hom ∘ₗ m.toLinearMap =
        m.toLinearMap ∘ₗ Matrix.toLin' (rho(R) (returnLoop(g, hβ))⁻¹) := by
    intro g
    have h := path_comparison_of_chart_pieces M P (paperPiece r) G
      (fun b ↦ P.obj (FundamentalGroupoid.mk b)) (fun b ↦ 𝟙 _)
      (fun _ ↦ inferInstance) (hpiece := fun x y q hq ↦ by
        haveI : Epi (cyclesP x) := hspanP ⟨x.val, hq.2.1⟩
        have h := (cancel_epi (cyclesP x)).1 (hG ⟨x.val, hq.2.1⟩ ⟨y.val, hq.2.2⟩ q hq.1)
        intro _
        exact (Category.id_comp _).trans (h.trans (Category.id_comp _).symm))
      (FundamentalGroup.toPath g) (paperPiece_closure_aux r hr1 w₀ w₀ (FundamentalGroup.toPath g))
    have h' := congrArg (fun t ↦ t.hom) h
    simp only [ModuleCat.hom_comp] at h'
    calc
      _ = (M.map (FundamentalGroup.toPath g)).hom ∘ₗ ((G refPoint).hom ∘ₗ pmark) := by
        rw [hcolumns]
      _ = (G refPoint).hom ∘ₗ ((P.map (FundamentalGroup.toPath g)).hom ∘ₗ pmark) := by
        rw [← LinearMap.comp_assoc, h', LinearMap.comp_assoc]
      _ = _ := by rw [hP, ← LinearMap.comp_assoc, hcolumns]
  have hbased : ∀ g : FundamentalGroup (boundary_punctured 17) refPoint,
      (D.variation.L.transport (FundamentalGroup.toPath g)).toLinearMap.baseChange ℂ ∘ₗ
        ((F refPoint).hom ∘ₗ m.toLinearMap) =
      ((F refPoint).hom ∘ₗ m.toLinearMap) ∘ₗ Matrix.toLin' (rho(R) (returnLoop(g, hβ))⁻¹) := by
    intro g
    exact (congrArg (· ∘ₗ m.toLinearMap) (hflat g)).trans
      (congrArg ((F refPoint).hom ∘ₗ ·) (hmodel g))
  intro j
  let T := (boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap
  let J := markedInclusion(i)
  let a := returnLoop(boundaryLoop j, hβ)
  let A := rho(R) a
  have hsqA : (A - 1) * (A - 1) = 0 := by
    rw [show A - 1 = _ from hdisp j]
    change (_ • (g34b_N j).map hp_embed) * (_ • (g34b_N j).map hp_embed) = 0
    have hsqN : (g34b_N j).map hp_embed * (g34b_N j).map hp_embed = 0 := by
      change hp_embed.mapMatrix (g34b_N j) * hp_embed.mapMatrix (g34b_N j) = 0
      rw [← map_mul, g34b_h1 j j, map_zero]
    rw [smul_mul_assoc, mul_smul_comm, hsqN, smul_zero, smul_zero]
  have hinvSub : rho(R) (a⁻¹) - 1 = -(A - 1) := by
    simpa only [↓reduceIte, Nat.cast_one, mul_one, neg_one_zsmul, pow_one] using
      oriented_pow_sub_one_of_sq_zero (rho(R)) a (A - 1) (by abel) hsqA 1 true
  have hinv : rho(R) (a⁻¹) = 1 - (A - 1) := by
    rw [← sub_add_cancel (rho(R) (a⁻¹)) 1, hinvSub]
    abel
  have hact : T.baseChange ℂ ∘ₗ J = J ∘ₗ (1 - Matrix.toLin' (A - 1)) := by
    let E := (F refPoint).hom ∘ₗ m.toLinearMap
    have he : E = J := hmark
    have h : T.baseChange ℂ ∘ₗ E = E ∘ₗ Matrix.toLin' (rho(R) (a⁻¹)) :=
      hbased (boundaryLoop j)
    rw [he, hinv, map_sub, Matrix.toLin'_one] at h
    exact h
  rw [← hdisp j]
  exact marked_transport_log_of_inverse_action T J _ (hsq j) hact

#print axioms markedPhiActualInverseLog

end

end HodgeLean.Foundations.Program.G34Native.MarkedPhiSlitTransportChecksProofs
