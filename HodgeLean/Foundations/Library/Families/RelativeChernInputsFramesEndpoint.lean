module

public import HodgeLean.Foundations.Library.Families.RelativePolarizationMarkingDefs
public import HodgeLean.Foundations.Library.Families.RelativeTorusExponentialDefs
public import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.ProjIcc

/-! # Lifts and endpoint displacements of marked period loops -/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativeChernInputsFramesEndpoint

open RelativePolarizationMarking RelativeTorusExponential
open RelativeDegreeOnePeriodCoordinates (fibreDimension)

private theorem fibreExp_surjective {M : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (σ : ComplexPoint M) (hP : IsProjective (b1_complexFiber A σ).total.hom) :
    Function.Surjective (fibreExp A σ hP) := by
  let Y := (b1_complexFiber A σ).total
  letI : IsProjective Y.hom := hP
  letI : IsIntegral Y.left := b1_baseChange_isIntegral_of_field A σ.left
  letI : IsCommMonObj Y := isCommMonObj_of_complexSelfProductIntegral _
    (complexSelfProductIntegral_of_isIntegral _)
  intro y
  obtain ⟨v, hv⟩ := surjective_complexExponential Y (fibreDimension A σ) (Additive.ofMul y)
  exact ⟨v, congrArg Additive.toMul hv⟩

/-- A local inverse at the common initial point supplies initial values for all marked loop
lifts on the same neighbourhood. Source: Hatcher, *Algebraic Topology* (2002), §1.3,
Prop. 1.30 (citation not checked against the text). -/
theorem exists_common_markedLoop_lifts
    {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    {A : RelativeAbelianScheme M.left} {q : B → ComplexPoint M}
    {X : Over (Spec ↧ℂ)} [GrpObj X] [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom}
    (mark : IntegralProductMarking A q X hP) (b₀ : B) {U : Opens B} (hb₀ : b₀ ∈ U)
    {r : ℕ} (frame : ∀ b : U, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A (q b)) → ℂ))
    (hcover : IsCoveringMap (fun p : U × (Fin r → ℂ) ↦
      pointInPullback A (fun b : U ↦ q b) p.1
        (fibreExp A (q p.1) (hP p.1) (frame p.1 p.2)))) :
    ∃ (W : Opens B) (_ : b₀ ∈ W) (hWU : W ≤ U),
      ∀ w : abelianPeriodLattice X, ∃ lift : C(unitInterval × W, Fin r → ℂ),
        ∀ (t : unitInterval) (b : W),
          fibreExp A (q b) (hP b) (frame (Opens.inclusion hWU b) (lift (t, b))) =
            mark.fibre b (abelianLatticeLoop X w ((t : ℝ) : UnitAddCircle)) := by
  classical
  let T := PullbackPoints M A (fun b : U ↦ q b)
  let p : U × (Fin r → ℂ) → T := fun z ↦
    pointInPullback A (fun b : U ↦ q b) z.1
      (fibreExp A (q z.1) (hP z.1) (frame z.1 z.2))
  let transport : U × ComplexPoint X → T := fun z ↦
    pointInPullback A (fun b : U ↦ q b) z.1 (mark.fibre z.1 z.2)
  have hval : Continuous (fun z : U × ComplexPoint X ↦ (transport z).val) :=
    (continuous_fst.prodMk
      ((continuous_snd.comp continuous_subtype_val).comp
        (mark.product.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))).congr fun z ↦ by
      have hs := congrArg Prod.snd (mark.on_fibre z.1 z.2)
      exact Prod.ext rfl hs
  have htransport : Continuous transport := hval.subtype_mk fun z ↦ (transport z).property
  let start : U → T := fun b ↦ transport (b, 1)
  have hstart : Continuous start := htransport.comp (continuous_id.prodMk continuous_const)
  let u₀ : U := ⟨b₀, hb₀⟩
  obtain ⟨v, hv⟩ := (fibreExp_surjective A (q u₀) (hP u₀)) (mark.fibre u₀ 1)
  let y₀ : U × (Fin r → ℂ) := (u₀, (frame u₀).symm v)
  change IsCoveringMap p at hcover
  have hy₀ : p y₀ = start u₀ := by
    change pointInPullback A (fun b : U ↦ q b) u₀
      (fibreExp A (q u₀) (hP u₀) (frame u₀ ((frame u₀).symm v))) = start u₀
    rw [LinearEquiv.apply_symm_apply, hv]
  obtain ⟨e, he, hpe⟩ := hcover.isLocalHomeomorph y₀
  let V : Set U := start ⁻¹' e.target
  have hV : IsOpen V := e.open_target.preimage hstart
  let W : Opens B := ⟨Subtype.val '' V, U.isOpen.isOpenMap_subtype_val _ hV⟩
  have hWU : W ≤ U := fun _ ⟨b, _, hb⟩ ↦ hb ▸ b.property
  have hbW : b₀ ∈ W := by
    refine ⟨u₀, ?_, rfl⟩
    change start u₀ ∈ e.target
    rw [← hy₀, hpe]
    exact e.map_source he
  let inc : W → U := Opens.inclusion hWU
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hmem (b : W) : start (inc b) ∈ e.target := by
    obtain ⟨u, hu, huv⟩ := b.property
    exact (show u = inc b from Subtype.ext huv) ▸ hu
  let initial : C(W, U × (Fin r → ℂ)) :=
    ⟨fun b ↦ e.symm (start (inc b)),
      e.continuousOn_symm.comp_continuous (hstart.comp hinc) hmem⟩
  refine ⟨W, hbW, hWU, fun w ↦ ?_⟩
  let H : C(unitInterval × W, T) :=
    ⟨fun z ↦ transport (inc z.2, abelianLatticeLoop X w ((z.1 : ℝ) : UnitAddCircle)),
      htransport.comp ((hinc.comp continuous_snd).prodMk
        ((abelianLatticeLoop X w).continuous.comp
          ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtype_val.comp continuous_fst))))⟩
  have H₀ (b : W) : H (0, b) = p (initial b) := by
    have hz : abelianLatticeLoop X w (0 : UnitAddCircle) = 1 := by
      rw [← AddCircle.coe_zero]
      change (oneParameterSubgroup X (dim X.left) w.val 0).toMul = 1
      exact congrArg Additive.toMul (map_zero (oneParameterSubgroup X (dim X.left) w.val))
    change transport (inc b, abelianLatticeLoop X w ((0 : ℝ) : UnitAddCircle)) =
      p (e.symm (start (inc b)))
    rw [AddCircle.coe_zero, hz, hpe, e.right_inv (hmem b)]
  let L := hcover.liftHomotopy H initial H₀
  refine ⟨⟨fun z ↦ (L z).2, continuous_snd.comp L.continuous⟩, fun t b ↦ ?_⟩
  have heq : p (L (t, b)) = H (t, b) :=
    congrFun (hcover.liftHomotopy_lifts H initial H₀) (t, b)
  have hb : (L (t, b)).1 = inc b := congrArg (fun y : T ↦ y.val.1) heq
  have heq' : p (inc b, (L (t, b)).2) = H (t, b) := by
    rw [← hb]
    exact heq
  obtain ⟨incl, hincl⟩ := relTorus_fibreHomeomorph M A (q b)
  apply incl.injective
  apply Subtype.ext
  rw [hincl, hincl]
  exact congrArg (fun y : T ↦ y.val.2) heq'

/-- Subtracting the lift's initial value from its endpoint gives a period. The original
loop is freely homotopic to the straight loop of that period. Source: Birkenhake–Lange,
*Complex Abelian Varieties*, 2nd ed. (2004), §1.1, and Hatcher, *Algebraic Topology*
(2002), §1.3, Prop. 1.30 (citation not checked against the text). -/
theorem exists_straightLoop_of_exponentialLift
    (Y : Over (Spec ↧ℂ)) [GrpObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : C(UnitAddCircle, ComplexPoint Y)) (pathLift : C(unitInterval, Fin (dim Y.left) → ℂ))
    (hlift : ∀ t : unitInterval, f ((t : ℝ) : UnitAddCircle) =
      (complexExponential Y (dim Y.left) (pathLift t)).toMul) :
    ∃ l : abelianPeriodLattice Y, l.val = pathLift 1 - pathLift 0 ∧
      Nonempty (ContinuousMap.Homotopy f (abelianLatticeLoop Y l)) := by
  letI : IsCommMonObj Y := isCommMonObj_of_complexSelfProductIntegral _
    (complexSelfProductIntegral_of_isIntegral _)
  let exp := complexExponentialHom Y (dim Y.left)
  have hexp : Continuous exp := continuous_complexExponential Y (dim Y.left)
  let d := pathLift 1 - pathLift 0
  have hclose : exp (pathLift 1) = exp (pathLift 0) := by
    suffices h : (exp (pathLift 1)).toMul = (exp (pathLift 0)).toMul from congrArg Additive.ofMul h
    change (complexExponential Y _ (pathLift 1)).toMul = (complexExponential Y _ (pathLift 0)).toMul
    rw [← hlift 1, ← hlift 0]
    change f ((1 : ℝ) : UnitAddCircle) = f ((0 : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  have hd : exp d = 0 := by
    change exp (pathLift 1 - pathLift 0) = 0
    rw [map_sub, hclose, sub_self]
  let l : abelianPeriodLattice Y := ⟨d, hd⟩
  let g : ℝ → (Fin (dim Y.left) → ℂ) := fun t ↦ pathLift (Set.projIcc 0 1 zero_le_one t) - t • d
  have hg : Continuous g :=
    (pathLift.continuous.comp continuous_projIcc).sub (continuous_id.smul continuous_const)
  have hg' (t : unitInterval) : g t = pathLift t - (t : ℝ) • d := by
    change pathLift (Set.projIcc 0 1 zero_le_one (t : ℝ)) - (t : ℝ) • d = _
    rw [Set.projIcc_of_mem zero_le_one t.property]
  have hg01 : g 0 = g 1 := by
    change g ((0 : unitInterval) : ℝ) = g ((1 : unitInterval) : ℝ)
    rw [hg', hg']
    change pathLift 0 - (0 : ℝ) • d = pathLift 1 - (1 : ℝ) • d
    rw [zero_smul, sub_zero, one_smul, sub_sub_cancel]
  let corr : C(UnitAddCircle, Fin (dim Y.left) → ℂ) :=
    ⟨AddCircle.liftIco 1 0 g, AddCircle.liftIco_zero_continuous hg01 hg.continuousOn⟩
  let straight := abelianLatticeLoop Y l
  have hstraight (t : ℝ) : Additive.ofMul (straight (t : UnitAddCircle)) = exp (t • d) := by
    change oneParameterSubgroup Y (dim Y.left) d t = complexExponential Y (dim Y.left) (t • d)
    exact (complexExponential_smul Y (dim Y.left) t d).symm
  refine ⟨l, rfl, ⟨{
    toFun := fun z ↦
      (exp ((1 - (z.1 : ℝ)) • corr z.2) + Additive.ofMul (straight z.2)).toMul
    continuous_toFun := continuous_toMul.comp ((hexp.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (corr.continuous.comp continuous_snd))).add
          (continuous_ofMul.comp (straight.continuous.comp continuous_snd)))
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro z
    let t := AddCircle.equivIco (1 : ℝ) 0 z
    have ht : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      simpa only [zero_add] using Set.Ico_subset_Icc_self t.property
    let u : unitInterval := ⟨t, ht⟩
    have hcoe : ((t : ℝ) : UnitAddCircle) = z := AddCircle.coe_equivIco
    have hcorr : corr ((t : ℝ) : UnitAddCircle) = g t := by
      change AddCircle.liftIco (1 : ℝ) 0 g ((t : ℝ) : UnitAddCircle) = g t
      exact AddCircle.liftIco_coe_apply t.property
    change (exp ((1 - (0 : ℝ)) • corr z) + Additive.ofMul (straight z)).toMul = f z
    rw [sub_zero, one_smul, ← hcoe, hcorr, hstraight, ← map_add]
    change (exp (g (u : ℝ) + (u : ℝ) • d)).toMul = f ((u : ℝ) : UnitAddCircle)
    rw [hg' u, sub_add_cancel]
    exact (hlift u).symm
  · intro z
    change (exp ((1 - (1 : ℝ)) • corr z) + Additive.ofMul (straight z)).toMul = straight z
    rw [sub_self, zero_smul, map_zero, zero_add]
    rfl

#print axioms exists_common_markedLoop_lifts
#print axioms exists_straightLoop_of_exponentialLift

end HodgeLean.Foundations.Library.Families.RelativeChernInputsFramesEndpoint
