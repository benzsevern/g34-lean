module

public import HodgeLean.Foundations.Library.Families.RelativeTorusExponentialLoops
public import HodgeLean.Foundations.Program.G32Native.HolomorphicTangentDual
public import HodgeLean.Foundations.Program.VariationHodgePeriod

/-! # Period comparison in a local Lie frame and a fixed topological marking
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Manifold TopologicalSpace
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations.Program
open HodgeLean.Foundations.CupProductOfNatural (sheafPullbackLinear cupComparison_sheafPullback)
open HodgeLean.Topology.RationalSheafComparison (sheafPullback sheafPullback_comp sheafPullback_id)
open scoped ContDiff TensorProduct

namespace HodgeLean.Foundations.Library.Families.RelativeTorusExponential

open RelativeDegreeOnePeriodCoordinates (fibreDimension markedPeriodClass)

private def markingPullback {X Y : Over (Spec ↧ℂ)}
    (φ : ComplexPoint X ≃ₜ ComplexPoint Y) :
    (ℂ ⊗[ℚ] HQ Y 1) ≃ₗ[ℂ] (ℂ ⊗[ℚ] HQ X 1) :=
  let i : TopCat.of (ComplexPoint X) ≅ TopCat.of (ComplexPoint Y) := TopCat.isoOfHomeo φ
  let f := sheafPullbackLinear (X := Y) (Y := X) i.hom 1
  let g := sheafPullbackLinear (X := X) (Y := Y) i.inv 1
  let e : HQ Y 1 ≃ₗ[ℚ] HQ X 1 := LinearEquiv.ofLinearMap f g
    (LinearMap.ext fun v ↦ by
      have hi := congrArg (fun k : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint X) ↦
        sheafPullback k 1 v) i.hom_inv_id
      exact (sheafPullback_comp i.hom i.inv 1 v).symm.trans
        (hi.trans (sheafPullback_id (TopCat.of (ComplexPoint X)) 1 v)))
    (LinearMap.ext fun v ↦ by
      have hi := congrArg (fun k : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint Y) ↦
        sheafPullback k 1 v) i.inv_hom_id
      exact (sheafPullback_comp i.inv i.hom 1 v).symm.trans
        (hi.trans (sheafPullback_id (TopCat.of (ComplexPoint Y)) 1 v)))
  e.baseChange ℚ ℂ _ _

private theorem markingPullback_apply {X Y : Over (Spec ↧ℂ)}
    (φ : ComplexPoint X ≃ₜ ComplexPoint Y) (z : ℂ ⊗[ℚ] HQ Y 1) :
    markingPullback φ z =
      (sheafPullbackLinear (X := Y) (Y := X) (TopCat.ofHom ⟨φ, φ.continuous⟩) 1).baseChange ℂ z :=
  rfl

private theorem markingPullback_trans {X Y Z : Over (Spec ↧ℂ)}
    (φ : ComplexPoint X ≃ₜ ComplexPoint Y) (ψ : ComplexPoint Y ≃ₜ ComplexPoint Z)
    (z : ℂ ⊗[ℚ] HQ Z 1) :
    markingPullback φ (markingPullback ψ z) = markingPullback (φ.trans ψ) z := by
  let f : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y) :=
    TopCat.ofHom ⟨φ, φ.continuous⟩
  let g : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint Z) :=
    TopCat.ofHom ⟨ψ, ψ.continuous⟩
  have he : sheafPullbackLinear (X := Z) (Y := X) (f ≫ g) 1 =
      (sheafPullbackLinear f 1).comp (sheafPullbackLinear g 1) :=
    LinearMap.ext (sheafPullback_comp f g 1)
  change (sheafPullbackLinear f 1).baseChange ℂ ((sheafPullbackLinear g 1).baseChange ℂ z) =
    (sheafPullbackLinear (f ≫ g) 1).baseChange ℂ z
  rw [he, LinearMap.baseChange_comp, LinearMap.comp_apply]

private theorem markingPullback_between {X Y Z : Over (Spec ↧ℂ)}
    (φ : ComplexPoint X ≃ₜ ComplexPoint Z) (φ₀ : ComplexPoint X ≃ₜ ComplexPoint Y)
    (z : ℂ ⊗[ℚ] HQ Z 1) :
    (markingPullback φ₀).symm (markingPullback φ z) = markingPullback (φ₀.symm.trans φ) z := by
  have he : φ₀.trans (φ₀.symm.trans φ) = φ := Homeomorph.ext fun x ↦
    congrArg φ (φ₀.symm_apply_apply x)
  apply (markingPullback φ₀).injective
  rw [LinearEquiv.apply_symm_apply, markingPullback_trans, he]

private theorem latticeBasis_period {Y : Over (Spec ↧ℂ)} [GrpObj Y] [IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] (y : HQ Y 1) (j : Fin (2 * dim Y.left)) :
    abelianPeriod Y y (abelianLatticeBasis Y j) = (abelianH1Basis Y).repr y j := by
  rw [abelianPeriod_eq_sum]
  classical
  simp only [Module.Basis.repr_self]
  rw [Finset.sum_eq_single j]
  · simp only [Finsupp.single_eq_same, Int.cast_one, mul_one]
  · intro i _ hij
    simp only [Finsupp.single_eq_of_ne hij, Int.cast_zero, mul_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- A homotopy of the transported reference loop to a fibre lattice loop identifies the
corresponding Betti coordinate with evaluation of the fibre period functional.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1
(checked against source), and the naturality of the Betti comparison. -/
theorem bettiCoordinate_eq_period_of_loopHomotopy
    {Y Z : Over (Spec ↧ℂ)} [GrpObj Y] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [GrpObj Z] [IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (f : C(ComplexPoint Y, ComplexPoint Z)) (j : Fin (2 * dim Y.left))
    (l : abelianPeriodLattice Z)
    (H : ContinuousMap.Homotopy (f.comp (abelianLatticeLoop Y (abelianLatticeBasis Y j)))
      (abelianLatticeLoop Z l)) (z : ℂ ⊗[ℚ] HQ Z 1) :
    ((abelianH1Basis Y).baseChange ℂ).equivFun
        ((sheafPullbackLinear (X := Z) (Y := Y) (TopCat.ofHom f) 1).baseChange ℂ z) j =
      abelianPeriodComplexEquiv Z z (l : Fin (dim Z.left) → ℂ) := by
  let F := sheafPullbackLinear (X := Z) (Y := Y) (TopCat.ofHom f) 1
  have hq (x : HQ Z 1) : (abelianH1Basis Y).repr (F x) j = abelianPeriod Z x l := by
    rw [← latticeBasis_period]
    change loopPeriod (abelianLatticeLoop Y (abelianLatticeBasis Y j))
      (cupComparison Y 1 (F x)) = loopPeriod (abelianLatticeLoop Z l) (cupComparison Z 1 x)
    rw [cupComparison_sheafPullback, ← loopPeriod_comp, loopPeriod_eq_of_homotopy H]
  change ((abelianH1Basis Y).baseChange ℂ).equivFun (F.baseChange ℂ z) j = _
  have hz := congrFun (latticeRestriction_abelianPeriodComplexEquiv Z z) l
  change abelianPeriodComplexEquiv Z z (l : Fin (dim Z.left) → ℂ) = complexAbelianPeriod Z z l at hz
  rw [hz]
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    rw [LinearMap.baseChange_tmul, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul]
    rw [hq, ← Rat.cast_smul_eq_qsmul ℂ, smul_eq_mul]
    have he : complexAbelianPeriod Z (c ⊗ₜ x) l = c * (abelianPeriod Z x l : ℂ) := by
      simp [complexAbelianPeriod]
    rw [he, mul_comm]
  | add z w hz hw =>
    simp only [map_add, Pi.add_apply, hz, hw]

set_option maxRecDepth 2048 in
private theorem markedPullback_at_reference {M X : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme M.left) (σ σ₀ : ComplexPoint M)
    (hP : IsProjective (b1_complexFiber A σ).total.hom)
    (φ : ComplexPoint X ≃ₜ ComplexPoint (b1_complexFiber A σ).total)
    (φ₀ : ComplexPoint X ≃ₜ ComplexPoint (b1_complexFiber A σ₀).total)
    (form : degreeOneLatticeHolomorphic (fibreDimension A σ)) :
    let : IsProjective (b1_complexFiber A σ).total.hom := hP
    let : IsIntegral (b1_complexFiber A σ).total.left := b1_baseChange_isIntegral_of_field A σ.left
    let e := φ₀.symm.trans φ
    (markingPullback φ₀).symm (markedPeriodClass A σ hP φ form) =
      (sheafPullbackLinear (X := (b1_complexFiber A σ).total)
        (Y := (b1_complexFiber A σ₀).total) (TopCat.ofHom ⟨e, e.continuous⟩) 1).baseChange ℂ
        ((abelianPeriodComplexEquiv (b1_complexFiber A σ).total).symm form.1) := by
  let : IsProjective (b1_complexFiber A σ).total.hom := hP
  let : IsIntegral (b1_complexFiber A σ).total.left := b1_baseChange_isIntegral_of_field A σ.left
  let Y := (b1_complexFiber A σ).total
  let z : ℂ ⊗[ℚ] HQ Y 1 := (abelianPeriodComplexEquiv Y).symm form.1
  have hmark : markedPeriodClass A σ hP φ form = markingPullback φ z :=
    (markingPullback_apply φ z).symm
  exact (congrArg (markingPullback φ₀).symm hmark).trans
    ((markingPullback_between φ φ₀ z).trans (markingPullback_apply (φ₀.symm.trans φ) z))

/-- A local relative exponential gives the period coordinates at its centre in the
supplied continuous product marking.
Source: Conrad, *Abelian Varieties: Geometry, Parameter Spaces, and Arithmetic* (2005),
§7.1, Def. 7.1.3, and Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1
(both checked against source). -/
theorem periodCoordinatesAt_of_localExponential
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace B] [ChartedSpace E B]
    {M X : Over (Spec ↧ℂ)} [Module.Finite ℚ (HQ X 1)]
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom)
    (φ : ∀ b, ComplexPoint X ≃ₜ ComplexPoint (b1_complexFiber A (q b)).total)
    (Φ : B × ComplexPoint X ≃ₜ PullbackPoints M A q)
    (hΦ : ∀ b y, (Φ (b, y)).1 = (b, relTorus_fibreIncl M A (q b) (φ b y)))
    {U : Set B} (hU : IsOpen U) {centre : U} {r : ℕ} (D : LocalExponential E A q hP centre r) :
    ∃ W : Set B, IsOpen W ∧ centre.1 ∈ W ∧
      ∃ (r' : ℕ) (β : ∀ b : W, Module.Basis (Fin r') ℂ
          (degreeOneLatticeHolomorphic (fibreDimension A (q b))))
        (a : Fin r' → Fin (Module.finrank ℂ (ℂ ⊗[ℚ] HQ X 1)) → B → ℂ),
        (∀ i j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (a i j) W) ∧
        ∀ (b : W) i j,
          a i j b = d1_coord (ℂ ⊗[ℚ] HQ X 1)
            (markedPeriodClass A (q b) (hP b) (φ b) (β b i)) j := by
  let Y₀ := (b1_complexFiber A (q centre)).total
  let : IsProjective Y₀.hom := hP centre
  let : IsIntegral Y₀.left := b1_baseChange_isIntegral_of_field A (q centre).left
  let n := 2 * dim Y₀.left
  let latticeAtCentre : Fin n → fibreLattice A (q centre) (hP centre) := abelianLatticeBasis Y₀
  have hkernel (j : Fin n) :
      D.frame centre ((D.frame centre).symm (latticeAtCentre j)) ∈ fibreLattice A (q centre) (hP centre) := by
    rw [LinearEquiv.apply_symm_apply]
    exact (latticeAtCentre j).2
  choose W hWU s hW hb₀ hs hs₀ hsL using fun j ↦ D.extend_kernel _ (hkernel j)
  let O := U ∩ ⋂ j, W j
  have hO : IsOpen O := hU.inter (isOpen_iInter_of_finite hW)
  have hcentre : centre.1 ∈ O := ⟨centre.2, Set.mem_iInter.mpr hb₀⟩
  obtain ⟨V, hV, hcV, hVO, hjoin⟩ := d1per_exists_joined_nhds E hO hcentre
  have huMem (b : V) : (b : B) ∈ U ∩ ⋂ j, W j := hVO b.2
  let u : V → U := fun b ↦ ⟨b, (huMem b).1⟩
  have hu : Continuous u := continuous_subtype_val.subtype_mk _
  let v₀ : V := ⟨centre, hcV⟩
  have hmem (b : V) (j : Fin n) : b.1 ∈ W j := Set.mem_iInter.mp (huMem b).2 j
  have hlatticeAt (j : Fin n) (b : V) :
      D.frame (u b) (s j b) ∈ fibreLattice A (q b) (hP b) :=
    hsL j b (hmem b j)
  let latticeAt (b : V) (j : Fin n) : fibreLattice A (q b) (hP b) := ⟨D.frame (u b) (s j b), hlatticeAt j b⟩
  have hinit (j : Fin n) : latticeAt v₀ j = latticeAtCentre j := by
    apply Subtype.ext
    change D.frame centre (s j centre) = (latticeAtCentre j).1
    rw [hs₀ j, LinearEquiv.apply_symm_apply]
  let c : (ℂ ⊗[ℚ] HQ X 1) ≃ₗ[ℂ] (Fin n → ℂ) :=
    (markingPullback (φ centre)).symm.trans ((abelianH1Basis Y₀).baseChange ℂ).equivFun
  let P := Pi.basisFun ℂ (Fin r)
  let β (b : V) : Module.Basis (Fin r) ℂ (degreeOneLatticeHolomorphic (fibreDimension A (q b))) :=
    P.dualBasis.map ((D.frame (u b)).symm.dualMap.trans (G32Native.holomorphicTangentDual _))
  have heval (b : V) (i : Fin r) (j : Fin n) :
      ((β b i).1 : DegreeOneLatticeDual (fibreDimension A (q b))) (latticeAt b j).1 = s j b i := by
    change P.dualBasis i ((D.frame (u b)).symm (D.frame (u b) (s j b))) = _
    simp only [LinearEquiv.symm_apply_apply, Module.Basis.dualBasis_apply, P, Pi.basisFun_repr]
  have hrow (b : V) (i : Fin r) (j : Fin n) :
      c (markedPeriodClass A (q b) (hP b) (φ b) (β b i)) j = s j b i := by
    let loop (b' : V) : C(UnitAddCircle, ComplexPoint X) :=
      (⟨(φ b').symm, (φ b').symm.continuous⟩ : C(_, _)).comp
        (fibreLoop A (q b') (hP b') (latticeAt b' j))
    have hsc : Continuous (fun z : V ↦ s j z) :=
      ((hs j).continuousOn.mono (fun z hz ↦ hmem ⟨z, hz⟩ j)).domRestrict
    have hc := continuous_referenceLoops A q hP φ Φ hΦ D u hu
      (fun z : V ↦ s j z) hsc (hlatticeAt j)
    let p : Path v₀ b := ((hjoin b b.2).symm.joined_subtype).somePath
    obtain ⟨H⟩ := endpointLoops_homotopic loop hc p
    let Y := (b1_complexFiber A (q b)).total
    let : IsProjective Y.hom := hP b
    let : IsIntegral Y.left := b1_baseChange_isIntegral_of_field A (q b).left
    let g : C(ComplexPoint X, ComplexPoint Y) := ⟨φ b, (φ b).continuous⟩
    let e := (φ centre).symm.trans (φ b)
    let f : C(ComplexPoint Y₀, ComplexPoint Y) := ⟨e, e.continuous⟩
    have hleft : g.comp (loop v₀) = f.comp (abelianLatticeLoop Y₀ (latticeAtCentre j)) := by
      apply ContinuousMap.ext
      intro t
      change φ b ((φ centre).symm (abelianLatticeLoop Y₀ (latticeAt v₀ j) t)) =
        φ b ((φ centre).symm (abelianLatticeLoop Y₀ (latticeAtCentre j) t))
      rw [hinit j]
    have hright : g.comp (loop b) = abelianLatticeLoop Y (latticeAt b j) :=
      ContinuousMap.ext fun t ↦ (φ b).apply_symm_apply _
    let H' := ((ContinuousMap.Homotopy.refl g).comp H).cast hleft hright
    change ((abelianH1Basis Y₀).baseChange ℂ).equivFun
      ((markingPullback (φ centre)).symm (markedPeriodClass A (q b) (hP b) (φ b) (β b i))) j = _
    rw [markedPullback_at_reference]
    let z := (abelianPeriodComplexEquiv Y).symm (β b i).1
    rw [bettiCoordinate_eq_period_of_loopHomotopy f j (latticeAt b j) H' z]
    change abelianPeriodComplexEquiv Y ((abelianPeriodComplexEquiv Y).symm (β b i).1) (latticeAt b j).1 = _
    rw [LinearEquiv.apply_symm_apply]
    exact heval b i j
  let d := d1_coord (ℂ ⊗[ℚ] HQ X 1)
  let K := (c.symm.trans d).toLinearMap.toContinuousLinearMap
  let a (i : Fin r) (b : B) : Fin (Module.finrank ℂ (ℂ ⊗[ℚ] HQ X 1)) → ℂ :=
    K (fun j ↦ s j b i)
  have hsRow (i : Fin r) : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ω
      (fun b j ↦ s j b i) V := by
    apply contMDiffOn_pi_module_iff.mpr
    intro j
    exact ((contMDiffOn_pi_module_iff.mp (hs j)) i).mono (fun z hz ↦ hmem ⟨z, hz⟩ j)
  have ha (i : Fin r) : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Fin (Module.finrank ℂ (ℂ ⊗[ℚ] HQ X 1)) → ℂ)
      ω (a i) V :=
    K.contMDiff.comp_contMDiffOn (hsRow i)
  refine ⟨V, hV, hcV, r, β, fun i j b ↦ a i b j, fun i j ↦ (contMDiffOn_pi_module_iff.mp (ha i)) j, ?_⟩
  intro b i j
  have h : (fun k ↦ s k b i) = c (markedPeriodClass A (q b) (hP b) (φ b) (β b i)) :=
    funext fun k ↦ (hrow b i k).symm
  change d (c.symm (fun k ↦ s k b i)) j = _
  rw [h, LinearEquiv.symm_apply_apply]

#print axioms bettiCoordinate_eq_period_of_loopHomotopy
#print axioms periodCoordinatesAt_of_localExponential

end HodgeLean.Foundations.Library.Families.RelativeTorusExponential
