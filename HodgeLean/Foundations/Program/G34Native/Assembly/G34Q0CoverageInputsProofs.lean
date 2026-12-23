module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34Q0CoverageInputSteps
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4cPointed
import HodgeLean.Foundations.Program.PrymVariationFramesTransport
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperPresentingTransportProofs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_locIsoOnBase_iff_nonempty_iso_of_field
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible

/-! # Proofs for the three classical inputs of the G34 Q0 unit 8 steps
-/

public section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Library.Families

namespace HodgeLean.Foundations.Program.G34Native.G34Q0Coverage

open G34PaperHmwc G34PaperModuli G34PaperLocalMarkedPeriod

open scoped CategoryTheory.MonObj in
/-- A Weil action fixes the unit point. -/
private theorem weilAct_one_comp {O : Type} [CommRing O] {star : O → O} {sig g d n : ℕ}
    {X : PolarisedAbelianScheme g d n ℂ} (w : WeilModuli.WeilStructure O star sig X) (y : O) :
    letI := X.L.grpObjOverMk
    (1 : ComplexPoint (Over.mk X.f)) ≫
      (Over.homMk (w.act y) (w.act_over y) : Over.mk X.f ⟶ Over.mk X.f) = 1 := by
  letI := X.L.grpObjOverMk
  let a : Over.mk X.f ⟶ Over.mk X.f := Over.homMk (w.act y) (w.act_over y)
  let q : ComplexPoint (Over.mk X.f) := 1 ≫ a
  let points := GoodReductionJacobian.overHomEquivSchemeHomOver
    (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) X.f
  have hq : q * q = q := by
    apply points.injective
    have hm := X.L.overHomToSchemeHomOver_mul (𝟙 (Spec (CommRingCat.of ℂ))) q q
    have hm1 := X.L.overHomToSchemeHomOver_mul (𝟙 (Spec (CommRingCat.of ℂ)))
      (1 : ComplexPoint (Over.mk X.f)) 1
    have hact := w.act_hom y (𝟙 (Spec (CommRingCat.of ℂ))) (points 1) (points 1)
    change points (q * q) = X.L.mul (𝟙 _) (points q) (points q) at hm
    change points (1 * 1) = X.L.mul (𝟙 _) (points 1) (points 1) at hm1
    have hpq : points q = CerednikDrinfeld.QM.pushPt (w.act y) (w.act_over y) (points 1) := rfl
    rw [hm, hpq, ← hact, ← hm1, mul_one]
  exact mul_left_cancel (hq.trans (mul_one q).symm)

open scoped CategoryTheory.MonObj in
open TopologicalSpace in
/-- The ordered framed fibre is pointed by its identification with the theta fibre. -/
private theorem markedFibres_objIso_one {n : ℕ} (D : MarkedFibres n) (m : wtr_Domain 4) :
    letI := (D.obj m).L.grpObjOverMk
    (1 : ComplexPoint (Over.mk (D.obj m).f)) ≫ (D.objIso m).hom = 1 := by
  letI := (D.obj m).L.grpObjOverMk
  let V := boundary_g34_universalFamily.univ m
  have hone : (1 : ComplexPoint (Over.mk (D.obj m).f)).left =
      ((D.obj m).L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1 :=
    congrArg Subtype.val ((D.obj m).L.overHomToSchemeHomOver_one (𝟙 (Spec (CommRingCat.of ℂ))))
  apply Over.OverMorphism.ext
  rw [Over.comp_left, hone]
  have hz : G34PaperHmwcContinuity.graphPeriodPoint m 0 0 = (1 : ComplexPoint V.X) := by
    rw [G34PaperHmwcContinuity.graphPeriodPoint_eq_abelianLatticeLoop]
    change Additive.toMul (oneParameterSubgroup V.X (dim V.X.left) _ 0) =
      Additive.toMul 0
    exact congrArg Additive.toMul (map_zero _)
  have hz' := congrArg Over.Hom.left hz
  simp only [G34PaperHmwcContinuity.graphPeriodPoint, Complex.ofReal_zero, zero_smul] at hz'
  exact (D.zero m).trans hz'

/-- The basis semicharacter is invariant under a change of lattice coordinates that sends the
chosen integral basis to the chosen integral basis. -/
private theorem b5_chi_compl_of_basis {L₁ L₂ : Type*} [AddCommGroup L₁] [Module.Finite ℤ L₁]
    [Module.Free ℤ L₁] [AddCommGroup L₂] [Module.Finite ℤ L₂] [Module.Free ℤ L₂]
    (ψ : L₁ ≃ₗ[ℤ] L₂) (hr : Module.finrank ℤ L₁ = Module.finrank ℤ L₂)
    (hψ : ∀ i, ψ (Module.finBasis ℤ L₁ i) = Module.finBasis ℤ L₂ (Fin.cast hr i))
    (Q : LinearMap.BilinForm ℤ L₁) (l : L₁) :
    b5_chi L₂ (Q.compl₁₂ ψ.symm.toLinearMap ψ.symm.toLinearMap) (ψ l) = b5_chi L₁ Q l := by
  have hb : (Module.finBasis ℤ L₁).map ψ =
      (Module.finBasis ℤ L₂).reindex (finCongr hr).symm := by
    ext i
    simp [hψ]
  have hrep : ∀ i, (Module.finBasis ℤ L₂).repr (ψ l) (Fin.cast hr i) =
      (Module.finBasis ℤ L₁).repr l i := by
    intro i
    have h := congrArg (fun b : Module.Basis _ ℤ L₂ ↦ b.repr (ψ l) i) hb
    simpa [Module.Basis.map_repr, Module.Basis.repr_reindex_apply] using h.symm
  have hQ : ∀ i j, Q.compl₁₂ ψ.symm.toLinearMap ψ.symm.toLinearMap
      (Module.finBasis ℤ L₂ (Fin.cast hr i)) (Module.finBasis ℤ L₂ (Fin.cast hr j)) =
        Q (Module.finBasis ℤ L₁ i) (Module.finBasis ℤ L₁ j) := by
    intro i j
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, ← hψ, LinearEquiv.symm_apply_apply]
  have href : b5_refinement L₂ (Q.compl₁₂ ψ.symm.toLinearMap ψ.symm.toLinearMap) (ψ l) =
      b5_refinement L₁ Q l := by
    unfold b5_refinement
    symm
    refine Fintype.sum_equiv (finCongr hr) _ _ fun i ↦ ?_
    refine Fintype.sum_equiv (finCongr hr) _ _ fun j ↦ ?_
    simp only [finCongr_apply, Fin.cast_lt_cast, hrep, hQ]
  unfold b5_chi
  rw [href]

/-- Proofs for a marking of the paper fibre at the classifying point of a period `m`
whose cover filtration is the graph of `m` in its own coordinates.
Source: G34 v1.5, §2.1 `subsec:moduli` and proof of Theorem `thm:transfer`, TeX 149–150 and 371
(checked against source). -/
theorem paperPoint_exists_periodMarking_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w)) (m : wtr_Domain 4) :
    ∃ mark : PaperFibreMarking K D hn (K.paperPoint D hc m),
      letI : IsIntegral (paperFibre K D hn (K.paperPoint D hc m)).left :=
        b1_baseChange_isIntegral_of_field (K.paperFamily D hn) (K.paperPoint D hc m).left
      letI := mark.projective
      mark.uniformization.filtration = (BoundaryPeriodTorus.filtration m).map
        (mark.coordinates.toIntLinearEquiv.toLinearMap.baseChange ℂ) := by
  open G34Q0CoverageInputSteps ThetaAmpleComparison HodgeLean.Adapters
    G34PaperHmwcContinuity BoundaryPeriodTorus CategoryTheory.MonObj in
  classical
  -- The theta fibre and the comparison `paperIso` with the paper fibre.
  let V := boundary_g34_universalFamily.univ m
  have : IsIntegral V.X.left := V.integral
  have : Smooth V.X.hom := V.smooth
  have : IsProjective V.X.hom := V.projective
  obtain ⟨hcl, hfib⟩ := paperPoint_objPair_fibreIso K D hn hc m
  set pI := K.paperIso D hn hc m with hpI
  let P : PaperFibrePresentation K D (K.paperPoint D hc m) :=
    ⟨objPair D.obj D.thetaType D.w m, hcl⟩
  have : IsIso pI.hom.left := ((Over.forget _).mapIso pI).isIso_hom
  have : IsIso pI.inv.left := ((Over.forget _).mapIso pI).isIso_inv
  have : IsIntegral (paperFibre K D hn (K.paperPoint D hc m)).left :=
    b1_baseChange_isIntegral_of_field (K.paperFamily D hn) (K.paperPoint D hc m).left
  have : Smooth (paperFibre K D hn (K.paperPoint D hc m)).hom := by
    rw [← Over.w pI.hom]
    infer_instance
  have hproj : IsProjective (paperFibre K D hn (K.paperPoint D hc m)).hom :=
    paperPoint_fibre_isProjective K D hn hc m
  have : IsMonHom pI.hom := paperIso_isMonHom K D hn hc m
  have hfhom : (P.fibreIso hn).hom = pI.hom ≫ (D.objIso m).inv := by
    have h : (P.fibreIso hn).hom ≫ (D.objIso m).hom = pI.hom := congrArg Iso.hom hfib
    exact (Iso.eq_comp_inv _).2 h
  have hfinv : (P.fibreIso hn).inv = (D.objIso m).hom ≫ pI.inv := by
    have h : (D.objIso m).inv ≫ (P.fibreIso hn).inv = pI.inv := congrArg Iso.inv hfib
    exact (Iso.inv_comp_eq _).1 h
  have hinv : ∀ z, Point.map pI.inv (Point.map pI.hom z) = z := by
    intro z
    change (z ≫ pI.hom) ≫ pI.inv = z
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- L1.2 on the theta fibre, L1.1(a) along `paperIso.symm`, L1.1(b) along `paperIso`.
  obtain ⟨u, ν, t, Q, hQ, e, b, hrank, hν, hpol, hshift, hcov, he, hb, hJ, hfilt⟩ :=
    exists_graphMarkedThetaModel_filtration m
  obtain ⟨u', ψ, A, hfilt', hA, hcoverA, hr, hψ⟩ := exists_markedUniformization_of_iso pI.symm u
  obtain ⟨φ, hφ⟩ := exists_abelianPeriodLattice_equiv_of_iso pI
  let marking := weilPeriodIntegralMarking 3 1 (by norm_num) boundary_g34_universalFamily.univ
    boundary_g34_universalFamily_fibres m
  let lat : weil_period_Lattice (Fin 4 ⊕ Fin 4) ≃+
      abelianPeriodLattice (paperFibre K D hn (K.paperPoint D hc m)) :=
    marking.trans φ.symm
  have hgpp (l : weil_period_Lattice (Fin 4 ⊕ Fin 4)) (r : ℝ) :
      graphPeriodPoint m r l = abelianLatticeLoop V.X (marking l) r :=
    graphPeriodPoint_eq_abelianLatticeLoop m r l
  have hloop (l : weil_period_Lattice (Fin 4 ⊕ Fin 4)) (r : ℝ) :
      Point.map pI.inv (graphPeriodPoint m r l) =
        abelianLatticeLoop (paperFibre K D hn (K.paperPoint D hc m)) (lat l) r := by
    have h := hφ (lat l) r
    have h2 : φ (lat l) = marking l := φ.apply_symm_apply _
    rw [h2] at h
    rw [hgpp, ← h]
    exact hinv _
  -- The cover cycles.
  have hlat0 (l : weil_period_Lattice (Fin 4 ⊕ Fin 4)) :
      b5_lattice _ u.filtration (ν l) = t (graphPeriodShift m l) := by
    simpa only [zero_add, map_zero] using (hshift 0 l).symm
  have hcc (l : weil_period_Lattice (Fin 4 ⊕ Fin 4)) (r : ℝ) :
      u'.cover ((r : ℂ) • b5_lattice _ u'.filtration (ψ (ν l))) =
        abelianLatticeLoop (paperFibre K D hn (K.paperPoint D hc m)) (lat l) r := by
    rw [← hA, ← map_smul, hcoverA, hlat0, ← map_smul, hcov]
    exact hloop l r
  -- The level points.
  have hlev (i : Fin (2 * 8)) :
      Point.map (P.fibreIso hn).inv (Over.homMk ((D.obj m).P i).1 ((D.obj m).P i).2) =
        abelianLatticeLoop (paperFibre K D hn (K.paperPoint D hc m))
          (lat (Pi.basisFun ℤ ((Fin 4 ⊕ Fin 4) × Fin 2) (Fintype.equivOfCardEq (by decide) i)))
          (((n : ℝ)⁻¹ : ℝ) : UnitAddCircle) := by
    rw [hfinv]
    change ((Over.homMk ((D.obj m).P i).1 ((D.obj m).P i).2 :
        ComplexPoint (Over.mk (D.obj m).f)) ≫ (D.objIso m).hom ≫ pI.inv) = _
    rw [← Category.assoc]
    change Point.map pI.inv (Point.map (D.objIso m).hom _) = _
    rw [markedFibres_level_eq_graphPeriodPoint D m i]
    exact hloop _ _
  -- The generator through L1.3 (order, both steps).
  letI gD : GrpObj (Over.mk (D.obj m).f) := (D.obj m).L.grpObjOverMk
  let a : Over.mk (D.obj m).f ⟶ Over.mk (D.obj m).f :=
    Over.homMk ((D.w m).act ⟨0, 1⟩) ((D.w m).act_over ⟨0, 1⟩)
  let fθ : V.X ⟶ V.X := (D.objIso m).inv ≫ a ≫ (D.objIso m).hom
  have ho := markedFibres_objIso_one D m
  have ha1 : (1 : ComplexPoint (Over.mk (D.obj m).f)) ≫ a = 1 := weilAct_one_comp (D.w m) _
  have hfθ1 : Point.map fθ 1 = 1 := by
    have hi : (1 : ComplexPoint V.X) ≫ (D.objIso m).inv = 1 := (Iso.comp_inv_eq _).2 ho.symm
    change (1 : ComplexPoint V.X) ≫ (D.objIso m).inv ≫ a ≫ (D.objIso m).hom = 1
    rw [← Category.assoc, hi, ← Category.assoc, ha1, ho]
  have : IsMonHom fθ := G34PaperModuliU4cPointed.isMonHom_of_pointed fθ hfθ1
  obtain ⟨ρ', hρ'⟩ := exists_latticeHom_of_isMonHom fθ
  have hgen := graphPeriodPoint_generator_eq_omega m fθ (D.generator m)
    (fun l ↦ marking.symm (ρ' (marking l))) (by
      intro l r
      rw [hgpp, hgpp, hρ', AddEquiv.apply_symm_apply])
  have hfθ (l : weil_period_Lattice (Fin 4 ⊕ Fin 4)) (r : ℝ) :
      Point.map fθ (graphPeriodPoint m r l) =
        graphPeriodPoint m r ((weil_period_omega : _ →ₗ[ℤ] _) l) := by
    rw [← hgen l, hgpp, hgpp, hρ', AddEquiv.apply_symm_apply]
  have hconj : (P.fibreIso hn).hom ≫ a ≫ (P.fibreIso hn).inv = pI.hom ≫ fθ ≫ pI.inv := by
    rw [hfhom, hfinv]
    change (pI.hom ≫ (D.objIso m).inv) ≫ a ≫ (D.objIso m).hom ≫ pI.inv =
      pI.hom ≫ ((D.objIso m).inv ≫ a ≫ (D.objIso m).hom) ≫ pI.inv
    simp only [Category.assoc]
  have hord (l : weil_period_Lattice (Fin 4 ⊕ Fin 4)) :
      (fun s : UnitAddCircle ↦ Point.map ((P.fibreIso hn).hom ≫ a ≫ (P.fibreIso hn).inv)
        (abelianLatticeLoop (paperFibre K D hn (K.paperPoint D hc m)) (lat l) s)) =
      fun s ↦ abelianLatticeLoop (paperFibre K D hn (K.paperPoint D hc m))
        (lat ((weil_period_omega : _ →ₗ[ℤ] _) l)) s := by
    funext s
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective s
    rw [hconj, ← hloop l r, ← hloop _ r, ← hfθ]
    change ((graphPeriodPoint m r l ≫ pI.inv) ≫ pI.hom ≫ fθ ≫ pI.inv) =
      (graphPeriodPoint m r l ≫ fθ) ≫ pI.inv
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  -- The cubic line: L1.4 on the theta fibre, carried to the paper fibre by L1.1(c).
  obtain ⟨hriem, -, ⟨hcf⟩⟩ := graphMarkedThetaModel_cubicLine D m u Q hQ e b he hJ
  let χ := -b52_translationCharacter (Fin u.rank → ℤ) u.filtration u.weightOne (3 • Q) 1 0
  let χ' : AddChar (Fin u'.rank → ℤ) ℂ := χ.compAddMonoidHom ψ.symm.toLinearMap.toAddMonoidHom
  have hχ' (l : Fin u.rank → ℤ) :
      χ' (ψ l) * (b5_chi _ ((3 • Q).compl₁₂ ψ.symm.toLinearMap ψ.symm.toLinearMap) (ψ l) : ℂ) =
        χ l * (b5_chi _ (3 • Q) l : ℂ) := by
    rw [b5_chi_compl_of_basis ψ hr hψ]
    simp only [χ', AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hcomp : pI.hom.left ≫ (D.objIso m).inv.left = (P.fibreIso hn).hom.left := by
    rw [hfhom, Over.comp_left]
  have hL : Nonempty ((Scheme.Modules.pullback pI.symm.inv.left).obj
      ((Scheme.Modules.pullback (D.objIso m).inv.left).obj (D.obj m).pol) ≅
      (Scheme.Modules.pullback (P.fibreIso hn).hom.left).obj P.pair.1.val.pol) :=
    ⟨(Scheme.Modules.pullbackComp pI.hom.left (D.objIso m).inv.left).app _ ≪≫
      (Scheme.Modules.pullbackCongr hcomp).app _⟩
  have hcubic := hasCharacterFactorCoordinates_of_iso pI.symm ψ A hA hcoverA hL χ' hχ' hcf
  -- The Riemann form in the transported coordinates.
  have hriem' : b2_IsRiemannForm (Fin u'.rank → ℤ) u'.filtration
      ((3 • Q).compl₁₂ ψ.symm.toLinearMap ψ.symm.toLinearMap) := by
    have h := b63e_riemann_comap ψ.symm u.filtration (3 • Q) hriem
    have hF : u'.filtration = u.filtration.comap (ψ.symm.toLinearMap.baseChange ℂ) := by
      rw [hfilt', ← LinearEquiv.coe_baseChange, Submodule.map_equiv_eq_comap_symm,
        ← LinearEquiv.baseChange_symm, LinearEquiv.coe_baseChange]
    rw [hF]
    exact h
  -- The filtration of the transported cover in the composite coordinates.
  have hlin : (ν.trans ψ).toAddEquiv.toIntLinearEquiv.toLinearMap =
      ψ.toLinearMap ∘ₗ ν.toLinearMap := LinearMap.ext fun _ ↦ rfl
  have hfiltc : u'.filtration = (filtration m).map
      ((ν.trans ψ).toAddEquiv.toIntLinearEquiv.toLinearMap.baseChange ℂ) := by
    rw [hlin, LinearMap.baseChange_comp, Submodule.map_comp, ← hfilt, ← hfilt']
  refine ⟨{ presentation := P
            projective := hproj
            lattice := lat
            uniformization := u'
            coordinates := (ν.trans ψ).toAddEquiv
            coverCycles := fun l r ↦ hcc l r
            order := fun l ↦ hord l
            level := fun i ↦ hlev i
            form := (3 • Q).compl₁₂ ψ.symm.toLinearMap ψ.symm.toLinearMap
            character := χ'
            riemann := hriem'
            cubic := hcubic
            polarization := ?_
            refinement := ?_ }, hfiltc⟩
  · intro l l'
    change (3 • Q) (ψ.symm (ψ (ν l))) (ψ.symm (ψ (ν l'))) = _
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hpol, nsmul_eq_mul]
    push_cast
    rfl
  · intro l
    change χ' (ψ (ν l)) * (b5_chi _ ((3 • Q).compl₁₂ ψ.symm.toLinearMap ψ.symm.toLinearMap)
      (ψ (ν l)) : ℂ) = _
    rw [hχ']
    exact graphMarkedThetaModel_refinement m u ν hrank hν Q hpol l

/-- Proofs for the Weil-pair isomorphism between the fibre of `D` at a period `τ` and
the presenting pair of any paper-fibre marking whose cover filtration is the graph of `τ`.
Source: G34 v1.5, Definition `def:weiltype` and §2.1 `subsec:moduli`, TeX 139–141 and
149–151 (checked against source); Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed.
(2004), Proposition 1.2.1 and Appell–Humbert Theorem 2.2.3 (checked against source). -/
theorem objPair_weilIso_of_periodMarking_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n) {x : ComplexPoint (K.paper D)}
    (mark : PaperFibreMarking K D hn x) (τ : wtr_Domain 4)
    (hτ : letI : IsIntegral (paperFibre K D hn x).left :=
        b1_baseChange_isIntegral_of_field (K.paperFamily D hn) x.left
      letI := mark.projective
      mark.uniformization.filtration = (BoundaryPeriodTorus.filtration τ).map
        (mark.coordinates.toIntLinearEquiv.toLinearMap.baseChange ℂ)) :
    WeilModuli.WeilStructure.Iso (objPair D.obj D.thetaType D.w τ).2
      mark.presentation.pair.2 := by
  open G34Q0CoverageInputSteps ThetaAmpleComparison HodgeLean.Adapters TopologicalSpace
    G34PaperHmwcContinuity BoundaryPeriodTorus CategoryTheory.MonObj in
  classical
  -- The theta fibre at `τ` and the paper fibre at `x`.
  let V := boundary_g34_universalFamily.univ τ
  have : IsIntegral V.X.left := V.integral
  have : Smooth V.X.hom := V.smooth
  have : IsProjective V.X.hom := V.projective
  have : IsIntegral (paperFibre K D hn x).left :=
    b1_baseChange_isIntegral_of_field (K.paperFamily D hn) x.left
  have := mark.projective
  let fI := mark.presentation.fibreIso hn
  letI gP : GrpObj (Over.mk mark.presentation.pair.1.val.f) :=
    mark.presentation.pair.1.val.L.grpObjOverMk
  letI gD : GrpObj (Over.mk (D.obj τ).f) := (D.obj τ).L.grpObjOverMk
  -- L1.2 on the theta fibre at `τ`, and the change of lattice coordinates to the marking.
  obtain ⟨u, ν, t, Q, hQ, eθ, b, hrank, hν, hQE, hshift, hcov, he, -, hJ, hfilt⟩ :=
    exists_graphMarkedThetaModel_filtration τ
  let φ : (Fin u.rank → ℤ) ≃ₗ[ℤ] (Fin mark.uniformization.rank → ℤ) :=
    ν.symm.trans mark.coordinates.toIntLinearEquiv
  have h2 (l : weil_period_Lattice (Fin 4 ⊕ Fin 4)) : φ (ν l) = mark.coordinates l := by
    first
      | exact congrArg (⇑mark.coordinates.toIntLinearEquiv) (ν.symm_apply_apply l)
      | simp [φ]
  have hsymm (l : weil_period_Lattice (Fin 4 ⊕ Fin 4)) : φ.symm (mark.coordinates l) = ν l := by
    rw [← h2 l, LinearEquiv.symm_apply_apply]
  have hτ' : mark.uniformization.filtration = (BoundaryPeriodTorus.filtration τ).map
      (mark.coordinates.toIntLinearEquiv.toLinearMap.baseChange ℂ) := hτ
  have hlin : mark.coordinates.toIntLinearEquiv.toLinearMap = φ.toLinearMap ∘ₗ ν.toLinearMap :=
    LinearMap.ext fun l ↦ (h2 l).symm
  have hφ : mark.uniformization.filtration = u.filtration.map (φ.toLinearMap.baseChange ℂ) := by
    rw [hτ', hlin, LinearMap.baseChange_comp, Submodule.map_comp, ← hfilt]
  -- L2.1 and the algebraization of the cover bijection.
  obtain ⟨A, Φ, hA, hΦ, hΦh, hΦs⟩ :=
    exists_coverEquiv_of_filtration_map u mark.uniformization φ hφ
  obtain ⟨g, hg, -⟩ :=
    HodgeLean.Foundations.iso_of_holomorphic_bijection V.X (paperFibre K D hn x) Φ hΦh hΦs
  have hgpt (p : ComplexPoint V.X) : Point.map g.hom p = Φ p := congrFun hg p
  -- The graph period loops go to the marked loops.
  have hlat0 (l : weil_period_Lattice (Fin 4 ⊕ Fin 4)) :
      b5_lattice _ u.filtration (ν l) = t (graphPeriodShift τ l) := by
    simpa only [zero_add, map_zero] using (hshift 0 l).symm
  have hΦloop (l : weil_period_Lattice (Fin 4 ⊕ Fin 4)) (r : ℝ) :
      Φ (graphPeriodPoint τ r l) =
        abelianLatticeLoop (paperFibre K D hn x) (mark.lattice l) r := by
    have h1 : u.cover ((r : ℂ) • b5_lattice _ u.filtration (ν l)) = graphPeriodPoint τ r l := by
      rw [hlat0, ← map_smul]
      exact hcov _
    rw [← h1, hΦ, map_smul, hA, h2]
    exact mark.coverCycles l r
  -- Unit points.
  have hz : graphPeriodPoint τ 0 0 = (1 : ComplexPoint V.X) := by
    rw [graphPeriodPoint_eq_abelianLatticeLoop]
    change Additive.toMul (oneParameterSubgroup V.X (dim V.X.left) _ 0) =
      Additive.toMul 0
    exact congrArg Additive.toMul (map_zero _)
  have hY0 : abelianLatticeLoop (paperFibre K D hn x) (mark.lattice 0)
      ((0 : ℝ) : UnitAddCircle) = 1 := by
    change Additive.toMul (oneParameterSubgroup (paperFibre K D hn x)
      (dim (paperFibre K D hn x).left) _ 0) = Additive.toMul 0
    exact congrArg Additive.toMul (map_zero _)
  have hΦ1 : Φ 1 = 1 := by
    rw [← hz, hΦloop]
    exact hY0
  have hg1 : (1 : ComplexPoint V.X) ≫ g.hom = 1 := (hgpt 1).trans hΦ1
  have hhi (q : ComplexPoint (Over.mk mark.presentation.pair.1.val.f)) :
      Point.map fI.hom (Point.map fI.inv q) = q := by
    change (q ≫ fI.inv) ≫ fI.hom = q
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hfi1 : (1 : ComplexPoint (Over.mk mark.presentation.pair.1.val.f)) ≫ fI.inv = 1 := by
    have h := G34PaperPresentingTransport.paperPresenting_fibreIso_inv_mul hn mark.presentation 1 1
    rw [_root_.mul_one] at h
    exact mul_left_cancel (h.symm.trans (_root_.mul_one _).symm)
  have hf1 : (1 : ComplexPoint (paperFibre K D hn x)) ≫ fI.hom = 1 := by
    have h := hhi 1
    rw [show Point.map fI.inv (1 : ComplexPoint (Over.mk mark.presentation.pair.1.val.f)) = 1
      from hfi1] at h
    exact h
  have ho := markedFibres_objIso_one D τ
  have hoi : (1 : ComplexPoint V.X) ≫ (D.objIso τ).inv = 1 := (Iso.comp_inv_eq _).2 ho.symm
  -- The pair isomorphism.
  let k : Over.mk (D.obj τ).f ≅ paperFibre K D hn x := D.objIso τ ≪≫ g
  let e' : Over.mk (D.obj τ).f ≅ Over.mk mark.presentation.pair.1.val.f := k ≪≫ fI
  have hcomp3 (q : ComplexPoint (Over.mk (D.obj τ).f)) :
      q ≫ e'.hom = ((q ≫ (D.objIso τ).hom) ≫ g.hom) ≫ fI.hom := by
    simp only [e', k, Iso.trans_hom, Category.assoc]
  -- L2.3(a): the unit section.
  have honeX : (1 : ComplexPoint (Over.mk (D.obj τ).f)).left =
      ((D.obj τ).L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1 :=
    congrArg Subtype.val ((D.obj τ).L.overHomToSchemeHomOver_one (𝟙 (Spec (CommRingCat.of ℂ))))
  have honeP : (1 : ComplexPoint (Over.mk mark.presentation.pair.1.val.f)).left =
      (mark.presentation.pair.1.val.L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1 :=
    congrArg Subtype.val
      (mark.presentation.pair.1.val.L.overHomToSchemeHomOver_one (𝟙 (Spec (CommRingCat.of ℂ))))
  have he'1 : (1 : ComplexPoint (Over.mk (D.obj τ).f)) ≫ e'.hom = 1 := by
    rw [hcomp3, ho, hg1, hf1]
  have h1 : ((D.obj τ).L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1 ≫ e'.hom.left =
      (mark.presentation.pair.1.val.L.one (𝟙 (Spec (CommRingCat.of ℂ)))).1 := by
    rw [← honeX, ← honeP]
    exact congrArg CommaMorphism.left he'1
  -- L2.3(a): the level points.
  have hP : ∀ i, ((D.obj τ).P i).1 ≫ e'.hom.left = (mark.presentation.pair.1.val.P i).1 := by
    intro i
    have hl : (Over.homMk ((D.obj τ).P i).1 ((D.obj τ).P i).2 :
          ComplexPoint (Over.mk (D.obj τ).f)) ≫ (D.objIso τ).hom =
        graphPeriodPoint τ ((n : ℝ)⁻¹)
          (Pi.basisFun ℤ ((Fin 4 ⊕ Fin 4) × Fin 2) (Fintype.equivOfCardEq (by decide) i)) :=
      markedFibres_level_eq_graphPeriodPoint D τ i
    have hm : Point.map fI.inv (Over.homMk (mark.presentation.pair.1.val.P i).1
          (mark.presentation.pair.1.val.P i).2) =
        abelianLatticeLoop (paperFibre K D hn x) (mark.lattice
          (Pi.basisFun ℤ ((Fin 4 ⊕ Fin 4) × Fin 2) (Fintype.equivOfCardEq (by decide) i)))
          (((n : ℝ)⁻¹ : ℝ) : UnitAddCircle) :=
      mark.level i
    have h3 : graphPeriodPoint τ ((n : ℝ)⁻¹)
          (Pi.basisFun ℤ ((Fin 4 ⊕ Fin 4) × Fin 2) (Fintype.equivOfCardEq (by decide) i)) ≫
          g.hom =
        Point.map fI.inv (Over.homMk (mark.presentation.pair.1.val.P i).1
          (mark.presentation.pair.1.val.P i).2) :=
      (hgpt _).trans ((hΦloop _ _).trans hm.symm)
    have hpt : (Over.homMk ((D.obj τ).P i).1 ((D.obj τ).P i).2 :
          ComplexPoint (Over.mk (D.obj τ).f)) ≫ e'.hom =
        Over.homMk (mark.presentation.pair.1.val.P i).1 (mark.presentation.pair.1.val.P i).2 := by
      rw [hcomp3, hl, h3]
      exact hhi _
    exact congrArg CommaMorphism.left hpt
  -- L2.3(b): the generator, through L1.3 (order) on the theta side and `mark.order`.
  let a : Over.mk (D.obj τ).f ⟶ Over.mk (D.obj τ).f :=
    Over.homMk ((D.w τ).act ⟨0, 1⟩) ((D.w τ).act_over ⟨0, 1⟩)
  let a' : Over.mk mark.presentation.pair.1.val.f ⟶ Over.mk mark.presentation.pair.1.val.f :=
    Over.homMk (mark.presentation.pair.2.act ⟨0, 1⟩) (mark.presentation.pair.2.act_over ⟨0, 1⟩)
  have ha1 : (1 : ComplexPoint (Over.mk (D.obj τ).f)) ≫ a = 1 := weilAct_one_comp (D.w τ) _
  have ha'1 : (1 : ComplexPoint (Over.mk mark.presentation.pair.1.val.f)) ≫ a' = 1 :=
    weilAct_one_comp mark.presentation.pair.2 _
  let fθ : V.X ⟶ V.X := (D.objIso τ).inv ≫ a ≫ (D.objIso τ).hom
  have hfθ1 : Point.map fθ 1 = 1 := by
    change (1 : ComplexPoint V.X) ≫ (D.objIso τ).inv ≫ a ≫ (D.objIso τ).hom = 1
    rw [← Category.assoc, hoi, ← Category.assoc, ha1, ho]
  have : IsMonHom fθ := G34PaperModuliU4cPointed.isMonHom_of_pointed fθ hfθ1
  let marking := weilPeriodIntegralMarking 3 1 (by norm_num) boundary_g34_universalFamily.univ
    boundary_g34_universalFamily_fibres τ
  have hgpp (l : weil_period_Lattice (Fin 4 ⊕ Fin 4)) (r : ℝ) :
      graphPeriodPoint τ r l = abelianLatticeLoop V.X (marking l) r :=
    graphPeriodPoint_eq_abelianLatticeLoop τ r l
  obtain ⟨ρ', hρ'⟩ := exists_latticeHom_of_isMonHom fθ
  have hgenθ := graphPeriodPoint_generator_eq_omega τ fθ (D.generator τ)
    (fun l ↦ marking.symm (ρ' (marking l))) (by
      intro l r
      rw [hgpp, hgpp, hρ', AddEquiv.apply_symm_apply])
  have hfθ (l : weil_period_Lattice (Fin 4 ⊕ Fin 4)) (r : ℝ) :
      Point.map fθ (graphPeriodPoint τ r l) =
        graphPeriodPoint τ r ((weil_period_omega : _ →ₗ[ℤ] _) l) := by
    rw [← hgenθ l, hgpp, hgpp, hρ', AddEquiv.apply_symm_apply]
  let f₁ : V.X ⟶ paperFibre K D hn x := fθ ≫ g.hom
  let g₁ : V.X ⟶ paperFibre K D hn x := g.hom ≫ fI.hom ≫ a' ≫ fI.inv
  have hf₁1 : Point.map f₁ 1 = 1 := by
    change (1 : ComplexPoint V.X) ≫ fθ ≫ g.hom = 1
    rw [← Category.assoc, show (1 : ComplexPoint V.X) ≫ fθ = 1 from hfθ1, hg1]
  have hg₁1 : Point.map g₁ 1 = 1 := by
    change (1 : ComplexPoint V.X) ≫ g.hom ≫ fI.hom ≫ a' ≫ fI.inv = 1
    rw [← Category.assoc, hg1, ← Category.assoc, hf1, ← Category.assoc, ha'1, hfi1]
  have : IsMonHom f₁ := G34PaperModuliU4cPointed.isMonHom_of_pointed f₁ hf₁1
  have : IsMonHom g₁ := G34PaperModuliU4cPointed.isMonHom_of_pointed g₁ hg₁1
  have hord : ∀ l, (fun s : UnitAddCircle ↦ Point.map (fI.hom ≫ a' ≫ fI.inv)
        (abelianLatticeLoop (paperFibre K D hn x) (mark.lattice l) s)) =
      fun s ↦ abelianLatticeLoop (paperFibre K D hn x)
        (mark.lattice ((weil_period_omega : _ →ₗ[ℤ] _) l)) s :=
    mark.order
  have hloops : ∀ (l : abelianPeriodLattice V.X) (s : UnitAddCircle),
      Point.map f₁ (abelianLatticeLoop V.X l s) = Point.map g₁ (abelianLatticeLoop V.X l s) := by
    intro l s
    obtain ⟨l₀, rfl⟩ := marking.surjective l
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective s
    rw [← hgpp l₀ r]
    have hA1 : Point.map f₁ (graphPeriodPoint τ r l₀) =
        Φ (Point.map fθ (graphPeriodPoint τ r l₀)) := by
      rw [← hgpt]
      exact (Category.assoc _ fθ g.hom).symm
    have hB1 : Point.map g₁ (graphPeriodPoint τ r l₀) =
        Point.map (fI.hom ≫ a' ≫ fI.inv) (Φ (graphPeriodPoint τ r l₀)) := by
      rw [← hgpt]
      exact (Category.assoc _ g.hom _).symm
    rw [hA1, hB1, hfθ, hΦloop, hΦloop]
    exact (congrFun (hord l₀) r).symm
  have hpm := point_map_eq_of_latticeLoops f₁ g₁ hloops
  have hgen : ∀ p : ComplexPoint (Over.mk (D.obj τ).f),
      Point.map (a ≫ e'.hom) p = Point.map (e'.hom ≫ a') p := by
    intro p
    have h : (p ≫ (D.objIso τ).hom) ≫ fθ ≫ g.hom =
        (p ≫ (D.objIso τ).hom) ≫ g.hom ≫ fI.hom ≫ a' ≫ fI.inv :=
      congrFun hpm (p ≫ (D.objIso τ).hom)
    have h' := congrArg (fun q ↦ q ≫ fI.hom) h
    simp only [fθ, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
      Category.comp_id] at h'
    change p ≫ a ≫ e'.hom = p ≫ e'.hom ≫ a'
    simp only [e', k, Iso.trans_hom, Category.assoc]
    exact h'
  -- L2.3(a): the polarization, by L1.4 (cubic) carried along `g` with L1.1(c), then L2.3(c).
  obtain ⟨-, -, ⟨hcf⟩⟩ := graphMarkedThetaModel_cubicLine D τ u Q hQ eθ b he hJ
  let χ := -b52_translationCharacter (Fin u.rank → ℤ) u.filtration u.weightOne (3 • Q) 1 0
  have hform : (3 • Q).compl₁₂ φ.symm.toLinearMap φ.symm.toLinearMap = mark.form := by
    refine LinearMap.ext fun y ↦ LinearMap.ext fun y' ↦ ?_
    obtain ⟨l, rfl⟩ := mark.coordinates.surjective y
    obtain ⟨l', rfl⟩ := mark.coordinates.surjective y'
    rw [mark.polarization l l']
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, hsymm, LinearMap.smul_apply, hQE]
    rw [nsmul_eq_mul]
    push_cast
    try rfl
  have href := graphMarkedThetaModel_refinement τ u ν hrank hν Q hQE
  have hχ (l : Fin u.rank → ℤ) :
      mark.character (φ l) *
          (b5_chi _ ((3 • Q).compl₁₂ φ.symm.toLinearMap φ.symm.toLinearMap) (φ l) : ℂ) =
        χ l * (b5_chi _ (3 • Q) l : ℂ) := by
    obtain ⟨l₀, rfl⟩ := ν.surjective l
    rw [hform, h2, mark.refinement l₀]
    exact (href l₀).symm
  let Lm := (Scheme.Modules.pullback (D.objIso τ).inv.left).obj (D.obj τ).pol
  let Lb := (Scheme.Modules.pullback k.inv.left).obj (D.obj τ).pol
  have hLb : Nonempty ((Scheme.Modules.pullback g.inv.left).obj Lm ≅ Lb) :=
    ⟨(Scheme.Modules.pullbackComp g.inv.left (D.objIso τ).inv.left).app (D.obj τ).pol⟩
  obtain ⟨hcb⟩ := hasCharacterFactorCoordinates_of_iso g φ A hA
    (fun z ↦ (hΦ z).symm.trans (hgpt _).symm) hLb mark.character hχ hcf
  rw [hform] at hcb
  obtain ⟨hca⟩ := mark.cubic
  obtain ⟨ian⟩ := nonempty_analyticIso_of_characterFactorCoordinates hca hcb
  have hLa : ((Scheme.Modules.pullback fI.hom.left).obj
      mark.presentation.pair.1.val.pol).IsInvertible :=
    Scheme.Modules.IsInvertible.pullback fI.hom.left mark.presentation.pair.1.val.pol_isInvertible
  have hLb' : Lb.IsInvertible :=
    Scheme.Modules.IsInvertible.pullback k.inv.left (D.obj τ).pol_isInvertible
  obtain ⟨iL⟩ : Nonempty ((Scheme.Modules.pullback fI.hom.left).obj
      mark.presentation.pair.1.val.pol ≅ Lb) :=
    (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).1
      (locIsoOnBase_of_analyticIso (paperFibre K D hn x) (lineOfInvertible hLa)
        (lineOfInvertible hLb') ian)
  have hkk : k.hom.left ≫ k.inv.left = 𝟙 _ := ((Over.forget _).mapIso k).hom_inv_id
  have hpol : Polarisation.LocIsoOnBase (D.obj τ).f
      ((Scheme.Modules.pullback e'.hom.left).obj mark.presentation.pair.1.val.pol)
      (D.obj τ).pol :=
    (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).2
      ⟨((Scheme.Modules.pullbackComp k.hom.left fI.hom.left).app
          mark.presentation.pair.1.val.pol).symm ≪≫
        (Scheme.Modules.pullback k.hom.left).mapIso iL ≪≫
        (Scheme.Modules.pullbackComp k.hom.left k.inv.left).app (D.obj τ).pol ≪≫
        (Scheme.Modules.pullbackCongr hkk).app (D.obj τ).pol ≪≫
        (Scheme.Modules.pullbackId _).app (D.obj τ).pol⟩
  exact ⟨(Over.forget _).mapIso e', isLocalPullbackHom_of_pointed e' h1 hP hpol,
    weilAct_comm_of_generator (D.w τ) mark.presentation.pair.2 e' h1 hgen⟩

/-- Proofs for holomorphy of the Weil classifying map of `D` into the analytification
of the whole Weil fine moduli: the finite lift L3.2b along `K.forget`, with `hc` and the
holomorphy of the ordinary classifier (L3.3'(i) at the chosen model, transferred by L3.3'(ii)).
Source: G34 v1.5, §2.1 `subsec:moduli` and proof of Theorem `thm:transfer`, TeX 149–151 and
368–370 (checked against source). -/
theorem weilClassifyingMap_analytification_isHom_aux {n : ℕ} {M : OrdinaryModel n}
    (K : WeilModel M) (D : MarkedFibres n) (hn : 3 ≤ n)
    (hc : Continuous (weilClassifyingMap K.ptK D.obj D.thetaType D.w))
    [LocallyOfFiniteType (Over.mk K.πK).hom] [QuasiCompact (Over.mk K.πK).hom]
    [IsSeparated (Over.mk K.πK).hom] :
    an_IsHom (an_manifoldSpace (Fin (4 ^ 2) → ℂ) (wtr_Domain 4))
      (f4_analytification (Over.mk K.πK)) (weilClassifyingMap K.ptK D.obj D.thetaType D.w) := by
  let M₀ := g34ChosenOrdinaryModel n hn
  haveI : LocallyOfFiniteType (Over.mk M.πM).hom := by
    haveI : LocallyOfFinitePresentation M.πM := M.finitePresentation
    change LocallyOfFiniteType M.πM
    infer_instance
  haveI : QuasiCompact (Over.mk M.πM).hom := M.quasiCompact
  haveI : IsSeparated (Over.mk M.πM).hom := M.separated
  haveI : LocallyOfFiniteType (Over.mk M₀.πM).hom := by
    haveI : LocallyOfFinitePresentation M₀.πM := M₀.finitePresentation
    change LocallyOfFiniteType M₀.πM
    infer_instance
  haveI : QuasiCompact (Over.mk M₀.πM).hom := M₀.quasiCompact
  haveI : IsSeparated (Over.mk M₀.πM).hom := M₀.separated
  let p : Over.mk K.πK ⟶ Over.mk M.πM := Over.homMk K.forget K.forget_over
  haveI : IsFinite p.left := K.finite
  have hfac : Point.map p ∘ weilClassifyingMap K.ptK D.obj D.thetaType D.w =
      G34PDBridge.paperClassifyingMap M.pt D.obj D.thetaType := by
    funext m
    apply Over.OverMorphism.ext
    change (weilClassifyingMap K.ptK D.obj D.thetaType D.w m).left ≫ K.forget =
      (M.pt ℂ (𝟙 _) (objPair D.obj D.thetaType D.w m).1).1
    exact K.forget_point ℂ (𝟙 _) (objPair D.obj D.thetaType D.w m)
  have hpf := G34Q0CoverageInputSteps.paperClassifyingMap_isHom_transfer M₀ M D
    (G34Q0CoverageInputSteps.chosenModel_paperClassifyingMap_isHom hn D)
  rw [← hfac] at hpf
  exact G34Q0CoverageInputSteps.isHom_lift_of_finite p _ hc hpf

end HodgeLean.Foundations.Program.G34Native.G34Q0Coverage
