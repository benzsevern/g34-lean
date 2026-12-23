module

public import HodgeLean.Adapters.PolarizedHodgeAbelianProofsPart1

@[expose] public section

noncomputable section

namespace HodgeLean.Adapters

open HodgeLean.Foundations HodgeLean.RealDefs HodgeBlocks
open HodgeLean.Foundations.Symplectic HodgeLean.Foundations.WeilHermitian
  HodgeLean.Foundations.HermitianForm
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Module
open scoped TensorProduct

private def pol1SkewMapQ {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (E : LinearMap.BilinForm ℚ V) :
    Module.End ℚ V →ₗ[ℚ] (Fin (Module.finrank ℚ V) × Fin (Module.finrank ℚ V) → ℚ) :=
  let b := Module.finBasis ℚ V
  { toFun := fun A ij => E (A (b ij.1)) (b ij.2) + E (b ij.1) (A (b ij.2))
    map_add' := by intros; funext ij; simp; ring
    map_smul' := by intros; funext ij; simp [mul_add] }

private def pol1SkewMapC {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (E : LinearMap.BilinForm ℚ V) :
    Module.End ℂ (ℂ ⊗[ℚ] V) →ₗ[ℂ]
      (Fin (Module.finrank ℚ V) × Fin (Module.finrank ℚ V) → ℂ) :=
  let b := Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ V)
  { toFun := fun A ij => E.baseChange ℂ (A (b ij.1)) (b ij.2) +
        E.baseChange ℂ (b ij.1) (A (b ij.2))
    map_add' := by intros; funext ij; simp; ring
    map_smul' := by intros; funext ij; simp [mul_add] }

private theorem pol1_mem_ker_skewMapQ {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (E : LinearMap.BilinForm ℚ V) (A : Module.End ℚ V) :
    A ∈ LinearMap.ker (pol1SkewMapQ E) ↔
      ∀ x y, E (A x) y = -E x (A y) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have hB : E.compl₁₂ A LinearMap.id + E.compl₁₂ LinearMap.id A = 0 := by
      apply LinearMap.ext_basis (Module.finBasis ℚ V) (Module.finBasis ℚ V)
      intro k l
      have := congrFun h (k, l)
      simpa [pol1SkewMapQ] using this
    intro x y
    have := LinearMap.congr_fun₂ hB x y
    simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply,
      LinearMap.zero_apply] at this
    exact eq_neg_of_add_eq_zero_left this
  · intro h
    funext p
    simp [pol1SkewMapQ, h]

private theorem pol1_mem_ker_skewMapC {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (E : LinearMap.BilinForm ℚ V)
    (A : Module.End ℂ (ℂ ⊗[ℚ] V)) :
    A ∈ LinearMap.ker (pol1SkewMapC E) ↔
      ∀ x y, E.baseChange ℂ (A x) y = -E.baseChange ℂ x (A y) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have hB : (E.baseChange ℂ).compl₁₂ A LinearMap.id +
        (E.baseChange ℂ).compl₁₂ LinearMap.id A = 0 := by
      apply LinearMap.ext_basis (Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ V))
        (Algebra.TensorProduct.basis ℂ (Module.finBasis ℚ V))
      intro k l
      have := congrFun h (k, l)
      simpa [Algebra.TensorProduct.basis_apply, pol1SkewMapC] using this
    intro x y
    have := LinearMap.congr_fun₂ hB x y
    simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply,
      LinearMap.zero_apply] at this
    exact eq_neg_of_add_eq_zero_left this
  · intro h
    funext p
    simp [pol1SkewMapC, h]

private theorem pol1_complexSpan_ker_skewMap {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (E : LinearMap.BilinForm ℚ V) :
    complexSpan (LinearMap.ker (pol1SkewMapQ E)) =
      LinearMap.ker (pol1SkewMapC E) := by
  -- Scalar extension commutes with the kernel of the skew-adjointness equations.
  let ψ := (TensorProduct.piScalarRight ℚ ℂ ℂ
    (Fin (Module.finrank ℚ V) × Fin (Module.finrank ℚ V))).toLinearMap
  have hcompat : ∀ X : Module.End ℚ V,
      pol1SkewMapC E (X.baseChange ℂ) = ψ (1 ⊗ₜ[ℚ] pol1SkewMapQ E X) := by
    intro X
    funext p
    simp [ψ, pol1SkewMapC, pol1SkewMapQ, TensorProduct.piScalarRightHom_tmul,
      LinearMap.BilinForm.baseChange_tmul]
  have key : ∀ y : ℂ ⊗[ℚ] Module.End ℚ V,
      ψ ((pol1SkewMapQ E).baseChange ℂ y) =
        pol1SkewMapC E (endBaseChangeEquiv V y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul z X =>
      rw [LinearMap.baseChange_tmul, endBaseChangeEquiv_apply, tensorProductEnd_tmul,
        map_smul, hcompat, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add y y' hy hy' => simp only [map_add, hy, hy']
  ext c
  rw [mem_complexSpan_iff, ← ker_baseChange_eq, LinearMap.mem_ker, LinearMap.mem_ker,
    ← (TensorProduct.piScalarRight ℚ ℂ ℂ _).injective.eq_iff, map_zero]
  change ψ ((pol1SkewMapQ E).baseChange ℂ ((endBaseChangeEquiv V).symm c)) = 0 ↔ _
  rw [key, LinearEquiv.apply_symm_apply]

private def pol1SkewLie {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (E : LinearMap.BilinForm ℚ V) :
    LieSubalgebra ℚ (Module.End ℚ V) where
  toSubmodule := LinearMap.ker (pol1SkewMapQ E)
  lie_mem' := by
    intro A B hA hB
    apply (pol1_mem_ker_skewMapQ E _).2
    have hA' := (pol1_mem_ker_skewMapQ E A).1 hA
    have hB' := (pol1_mem_ker_skewMapQ E B).1 hB
    intro x y
    rw [Ring.lie_def]
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    rw [map_sub E, map_sub (E x)]
    change E (A (B x)) y - E (B (A x)) y =
      -(E x (A (B y)) - E x (B (A y)))
    rw [hA' (B x) y, hB' (A x) y, hB' x (A y), hA' x (B y)]
    module

theorem spec_polarization_hodgeLieAlgebra_skew_aux
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (hF : FiniteBetti X) (hB : BettiDeRhamIso X)
    {A : Module.End ℚ (HQ X 1)} {x y : HQ X 1} {eta : HQ X 2}
    (homega : Symplectic.IsNondegenerate
      (polarizationVec (torusCohomology_cupProductOf X) eta))
    (hfirst : (eta : H^(2 * 1)(X; ℚ)) ∈ Hdg^1(X; ℚ))
    (hA : let hT := torusCohomology_cupProductOf X
      letI := hT.finite
      let hD := spec_hodgeDecomposition_of_cupLeft_alone X hT
        (spec_cupLeft_cupProductOf X)
      A ∈ hodgeLieAlgebra (abelianVarietyCohomologyOf hF hB hD hT).weight1.H
        (abelianVarietyCohomologyOf hF hB hD hT).weight1.isInternal) :
    let hT := torusCohomology_cupProductOf X
    letI := hT.finite
    polarizationForm hT homega (A x) y = -polarizationForm hT homega x (A y) := by
  let hT := torusCohomology_cupProductOf X
  letI := hT.finite
  let hD := spec_hodgeDecomposition_of_cupLeft_alone X hT
    (spec_cupLeft_cupProductOf X)
  let M := (abelianVarietyCohomologyOf hF hB hD hT).weight1
  let E := polarizationForm hT homega
  obtain ⟨I, -, hIC, -⟩ :=
    spec_exists_weightOneComplexStructure_dictionary_aux X hF hB
  have hiso := ((spec_firstRiemannRelation_aux X hF hB homega I hIC).mp hfirst).1
  have hCskew : ∀ u v : ℂ ⊗[ℚ] HQ X 1,
      E.baseChange ℂ (gradingOperator M.H M.isInternal u) v =
        -E.baseChange ℂ u (gradingOperator M.H M.isInternal v) := by
    intro u v
    have hu : u ∈ ⨆ i, M.H i := by
      rw [M.isInternal.submodule_iSup_eq_top]
      trivial
    induction hu using Submodule.iSup_induction' with
    | zero => simp
    | add u u' _ _ hu hu' => simp [hu, hu']; ring
    | mem pq u hu =>
      have hv : v ∈ ⨆ i, M.H i := by
        rw [M.isInternal.submodule_iSup_eq_top]
        trivial
      induction hv using Submodule.iSup_induction' with
      | zero => simp
      | add v v' _ _ hv hv' => simp [hv, hv']; ring
      | mem rs v hv =>
        by_cases hpq10 : pq = (1, 0)
        · subst pq
          by_cases hrs10 : rs = (1, 0)
          · subst rs
            rw [gradingOperator_apply_of_mem M.H M.isInternal hu,
              gradingOperator_apply_of_mem M.H M.isInternal hv]
            have hz := hiso.1 u hu v hv
            simp only [map_smul, LinearMap.smul_apply]
            rw [hz]
            simp
          · by_cases hrs01 : rs = (0, 1)
            · subst rs
              rw [gradingOperator_apply_of_mem M.H M.isInternal hu,
                gradingOperator_apply_of_mem M.H M.isInternal hv]
              simp only [map_smul, LinearMap.smul_apply]
              ring
            · have hrsbot : M.H rs = ⊥ := by
                change cohomologyHodgePiece X 1 rs = ⊥
                exact cohomologyHodgePiece_one_eq_bot X rs hrs10 hrs01
              rw [hrsbot] at hv
              simp only [Submodule.mem_bot] at hv
              subst v
              simp
        · by_cases hpq01 : pq = (0, 1)
          · subst pq
            by_cases hrs10 : rs = (1, 0)
            · subst rs
              rw [gradingOperator_apply_of_mem M.H M.isInternal hu,
                gradingOperator_apply_of_mem M.H M.isInternal hv]
              simp only [map_smul, LinearMap.smul_apply]
              ring
            · by_cases hrs01 : rs = (0, 1)
              · subst rs
                rw [gradingOperator_apply_of_mem M.H M.isInternal hu,
                  gradingOperator_apply_of_mem M.H M.isInternal hv]
                have hz := hiso.2 u hu v hv
                simp only [map_smul, LinearMap.smul_apply]
                rw [hz]
                simp
              · have hrsbot : M.H rs = ⊥ := by
                  change cohomologyHodgePiece X 1 rs = ⊥
                  exact cohomologyHodgePiece_one_eq_bot X rs hrs10 hrs01
                rw [hrsbot] at hv
                simp only [Submodule.mem_bot] at hv
                subst v
                simp
          · have hpqbot : M.H pq = ⊥ := by
              change cohomologyHodgePiece X 1 pq = ⊥
              exact cohomologyHodgePiece_one_eq_bot X pq hpq10 hpq01
            rw [hpqbot] at hu
            simp only [Submodule.mem_bot] at hu
            subst u
            simp
  have hspan : gradingOperator M.H M.isInternal ∈
      complexSpan (pol1SkewLie E).toSubmodule := by
    change gradingOperator M.H M.isInternal ∈
      complexSpan (LinearMap.ker (pol1SkewMapQ E))
    rw [pol1_complexSpan_ker_skewMap]
    exact (pol1_mem_ker_skewMapC E _).2 hCskew
  have hle : hodgeLieAlgebra M.H M.isInternal ≤ pol1SkewLie E :=
    hodgeLieAlgebra_le M.H M.isInternal hspan
  exact (pol1_mem_ker_skewMapQ E A).1 (hle hA) x y

private theorem pol1_baseChange_map {R S V : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup V] [Module R V]
    (P : Submodule R V) (f : V →ₗ[R] V) :
    (P.map f).baseChange S = (P.baseChange S).map (f.baseChange S) := by
  rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨1 ⊗ₜ[R] v, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨f v, ⟨v, hv, rfl⟩, rfl⟩

private theorem pol1_mem_of_tmul_mem_baseChange {R S V : Type*} [Field R] [Field S]
    [Algebra R S] [AddCommGroup V] [Module R V] (P : Submodule R V) (x : V)
    (hx : 1 ⊗ₜ[R] x ∈ P.baseChange S) : x ∈ P := by
  have hle : P.baseChange S ≤ LinearMap.ker (P.mkQ.baseChange S) := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    change P.mkQ.baseChange S (1 ⊗ₜ[R] y) = 0
    rw [LinearMap.baseChange_tmul, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero P).mpr hy, TensorProduct.tmul_zero]
  have hz := hle hx
  rw [LinearMap.mem_ker, LinearMap.baseChange_tmul] at hz
  have : P.mkQ x = 0 := by simpa using hz
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this

set_option maxHeartbeats 400000 in
theorem spec_polarization_orthogonal_stable_complement_aux
    (X : Over (Spec ↧ℂ)) [GrpObj X] [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (hF : FiniteBetti X) (hB : BettiDeRhamIso X)
    {eta : HQ X 2} (homega : Symplectic.IsNondegenerate
      (polarizationVec (torusCohomology_cupProductOf X) eta))
    (hpos : let hT := torusCohomology_cupProductOf X
      let hD := spec_hodgeDecomposition_of_cupLeft_alone X hT
        (spec_cupLeft_cupProductOf X)
      PolarizationPositive hF hB hD hT homega)
    (W : Submodule ℚ (HQ X 1))
    (hW : let hT := torusCohomology_cupProductOf X
      letI := hT.finite
      let hD := spec_hodgeDecomposition_of_cupLeft_alone X hT
        (spec_cupLeft_cupProductOf X)
      ∀ A ∈ hodgeLieAlgebra (abelianVarietyCohomologyOf hF hB hD hT).weight1.H
        (abelianVarietyCohomologyOf hF hB hD hT).weight1.isInternal,
        W.map A ≤ W) :
    let hT := torusCohomology_cupProductOf X
    letI := hT.finite
    let hD := spec_hodgeDecomposition_of_cupLeft_alone X hT
      (spec_cupLeft_cupProductOf X)
    let L := hodgeLieAlgebra (abelianVarietyCohomologyOf hF hB hD hT).weight1.H
      (abelianVarietyCohomologyOf hF hB hD hT).weight1.isInternal
    let Wperp := (polarizationForm hT homega).orthogonal W
    (∀ A ∈ L, Wperp.map A ≤ Wperp) ∧ W ⊓ Wperp = ⊥ ∧ W ⊔ Wperp = ⊤ := by
  let hT := torusCohomology_cupProductOf X
  letI := hT.finite
  let hD := spec_hodgeDecomposition_of_cupLeft_alone X hT
    (spec_cupLeft_cupProductOf X)
  let M := (abelianVarietyCohomologyOf hF hB hD hT).weight1
  letI : LieRing (Module.End ℚ (HQ X 1)) := LieRing.ofAssociativeRing
  let L := hodgeLieAlgebra M.H M.isInternal
  let E := polarizationForm hT homega
  let Wperp := E.orthogonal W
  have hfirst : (eta : H^(2 * 1)(X; ℚ)) ∈ Hdg^1(X; ℚ) := by
    obtain ⟨I, -, hIC, -⟩ := spec_exists_weightOneComplexStructure_dictionary_aux X hF hB
    exact ((spec_polarizationPositive_iff_aux X hF hB homega I hIC).mp hpos).1
  have hstable : ∀ A ∈ L, Wperp.map A ≤ Wperp := by
    intro A hA z hz
    obtain ⟨x, hx, rfl⟩ := hz
    intro w hw
    change E w (A x) = 0
    rw [← neg_eq_zero, ← spec_polarization_hodgeLieAlgebra_skew_aux X hF hB homega hfirst hA]
    exact hx (A w) (hW A hA ⟨w, hw, rfl⟩)
  refine ⟨hstable, ?_⟩
  obtain ⟨I, hI, hIC, -⟩ := spec_exists_weightOneComplexStructure_dictionary_aux X hF hB
  have hposI : ∀ x, x ≠ 0 → 0 < E.baseChange ℝ x (I x) :=
    ((spec_polarizationPositive_iff_aux X hF hB homega I hIC).mp hpos).2
  have hWC : (W.baseChange ℂ).map
      (-gradingOperator M.H M.isInternal) ≤ W.baseChange ℂ := by
    let Stab : Submodule ℂ (Module.End ℂ (ℂ ⊗[ℚ] HQ X 1)) :=
      { carrier := {A | (W.baseChange ℂ).map A ≤ W.baseChange ℂ}
        zero_mem' := by simp
        add_mem' := by
          intro A B hA hB
          rintro z ⟨x, hx, rfl⟩
          exact (W.baseChange ℂ).add_mem (hA ⟨x, hx, rfl⟩) (hB ⟨x, hx, rfl⟩)
        smul_mem' := by
          intro c A hA
          rintro z ⟨x, hx, rfl⟩
          exact (W.baseChange ℂ).smul_mem c (hA ⟨x, hx, rfl⟩) }
    have hspan : complexSpan L.toSubmodule ≤ Stab := by
      rw [complexSpan, Submodule.span_le]
      rintro A ⟨a, ha, rfl⟩
      change (W.baseChange ℂ).map (a.baseChange ℂ) ≤ W.baseChange ℂ
      rw [← pol1_baseChange_map]
      exact Submodule.baseChange_mono ℂ (hW a ha)
    have hC : (W.baseChange ℂ).map (gradingOperator M.H M.isInternal) ≤ W.baseChange ℂ :=
      hspan (gradingOperator_mem_span_hodgeLieAlgebra M.H M.isInternal)
    rintro z ⟨x, hx, rfl⟩
    change -(gradingOperator M.H M.isInternal x) ∈ W.baseChange ℂ
    exact (W.baseChange ℂ).neg_mem (hC ⟨x, hx, rfl⟩)
  have hdisj : W ⊓ Wperp = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hxR : (1 : ℝ) ⊗ₜ[ℚ] x ∈ W.baseChange ℝ :=
      Submodule.tmul_mem_baseChange_of_mem 1 hx.1
    have hIR : I ((1 : ℝ) ⊗ₜ[ℚ] x) ∈ W.baseChange ℝ := by
      let e := TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ (HQ X 1)
      apply pol1_mem_of_tmul_mem_baseChange (R := ℝ) (S := ℂ) (W.baseChange ℝ)
      have hxC : e ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] x)) ∈ W.baseChange ℂ := by
        simpa [e] using Submodule.tmul_mem_baseChange_of_mem 1 hx.1
      have hout : e ((1 : ℂ) ⊗ₜ[ℝ] I ((1 : ℝ) ⊗ₜ[ℚ] x)) ∈ W.baseChange ℂ := by
        have hc := hWC ⟨_, hxC, rfl⟩
        change (-gradingOperator M.H M.isInternal)
          (e ((1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] x))) ∈ W.baseChange ℂ at hc
        rw [← hIC] at hc
        simpa [complexifyRealEnd, e] using hc
      have hbridge : W.baseChange ℂ ≤
          ((W.baseChange ℝ).baseChange ℂ).map e.toLinearMap := by
        rw [Submodule.baseChange_eq_span, Submodule.span_le]
        rintro _ ⟨w, hw, rfl⟩
        refine ⟨(1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] w),
          Submodule.tmul_mem_baseChange_of_mem 1
            (Submodule.tmul_mem_baseChange_of_mem 1 hw), ?_⟩
        simp [e]
      obtain ⟨y, hy, hey⟩ := hbridge hout
      have := e.injective hey
      exact this ▸ hy
    have hzero : E.baseChange ℝ ((1 : ℝ) ⊗ₜ[ℚ] x) (I ((1 : ℝ) ⊗ₜ[ℚ] x)) = 0 := by
      let z := I ((1 : ℝ) ⊗ₜ[ℚ] x)
      change E.baseChange ℝ ((1 : ℝ) ⊗ₜ[ℚ] x) z = 0
      have hzmem : z ∈ W.baseChange ℝ := hIR
      rw [Submodule.baseChange_eq_span] at hzmem
      refine Submodule.span_induction (p := fun y _ =>
        E.baseChange ℝ ((1 : ℝ) ⊗ₜ[ℚ] x) y = 0) ?_ (by simp)
          (fun y z _ _ hy hz => by simp [hy, hz])
          (fun c y _ hy => by simp [hy]) hzmem
      rintro y ⟨w, hw, rfl⟩
      simpa [LinearMap.BilinForm.baseChange_tmul] using
        (isAlt_polarizationForm hT homega).eq_iff.mpr (hx.2 w hw)
    by_contra hx0
    have hxR0 : (1 : ℝ) ⊗ₜ[ℚ] x ≠ 0 := by simpa using hx0
    exact (ne_of_gt (hposI _ hxR0)) hzero
  have hc : IsCompl W Wperp :=
    (E.isCompl_orthogonal_iff_disjoint (isAlt_polarizationForm hT homega).isRefl).2
    (disjoint_iff.mpr hdisj)
  exact ⟨hdisj, hc.sup_eq_top⟩

end HodgeLean.Adapters
