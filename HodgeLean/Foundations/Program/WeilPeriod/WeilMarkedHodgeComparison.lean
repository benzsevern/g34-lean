module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedHodgeTransport

@[expose] public section

/-! Integral markings, the dual quadratic action and the Hodge plane. -/
noncomputable section
set_option maxRecDepth 8000
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Symplectic HodgeLean.Foundations.AppellHumbert
namespace HodgeLean.Foundations.Program
variable (Λ : Type) [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (E : LinearMap.BilinForm ℤ Λ) (hE : b2_IsRiemannForm Λ F E)
    (J : Λ →+ Λ) (hJ : ∀ x, J (J x) = (-3 : ℤ) • x)
    (hJF : F ≤ F.comap (b2_cplxMap J))
local notation "P" => weil_marked_torus Λ F hF E hE J hJ hJF
local notation "e" => weil_marked_integralMarking Λ F hF E hE J hJ hJF
local notation "Q" => b4b_transportForm Λ (g32t_Sixfold.X (weil_marked_torus Λ F hF E hE J hJ hJF)) (weil_marked_integralMarking Λ F hF E hE J hJ hJF) E
variable (hskew : ∀ x y, E (J x) y = -E x (J y))

set_option maxHeartbeats 200000 in
/-- Transport through the retained integral marking and original Riemann form.
Source: Birkenhake–Lange, §§1.2–1.3, 2.2, 9.4–9.6. -/
theorem weil_marked_marking_intertwines_action 
    (x : TensorProduct ℤ ℂ Λ) :
    (LinearEquiv.baseChange ℤ ℂ _ _ (e).toIntLinearEquiv)
        (b2_cplxMap J x) =
      b2_cplxMap ((e).toAddMonoidHom.comp
        (J.comp (e).symm.toAddMonoidHom))
        ((LinearEquiv.baseChange ℤ ℂ _ _
          (e).toIntLinearEquiv) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c u =>
      simp only [ LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul,
        b2_cplxMap]
      congr 1
      change e (J u) =
        e (J ((e).symm (e u)))
      rw [(e).symm_apply_apply]

set_option maxHeartbeats 200000 in
/-- Transport through the retained integral marking and original Riemann form.
Source: Birkenhake–Lange, §§1.2–1.3, 2.2, 9.4–9.6. -/
theorem weil_marked_period_intertwines_action 
    (x : TensorProduct ℚ ℂ (HQ ((P).X) 1)) :
    (LinearEquiv.baseChange ℚ ℂ _ _ (b60b_periodLinearEquiv ((P).X)))
        (((P).W.J).baseChange ℂ x) =
      (b60b_dualPrecomp ((e).toAddMonoidHom.comp
        (J.comp (e).symm.toAddMonoidHom))).baseChange ℂ
        ((LinearEquiv.baseChange ℚ ℂ _ _
          (b60b_periodLinearEquiv ((P).X))) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c v =>
      rw [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul,
        LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul]
      congr 1
      ext l
      change abelianPeriodEquiv ((P).X) ((P).W.J v) l =
        abelianPeriodEquiv ((P).X) v
          (e (J ((e).symm l)))
      change abelianPeriodEquiv (P).X (b4b_cohomologyAction Λ (P).X e J v) l = _
      unfold b4b_cohomologyAction
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      rfl

include hskew in
set_option maxHeartbeats 200000 in
/-- Transport through the retained integral marking and original Riemann form.
Source: Birkenhake–Lange, §§1.2–1.3, 2.2, 9.4–9.6. -/
theorem weil_marked_homologyCohomology_intertwines 
    (x : TensorProduct ℤ ℂ Λ) :
    weil_marked_homologyCohomologyEquiv Λ F hF E hE J hJ hJF (b2_cplxMap J x) =
      -((P).W.J).baseChange ℂ (weil_marked_homologyCohomologyEquiv Λ F hF E hE J hJ hJF x) := by
  let em := LinearEquiv.baseChange ℤ ℂ _ _ (e).toIntLinearEquiv
  let hflat := b2bpol_flat_bijective (b2_abelianLattice ((P).X)) (Q)
    (fun u hu ↦ b2_riemannForm_nondegenerate (b2_abelianF ((P).X))
      (Q) (b2_abelianF_isWeightOne ((P).X))
      (weil_marked_form_riemann Λ F hF E hE J hJ hJF) u hu)
  let emus := LinearEquiv.ofBijective
    (b2bpol_musical (b2_abelianLattice ((P).X)) (Q))
    (b2bpol_musical_bijective (b2_abelianLattice ((P).X)) (Q) hflat)
  let ep := LinearEquiv.baseChange ℚ ℂ _ _ (b60b_periodLinearEquiv ((P).X))
  let K := (e).toAddMonoidHom.comp
    (J.comp (e).symm.toAddMonoidHom)
  have hKskew (u v : b2_abelianLattice ((P).X)) :
      Q (K u) v = -Q u (K v) := by
    dsimp only [K, b4b_transportForm, LinearMap.compl₁₂_apply,
      AddMonoidHom.comp_apply]
    change E ((e).symm
        (e (J ((e).symm u))))
        ((e).symm v) =
      -E ((e).symm u) ((e).symm
        (e (J ((e).symm v))))
    rw [(e).symm_apply_apply, (e).symm_apply_apply]
    exact hskew _ _
  have hep (y : TensorProduct ℚ ℂ (b2b_dual (b2_abelianLattice ((P).X)))) :
      ep.symm ((b60b_dualPrecomp K).baseChange ℂ y) =
        ((P).W.J).baseChange ℂ (ep.symm y) := by
    dsimp only [K]
    have h := weil_marked_period_intertwines_action Λ F hF E hE J hJ hJF (ep.symm y)
    change ep (((P).W.J).baseChange ℂ (ep.symm y)) =
      (b60b_dualPrecomp _).baseChange ℂ (ep (ep.symm y)) at h
    rw [ep.apply_symm_apply] at h
    apply ep.injective
    rw [ep.apply_symm_apply]
    exact h.symm
  change ep.symm (b2bpol_musical _ _ (em (b2_cplxMap J x))) =
    -((P).W.J).baseChange ℂ (ep.symm (b2bpol_musical _ _ (em x)))
  rw [weil_marked_marking_intertwines_action Λ F hF E hE J hJ hJF]
  change ep.symm (b2bpol_musical _ _ (b2_cplxMap K (em x))) = _
  rw [b60b_musical_skew _ K hKskew, map_neg, hep]

include hskew in
set_option maxHeartbeats 200000 in
/-- Transport through the retained integral marking and original Riemann form.
Source: Birkenhake–Lange, §§1.2–1.3, 2.2, 9.4–9.6. -/
theorem weil_marked_map_eigenspace  (r : ℂ) :
    (Module.End.eigenspace (b2_cplxMap J) (-r)).map
        (weil_marked_homologyCohomologyEquiv Λ F hF E hE J hJ hJF).toLinearMap =
      Module.End.eigenspace (((P).W.J).baseChange ℂ) r := by
  ext y
  simp only [Submodule.mem_map, Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hi := weil_marked_homologyCohomology_intertwines Λ F hF E hE J hJ hJF hskew x
    rw [hx, map_smul] at hi
    apply neg_injective
    change -((P).W.J).baseChange ℂ (weil_marked_homologyCohomologyEquiv Λ F hF E hE J hJ hJF x) =
      -(r • weil_marked_homologyCohomologyEquiv Λ F hF E hE J hJ hJF x)
    simpa only [neg_smul, neg_neg] using hi.symm
  · intro hy
    refine ⟨(weil_marked_homologyCohomologyEquiv Λ F hF E hE J hJ hJF).symm y, ?_,
      (weil_marked_homologyCohomologyEquiv Λ F hF E hE J hJ hJF).apply_symm_apply y⟩
    apply (weil_marked_homologyCohomologyEquiv Λ F hF E hE J hJ hJF).injective
    have hi := weil_marked_homologyCohomology_intertwines Λ F hF E hE J hJ hJF hskew
      ((weil_marked_homologyCohomologyEquiv Λ F hF E hE J hJ hJF).symm y)
    rw [(weil_marked_homologyCohomologyEquiv Λ F hF E hE J hJ hJF).apply_symm_apply] at hi
    rw [hi, map_smul, (weil_marked_homologyCohomologyEquiv Λ F hF E hE J hJ hJF).apply_symm_apply, hy]
    simp only [neg_smul, neg_neg]

set_option maxHeartbeats 400000 in
/-- Transport through the retained integral marking and original Riemann form.
Source: Birkenhake–Lange, §§1.2–1.3, 2.2, 9.4–9.6. -/
theorem weil_marked_homologyCohomology_F  :
    letI := (torusCohomology_cupProductOf ((P).X)).finite
    let S := abelianVarietyCohomologyOf (finiteBetti_abelian ((P).X))
      (spec_bettiDeRhamIso_abelian ((P).X))
      (hodgeDecomposition_of_abelian ((P).X))
      (torusCohomology_cupProductOf ((P).X))
    (F).map (weil_marked_homologyCohomologyEquiv Λ F hF E hE J hJ hJF).toLinearMap = S.weight1.H (1, 0) := by
  letI := (torusCohomology_cupProductOf ((P).X)).finite
  let S := abelianVarietyCohomologyOf (finiteBetti_abelian ((P).X))
    (spec_bettiDeRhamIso_abelian ((P).X))
    (hodgeDecomposition_of_abelian ((P).X))
    (torusCohomology_cupProductOf ((P).X))
  let em := LinearEquiv.baseChange ℤ ℂ _ _ (e).toIntLinearEquiv
  let hflat := b2bpol_flat_bijective (b2_abelianLattice ((P).X)) (Q)
    (fun u hu ↦ b2_riemannForm_nondegenerate (b2_abelianF ((P).X))
      (Q) (b2_abelianF_isWeightOne ((P).X))
      (weil_marked_form_riemann Λ F hF E hE J hJ hJF) u hu)
  let emus := LinearEquiv.ofBijective
    (b2bpol_musical (b2_abelianLattice ((P).X)) (Q))
    (b2bpol_musical_bijective (b2_abelianLattice ((P).X)) (Q) hflat)
  let ep := LinearEquiv.baseChange ℚ ℂ _ _ (b60b_periodLinearEquiv ((P).X))
  dsimp only [S]
  rw [show weil_marked_homologyCohomologyEquiv Λ F hF E hE J hJ hJF = em.trans (emus.trans ep.symm) by rfl]
  change (F).map
    (ep.symm.toLinearMap.comp (emus.toLinearMap.comp em.toLinearMap)) = _
  rw [Submodule.map_comp, Submodule.map_comp]
  change (((F).map em.toLinearMap).map emus.toLinearMap).map
    ep.symm.toLinearMap = _
  have hmark : (F).map em.toLinearMap = b2_abelianF ((P).X) := by
    change (F).map (b2_cplxMap (e).toAddMonoidHom) = _
    exact weil_marked_marking_F Λ F hF E hE J hJ hJF
  rw [hmark]
  have hmus := b2bpol_hodgeOne_eq_map (b2_abelianLattice ((P).X))
    (b2_abelianF ((P).X)) (Q)
    (b2_abelianF_isWeightOne ((P).X)) (weil_marked_form_riemann Λ F hF E hE J hJ hJF) hflat
  change ((b2_abelianF ((P).X)).map
    (b2bpol_musical (b2_abelianLattice ((P).X)) (Q))).map
      ep.symm.toLinearMap = _
  rw [← hmus]
  have hp := b60b_h10_period ((P).X)
  change (S.weight1.H (1, 0)).map ep.toLinearMap = _ at hp
  rw [← hp, ← Submodule.map_comp]
  have hc : ep.symm.toLinearMap.comp ep.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact ep.symm_apply_apply x
  rw [hc, Submodule.map_id]



#print axioms weil_marked_homologyCohomology_F
#print axioms weil_marked_map_eigenspace
end HodgeLean.Foundations.Program
