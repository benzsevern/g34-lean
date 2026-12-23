module

public import HodgeLean.Foundations.Program.G34Native.ThetaFactorPolarization
public import HodgeLean.Foundations.Program.UniversalFamilyCoverDefs

import HodgeLean.Foundations.Program.WeilPeriod.WeilRiemannCohomology
import HodgeLean.Foundations.Program.RelativeTorusVHSAna

noncomputable section
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
public theorem sixfold_markedHodgeOne_aux
    {Λ L : Type} [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ] [AddCommGroup L]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (φ : Λ →+ Λ) (hsq : ∀ x, φ (φ x) = (-3 : ℤ) • x)
    (hφ : F ≤ F.comap (b2_cplxMap φ))
    (e : L ≃+ Λ)
    (compare : b2b_dual L ≃ₗ[ℚ] HQ (b63g2_sixfold Λ F hF Q hQ φ hsq hφ).X 1)
    (hperiod : ∀ x l,
      b63g4_periodEval (b63g2_sixfold Λ F hF Q hQ φ hsq hφ).X
        (b5_periodEquiv Λ F hF Q hQ (e l)) (compare x) = x l) :
    (b2b_hodgeOne L (F.comap (b2_cplxMap e.toAddMonoidHom))).map
        (compare.toLinearMap.baseChange ℂ) =
      b60c_F (b63g2_sixfold Λ F hF Q hQ φ hsq hφ) := by
  let P := b63g2_sixfold Λ F hF Q hQ φ hsq hφ
  let m := b5_periodEquiv Λ F hF Q hQ
  let E := LinearEquiv.baseChange ℤ ℂ _ _ e.toIntLinearEquiv
  let M := LinearEquiv.baseChange ℤ ℂ _ _ m.toIntLinearEquiv
  let T := LinearEquiv.baseChange ℚ ℂ _ _ (b60b_periodLinearEquiv P.X)
  have hFmap : F.map M.toLinearMap = b2_abelianF P.X :=
    b5_period_filtration Λ F hF Q hQ
  have hT : (b60c_F P).map T.toLinearMap =
      b2b_hodgeOne (b2_abelianLattice P.X) (b2_abelianF P.X) :=
    b60b_h10_period P.X
  let n := e.trans m
  let K := b2bAna_contra n.toIntLinearEquiv
  have hc : (b60b_periodLinearEquiv P.X).toLinearMap ∘ₗ compare.toLinearMap = K.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro l
    obtain ⟨i, rfl⟩ := n.surjective l
    change b63g4_periodEval P.X (m (e i)) (compare x) = x (n.symm (n i))
    rw [n.symm_apply_apply]
    exact hperiod x i
  have hm : M.toLinearMap ∘ₗ E.toLinearMap =
      (LinearEquiv.baseChange ℤ ℂ _ _ n.toIntLinearEquiv).toLinearMap := by
    rw [LinearEquiv.coe_baseChange, LinearEquiv.coe_baseChange,
      ← LinearMap.baseChange_comp]
    rfl
  have hpair (u : ℂ ⊗[ℚ] b2b_dual L) (v : ℂ ⊗[ℤ] L) :
      b2b_pairing _ (T (compare.toLinearMap.baseChange ℂ u)) (M (E v)) =
        b2b_pairing _ u v := by
    change b2b_pairing _ ((T.toLinearMap ∘ₗ compare.toLinearMap.baseChange ℂ) u)
      ((M.toLinearMap ∘ₗ E.toLinearMap) v) = _
    rw [hm]
    dsimp only [T]
    rw [LinearEquiv.coe_baseChange, ← LinearMap.baseChange_comp, hc]
    exact b2bAna_pairing_contra n.toIntLinearEquiv u v
  apply (Submodule.map_injective_of_injective T.injective)
  rw [hT, ← hFmap, ← Submodule.map_comp]
  let U := (LinearEquiv.baseChange ℚ ℂ _ _ compare).trans T
  change (b2b_hodgeOne L (F.comap E.toLinearMap)).map U.toLinearMap =
    b2b_hodgeOne _ (F.map M.toLinearMap)
  apply Submodule.ext
  intro z
  obtain ⟨u, rfl⟩ := U.surjective z
  have hmem : U u ∈ (b2b_hodgeOne L (F.comap E.toLinearMap)).map U.toLinearMap ↔
      u ∈ b2b_hodgeOne L (F.comap E.toLinearMap) := by
    constructor
    · intro h
      obtain ⟨v, hv, heq⟩ := Submodule.mem_map.1 h
      exact U.injective heq ▸ hv
    · intro h
      exact Submodule.mem_map.2 ⟨u, h, rfl⟩
  rw [hmem]
  have hleft : u ∈ b2b_hodgeOne L (F.comap E.toLinearMap) ↔
      ∀ v ∈ F.comap E.toLinearMap, b2b_pairing L u v = 0 :=
    Submodule.mem_dualAnnihilator _
  have hright : U u ∈ b2b_hodgeOne _ (F.map M.toLinearMap) ↔
      ∀ w ∈ F.map M.toLinearMap, b2b_pairing _ (U u) w = 0 :=
    Submodule.mem_dualAnnihilator _
  refine hleft.trans (Iff.trans ?_ hright.symm)
  constructor
  · intro hu w hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hw
    obtain ⟨l, rfl⟩ := E.surjective v
    exact (hpair u l).trans (hu l hv)
  · intro hu v hv
    exact (hpair u v).symm.trans (hu (M (E v)) (Submodule.mem_map.2 ⟨E v, hv, rfl⟩))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
public theorem sixfold_markedDualForm_aux
    {Λ L : Type} [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ] [AddCommGroup L]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (φ : Λ →+ Λ) (hsq : ∀ x, φ (φ x) = (-3 : ℤ) • x)
    (hφ : F ≤ F.comap (b2_cplxMap φ))
    (e : L ≃+ Λ)
    (compare : b2b_dual L ≃ₗ[ℚ] HQ (b63g2_sixfold Λ F hF Q hQ φ hsq hφ).X 1)
    (hperiod : ∀ x l,
      b63g4_periodEval (b63g2_sixfold Λ F hF Q hQ φ hsq hφ).X
        (b5_periodEquiv Λ F hF Q hQ (e l)) (compare x) = x l) :
    let P := b63g2_sixfold Λ F hF Q hQ φ hsq hφ
    ∀ x y, b2b_dualForm L (Q.compl₁₂ e.toIntLinearEquiv.toLinearMap
      e.toIntLinearEquiv.toLinearMap) x y =
        polarizationForm (torusCohomology_cupProductOf P.X)
          (thetaFactor_nondegenerate Λ F hF Q hQ φ hsq hφ) (compare x) (compare y) := by
  dsimp only
  let P := b63g2_sixfold Λ F hF Q hQ φ hsq hφ
  let m := b5_periodEquiv Λ F hF Q hQ
  let R := b63g_modelForm Λ F hF Q hQ
  let hR := b63g_modelForm_riemann Λ F hF Q hQ
  intro x y
  let n := e.trans m
  have he (z : b2b_dual L) :
      b60b_periodLinearEquiv P.X (compare z) = z ∘ₗ n.symm.toIntLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro l
    obtain ⟨i, rfl⟩ := n.surjective l
    change b63g4_periodEval P.X (m (e i)) (compare z) = z (n.symm (n i))
    rw [n.symm_apply_apply]
    exact hperiod z i
  have hform := weil_riemann_polarizationForm_period P.X R hR (compare x) (compare y)
  have hchars := congrArg₂ (fun u v ↦ b2b_dualForm (b2_abelianLattice P.X) R u v)
    (he x) (he y)
  have hdual := b2bpol_dualForm_comp L
    (Q.compl₁₂ e.toIntLinearEquiv.toLinearMap e.toIntLinearEquiv.toLinearMap)
    R n (fun i j ↦ by
      change Q (m.symm (m (e i))) (m.symm (m (e j))) = Q (e i) (e j)
      rw [m.symm_apply_apply, m.symm_apply_apply]) x y
  exact (hform.trans (hchars.trans hdual)).symm

set_option maxHeartbeats 400000 in
public theorem sixfold_markedWeilGenerator_aux
    {Λ L : Type} [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ] [AddCommGroup L]
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q)
    (φ : Λ →+ Λ) (hsq : ∀ x, φ (φ x) = (-3 : ℤ) • x)
    (hφ : F ≤ F.comap (b2_cplxMap φ))
    (e : L ≃+ Λ)
    (compare : b2b_dual L ≃ₗ[ℚ] HQ (b63g2_sixfold Λ F hF Q hQ φ hsq hφ).X 1)
    (hperiod : ∀ x l,
      b63g4_periodEval (b63g2_sixfold Λ F hF Q hQ φ hsq hφ).X
        (b5_periodEquiv Λ F hF Q hQ (e l)) (compare x) = x l) :
    let P := b63g2_sixfold Λ F hF Q hQ φ hsq hφ
    ∀ x, compare (x ∘ₗ (e.symm.toIntLinearEquiv.toLinearMap ∘ₗ
      φ.toIntLinearMap ∘ₗ e.toIntLinearEquiv.toLinearMap)) = P.W.J (compare x) := by
  dsimp only
  let P := b63g2_sixfold Λ F hF Q hQ φ hsq hφ
  let m := b5_periodEquiv Λ F hF Q hQ
  intro x
  apply (b60b_periodLinearEquiv P.X).injective
  apply LinearMap.ext
  intro l
  obtain ⟨i, rfl⟩ := (e.trans m).surjective l
  change b63g4_periodEval P.X (m (e i)) (compare (_ ∘ₗ _)) =
    b63g4_periodEval P.X (m (e i)) (P.W.J (compare x))
  rw [hperiod]
  have hop : b63g4_periodEval P.X (m (e i)) (P.W.J (compare x)) =
      b63g4_periodEval P.X (m (φ (e i))) (compare x) := by
    let E := abelianPeriodEquiv P.X
    let K := b63g_modelMap Λ F hF Q hQ φ
    change E (E.symm (b63g_precomp K (E (compare x)))) (m (e i)) =
      E (compare x) (m (φ (e i)))
    calc
      _ = b63g_precomp K (E (compare x)) (m (e i)) :=
        congrArg (fun f : b2_abelianLattice P.X →+ ℚ ↦ f (m (e i))) (E.apply_symm_apply _)
      _ = E (compare x) (m (φ (e i))) := by
        change E (compare x) (m (φ (m.symm (m (e i))))) = E (compare x) (m (φ (e i)))
        rw [m.symm_apply_apply]
  rw [hop]
  have hr := hperiod x (e.symm (φ (e i)))
  rw [e.apply_symm_apply] at hr
  exact hr.symm

end HodgeLean.Foundations.Program.G34Native
