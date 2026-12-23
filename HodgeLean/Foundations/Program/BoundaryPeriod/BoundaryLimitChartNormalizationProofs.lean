module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryPeriodFrameNormalization

@[expose] public section

noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program

theorem boundary_limit_graph_tangent_chart_aux
    {E P Q C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P] [FiniteDimensional ℂ P]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    (e : E ≃L[ℂ] P × Q) (b : (P →L[ℂ] Q) ≃L[ℂ] C)
    (s : P →L[ℂ] E) (hs : IsUnit (((ContinuousLinearMap.fst ℂ _ _).comp e.toContinuousLinearMap).comp s))
    (F : Submodule ℂ E) (hF : F = LinearMap.range s.toLinearMap) :
    let p := (ContinuousLinearMap.fst ℂ _ _).comp e.toContinuousLinearMap
    let q := (ContinuousLinearMap.snd ℂ _ _).comp e.toContinuousLinearMap
    let X := boundary_frameGraph p q s
    ∃ chart : (F →ₗ[ℂ] E ⧸ F) ≃ₗ[ℂ] C,
      ∀ M : E →L[ℂ] E,
        chart (F.mkQ ∘ₗ M.toLinearMap ∘ₗ F.subtype) = b ((q - X.comp p).comp (M.comp (s.comp (Ring.inverse (p.comp s))))) := by
  intro p q X
  let S := s.comp (Ring.inverse (p.comp s))
  let D := q - X.comp p
  have hp (v : P) : p (S v) = v :=
    congrArg (fun f : P →L[ℂ] P ↦ f v) (Ring.mul_inverse_cancel (p.comp s) hs)
  have hq (v : P) : q (S v) = X v := rfl
  have hr : LinearMap.range S.toLinearMap = F :=
    (boundary_frame_normalization_range p s hs).trans hF.symm
  have hk : D.toLinearMap.ker = F := by
    rw [← hr]
    apply le_antisymm
    · intro w hw
      have hw' : q w - X (p w) = 0 := hw
      refine ⟨p w, e.injective (Prod.ext ?_ ?_)⟩
      · exact hp (p w)
      · exact (hq (p w)).trans (sub_eq_zero.mp hw').symm
    · rintro _ ⟨v, rfl⟩
      change q (S v) - X (p (S v)) = 0
      rw [hp, hq, sub_self]
  have hd : Function.Surjective D.toLinearMap := by
    intro v
    refine ⟨e.symm (0, v), ?_⟩
    change (e (e.symm (0, v))).2 - X (e (e.symm (0, v))).1 = v
    rw [e.apply_symm_apply, map_zero, sub_zero]
  let eq : (E ⧸ F) ≃ₗ[ℂ] Q :=
    (Submodule.quotEquivOfEq _ _ hk.symm).trans (D.toLinearMap.quotKerEquivOfSurjective hd)
  have heq (w : E) : eq (F.mkQ w) = D w :=
    LinearMap.quotKerEquivOfSurjective_apply_mk _ hd w
  let ep : P ≃ₗ[ℂ] F := LinearEquiv.ofInjective S.toLinearMap
    (fun v w h ↦ (hp v).symm.trans ((congrArg p h).trans (hp w))) |>.trans
      (LinearEquiv.ofEq _ _ hr)
  let forget : (P →L[ℂ] Q) →ₗ[ℂ] (P →ₗ[ℂ] Q) :=
    { toFun := ContinuousLinearMap.toLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ec := LinearEquiv.ofBijective forget
    ⟨fun f g h ↦ ContinuousLinearMap.ext (fun v ↦ LinearMap.congr_fun h v),
      fun f ↦ ⟨f.toContinuousLinearMap, rfl⟩⟩
  refine ⟨((LinearEquiv.arrowCongr ep.symm eq).trans ec.symm).trans b.toLinearEquiv, ?_⟩
  intro M
  let column := LinearEquiv.arrowCongr ep.symm eq (F.mkQ ∘ₗ M.toLinearMap ∘ₗ F.subtype)
  have hcolumn : column = ec (D.comp (M.comp S)) := by
    apply LinearMap.ext
    intro v
    exact heq (M (S v))
  have hcontinuous : ec.symm column = D.comp (M.comp S) :=
    (congrArg ec.symm hcolumn).trans (ec.symm_apply_apply _)
  exact congrArg b hcontinuous

theorem boundary_normalized_scalar_column_continuous_aux
    {E P Q C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    (e : E ≃L[ℂ] P × Q) (b : (P →L[ℂ] Q) ≃L[ℂ] C)
    {T : Type*} [TopologicalSpace T] (t : T → P →L[ℂ] E) (u : T)
    (ht : ContinuousAt t u) (hs : IsUnit (((ContinuousLinearMap.fst ℂ _ _).comp e.toContinuousLinearMap).comp (t u)))
    (M : E →L[ℂ] E) :
    let p := (ContinuousLinearMap.fst ℂ _ _).comp e.toContinuousLinearMap
    let q := (ContinuousLinearMap.snd ℂ _ _).comp e.toContinuousLinearMap
    ContinuousAt (fun v ↦
      let s := t v
      let X := boundary_frameGraph p q s
      b ((q - X.comp p).comp (M.comp (s.comp (Ring.inverse (p.comp s)))))) u := by
  intro p q
  have hp : ContinuousAt (fun v ↦ p.comp (t v)) u :=
    continuousAt_const.clm_comp ht
  obtain ⟨a, ha⟩ := hs
  have hi : ContinuousAt (fun v ↦ Ring.inverse (p.comp (t v))) u :=
    (NormedRing.inverse_continuousAt a).comp_of_eq hp ha.symm
  have hX : ContinuousAt (fun v ↦ boundary_frameGraph p q (t v)) u :=
    (continuousAt_const.clm_comp ht).clm_comp hi
  exact b.continuous.continuousAt.comp
    ((continuousAt_const.sub (hX.clm_comp continuousAt_const)).clm_comp
      (continuousAt_const.clm_comp (ht.clm_comp hi)))


theorem boundary_rebased_period_graph_coordinates_aux
    {n : ℕ} {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    (e : (Fin n ⊕ Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) × Q)
    (b : ((Fin n → ℂ) →L[ℂ] Q) ≃L[ℂ] (Fin (n ^ 2) → ℂ))
    (H : (Fin n ⊕ Fin n → ℂ) ≃L[ℂ] (Fin n ⊕ Fin n → ℂ))
    (s : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n ⊕ Fin n → ℂ))
    (τ : ℂ → Fin (n ^ 2) → ℂ) (M : (Fin n ⊕ Fin n → ℂ) →L[ℂ] (Fin n ⊕ Fin n → ℂ))
    (hs : ContinuousAt s 0)
    (hhead : IsUnit (((ContinuousLinearMap.fst ℂ _ _).comp e.toContinuousLinearMap).comp (s 0)))
    (hplane : ∀ᶠ z in 𝓝 (0 : ℂ),
      (LinearMap.range (boundary_standardPeriodFrame n (τ z)).toLinearMap).map
        H.symm.toLinearMap =
      (LinearMap.range (s z).toLinearMap).map (LinearMap.id + z • M.toLinearMap)) :
    let p := (ContinuousLinearMap.fst ℂ _ _).comp e.toContinuousLinearMap
    let q := (ContinuousLinearMap.snd ℂ _ _).comp e.toContinuousLinearMap
    let X := fun z ↦ boundary_frameGraph p q (s z)
    (fun z ↦ boundary_inversePeriodCoordinates e b H (τ z)) =ᶠ[𝓝 0]
      (fun z ↦ boundary_splitCoordinateAction e b (X 0) M (z, b (X z))) := by
  intro p q X
  let r := fun z : ℂ ↦
    (ContinuousLinearMap.id ℂ (Fin n ⊕ Fin n → ℂ) + z • M).comp (s z)
  have hsc : ContinuousAt (fun z ↦ p.comp (s z)) 0 :=
    continuousAt_const.clm_comp hs
  have hrc : ContinuousAt (fun z ↦ p.comp (r z)) 0 :=
    continuousAt_const.clm_comp
      ((continuousAt_const.add (continuousAt_id.smul continuousAt_const)).clm_comp hs)
  have hr0 : r 0 = s 0 := by
    simp only [r, zero_smul, add_zero, ContinuousLinearMap.id_comp]
  have hsu : ∀ᶠ z in 𝓝 (0 : ℂ), IsUnit (p.comp (s z)) :=
    hsc.eventually (Units.isOpen.mem_nhds hhead)
  have hru : ∀ᶠ z in 𝓝 (0 : ℂ), IsUnit (p.comp (r z)) :=
    hrc.eventually (Units.isOpen.mem_nhds (show IsUnit (p.comp (r 0)) by
      rw [hr0]
      exact hhead))
  filter_upwards [hplane, hsu, hru] with z hz hsz hrz
  have hrange :
      (LinearMap.range (r z).toLinearMap).map H.toLinearMap =
        LinearMap.range (boundary_standardPeriodFrame n (τ z)).toLinearMap := by
    have hr : LinearMap.range (r z).toLinearMap =
        (LinearMap.range (s z).toLinearMap).map (LinearMap.id + z • M.toLinearMap) := by
      change LinearMap.range ((LinearMap.id + z • M.toLinearMap).comp (s z).toLinearMap) = _
      rw [LinearMap.range_comp]
    rw [hr, ← hz, ← Submodule.map_comp]
    have hcomp : H.toLinearMap.comp H.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext H.apply_symm_apply
    rw [hcomp, Submodule.map_id]
  exact (boundary_inversePeriodCoordinates_of_range e b H (r z) (τ z) hrange hrz).trans
    (boundary_splitCoordinateAction_frame e b (X 0) M (s z) z hsz hrz).symm

#print axioms boundary_limit_graph_tangent_chart_aux
#print axioms boundary_normalized_scalar_column_continuous_aux
#print axioms boundary_rebased_period_graph_coordinates_aux


end HodgeLean.Foundations.Program
