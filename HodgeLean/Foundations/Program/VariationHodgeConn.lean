module

public import HodgeLean.Foundations.Program.VariationHodgeDefs

@[expose] public section

/-!
# Abstract polarized variations of Hodge structure: the flat connection

Helper lemmas for the flat connection of `VariationHodgeDefs`. In flat coordinates the
connection is the ordinary derivative: flat sections have constant coordinates, the Leibniz rule
is the product rule for `mfderiv`, and changing the simply connected chart `U` and reference
point `b₀` changes the flat coordinates near a point by a constant linear isomorphism (parallel
transport along a path in `U ∩ U'`), which commutes with the derivative.
-/

noncomputable section

open CategoryTheory Manifold
open scoped TensorProduct ContDiff

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]

theorem d1conn_isHolomorphicOn_iff_dual [IsManifold 𝓘(ℂ, E) ω B]
    {H : Type*} [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H] (f : B → H) (U : Set B) :
    d1_IsHolomorphicOn E f U ↔
      ∀ ψ : Module.Dual ℂ H, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (ψ ∘ f) U := by
  constructor
  · intro h ψ
    let M : (Fin (Module.finrank ℂ H) → ℂ) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap (ψ ∘ₗ (d1_coord H).symm.toLinearMap)
    have hM := (M.contMDiff (n := ω)).comp_contMDiffOn h
    convert hM using 1
    funext b
    simp [M]
  · intro h
    show ContMDiffOn _ _ _ (d1_coord H ∘ f) U
    rw [contMDiffOn_pi_space]
    intro i
    exact h ((Module.finBasis ℂ H).coord i)

theorem d1conn_mfderiv_clm_comp {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] (M : F →L[ℂ] F') {g : B → F} {b : B}
    (hg : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) g b) (v : E) :
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F') (M ∘ g) b v = M (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) g b v) := by
  rw [mfderiv_comp b M.mdifferentiableAt hg, M.mfderiv_eq]
  rfl

theorem d1conn_mvfderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (g : B → F) (b : B) (v : E) :
    mvfderiv 𝓘(ℂ, E) g b v = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) g b v := rfl

end Coordinates

namespace d1_LocalSystem

section Transport

variable {B : Type*} [TopologicalSpace B] (L : d1_LocalSystem B)

theorem d1conn_transport_trans {b b' b'' : B} (γ : Path.Homotopic.Quotient b b')
    (δ : Path.Homotopic.Quotient b' b'') (x : L.fiber b) :
    L.transport (γ.trans δ) x = L.transport δ (L.transport γ x) := by
  show (L.functor.map (γ ≫ δ)).hom x = _
  rw [Functor.map_comp]
  rfl

theorem d1conn_classIn_of_path (U : Set B) (hU : IsSimplyConnected U) (b₀ : U) {b b' : B}
    (hb : b ∈ U) (hb' : b' ∈ U) (δ : Path b b') (hδ : ∀ t, δ t ∈ U) :
    classIn U hU ⟨b', hb'⟩ b₀ =
      (Path.Homotopic.Quotient.mk δ.symm).trans (classIn U hU ⟨b, hb⟩ b₀) := by
  have := hU.simplyConnectedSpace
  let δU : Path (⟨b, hb⟩ : U) ⟨b', hb'⟩ :=
    { toFun := fun t ↦ ⟨δ t, hδ t⟩
      continuous_toFun := δ.continuous.subtype_mk _
      source' := Subtype.ext δ.source
      target' := Subtype.ext δ.target }
  have hmap : δU.map continuous_subtype_val = δ := by ext t; rfl
  unfold classIn
  rw [← Path.Homotopic.Quotient.mk_trans, ← hmap, Path.map_symm, ← Path.map_trans]
  apply Quotient.sound
  exact (SimplyConnectedSpace.paths_homotopic _ _).map ⟨Subtype.val, continuous_subtype_val⟩

theorem d1conn_flatTransport_of_path (U : Set B) (hU : IsSimplyConnected U) (b₀ : U) {b b' : B}
    (hb : b ∈ U) (hb' : b' ∈ U) (δ : Path b b') (hδ : ∀ t, δ t ∈ U) (y : L.cFiber b') :
    L.flatTransport U hU ⟨b', hb'⟩ b₀ y = L.flatTransport U hU ⟨b, hb⟩ b₀
      (LinearEquiv.baseChange ℚ ℂ _ _ (L.transport (Path.Homotopic.Quotient.mk δ.symm)) y) := by
  unfold flatTransport
  rw [d1conn_classIn_of_path U hU b₀ hb hb' δ hδ]
  induction y using TensorProduct.inductionOn with
  | tmul a m => simp [d1conn_transport_trans]
  | add y z hy hz => simp only [map_add, hy, hz]

theorem d1conn_flatTransport_ratio (U U' : Set B) (hU : IsSimplyConnected U)
    (hU' : IsSimplyConnected U') (b₀ : U) (b₀' : U') {b b' : B}
    (hb : b ∈ U) (hb' : b' ∈ U) (hbU' : b ∈ U') (hb'U' : b' ∈ U') (δ : Path b b')
    (hδ : ∀ t, δ t ∈ U) (hδ' : ∀ t, δ t ∈ U') (x : L.cFiber b₀') :
    L.flatTransport U hU ⟨b', hb'⟩ b₀ ((L.flatTransport U' hU' ⟨b', hb'U'⟩ b₀').symm x) =
      L.flatTransport U hU ⟨b, hb⟩ b₀ ((L.flatTransport U' hU' ⟨b, hbU'⟩ b₀').symm x) := by
  set D := LinearEquiv.baseChange ℚ ℂ _ _ (L.transport (Path.Homotopic.Quotient.mk δ.symm))
  have h1 : (L.flatTransport U' hU' ⟨b', hb'U'⟩ b₀').symm x =
      D.symm ((L.flatTransport U' hU' ⟨b, hbU'⟩ b₀').symm x) := by
    rw [LinearEquiv.symm_apply_eq, L.d1conn_flatTransport_of_path U' hU' b₀' hbU' hb'U' δ hδ']
    simp [D]
  rw [h1, L.d1conn_flatTransport_of_path U hU b₀ hb hb' δ hδ]
  simp [D]

/-- Near a point of `U ∩ U'`, the change of flat trivialisation from `U'` to `U` is constant. -/
theorem d1conn_eventually_flatTransport_ratio [LocallyPathConnectedSpace B] (U U' : Set B)
    (hU : IsSimplyConnected U) (hU' : IsSimplyConnected U') (hUo : IsOpen U) (hUo' : IsOpen U')
    (b₀ : U) (b₀' : U') {b : B} (hb : b ∈ U) (hbU' : b ∈ U') :
    ∀ᶠ b' in nhds b, ∃ (hb' : b' ∈ U) (hb'U' : b' ∈ U'), ∀ x : L.cFiber b₀',
      L.flatTransport U hU ⟨b', hb'⟩ b₀ ((L.flatTransport U' hU' ⟨b', hb'U'⟩ b₀').symm x) =
        L.flatTransport U hU ⟨b, hb⟩ b₀ ((L.flatTransport U' hU' ⟨b, hbU'⟩ b₀').symm x) := by
  filter_upwards [pathComponentIn_mem_nhds ((hUo.inter hUo').mem_nhds ⟨hb, hbU'⟩)] with b' h
  have hJ : JoinedIn (U ∩ U') b b' := h
  have hmem := hJ.mem.2
  exact ⟨hmem.1, hmem.2, fun x ↦ L.d1conn_flatTransport_ratio U U' hU hU' b₀ b₀' hb hmem.1 hbU'
    hmem.2 hJ.somePath (fun t ↦ (hJ.somePath_mem t).1) (fun t ↦ (hJ.somePath_mem t).2) x⟩

end Transport

section Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B] (L : d1_LocalSystem B)


theorem d1conn_flatCoord_flatSection (U : Set B) (hU : IsSimplyConnected U) (b₀ : U)
    (x : L.cFiber b₀) (b : B) (hb : b ∈ U) :
    L.flatCoord U hU b₀ (L.flatSection U hU b₀ x) b = x := by
  simp [flatCoord, flatSection, hb]

theorem d1conn_connection_flatSection [IsManifold 𝓘(ℂ, E) ω B]
    (U : Set B) (hU : IsSimplyConnected U) (hUo : IsOpen U) (b₀ : U) (x : L.cFiber b₀)
    (b : U) (v : E) :
    L.connection E U hU b₀ (L.flatSection U hU b₀ x) b v = 0 := by
  have hev : (d1_coord _ ∘ L.flatCoord U hU b₀ (L.flatSection U hU b₀ x)) =ᶠ[nhds (b : B)]
      fun _ ↦ d1_coord _ x := by
    filter_upwards [hUo.mem_nhds b.2] with b' hb'
    simp [L.d1conn_flatCoord_flatSection U hU b₀ x b' hb']
  simp only [connection, d1_flatDeriv]
  rw [hev.mfderiv_eq, mfderiv_const]
  erw [zero_apply]
  show (L.flatTransport U hU b b₀).symm ((d1_coord (L.cFiber b₀)).symm 0) = 0
  simp only [map_zero]

theorem d1conn_connection_leibniz [IsManifold 𝓘(ℂ, E) ω B]
    (U : Set B) (hU : IsSimplyConnected U) (hUo : IsOpen U) (b₀ : U)
    (g : B → ℂ) (s : ∀ b, L.cFiber b)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω g U) (hs : L.IsHolomorphicSectionOn E U hU b₀ s)
    (b : U) (v : E) :
    L.connection E U hU b₀ (fun b' ↦ g b' • s b') b v =
      (show ℂ from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) g b v) • s b + g b • L.connection E U hU b₀ s b v := by
  have hfc : L.flatCoord U hU b₀ (fun b' ↦ g b' • s b') = fun b' ↦ g b' • L.flatCoord U hU b₀ s b' := by
    funext b'
    by_cases hb' : b' ∈ U <;> simp [flatCoord, hb']
  have hcomp : d1_coord _ ∘ L.flatCoord U hU b₀ (fun b' ↦ g b' • s b') =
      g • (d1_coord _ ∘ L.flatCoord U hU b₀ s) := by
    rw [hfc]; funext b'; simp
  have hgd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) g b :=
    ((hg.contMDiffAt (hUo.mem_nhds b.2)).mdifferentiableAt (by simp))
  have hsd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, _) (d1_coord _ ∘ L.flatCoord U hU b₀ s) b :=
    ((ContMDiffOn.contMDiffAt hs (hUo.mem_nhds b.2)).mdifferentiableAt (by simp))
  have key := congrArg (fun φ ↦ φ (show TangentSpace 𝓘(ℂ, E) (b : B) from v))
    (mvfderiv_smul (I := 𝓘(ℂ, E)) hgd hsd)
  simp only [connection, d1_flatDeriv]
  rw [hcomp]
  erw [key, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]
  simp only [d1conn_mvfderiv_apply, map_add, Function.comp_apply, flatCoord, b.2,
    ↓reduceDIte]
  rw [add_comm]
  congr 1
  · erw [LinearEquiv.map_smul, LinearEquiv.map_smul, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
  · erw [LinearEquiv.map_smul, LinearEquiv.map_smul]

theorem d1conn_connection_congr [IsManifold 𝓘(ℂ, E) ω B]
    (U U' : Set B) (hU : IsSimplyConnected U) (hU' : IsSimplyConnected U')
    (hUo : IsOpen U) (hUo' : IsOpen U') (b₀ : U) (b₀' : U') (s : ∀ b, L.cFiber b)
    (hs : L.IsHolomorphicSectionOn E U' hU' b₀' s) (b : B) (hb : b ∈ U) (hb' : b ∈ U')
    (v : E) :
    L.connection E U hU b₀ s ⟨b, hb⟩ v = L.connection E U' hU' b₀' s ⟨b, hb'⟩ v := by
  have : LocallyPathConnectedSpace B := ChartedSpace.locallyPathConnectedSpace E B
  let A : L.cFiber b₀' ≃ₗ[ℂ] L.cFiber b₀ :=
    (L.flatTransport U' hU' ⟨b, hb'⟩ b₀').symm.trans (L.flatTransport U hU ⟨b, hb⟩ b₀)
  let M : (Fin (Module.finrank ℂ (L.cFiber b₀')) → ℂ) →L[ℂ]
      (Fin (Module.finrank ℂ (L.cFiber b₀)) → ℂ) :=
    LinearMap.toContinuousLinearMap
      ((d1_coord _).toLinearMap ∘ₗ A.toLinearMap ∘ₗ (d1_coord _).symm.toLinearMap)
  have hev : d1_coord _ ∘ L.flatCoord U hU b₀ s =ᶠ[nhds b]
      M ∘ (d1_coord _ ∘ L.flatCoord U' hU' b₀' s) := by
    filter_upwards [L.d1conn_eventually_flatTransport_ratio U U' hU hU' hUo hUo' b₀ b₀' hb hb']
      with b' ⟨h1, h2, h⟩
    have := h (L.flatTransport U' hU' ⟨b', h2⟩ b₀' (s b'))
    rw [LinearEquiv.symm_apply_apply] at this
    simp [M, A, flatCoord, h1, h2, this]
  have hsd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, _) (d1_coord _ ∘ L.flatCoord U' hU' b₀' s) b :=
    ((ContMDiffOn.contMDiffAt hs (hUo'.mem_nhds hb')).mdifferentiableAt (by simp))
  simp only [connection, d1_flatDeriv]
  rw [hev.mfderiv_eq]
  erw [d1conn_mfderiv_clm_comp M hsd v]
  simp only [M, A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply]
  erw [LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

end Connection

end d1_LocalSystem

end HodgeLean.Foundations.Program
