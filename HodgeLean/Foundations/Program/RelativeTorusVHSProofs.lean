module

public import HodgeLean.Foundations.Program.RelativeTorusVHSDefs
public import HodgeLean.Foundations.Program.RelativeTorusVHSPol
public import HodgeLean.Foundations.Program.RelativeTorusVHSAna

@[expose] public section

/-! # Proof obligations for the cohomology variation of a B2 torus family -/

noncomputable section

open CategoryTheory Manifold
open scoped TensorProduct ContDiff Matrix

namespace HodgeLean.Foundations.Program

open HodgeBlocks

section Fibre

variable (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

theorem b2b_filtration_isHodge_aux (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F) :
    d1_IsHodgeFiltration 1 (b2b_filtration Λ F) :=
  b2bpol_filtration_isHodge Λ F hF

theorem b2b_dualForm_flat_apply_aux (Q : LinearMap.BilinForm ℤ Λ) (hQ : Q.Nondegenerate)
    (u v : Λ) :
    b2b_dualForm Λ Q (b2b_flat Λ Q ((1 : ℚ) ⊗ₜ u)) (b2b_flat Λ Q ((1 : ℚ) ⊗ₜ v)) =
      (Q u v : ℚ) := by
  rw [b2bpol_dualForm_flat Λ Q (b2bpol_flat_bijective Λ Q hQ.1),
    LinearMap.BilinForm.baseChange_tmul]
  simp

theorem b2b_dualForm_isPolarized_aux (F : Submodule ℂ (ℂ ⊗[ℤ] Λ))
    (Q : LinearMap.BilinForm ℤ Λ) (hF : b2_IsWeightOne Λ F) (hQ : b2_IsRiemannForm Λ F Q) :
    d1_IsPolarizedFiltration 1 (b2b_dualForm Λ Q) (b2b_filtration Λ F) :=
  b2bpol_dualForm_isPolarized Λ F Q hF hQ

end Fibre

section LocalSystem

variable {B : Type*} [TopologicalSpace B]

theorem b2b_dualTransport_apply_aux (L : b2_LatticeLocalSystem B) {b b' : B}
    (γ : Path.Homotopic.Quotient b b') (φ : b2b_dual (L.fiber b)) :
    (b2b_dualLocalSystem L).transport γ φ =
      φ ∘ₗ (L.transport γ).symm.toIntLinearEquiv.toLinearMap := by
  apply LinearMap.ext
  intro x
  change φ ((L.functor.map (Groupoid.inv γ)).hom x) = _
  simp [b2_LatticeLocalSystem.transport]

theorem b2b_dualTransport_const_aux (W : Type) [AddCommGroup W] [Module.Free ℤ W]
    [Module.Finite ℤ W] {b b' : B} (γ : Path.Homotopic.Quotient b b')
    (φ : (b2b_dualLocalSystem (b2_constLocalSystem B W)).fiber b) :
    (b2b_dualLocalSystem (b2_constLocalSystem B W)).transport γ φ = φ := by
  rw [show (b2b_dualLocalSystem (b2_constLocalSystem B W)).transport γ φ =
    φ ∘ₗ ((b2_constLocalSystem B W).transport γ).symm.toIntLinearEquiv.toLinearMap from
      b2b_dualTransport_apply_aux (b2_constLocalSystem B W) γ φ]
  apply LinearMap.ext
  intro x
  rfl

theorem b2b_dualForm_flat_aux (L : b2_LatticeLocalSystem B)
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hQ : ∀ (b b' : B) (γ : Path.Homotopic.Quotient b b') (x y : L.fiber b),
      Q b' (L.transport γ x) (L.transport γ y) = Q b x y)
    (b b' : B) (γ : Path.Homotopic.Quotient b b') (φ ψ : (b2b_dualLocalSystem L).fiber b) :
    b2b_dualForm (L.fiber b') (Q b') ((b2b_dualLocalSystem L).transport γ φ)
      ((b2b_dualLocalSystem L).transport γ ψ) = b2b_dualForm (L.fiber b) (Q b) φ ψ := by
  exact (congrArg₂ (fun x y ↦ b2b_dualForm (L.fiber b') (Q b') x y)
    (b2b_dualTransport_apply_aux L γ φ) (b2b_dualTransport_apply_aux L γ ψ)).trans
    (b2bpol_dualForm_comp (L.fiber b) (Q b) (Q b') (L.transport γ) (hQ b b' γ) φ ψ)

end LocalSystem

section Family

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]

theorem b2b_filtration_holomorphic_aux (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b)) (hF : L.IsHolomorphicSubbundle E F)
    (hw : ∀ b, b2_IsWeightOne (L.fiber b) (F b)) (p : ℤ) :
    (b2b_dualLocalSystem L).IsHolomorphicSubbundle E
      (fun b ↦ b2b_filtration (L.fiber b) (F b) p) :=
  b2bAna_filtration_holomorphic E L F hF hw p

theorem b2b_filtration_transversal_aux (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b)) :
    (b2b_dualLocalSystem L).IsTransversal E (fun p b ↦ b2b_filtration (L.fiber b) (F b) p) := by
  intro U hU _ b₀ p s _ hsF b v
  by_cases hp : p ≤ 1
  · show _ ∈ b2b_filtration (L.fiber b) (F b) (p - 1)
    rw [show b2b_filtration (L.fiber b) (F b) (p - 1) = ⊤ by
      simp [b2b_filtration, b2b_weightOne, show p - 1 ≤ 0 by omega]]
    exact Submodule.mem_top
  · have hs0 : ∀ b' : U, s b' = 0 := fun b' ↦ by
      have hs := hsF b'
      have hbot : b2b_filtration (L.fiber b') (F b') p = ⊥ := by
        simp [b2b_filtration, b2b_weightOne, show ¬ p ≤ 0 by omega,
          show p ≠ 1 by omega]
      change s (b' : B) ∈ b2b_filtration (L.fiber b') (F b') p at hs
      rw [hbot] at hs
      exact (Submodule.mem_bot ℂ).mp hs
    have hc : (b2b_dualLocalSystem L).flatCoord U hU b₀ s = fun _ ↦ 0 := by
      funext b'
      by_cases hb : b' ∈ U
      · simp only [d1_LocalSystem.flatCoord, hb, dite_true]
        rw [hs0 ⟨b', hb⟩, map_zero]
      · simp [d1_LocalSystem.flatCoord, hb]
    have hd : d1_flatDeriv E
        (fun _ : B ↦ (0 : (b2b_dualLocalSystem L).cFiber b₀)) b v = 0 := by
      have hz : (d1_coord _ ∘ fun _ : B ↦ (0 : (b2b_dualLocalSystem L).cFiber b₀)) =
          fun _ ↦ 0 := by funext; simp
      rw [d1_flatDeriv, hz, mfderiv_const]
      exact map_zero _
    simp only [d1_LocalSystem.connection, hc, hd, map_zero]
    exact Submodule.zero_mem _

end Family

section KodairaSpencer

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]

theorem b2b_periodDerivative_aux [IsManifold 𝓘(ℂ, E) ω B] (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b)) (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hhol : ∀ p, (b2b_dualLocalSystem L).IsHolomorphicSubbundle E
      (fun b ↦ b2b_filtration (L.fiber b) (F b) p))
    (htr : (b2b_dualLocalSystem L).IsTransversal E
      (fun p b ↦ b2b_filtration (L.fiber b) (F b) p))
    (hflat : ∀ (b b' : B) (γ : Path.Homotopic.Quotient b b')
      (x y : (b2b_dualLocalSystem L).fiber b),
      b2b_dualForm (L.fiber b') (Q b') ((b2b_dualLocalSystem L).transport γ x)
        ((b2b_dualLocalSystem L).transport γ y) = b2b_dualForm (L.fiber b) (Q b) x y)
    (hpol : ∀ b, d1_IsPolarizedFiltration 1 (b2b_dualForm (L.fiber b) (Q b))
      (b2b_filtration (L.fiber b) (F b)))
    (U : Set B) (hU : IsSimplyConnected U) (b₀ b : U)
    (hb : (b : B) ∈ d1_chartDomain (b2b_mkVHS E L F Q hhol htr hflat hpol) U hU b₀ 1 1) :
    LinearMap.ker (show E →L[ℂ] (Fin 1 →
        Fin (Module.finrank ℂ ((b2b_mkVHS E L F Q hhol htr hflat hpol).L.cFiber b₀)) →
        Fin (Module.finrank ℂ ((b2b_mkVHS E L F Q hhol htr hflat hpol).L.cFiber b₀)) → ℂ) from
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin 1 →
        Fin (Module.finrank ℂ ((b2b_mkVHS E L F Q hhol htr hflat hpol).L.cFiber b₀)) →
        Fin (Module.finrank ℂ ((b2b_mkVHS E L F Q hhol htr hflat hpol).L.cFiber b₀)) → ℂ)
        (d1_chartPeriod (b2b_mkVHS E L F Q hhol htr hflat hpol) U hU b₀ 1 1) b).toLinearMap =
      LinearMap.ker (b2b_kodairaSpencer E L F U hU b) :=
  b2bAna_periodDerivative E L F Q hhol htr hflat hpol U hU b₀ b hb

theorem b2b_kodairaSpencer_independent_aux [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (U U' : Set B) (hU : IsSimplyConnected U) (hU' : IsSimplyConnected U') (b : B)
    (hb : b ∈ interior U) (hb' : b ∈ interior U') :
    b2b_kodairaSpencer E L F U hU ⟨b, interior_subset hb⟩ =
      b2b_kodairaSpencer E L F U' hU' ⟨b, interior_subset hb'⟩ := by
  unfold b2b_kodairaSpencer
  rw [b2bAna_projDeriv_eq E L F U U' hU hU' b hb hb' (interior_subset hb) (interior_subset hb')]

theorem b2b_kodairaSpencer_const_aux (W : Type) [AddCommGroup W] [Module.Free ℤ W]
    [Module.Finite ℤ W] (F₀ : Submodule ℂ (ℂ ⊗[ℤ] W)) (U : Set B) (hU : IsSimplyConnected U)
    (b₀ : U) :
    b2b_kodairaSpencer E (b2_constLocalSystem B W) (b2_constF B W F₀) U hU b₀ = 0 := by
  classical
  have hflat (b : U)
      (x : (b2b_dualLocalSystem (b2_constLocalSystem B W)).cFiber b) :
      (b2b_dualLocalSystem (b2_constLocalSystem B W)).flatTransport U hU b b₀ x = x := by
    induction x using TensorProduct.inductionOn with
    | tmul c φ =>
        change c ⊗ₜ[ℚ] ((b2b_dualLocalSystem (b2_constLocalSystem B W)).transport _ φ) = _
        rw [b2b_dualTransport_const_aux]
        rfl
    | add x y hx hy => rw [map_add, hx, hy]; rfl
  have hline (c : B) :
      b2b_periodLine (b2_constLocalSystem B W) (b2_constF B W F₀) U hU b₀ c =
        b2b_hodgeOne ((b2_constLocalSystem B W).fiber b₀) (b2_constF B W F₀ b₀) := by
    by_cases hc : c ∈ U
    · refine (dite_eq_left hc).trans ?_
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change y ∈ b2b_hodgeOne W F₀ at hy
        change ((b2b_dualLocalSystem (b2_constLocalSystem B W)).flatTransport
          U hU ⟨c, hc⟩ b₀ y) ∈ b2b_hodgeOne W F₀
        rw [hflat]
        exact hy
      · intro hx
        change x ∈ b2b_hodgeOne W F₀ at hx
        refine ⟨x, hx, ?_⟩
        exact hflat ⟨c, hc⟩ x
    · exact dite_eq_right_of_eq_false (eq_false hc)
  have hmatrix : b2b_projMatrix (b2_constLocalSystem B W) (b2_constF B W F₀)
      U hU b₀ = fun _ ↦ b2b_projMatrix (b2_constLocalSystem B W) (b2_constF B W F₀)
        U hU b₀ b₀ := by
    funext c
    simp only [b2b_projMatrix, hline]
    rfl
  have hderiv : b2b_projDeriv E (b2_constLocalSystem B W) (b2_constF B W F₀)
      U hU b₀ = 0 := by
    rw [b2b_projDeriv, hmatrix, mfderiv_const]
    change _ ∘ₗ (0 : E →ₗ[ℂ] _) = 0
    exact LinearMap.comp_zero _
  ext v φ
  rw [b2b_kodairaSpencer, hderiv]
  rfl

end KodairaSpencer

section Marked

variable {g : ℕ}

theorem b2b_marked_pairing_aux (x : ℂ ⊗[ℚ] b2b_dual (Fin (2 * g) → ℤ)) :
    b2b_pairing (Fin (2 * g) → ℤ) x =
      d2b_pairing g (LinearEquiv.baseChange ℚ ℂ _ _ (b2b_markedEquiv g) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul c φ =>
      apply LinearMap.ext
      intro z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp [map_add, hx, hy]
      | tmul d n =>
          simp only [b2b_pairing, b2b_cplxForm, LinearMap.liftBaseChange_tmul,
            LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, LinearMap.coe_comp,
            LinearMap.coe_restrictScalars, Function.comp_apply,
            LinearMap.pi_apply_eq_sum_univ φ n, zsmul_eq_mul, map_sum,
            Algebra.linearMap_apply, eq_ratCast, Rat.cast_mul, Rat.cast_intCast,
            smul_eq_mul, d2b_pairing, d2_vec, LinearEquiv.symm_symm, d2b_vecZ,
            b2b_markedEquiv, LinearEquiv.baseChange_tmul, LinearMap.compl₁₂_apply,
            LinearEquiv.coe_coe, Module.Basis.equivFun_apply, dotProductBilin_apply_apply,
            dotProduct, Module.Basis.baseChange_repr_tmul, Pi.basisFun_repr,
            Module.Basis.constr_symm_apply, Pi.basisFun_apply, Algebra.smul_mul_assoc]
          have he (k : Fin (2 * g)) :
              φ (Pi.single k 1) = φ (fun j ↦ if k = j then 1 else 0) := by
            congr 1
            funext j
            by_cases h : k = j
            · subst j
              simp [Pi.single_apply]
            · have h' : j ≠ k := Ne.symm h
              simp [Pi.single_apply, h, h']
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [he k]
          push_cast
          simp only [Algebra.smul_def]
          simp only [eq_ratCast]
          push_cast
          ring

theorem b2b_marked_hodgeOne_aux (P : Fin g → Fin (2 * g) → ℂ) :
    (b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF P)).map
      (LinearEquiv.baseChange ℚ ℂ _ _ (b2b_markedEquiv g)).toLinearMap = d2_hodgeOne P := by
  ext c
  have hann : c ∈ d2_hodgeOne P ↔
      ∀ n ∈ d2b_homologyF P, d2b_pairing g c n = 0 := by
    change c ∈ (d2_hodgeOne P : Set _) ↔ c ∈
      {c | ∀ n ∈ d2b_homologyF P, d2b_pairing g c n = 0}
    rw [d2b_hodgeOne_eq_annihilator]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hann.mpr fun n hn ↦ by
      change d2b_pairing g
        (LinearEquiv.baseChange ℚ ℂ _ _ (b2b_markedEquiv g) x) n = 0
      rw [← b2b_marked_pairing_aux]
      exact (Submodule.mem_dualAnnihilator _).mp hx n hn
  · intro hc
    have hc := hann.mp hc
    let e := LinearEquiv.baseChange ℚ ℂ _ _ (b2b_markedEquiv g)
    refine ⟨e.symm c, ?_, e.apply_symm_apply c⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun n hn ↦ by
      rw [b2b_marked_pairing_aux, e.apply_symm_apply]
      exact hc n hn

theorem b2b_marked_dualForm_aux (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
    (φ ψ : b2b_dual (Fin (2 * g) → ℤ)) :
    b2b_dualForm (Fin (2 * g) → ℤ) (Matrix.toLinearMap₂' ℤ A) φ ψ =
      d2_dualForm A (b2b_markedEquiv g φ) (b2b_markedEquiv g ψ) :=
  b2bpol_marked_dualForm A φ ψ

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace B] [ChartedSpace E B]

theorem b2b_d2_vhs_comparison_aux [IsManifold 𝓘(ℂ, E) ω B]
    (X : d2_MarkedPeriodFamily E B g) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
    (hA : ∀ b, d2_IsRiemannForm (X.period b) A)
    (hhol : ∀ p, (b2b_dualLocalSystem (d2b_localSystem B g)).IsHolomorphicSubbundle E
      (fun b ↦ b2b_filtration (Fin (2 * g) → ℤ) (d2b_homologyF (X.period b)) p))
    (htr : (b2b_dualLocalSystem (d2b_localSystem B g)).IsTransversal E
      (fun p b ↦ b2b_filtration (Fin (2 * g) → ℤ) (d2b_homologyF (X.period b)) p))
    (hflat : ∀ (b b' : B) (γ : Path.Homotopic.Quotient b b')
      (x y : (b2b_dualLocalSystem (d2b_localSystem B g)).fiber b),
      b2b_dualForm (Fin (2 * g) → ℤ) (Matrix.toLinearMap₂' ℤ A)
        ((b2b_dualLocalSystem (d2b_localSystem B g)).transport γ x)
        ((b2b_dualLocalSystem (d2b_localSystem B g)).transport γ y) =
        b2b_dualForm (Fin (2 * g) → ℤ) (Matrix.toLinearMap₂' ℤ A) x y)
    (hpol : ∀ b, d1_IsPolarizedFiltration 1
      (b2b_dualForm (Fin (2 * g) → ℤ) (Matrix.toLinearMap₂' ℤ A))
      (b2b_filtration (Fin (2 * g) → ℤ) (d2b_homologyF (X.period b)))) :
    b2b_IsVHSIso E
      (b2b_mkVHS E (d2b_localSystem B g) (fun b ↦ d2b_homologyF (X.period b))
        (fun _ ↦ Matrix.toLinearMap₂' ℤ A) hhol htr hflat hpol)
      (d2_toriVHS X A hA) (fun _ ↦ b2b_markedEquiv g) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro b b' γ x
    dsimp only [b2b_mkVHS, d2_toriVHS, d2_mkVHS] at x ⊢
    change b2b_markedEquiv g
        ((b2b_dualLocalSystem (b2_constLocalSystem B (Fin (2 * g) → ℤ))).transport γ x) =
      b2b_markedEquiv g x
    exact congrArg (b2b_markedEquiv g)
      (b2b_dualTransport_const_aux (Fin (2 * g) → ℤ) γ x)
  · intro p b
    change (b2b_filtration (Fin (2 * g) → ℤ) (d2b_homologyF (X.period b)) p).map
        (LinearEquiv.baseChange ℚ ℂ _ _ (b2b_markedEquiv g)).toLinearMap =
      d2_filtration (X.period b) p
    by_cases hp0 : p ≤ 0
    · rw [show b2b_filtration (Fin (2 * g) → ℤ) (d2b_homologyF (X.period b)) p = ⊤ by
          simp [b2b_filtration, b2b_weightOne, hp0], Submodule.map_top,
        LinearMap.range_eq_top.mpr
          (LinearEquiv.baseChange ℚ ℂ _ _ (b2b_markedEquiv g)).surjective]
      simp [d2_filtration, hp0]
    · by_cases hp1 : p = 1
      · subst p
        simpa [b2b_filtration, b2b_weightOne, d2_filtration] using
          b2b_marked_hodgeOne_aux (X.period b)
      · simp [b2b_filtration, b2b_weightOne, d2_filtration, hp0, hp1]
  · intro b x y
    exact (b2b_marked_dualForm_aux A x y).symm

theorem b2b_d2_kodairaSpencer_comparison_aux [IsManifold 𝓘(ℂ, E) ω B]
    (X : d2_MarkedPeriodFamily E B g) (U : Set B) (hU : IsSimplyConnected U) (hUo : IsOpen U)
    (b : U) (v : E) (φ : Module.Dual ℂ (Fin g → ℂ))
    (x : b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF (X.period b)))
    (y : ℂ ⊗[ℚ] b2b_dual (Fin (2 * g) → ℤ))
    (hx : LinearEquiv.baseChange ℚ ℂ _ _ (b2b_markedEquiv g) x = d2_evalBilin (X.period b) φ)
    (hy : b2b_kodairaSpencer E (d2b_localSystem B g) (fun b ↦ d2b_homologyF (X.period b))
      U hU b v x = Submodule.Quotient.mk y) :
    d2_kodairaSpencer X b v φ =
      Submodule.Quotient.mk (LinearEquiv.baseChange ℚ ℂ _ _ (b2b_markedEquiv g) y) :=
  b2bAna_d2_comparison b2b_marked_hodgeOne_aux X U hU hUo b v φ x y hx hy

theorem b2b_kodairaSpencer_elliptic_injective_aux (U : Set d2_upperHalf)
    (hU : IsSimplyConnected U) (hUo : IsOpen U) (τ : U) :
    Function.Injective (b2b_kodairaSpencer ℂ (d2b_localSystem d2_upperHalf 1)
      (fun τ ↦ d2b_homologyF (d2_ellipticPeriodFamily.period τ)) U hU τ) := by
  intro v w hvw
  apply d2_kodairaSpencer_elliptic_injective τ
  apply LinearMap.ext
  intro φ
  have hmem : d2_evalBilin (d2_ellipticPeriodFamily.period τ) φ ∈
      d2_hodgeOne (d2_ellipticPeriodFamily.period τ) := by
    exact ⟨φ, rfl⟩
  rw [← b2b_marked_hodgeOne_aux] at hmem
  obtain ⟨x, hxmem, hx⟩ := hmem
  let x' : b2b_hodgeOne (Fin (2 * 1) → ℤ)
      (d2b_homologyF (d2_ellipticPeriodFamily.period τ)) := ⟨x, hxmem⟩
  have hx' : LinearEquiv.baseChange ℚ ℂ _ _ (b2b_markedEquiv 1) x' =
      d2_evalBilin (d2_ellipticPeriodFamily.period τ) φ := by
    change LinearMap.baseChange ℂ (b2b_markedEquiv 1).toLinearMap x = _
    exact hx
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_surjective
    (b2b_hodgeOne (Fin (2 * 1) → ℤ)
      (d2b_homologyF (d2_ellipticPeriodFamily.period τ))))
    (b2b_kodairaSpencer ℂ (d2b_localSystem d2_upperHalf 1)
      (fun t ↦ d2b_homologyF (d2_ellipticPeriodFamily.period t)) U hU τ v x')
  have hyv : b2b_kodairaSpencer ℂ (d2b_localSystem d2_upperHalf 1)
      (fun t ↦ d2b_homologyF (d2_ellipticPeriodFamily.period t)) U hU τ v x' =
      Submodule.Quotient.mk y := hy.symm
  have hyw : b2b_kodairaSpencer ℂ (d2b_localSystem d2_upperHalf 1)
      (fun t ↦ d2b_homologyF (d2_ellipticPeriodFamily.period t)) U hU τ w x' =
      Submodule.Quotient.mk y := by rw [← hyv, LinearMap.congr_fun hvw x']
  rw [b2b_d2_kodairaSpencer_comparison_aux d2_ellipticPeriodFamily U hU hUo τ v φ x' y
      hx' hyv,
    b2b_d2_kodairaSpencer_comparison_aux d2_ellipticPeriodFamily U hU hUo τ w φ x' y
      hx' hyw]

end Marked

end HodgeLean.Foundations.Program
