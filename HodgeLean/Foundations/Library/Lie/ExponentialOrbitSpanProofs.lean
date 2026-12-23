module

public import HodgeLean.Foundations.Library.Lie.ExponentialOrbitSpanDefs
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas

public section

/-! # Finite exponential charts and orbit spans: proof -/

namespace HodgeLean.Foundations.Library.Lie.ExponentialOrbitSpanProofs

private theorem expGL_inv_eq_neg_direction {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    (g2k_expGL D t)⁻¹ = g2k_expGL (-D) t := by
  symm
  apply eq_inv_of_mul_eq_one_right
  apply Units.ext
  rw [Units.val_mul, Units.val_one, g2k_coe_expGL, g2k_coe_expGL, smul_neg, ← neg_smul,
    ← g2k_exp_add, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

open scoped Matrix.Norms.Operator in
private theorem quaternionFamily_bracket_mem {n : ℕ}
    (L : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (X Y : Matrix (Fin n) (Fin n) ℂ)
    (hOrbit : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • X) * Y *
      NormedSpace.exp ((t : ℂ) • (-X)) ∈ L) :
    X * Y - Y * X ∈ L := by
  let curve := fun t : ℂ => NormedSpace.exp (t • X) * Y * NormedSpace.exp (t • (-X))
  have hExp (A : Matrix (Fin n) (Fin n) ℂ) := hasDerivAt_exp_smul_const A (0 : ℂ)
  have hCurve := ((hExp X).mul_const Y).mul (hExp (-X))
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, mul_neg, ← sub_eq_add_neg] at hCurve
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L _).mp
  intro phi hPhi
  have hDeriv : HasDerivAt (fun t : ℂ => phi (curve t)) (phi (X * Y - Y * X)) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact phi.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hCurve
  have hReal := hDeriv.comp_ofReal
  have hZero : (fun t : ℝ => phi (curve t)) = fun _ => 0 := by
    funext t
    exact (Submodule.mem_dualAnnihilator phi).mp hPhi _ (hOrbit t)
  rw [hZero] at hReal
  exact hReal.unique (hasDerivAt_const 0 0)

/-- Proof of `exists_expWord_chart_span_eq`.
Source: bookkeeping: shown here. Setting: Abdulali, Internat. J. Math. 10 (1999), §§2.5 and 4. -/
theorem exists_expWord_chart_span_eq_aux {ι : Type*} {n : ℕ}
    (𝔤 : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (X : ι → Matrix (Fin n) (Fin n) ℂ)
    (hX : Submodule.span ℂ (Set.range X) = 𝔤)
    (hAd : ∀ i (t : ℝ), ∀ A ∈ 𝔤,
      (g2k_expGL (X i) (t : ℂ)).val * A * (g2k_expGL (X i) (t : ℂ))⁻¹.val ∈ 𝔤)
    (hSimple : ∀ I ≤ 𝔤, (∀ A ∈ 𝔤, ∀ B ∈ I, A * B - B * A ∈ I) → I = ⊥ ∨ I = 𝔤)
    (Y : Matrix (Fin n) (Fin n) ℂ) (hY : Y ∈ 𝔤) (hY0 : Y ≠ 0) :
    ∃ (m : ℕ) (d : Fin m → ι),
      Submodule.span ℂ (Set.range fun t : Fin m → ℝ =>
        (expWord X (List.ofFn fun i => (d i, t i))).val * Y *
          (expWord X (List.ofFn fun i => (d i, t i)))⁻¹.val) = 𝔤 := by
  classical
  let conj (u : Matrix.GeneralLinearGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :=
    u.val * A * u⁻¹.val
  let orbit (w : List (ι × ℝ)) := conj (expWord X w) Y
  let L := Submodule.span ℂ (Set.range orbit)
  have hEmpty : orbit [] = Y := by
    simp only [orbit, conj, expWord, List.map_nil, List.prod_nil, inv_one, Units.val_one,
      one_mul, mul_one]
  have hPrepend (i : ι) (t : ℝ) (w : List (ι × ℝ)) :
      orbit ((i, t) :: w) = conj (g2k_expGL (X i) (t : ℂ)) (orbit w) := by
    simp only [orbit, conj, expWord, List.map_cons, List.prod_cons, mul_inv_rev,
      Units.val_mul, mul_assoc]
  have hLe : L ≤ 𝔤 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    induction w with
    | nil =>
      change orbit [] ∈ 𝔤
      rwa [hEmpty]
    | cons p w ih =>
      rcases p with ⟨i, t⟩
      rw [hPrepend]
      exact hAd i t _ ih
  have hYmem : Y ∈ L := Submodule.subset_span ⟨[], hEmpty⟩
  have hStable (i : ι) (t : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A ∈ L) :
      conj (g2k_expGL (X i) (t : ℂ)) A ∈ L := by
    refine Submodule.span_induction (p := fun B _ => conj (g2k_expGL (X i) (t : ℂ)) B ∈ L)
      ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨w, rfl⟩
      rw [← hPrepend]
      exact Submodule.subset_span ⟨_, rfl⟩
    · simpa only [conj, mul_zero, zero_mul] using L.zero_mem
    · intro A B _ _ hA hB
      simpa only [conj, mul_add, add_mul] using L.add_mem hA hB
    · intro c A _ hA
      simpa only [conj, mul_smul_comm, smul_mul_assoc] using L.smul_mem c hA
  have hBracket (i : ι) (B : Matrix (Fin n) (Fin n) ℂ) (hB : B ∈ L) :
      X i * B - B * X i ∈ L := by
    apply quaternionFamily_bracket_mem L (X i) B
    intro t
    simpa only [conj, expGL_inv_eq_neg_direction, g2k_coe_expGL] using hStable i t B hB
  have hIdeal : ∀ A ∈ 𝔤, ∀ B ∈ L, A * B - B * A ∈ L := by
    intro A hA B hB
    rw [← hX] at hA
    refine Submodule.span_induction (p := fun C _ => C * B - B * C ∈ L) ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨i, rfl⟩
      exact hBracket i B hB
    · simpa only [zero_mul, mul_zero, sub_zero] using L.zero_mem
    · intro C D _ _ hC hD
      rw [add_mul, mul_add, add_sub_add_comm]
      exact L.add_mem hC hD
    · intro c C _ hC
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
      exact L.smul_mem c hC
  have hSpan : L = 𝔤 := by
    rcases hSimple L hLe hIdeal with hBot | hEq
    · exact (hY0 ((Submodule.mem_bot ℂ).mp (hBot ▸ hYmem))).elim
    · exact hEq
  obtain ⟨f, hf, hfSpan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range orbit)
  choose words hWords using hf
  let chart (m : ℕ) (d : Fin m → ι) (t : Fin m → ℝ) :=
    expWord X (List.ofFn fun i => (d i, t i))
  have hChartZero (m : ℕ) (d : Fin m → ι) : chart m d (fun _ => 0) = 1 := by
    have hZero (i : ι) : g2k_expGL (X i) 0 = 1 := by
      apply Units.ext
      rw [Units.val_one, g2k_coe_expGL, zero_smul, NormedSpace.exp_zero]
    simp only [chart, expWord, List.map_ofFn, Function.comp_def, Complex.ofReal_zero,
      hZero, List.ofFn_const, List.prod_replicate, one_pow]
  have hAppend {a b : ℕ} (da : Fin a → ι) (db : Fin b → ι) (ta : Fin a → ℝ) (tb : Fin b → ℝ) :
      chart (a + b) (Fin.append da db) (Fin.append ta tb) = chart a da ta * chart b db tb := by
    have hPairs : (fun i => (Fin.append da db i, Fin.append ta tb i)) =
        Fin.append (fun i => (da i, ta i)) (fun i => (db i, tb i)) :=
      funext (Fin.addCases (fun i => by simp only [Fin.append_left])
        (fun i => by simp only [Fin.append_right]))
    simp only [chart, hPairs, List.ofFn_fin_append, expWord, List.map_append, List.prod_append]
  -- A new block realizes its own word with the tail set to zero, and vice versa.
  have hCover (ws : List (List (ι × ℝ))) :
      ∃ (m : ℕ) (d : Fin m → ι), ∀ w ∈ ws, ∃ t, chart m d t = expWord X w := by
    induction ws with
    | nil => exact ⟨0, Fin.elim0, fun _ h => nomatch h⟩
    | cons w ws ih =>
      obtain ⟨m, d, hd⟩ := ih
      let dw : Fin w.length → ι := fun i => (w.get i).1
      let tw : Fin w.length → ℝ := fun i => (w.get i).2
      have hw : chart w.length dw tw = expWord X w := by
        simpa only [chart, dw, tw, Prod.mk.eta] using congrArg (expWord X) (List.ofFn_get w)
      refine ⟨w.length + m, Fin.append dw d, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨Fin.append tw (fun _ => 0), by rw [hAppend, hw, hChartZero, mul_one]⟩
      · obtain ⟨t, ht⟩ := hd v hv
        exact ⟨Fin.append (fun _ => 0) t, by rw [hAppend, hChartZero, one_mul, ht]⟩
  obtain ⟨m, d, hd⟩ := hCover (List.ofFn words)
  refine ⟨m, d, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact hLe (Submodule.subset_span (s := Set.range orbit) ⟨List.ofFn (fun i => (d i, t i)), rfl⟩)
  · rw [← hSpan, show L = _ from hfSpan.symm]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    obtain ⟨t, ht⟩ := hd (words i) ((List.mem_ofFn' _ _).mpr ⟨i, rfl⟩)
    exact ⟨t, (congrArg (fun u => conj u Y) ht).trans (hWords i)⟩

/-- Auxiliary proof of `expWord_chart_analytic`.
Source: Mathlib v4.36.0, `Differentiable.analyticAt` (Cauchy integral formula). -/
theorem expWord_chart_analytic_aux {ι : Type*} {n m : ℕ}
    (X : ι → Matrix (Fin n) (Fin n) ℂ) (d : Fin m → ι) (i j : Fin n) :
    AnalyticOnNhd ℝ (fun t : Fin m → ℝ =>
        (expWord X (List.ofFn fun a => (d a, t a))).val i j) Set.univ ∧
      AnalyticOnNhd ℝ (fun t : Fin m → ℝ =>
        (expWord X (List.ofFn fun a => (d a, t a)))⁻¹.val i j) Set.univ := by
  have hAt (s : Fin m → ℝ) :
      AnalyticAt ℝ (fun t : Fin m → ℝ => (expWord X (List.ofFn fun a => (d a, t a))).val i j) s ∧
        AnalyticAt ℝ (fun t : Fin m → ℝ =>
          (expWord X (List.ofFn fun a => (d a, t a)))⁻¹.val i j) s := by
    have hExp (D : Matrix (Fin n) (Fin n) ℂ) (a : Fin m) (p q : Fin n) :
        AnalyticAt ℝ (fun t : Fin m → ℝ => (g2k_expGL D (t a : ℂ)).val p q) s := by
      have hDiff : Differentiable ℂ (fun z : ℂ => (g2k_expGL D z).val p q) := by
        intro z
        simpa only [g2k_coe_expGL, mul_one] using
          (g2k_hasDerivAt_exp_mul D 1 z p q).differentiableAt
      let u : (Fin m → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj a)
      have hu (t : Fin m → ℝ) : u t = (t a : ℂ) := by
        simp only [u, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          Complex.ofRealCLM_apply]
      have hAnalytic : AnalyticAt ℝ (fun z : ℂ => (g2k_expGL D z).val p q) (u s) :=
        (hDiff.analyticAt (u s)).restrictScalars
      have hComp := hAnalytic.comp (f := ⇑u) (u.analyticAt s)
      simpa only [Function.comp_def, hu] using hComp
    let word (w : List (Fin m)) (t : Fin m → ℝ) : Matrix.GeneralLinearGroup (Fin n) ℂ :=
      expWord X (w.map fun a => (d a, t a))
    have hWord (w : List (Fin m)) (p q : Fin n) :
        AnalyticAt ℝ (fun t => (word w t).val p q) s ∧
          AnalyticAt ℝ (fun t => (word w t)⁻¹.val p q) s := by
      induction w generalizing p q with
      | nil =>
          simp only [word, expWord, List.map_nil, List.prod_nil, inv_one, Units.val_one]
          exact ⟨analyticAt_const, analyticAt_const⟩
      | cons a w ih =>
          have hCons (t : Fin m → ℝ) :
              word (a :: w) t = g2k_expGL (X (d a)) (t a : ℂ) * word w t := by
            simp only [word, expWord, List.map_cons, List.prod_cons]
          constructor
          · simp only [hCons, Units.val_mul, Matrix.mul_apply]
            exact Finset.analyticAt_fun_sum _ fun k _ =>
              (hExp (X (d a)) a p k).fun_mul (ih k q).1
          · simp only [hCons, mul_inv_rev, Units.val_mul, expGL_inv_eq_neg_direction, Matrix.mul_apply]
            exact Finset.analyticAt_fun_sum _ fun k _ =>
              (ih p k).2.fun_mul (hExp (-X (d a)) a k q)
    have hChart (t : Fin m → ℝ) :
        word (List.ofFn id) t = expWord X (List.ofFn fun a => (d a, t a)) := by
      simp only [word, List.map_ofFn, Function.comp_id]
    simpa only [hChart] using hWord (List.ofFn id) i j
  exact ⟨fun s _ => (hAt s).1, fun s _ => (hAt s).2⟩

end HodgeLean.Foundations.Library.Lie.ExponentialOrbitSpanProofs
