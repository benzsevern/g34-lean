module

public import HodgeLean.Foundations.Program.MonodromyLinearLA2
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program

open IntermediateField

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]


theorem e1_la2_lattice_bases {T : Module.End ℚ V} {Λ : Submodule ℤ V}
    (hΛ : e1_IsIntegralLattice T Λ) :
    ∃ (n : ℕ) (bZ : Module.Basis (Fin n) ℤ Λ) (bQ : Module.Basis (Fin n) ℚ V),
      (∀ i, bQ i = bZ i) ∧ ∀ (x : Λ) i, bQ.repr x i = (bZ.repr x i : ℚ) := by
  obtain ⟨n, bZ, bQ, hb⟩ := (show ∃ (n : ℕ) (bZ : Module.Basis (Fin n) ℤ Λ)
      (bQ : Module.Basis (Fin n) ℚ V), ∀ i, bQ i = bZ i from by
    letI : Module.Finite ℤ Λ := Module.Finite.of_fg hΛ.fg
    letI : HasUniqueDiv V := HasUniqueDiv.of_module_rat V
    letI : Module.IsTorsionFree ℤ V := by infer_instance
    letI : Module.IsTorsionFree ℤ Λ :=
      Subtype.val_injective.moduleIsTorsionFree _ (fun _ _ ↦ rfl)
    letI : Module.Free ℤ Λ := Module.free_of_finite_type_torsion_free'
    let ι := Module.Free.ChooseBasisIndex ℤ Λ
    let b := Module.Free.chooseBasis ℤ Λ
    let n := Fintype.card ι
    let e : Fin n ≃ ι := Fintype.equivFin ι |>.symm
    let bZ : Module.Basis (Fin n) ℤ Λ := b.reindex e.symm
    let v : Fin n → V := fun i ↦ bZ i
    have hliZ : LinearIndependent ℤ v :=
      LinearIndependent.map' bZ.linearIndependent Λ.subtype (by simp)
    have hliQ : LinearIndependent ℚ v :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).mp hliZ
    have hspanZ : Submodule.span ℤ (Set.range v) = Λ := by
      calc
        Submodule.span ℤ (Set.range v) =
            (Submodule.span ℤ (Set.range bZ)).map Λ.subtype := by
              rw [Submodule.map_span]
              congr 1
              ext x
              simp [v]
        _ = Λ := by rw [bZ.span_eq, Submodule.map_top, Submodule.range_subtype]
    have hspan : Submodule.span ℚ (Set.range v) = ⊤ := by
      rw [← hΛ.span_eq, ← hspanZ, Submodule.span_span_of_tower]
    let bQ : Module.Basis (Fin n) ℚ V := Module.Basis.mk hliQ (by rw [hspan])
    refine ⟨n, bZ, bQ, fun i ↦ by simp [bQ, v]⟩)
  refine ⟨n, bZ, bQ, hb, ?_⟩
  intro x i
  let c : (Fin n →₀ ℚ) := Finsupp.mapRange.linearMap (Algebra.linearMap ℤ ℚ) (bZ.repr x)
  have hc : bQ.repr (x : V) = c := by
    apply bQ.repr.symm.injective
    rw [LinearEquiv.symm_apply_apply, bQ.repr_symm_apply]
    simp only [c, Finsupp.mapRange.linearMap_apply, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_mapRange_index]
    · rw [show bQ = fun i ↦ (bZ i : V) from funext hb]
      simp only [Algebra.linearMap_apply, Int.cast_smul_eq_zsmul]
      calc
        (x : V) = ((∑ i, (bZ.repr x) i • bZ i : Λ) : V) :=
          (congrArg Subtype.val (bZ.sum_repr x)).symm
        _ = (bZ.repr x).sum fun a b ↦ (b : ℚ) • (bZ a : V) := by
          classical
          change Λ.subtype (∑ i, (bZ.repr x) i • bZ i) = _
          rw [map_sum]
          rw [Finsupp.sum_fintype (bZ.repr x) (fun a b ↦ (b : ℚ) • (bZ a : V))
            (fun _ ↦ zero_smul ℚ _)]
          apply Finset.sum_congr rfl
          intro j hj
          exact (Int.cast_smul_eq_zsmul ℚ (bZ.repr x j) (bZ j : V)).symm
    · simp
  rw [hc]
  simp [c]

theorem e1_la2_eigen_root_unity {T : Module.End ℚ V} {Λ : Submodule ℤ V}
    (hΛ : e1_IsIntegralLattice T Λ) {mu : ℂ}
    (hT : ∀ z : ℂ, Module.End.HasEigenvalue (T.baseChange ℂ) z → ‖z‖ = 1)
    (hmu : Module.End.HasEigenvalue (T.baseChange ℂ) mu) :
    ∃ n : ℕ, 0 < n ∧ mu ^ n = 1 := by
  obtain ⟨d, bZ, bQ, hb, hrepr⟩ := e1_la2_lattice_bases hΛ
  let fZ : Module.End ℤ Λ :=
    { toFun := fun x ↦ ⟨T x, hΛ.mapsTo x x.property⟩
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun z x ↦ by ext; simp }
  let MZ := LinearMap.toMatrix bZ bZ fZ
  have hmatrix : LinearMap.toMatrix bQ bQ T = MZ.map (Int.castRingHom ℚ) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.map_apply]
    dsimp [MZ]
    rw [LinearMap.toMatrix_apply]
    change bQ.repr (T (bQ j)) i = ((bZ.repr (fZ (bZ j))) i : ℚ)
    rw [hb]
    exact hrepr (fZ (bZ j)) i
  have hchar : (T.baseChange ℂ).charpoly = MZ.charpoly.map (Int.castRingHom ℂ) := by
    rw [LinearMap.charpoly_baseChange, ← T.charpoly_toMatrix bQ, hmatrix,
      Matrix.charpoly_map, Polynomial.map_map]
    rfl
  have hroot : (MZ.charpoly.map (Int.castRingHom ℂ)).IsRoot mu := by
    rw [← hchar, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact hmu
  have hmui : IsIntegral ℤ mu := ⟨MZ.charpoly, MZ.charpoly_monic, by
    simpa [Polynomial.IsRoot.def, Polynomial.eval_map] using hroot⟩
  let K := ℚ⟮mu⟯
  letI : NumberField K :=
    { to_charZero := ℚ⟮mu⟯.charZero
      to_finiteDimensional := IntermediateField.adjoin.finiteDimensional hmui.tower_top }
  let y : K := ⟨mu, IntermediateField.mem_adjoin_simple_self ℚ mu⟩
  have hyi : IsIntegral ℤ y := IntermediateField.coe_isIntegral_iff.mp hmui
  have hynorm : ∀ φ : K →+* ℂ, ‖φ y‖ = 1 := by
    intro φ
    apply hT
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, hchar]
    have hyroot : (MZ.charpoly.map (Int.castRingHom K)).IsRoot y := by
      rw [Polynomial.IsRoot.def]
      apply (algebraMap K ℂ).injective
      simpa [y, Polynomial.eval_map] using hroot
    rw [Polynomial.IsRoot.def] at hyroot ⊢
    have := congrArg φ hyroot
    simpa [Polynomial.eval_map] using this
  obtain ⟨n, hn, hyn⟩ :=
    NumberField.Embeddings.pow_eq_one_of_norm_eq_one K ℂ hyi hynorm
  exact ⟨n, hn, congrArg (algebraMap K ℂ) hyn⟩

theorem e1_la2_quasiUnipotent_of_lattice {T : Module.End ℚ V} {Λ : Submodule ℤ V}
    (hΛ : e1_IsIntegralLattice T Λ)
    (hT : ∀ z : ℂ, Module.End.HasEigenvalue (T.baseChange ℂ) z → ‖z‖ = 1) :
    ∃ m : ℕ, 0 < m ∧ IsNilpotent (T ^ m - 1) := by
  let A := T.baseChange ℂ
  let S := A.charpoly.rootSet ℂ
  have hrootUnity (z : S) : ∃ n : ℕ, 0 < n ∧ (z : ℂ) ^ n = 1 := by
    apply e1_la2_eigen_root_unity hΛ hT
    change Module.End.HasEigenvalue A (z : ℂ)
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact (Polynomial.mem_rootSet.mp z.property).2
  choose ord hordpos hord using hrootUnity
  let m := ∏ z : S, ord z
  have hm : 0 < m := by
    dsimp [m]
    exact Finset.prod_pos fun z _ ↦ hordpos z
  refine ⟨m, hm, ?_⟩
  let d := Module.finrank ℂ (TensorProduct ℚ ℂ V)
  have hcomplex : (A ^ m - 1) ^ d = 0 := by
    apply LinearMap.ker_eq_top.mp
    rw [← top_le_iff, ← Module.End.iSup_maxGenEigenspace_eq_top A]
    apply iSup_le
    intro mu
    by_cases hmu : Module.End.HasEigenvalue A mu
    · have hmem : mu ∈ S := by
        exact Polynomial.mem_rootSet.mpr ⟨A.charpoly_monic.ne_zero,
          (Module.End.hasEigenvalue_iff_isRoot_charpoly A mu).mp hmu⟩
      let z : S := ⟨mu, hmem⟩
      have hdiv : ord z ∣ m := by
        dsimp [m]
        exact Finset.dvd_prod_of_mem ord (Finset.mem_univ z)
      obtain ⟨c, hmc⟩ := hdiv
      have hmupow : mu ^ m = 1 := by rw [hmc, pow_mul, hord z, one_pow]
      let p : Polynomial ℂ := Polynomial.X ^ m - 1
      obtain ⟨q, hq⟩ := (Polynomial.dvd_iff_isRoot.mpr (by
        simp [p, Polynomial.IsRoot.def, hmupow] : p.IsRoot mu))
      intro x hx
      rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank A mu,
        Module.End.genEigenspace_nat] at hx
      change ((A - algebraMap ℂ _ mu) ^ d) x = 0 at hx
      change ((A ^ m - 1) ^ d) x = 0
      have hop0 : A ^ m - 1 = (A - algebraMap ℂ _ mu) * Polynomial.aeval A q := by
        have := congrArg (Polynomial.aeval A) hq
        simpa [p] using this
      have hcomm : Commute (A - algebraMap ℂ _ mu) (Polynomial.aeval A q) := by
        convert (Commute.all (Polynomial.X - Polynomial.C mu) q).map
          (Polynomial.aeval A : Polynomial ℂ →ₐ[ℂ] Module.End ℂ (TensorProduct ℚ ℂ V)) using 1 <;>
          simp
      have hop : A ^ m - 1 = Polynomial.aeval A q * (A - algebraMap ℂ _ mu) :=
        hop0.trans hcomm.eq
      rw [hop, hcomm.symm.mul_pow, Module.End.mul_apply, hx, map_zero]
    · intro x hx
      rw [Module.End.mem_maxGenEigenspace] at hx
      obtain ⟨k, hk⟩ := hx
      have hinj : Function.Injective
          (A - algebraMap ℂ (Module.End ℂ (TensorProduct ℚ ℂ V)) mu) := by
        rw [← LinearMap.ker_eq_bot]
        simpa [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def,
          Algebra.algebraMap_eq_smul_one] using hmu
      have hinjpow : ∀ n : ℕ, Function.Injective
          ((A - algebraMap ℂ (Module.End ℂ (TensorProduct ℚ ℂ V)) mu) ^ n) := by
        intro n
        induction n with
        | zero => exact fun a b h ↦ by simpa using h
        | succ n ih =>
            rw [pow_succ']
            intro a b hab
            apply ih
            apply hinj
            simpa [Module.End.mul_apply] using hab
      have : x = 0 := hinjpow k (by
        simpa [Algebra.algebraMap_eq_smul_one] using hk)
      subst x
      simp
  refine ⟨d, ?_⟩
  apply LinearMap.ext
  intro x
  change ((T ^ m - 1) ^ d) x = 0
  have hb : ((T ^ m - 1) ^ d).baseChange ℂ = (A ^ m - 1) ^ d := by
    rw [LinearMap.baseChange_pow, LinearMap.baseChange_sub, LinearMap.baseChange_pow,
      LinearMap.baseChange_one]
  have hx := LinearMap.congr_fun hcomplex (1 ⊗ₜ[ℚ] x)
  rw [← hb, LinearMap.baseChange_tmul] at hx
  have hzero : (1 : ℂ) ⊗ₜ[ℚ] ((T ^ m - 1) ^ d) x = 0 := by simpa using hx
  let b := Module.Free.chooseBasis ℚ V
  apply b.repr.injective
  ext i
  have hc := congrArg (fun y ↦ (b.baseChange ℂ).repr y i) hzero
  simp [Module.Basis.baseChange_repr_tmul] at hc
  rw [map_zero, Finsupp.zero_apply]
  exact_mod_cast hc

end HodgeLean.Foundations.Program
