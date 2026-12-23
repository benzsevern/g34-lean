module

public import HodgeLean.Adapters.IntersectionProductSerreVanishing
public import HodgeLean.Adapters.IntersectionProductTorLocal

@[expose] public section

/-! # Diagonal cone coefficient: `Tor` along a quotient by a regular element

For a surjection `π : R → T` with kernel `(r)`, `r` regular on `R` and on an `R`-module `N`, the
`Tor` of a `T`-module `M` against `N` over `R` is the `Tor` of `M` against `T ⊗ N = N/rN` over `T`:
a projective resolution `Q` of `N` gives the projective resolution `T ⊗ Q` of `T ⊗ N`, because
`Tor_i^R(T, N) = Tor_i^R(R/r, N) = 0` for `i > 0`, and `M ⊗_T (T ⊗ Q) = M ⊗_R Q`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pointwise

noncomputable section
namespace HodgeLean.Adapters
universe u

section vanish
variable {R : Type u} [CommRing R]

/-- `Tor_i(R/r, N) = 0` for `i > 0` when `r` is regular on `R` and on `N`.
Source: Weibel, *An Introduction to Homological Algebra*, Lemma 3.1.7 (the resolution
`0 → R → R → R/r → 0`); theorems `a3c_isZero_tor_iterQuot` and
`a3c_isZero_tor_of_isSMulRegular`. -/
theorem a3b3_isZero_tor_quotSMulTop (r : R) (hrR : IsSMulRegular R r) (N : ModuleCat.{u} R)
    (hrN : IsSMulRegular N r) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} R) (n + 1)).obj
      (ModuleCat.of R (QuotSMulTop r (ModuleCat.of R R)))).obj N) := by
  have hge2 : ∀ (X : ModuleCat.{u} R) (k : ℕ), 1 < k →
      IsZero (((Tor (ModuleCat.{u} R) k).obj
        (ModuleCat.of R (QuotSMulTop r (ModuleCat.of R R)))).obj X) := by
    intro X k hk
    have := a3c_isZero_tor_iterQuot X [r] (ModuleCat.of R R) 0
      ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).2 ⟨hrR, by simp⟩)
      (fun m hm => by
        obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        exact a3c_isZero_tor_self X m) k (by simpa using hk)
    exact this
  rcases n with _ | n
  · -- `Tor_1(R/r, N) ≅ Tor_1(N, R/r)`, and `r` is regular on `N`
    refine a3e_isZero_tor_symm _ _ 1 ?_
    refine a3c_isZero_tor_of_isSMulRegular N _ r hrN 1 1 (fun t => ?_) ?_
    · rw [pow_one]
      refine a3c_smul_tor_eq_zero_of_mem_annihilator_right _ _ r ?_ 1 t
      rw [Module.mem_annihilator]
      intro x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
    · exact a3e_isZero_tor_symm _ _ _ (hge2 _ 2 (by norm_num))
  · exact hge2 N (n + 2) (by omega)

end vanish

section change
variable {R T : Type u} [CommRing R] [CommRing T] (π : R →+* T)

/-- Base change of a complex of modules is exact wherever its tensor product with `T` (as an
`R`-module) is: they are the same maps on the same underlying groups.
Source: Mathlib, `ModuleCat.ExtendScalars.map'` and `LinearMap.baseChange_eq_ltensor`. -/
theorem a3b3_exactAt_extendScalars (K : ChainComplex (ModuleCat.{u} R) ℕ) (i : ℕ)
    (h : (a3c_tensC ((ModuleCat.restrictScalars π).obj (ModuleCat.of T T)) K).ExactAt i) :
    (((ModuleCat.extendScalars π).mapHomologicalComplex _).obj K).ExactAt i := by
  rw [HomologicalComplex.exactAt_iff, ShortComplex.moduleCat_exact_iff] at h ⊢
  intro x hx
  exact h x hx

/-- The base change `T ⊗ Q` of a projective resolution `Q` of `N`, along a surjection with kernel
`(r)` for `r` regular on `R` and on `N`, is a projective resolution of `T ⊗ N`.
Source: Weibel, *An Introduction to Homological Algebra*, Lemma 3.1.7 and §2.4; theorems
`a3b3_isZero_tor_quotSMulTop` and `a3b3_exactAt_extendScalars`. -/
def a3b3_baseChangeResolution (hπ : Function.Surjective π) (r : R)
    (hker : RingHom.ker π = Ideal.span {r}) (hrR : IsSMulRegular R r) (N : ModuleCat.{u} R)
    (hrN : IsSMulRegular N r) (Q : ProjectiveResolution N) :
    ProjectiveResolution ((ModuleCat.extendScalars.{u, u, u} π).obj N) where
  complex := ((ModuleCat.extendScalars.{u, u, u} π).mapHomologicalComplex _).obj Q.complex
  projective n := Functor.PreservesProjectiveObjects.projective_obj
    (F := ModuleCat.extendScalars.{u, u, u} π) (Q.projective n)
  π := ((ModuleCat.extendScalars.{u, u, u} π).mapHomologicalComplex _).map Q.π ≫
    (HomologicalComplex.singleMapHomologicalComplex (ModuleCat.extendScalars.{u, u, u} π)
      _ 0).hom.app N
  quasiIso := by
    rw [quasiIso_iff]
    intro i
    rcases i with _ | n
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ (by simp <;> rfl)
        (by simp <;> rfl) (by simp <;> rfl)]
      set F := ModuleCat.extendScalars.{u, u, u} π
      let S0 := ShortComplex.mk (Q.complex.d 1 0) (Q.π.f 0) Q.complex_d_comp_π_f_zero
      have hS0 : S0.Exact := ShortComplex.exact_of_g_is_cokernel S0 Q.isColimitCokernelCofork
      have hFS0 : (S0.map F).Exact := hS0.map_of_epi_of_preservesCokernel F (by
        change Epi (Q.π.f 0); infer_instance) inferInstance
      set e0 := ((HomologicalComplex.singleMapHomologicalComplex F
        (ComplexShape.down ℕ) 0).hom.app N).f 0
      have he0 : IsIso e0 := by
        change IsIso ((HomologicalComplex.eval _ _ 0).mapIso
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).app N)).hom
        infer_instance
      refine ⟨?_, ?_⟩
      · refine (ShortComplex.exact_iff_of_iso ?_).1 hFS0
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (asIso e0) (by simp; rfl)
          (by simp [S0, e0]; rfl)
      · change Epi (F.map (Q.π.f 0) ≫ e0)
        infer_instance
    · rw [quasiIsoAt_iff_exactAt' _ (n + 1) (ChainComplex.exactAt_succ_single_obj _ _)]
      apply a3b3_exactAt_extendScalars
      rw [HomologicalComplex.exactAt_iff_isZero_homology]
      refine IsZero.of_iso ?_ (a3c_torIso _ N Q (n + 1)).symm
      let f : R →ₗ[R] (ModuleCat.restrictScalars π).obj (ModuleCat.of T T) :=
        { toFun := fun a => π a
          map_add' := fun a b => map_add π a b
          map_smul' := fun a b => map_mul π a b }
      have hf : Function.Surjective f := hπ
      have hkerf : LinearMap.ker f = (r • ⊤ : Submodule R R) := by
        ext a
        change π a = 0 ↔ _
        rw [← RingHom.mem_ker, hker, Ideal.mem_span_singleton', Submodule.mem_smul_pointwise_iff_exists]
        constructor
        · rintro ⟨b, rfl⟩
          exact ⟨b, Submodule.mem_top, by rw [smul_eq_mul, mul_comm]⟩
        · rintro ⟨b, -, rfl⟩
          exact ⟨b, by rw [smul_eq_mul, mul_comm]⟩
      let e : ModuleCat.of R (QuotSMulTop r (ModuleCat.of R R)) ≅
          (ModuleCat.restrictScalars π).obj (ModuleCat.of T T) :=
        ((Submodule.quotEquivOfEq _ _ hkerf.symm).trans
          (f.quotKerEquivOfSurjective hf)).toModuleIso
      exact a3c_isZero_tor_of_iso e N (n + 1) (a3b3_isZero_tor_quotSMulTop r hrR N hrN n)

/-- The cancellation `M ⊗_T (T ⊗_R X) ≅ M ⊗_R X`, as `R`-modules. -/
def a3b3_cancelIso (M : ModuleCat.{u} T) (X : ModuleCat.{u} R) :
    (ModuleCat.restrictScalars π).obj (M ⊗ (ModuleCat.extendScalars.{u, u, u} π).obj X) ≅
      (ModuleCat.restrictScalars π).obj M ⊗ X :=
  letI := π.toAlgebra
  letI : Module R M := Module.compHom M π
  haveI : IsScalarTower R T M := ⟨fun a b m => mul_smul (π a) b m⟩
  LinearEquiv.toModuleIso
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R T T M X).restrictScalars R)

set_option maxHeartbeats 400000 in
theorem a3b3_cancelIso_natural (M : ModuleCat.{u} T) {X Y : ModuleCat.{u} R} (f : X ⟶ Y) :
    (ModuleCat.restrictScalars π).map (M ◁ (ModuleCat.extendScalars.{u, u, u} π).map f) ≫
      (a3b3_cancelIso π M Y).hom = (a3b3_cancelIso π M X).hom ≫ ((ModuleCat.restrictScalars π).obj M ◁ f) := by
  letI := π.toAlgebra
  letI : Module R M := Module.compHom M π
  haveI : IsScalarTower R T M := ⟨fun a b m => mul_smul (π a) b m⟩
  ext x
  change (a3b3_cancelIso π M Y).hom ((M ◁ (ModuleCat.extendScalars.{u, u, u} π).map f) x) =
    ((ModuleCat.restrictScalars π).obj M ◁ f) ((a3b3_cancelIso π M X).hom x)
  induction x using TensorProduct.induction_on with
  | zero => erw [map_zero]
  | add x y hx hy =>
    erw [map_add, map_add, map_add, map_add]
    erw [hx, hy]
  | tmul m z =>
    induction z using TensorProduct.induction_on with
    | zero =>
      erw [TensorProduct.tmul_zero, map_zero]
    | add z w hz hw =>
      erw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add]
      erw [hz, hw]
    | tmul t y => rfl

/-- Restriction of scalars along a surjection does not change lengths.
Source: Mathlib, `Module.length_eq_of_surjective`. -/
theorem a3b3_length_restrictScalars (hπ : Function.Surjective π) (X : ModuleCat.{u} T) :
    Module.length R ((ModuleCat.restrictScalars π).obj X) = Module.length T X := by
  let := π.toAlgebra
  let : Module R X := Module.compHom X π
  have : IsScalarTower R T X := ⟨fun a b x => mul_smul (π a) b x⟩
  exact Module.length_eq_of_surjective (R := T) (S := R) (M := X) hπ

/-- `Tor` along a quotient by a regular element: for `π : R → T` surjective with kernel `(r)`, `r`
regular on `R` and on `N`, and a `T`-module `M`, the lengths of `Tor_n^R(M, N)` and of
`Tor_n^T(M, T ⊗ N)` agree.
Source: Weibel, *An Introduction to Homological Algebra*, Lemma 3.1.7 and §2.4; Matsumura,
*Commutative Ring Theory*, Lemma 18.2. -/
theorem a3b3_length_tor_changeRings (hπ : Function.Surjective π) (r : R)
    (hker : RingHom.ker π = Ideal.span {r}) (hrR : IsSMulRegular R r) (N : ModuleCat.{u} R)
    (hrN : IsSMulRegular N r) (M : ModuleCat.{u} T) (n : ℕ) :
    Module.length R (((Tor (ModuleCat.{u} R) n).obj ((ModuleCat.restrictScalars π).obj M)).obj N) =
      Module.length T (((Tor (ModuleCat.{u} T) n).obj M).obj
        ((ModuleCat.extendScalars.{u, u, u} π).obj N)) := by
  let Q := ProjectiveResolution.of N
  let Q' := a3b3_baseChangeResolution π hπ r hker hrR N hrN Q
  rw [(a3c_torIso _ N Q n).toLinearEquiv.length_eq, (a3c_torIso M _ Q' n).toLinearEquiv.length_eq]
  set G := ModuleCat.restrictScalars.{u} π
  let hiso : (G.mapHomologicalComplex _).obj (a3c_tensC M Q'.complex) ≅
      a3c_tensC (G.obj M) Q.complex :=
    HomologicalComplex.Hom.isoOfComponents (fun i => a3b3_cancelIso π M (Q.complex.X i))
      (fun i j _ => (a3b3_cancelIso_natural π M (Q.complex.d i j)).symm)
  let e := (HomologicalComplex.homologyMapIso hiso n).symm ≪≫
    ((a3c_tensC M Q'.complex).sc n).mapHomologyIso G
  rw [e.toLinearEquiv.length_eq]
  exact a3b3_length_restrictScalars π hπ _

/-- `T ⊗_R N` is a `T`-module `P` receiving a surjection `N → P` with kernel `r N`.
Source: Mathlib, `ModuleCat.extendRestrictScalarsAdj` and `Submodule.liftQ`. -/
def a3b3_extendScalarsIso (hπ : Function.Surjective π) (r : R)
    (hker : RingHom.ker π = Ideal.span {r}) (N : ModuleCat.{u} R) (P : ModuleCat.{u} T)
    (f : N →ₗ[R] (ModuleCat.restrictScalars π).obj P) (hf : Function.Surjective f)
    (hkerf : LinearMap.ker f = r • (⊤ : Submodule R N)) :
    (ModuleCat.extendScalars.{u, u, u} π).obj N ≅ P := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} π
  let F := ModuleCat.extendScalars.{u, u, u} π
  let G := ModuleCat.restrictScalars.{u} π
  let f' : N ⟶ G.obj P := ModuleCat.ofHom (X := N) (Y := G.obj P) f
  let Φ : F.obj N ⟶ P := (adj.homEquiv N P).symm f'
  have hΦ : adj.unit.app N ≫ G.map Φ = f' := by
    exact (adj.homEquiv_unit N P Φ).symm.trans ((adj.homEquiv N P).apply_symm_apply _)
  have hrz : ∀ x : G.obj (F.obj N), r • x = 0 := by
    intro x
    change π r • (show F.obj N from x) = 0
    rw [show π r = 0 from (RingHom.mem_ker).1 (hker ▸ Ideal.subset_span (Set.mem_singleton r)),
      zero_smul]
  have hγ : LinearMap.ker f ≤ LinearMap.ker (adj.unit.app N).hom := by
    rw [hkerf]
    intro n hn
    obtain ⟨m, -, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.1 hn
    rw [LinearMap.mem_ker, map_smul]
    exact hrz _
  let e := f.quotKerEquivOfSurjective hf
  let ψ : G.obj P →ₗ[R] G.obj (F.obj N) :=
    ((LinearMap.ker f).liftQ (adj.unit.app N).hom hγ).comp e.symm.toLinearMap
  have hψ : ∀ n, ψ (f n) = (adj.unit.app N).hom n := by
    intro n
    change (LinearMap.ker f).liftQ _ hγ (e.symm (f n)) = _
    rw [show e.symm (f n) = Submodule.Quotient.mk n from e.symm_apply_eq.2 rfl]
    rfl
  let Ψl : P →ₗ[T] F.obj N :=
    { toFun := fun x => id (α := F.obj N) (ψ x)
      map_add' := fun a b => by exact map_add ψ a b
      map_smul' := fun s x => by
        obtain ⟨a, rfl⟩ := hπ s
        have := map_smul ψ a (id (α := G.obj P) x)
        exact this }
  let Ψ : P ⟶ F.obj N := ModuleCat.ofHom (X := ↑P) (Y := ↑(F.obj N)) Ψl
  have h1 : Ψ ≫ Φ = 𝟙 P := by
    ext p
    obtain ⟨n, rfl⟩ := hf p
    change Φ.hom (ψ (f n)) = f n
    rw [hψ]
    exact congrArg (fun φ => φ.hom n) hΦ
  have h2 : Φ ≫ Ψ = 𝟙 (F.obj N) := by
    apply (adj.homEquiv N (F.obj N)).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      hΦ, CategoryTheory.Functor.map_id]
    ext n
    change ψ (f n) = _
    rw [hψ]
    rfl
  exact ⟨Φ, Ψ, h2, h1⟩

end change

end HodgeLean.Adapters
