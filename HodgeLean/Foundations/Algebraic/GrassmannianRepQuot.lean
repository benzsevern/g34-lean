module

public import HodgeLean.Foundations.Algebraic.GrassmannianRepChartRing
import all Mathlib.RingTheory.Grassmannian

@[expose] public section

/-! # Grassmannian representability: quotients of `Aⁿ`

Algebra of the points of `Module.Grassmannian.functor` on `ℤ`-algebras `A`, with `ℤⁿ` written as
`Fin n → ℤ`. The module `A ⊗ ℤⁿ` has the basis `eⱼ = 1 ⊗ Pi.single j 1`; a `k × n` matrix `Y`
over `A` gives the linear map `A ⊗ ℤⁿ → Aᵏ` sending `eⱼ` to the `j`-th column of `Y`. A
surjective linear map onto `Aᵏ` defines a point of the Grassmannian, its kernel. A surjection
from `Aᵏ` onto a finite projective module of constant rank `k` is injective.
-/

noncomputable section

open CategoryTheory TensorProduct Module

namespace HodgeLean.Foundations.Algebraic

variable {k n : ℕ} {A : Type} [CommRing A]

/-- The basis `eⱼ = 1 ⊗ Pi.single j 1` of `A ⊗ ℤⁿ`.
Source: Bourbaki, Algèbre, Ch. II, §5, no. 1 (bases of an extension of scalars). -/
def f5rep_basis (A : Type) [CommRing A] (n : ℕ) : Basis (Fin n) A (A ⊗[ℤ] (Fin n → ℤ)) :=
  Algebra.TensorProduct.basis A (Pi.basisFun ℤ (Fin n))

example (j : Fin n) : f5rep_basis A n j = (1 : A) ⊗ₜ[ℤ] (Pi.single j 1 : Fin n → ℤ) := by
  rw [f5rep_basis, Algebra.TensorProduct.basis_apply, Pi.basisFun_apply]

theorem f5rep_basis_apply (j : Fin n) :
    f5rep_basis A n j = (1 : A) ⊗ₜ[ℤ] (Pi.single j 1 : Fin n → ℤ) := by
  rw [f5rep_basis, Algebra.TensorProduct.basis_apply, Pi.basisFun_apply]

/-- The linear map `A ⊗ ℤⁿ → Aᵏ` of a `k × n` matrix: `eⱼ` goes to the `j`-th column.
Source: Bourbaki, Algèbre, Ch. II, §10 (the linear map of a matrix). -/
def f5rep_matMap (Y : Matrix (Fin k) (Fin n) A) : A ⊗[ℤ] (Fin n → ℤ) →ₗ[A] (Fin k → A) :=
  (f5rep_basis A n).constr A fun j a => Y a j

example (Y : Matrix (Fin k) (Fin n) A) (j : Fin n) :
    f5rep_matMap Y (f5rep_basis A n j) = fun a => Y a j :=
  (f5rep_basis A n).constr_basis A _ j

theorem f5rep_matMap_basis (Y : Matrix (Fin k) (Fin n) A) (j : Fin n) :
    f5rep_matMap Y (f5rep_basis A n j) = fun a => Y a j :=
  (f5rep_basis A n).constr_basis A _ j

/-- A surjection from `Aᵏ` onto a finite projective module of constant rank `k` is injective. -/
theorem f5rep_injective_of_surjective {Q : Type} [AddCommGroup Q] [Module A Q]
    [Module.Finite A Q] [Projective A Q] (hQ : ∀ p, rankAtStalk (R := A) Q p = k)
    (β : (Fin k → A) →ₗ[A] Q) (hβ : Function.Surjective β) : Function.Injective β := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property β LinearMap.id hβ
  have hs' : ∀ q, β (s q) = q := fun q => LinearMap.congr_fun hs q
  let K := LinearMap.ker β
  let r : (Fin k → A) →ₗ[A] K := (LinearMap.id - s ∘ₗ β).codRestrict K (fun v => by
    simp [K, hs'])
  have hr : r ∘ₗ K.subtype = LinearMap.id := by
    ext ⟨v, hv⟩ : 1
    apply Subtype.ext
    simp only [LinearMap.comp_apply, LinearMap.id_apply, r, LinearMap.codRestrict_apply,
      Submodule.subtype_apply, LinearMap.sub_apply]
    rw [LinearMap.mem_ker.mp hv, map_zero, sub_zero]
  have : Projective A K := Module.Projective.of_split K.subtype r hr
  have : Module.Finite A K := Module.Finite.of_surjective r (fun x => ⟨x, by
    simpa using LinearMap.congr_fun hr x⟩)
  let e : (Fin k → A) ≃ₗ[A] K × Q :=
    { toFun := fun v => (r v, β v)
      invFun := fun x => x.1.1 + s x.2
      map_add' := fun v w => by simp
      map_smul' := fun c v => by simp
      left_inv := fun v => by simp [r]
      right_inv := fun x => by
        obtain ⟨⟨v, hv⟩, q⟩ := x
        have hv' : β v = 0 := hv
        ext
        · simp [r, hv', hs']
        · simp [hv', hs'] }
  have hrank : rankAtStalk (R := A) K = 0 := by
    ext p
    have hA : Nontrivial A := ⟨⟨0, 1, fun h => p.isPrime.ne_top
      ((Ideal.eq_top_iff_one _).mpr (h ▸ p.asIdeal.zero_mem))⟩⟩
    have h1 := congrFun (rankAtStalk_eq_of_equiv e) p
    rw [rankAtStalk_prod, Pi.add_apply, hQ, rankAtStalk_eq_finrank_of_free] at h1
    simp only [Module.finrank_fin_fun] at h1
    have h2 : ((k : PrimeSpectrum A → ℕ)) p = k := rfl
    rw [h2] at h1
    change rankAtStalk (R := A) K p = 0
    omega
  have : Subsingleton K := rankAtStalk_eq_zero_iff_subsingleton.mp hrank
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  exact congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : K) 0)


variable (k n A) in
/-- The points of the Grassmannian functor over `A`: the submodules of `A ⊗ ℤⁿ` whose quotient
is finite projective of constant rank `k`.
Source: Stacks Project, Tag 089R; EGA I, §9.7.4. -/
abbrev f5rep_Gr : Type := Module.Grassmannian A (A ⊗[ℤ] (Fin n → ℤ)) k

example (N : f5rep_Gr k n A) : Module.Finite A ((A ⊗[ℤ] (Fin n → ℤ)) ⧸ N.toSubmodule) :=
  inferInstance

theorem f5rep_rankAtStalk_fin (p : PrimeSpectrum A) : rankAtStalk (R := A) (Fin k → A) p = k := by
  have : Nontrivial A := ⟨⟨0, 1, fun h => p.isPrime.ne_top
    ((Ideal.eq_top_iff_one _).mpr (h ▸ p.asIdeal.zero_mem))⟩⟩
  rw [rankAtStalk_eq_finrank_of_free]
  simp only [Module.finrank_fin_fun]
  rfl

/-- The point of the Grassmannian given by a surjection onto `Aᵏ`: its kernel.
Source: Stacks Project, Tag 089R. -/
def f5rep_quotOfSurj (φ : A ⊗[ℤ] (Fin n → ℤ) →ₗ[A] (Fin k → A)) (hφ : Function.Surjective φ) :
    f5rep_Gr k n A where
  toSubmodule := LinearMap.ker φ
  finite_quotient := Module.Finite.equiv (φ.quotKerEquivOfSurjective hφ).symm
  projective_quotient := Module.Projective.of_equiv (φ.quotKerEquivOfSurjective hφ).symm
  rankAtStalk_eq p := by
    rw [rankAtStalk_eq_of_equiv (φ.quotKerEquivOfSurjective hφ), f5rep_rankAtStalk_fin]

example (φ : A ⊗[ℤ] (Fin n → ℤ) →ₗ[A] (Fin k → A)) (hφ : Function.Surjective φ) :
    (f5rep_quotOfSurj φ hφ).toSubmodule = LinearMap.ker φ := rfl

theorem f5rep_quotOfSurj_toSubmodule (φ : A ⊗[ℤ] (Fin n → ℤ) →ₗ[A] (Fin k → A))
    (hφ : Function.Surjective φ) : (f5rep_quotOfSurj φ hφ).toSubmodule = LinearMap.ker φ := rfl

/-- The map `Aᵏ → A ⊗ ℤⁿ / N` sending the `b`-th unit vector to the class of `e_{I_b}`.
Source: EGA I, §9.7.3; Stacks Project, Tag 089T. -/
def f5rep_chartβ (I : f5_PluckerIndex k n) (N : f5rep_Gr k n A) :
    (Fin k → A) →ₗ[A] (A ⊗[ℤ] (Fin n → ℤ)) ⧸ N.toSubmodule :=
  Fintype.linearCombination A fun b => N.toSubmodule.mkQ (f5rep_basis A n (I.1.orderEmbOfFin I.2 b))

example (I : f5_PluckerIndex k n) (N : f5rep_Gr k n A) : f5rep_chartβ I N 0 = 0 := map_zero _

/-- A point lies in the chart of index `I` when the classes of `eᵢ`, `i ∈ I`, span its quotient.
Source: EGA I, §9.7.3; Stacks Project, Tag 089T. -/
def f5rep_InChart (I : f5_PluckerIndex k n) (N : f5rep_Gr k n A) : Prop :=
  Function.Surjective (f5rep_chartβ I N)

example (I : f5_PluckerIndex k n) (N : f5rep_Gr k n A) :
    f5rep_InChart I N ↔ Function.Surjective (f5rep_chartβ I N) := Iff.rfl

theorem f5rep_chartβ_injective {I : f5_PluckerIndex k n} {N : f5rep_Gr k n A}
    (h : f5rep_InChart I N) : Function.Injective (f5rep_chartβ I N) :=
  f5rep_injective_of_surjective N.rankAtStalk_eq _ h

/-- On the chart of index `I`, the quotient is `Aᵏ`, with basis the classes of `eᵢ`, `i ∈ I`.
Source: EGA I, §9.7.3; Stacks Project, Tag 089T. -/
def f5rep_chartβEquiv {I : f5_PluckerIndex k n} {N : f5rep_Gr k n A} (h : f5rep_InChart I N) :
    (Fin k → A) ≃ₗ[A] (A ⊗[ℤ] (Fin n → ℤ)) ⧸ N.toSubmodule :=
  LinearEquiv.ofBijective _ ⟨f5rep_chartβ_injective h, h⟩

example {I : f5_PluckerIndex k n} {N : f5rep_Gr k n A} (h : f5rep_InChart I N) (c : Fin k → A) :
    f5rep_chartβEquiv h c = f5rep_chartβ I N c := rfl

/-- The normalized matrix with coordinates `y`: the identity on the columns `I`.
Source: EGA I, §9.7.3; Stacks Project, Tag 089T. -/
def f5rep_normMat (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A) :
    Matrix (Fin k) (Fin n) A :=
  (f5rep_normMatrix k n I).map (MvPolynomial.aeval y)

example (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A) (a : Fin k) (j : Fin n) :
    f5rep_normMat I y a j = MvPolynomial.aeval y (f5rep_normMatrix k n I a j) := rfl

theorem f5rep_normMat_orderEmb (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A)
    (a b : Fin k) : f5rep_normMat I y a (I.1.orderEmbOfFin I.2 b) = if b = a then 1 else 0 := by
  rw [f5rep_normMat, Matrix.map_apply, f5rep_normMatrix_orderEmb]
  split_ifs <;> simp_all

theorem f5rep_normMat_of_not_mem (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A)
    (a : Fin k) (j : Fin n) (hj : j ∉ I.1) : f5rep_normMat I y a j = y (a, ⟨j, hj⟩) := by
  simp [f5rep_normMat, f5rep_normMatrix, hj]

theorem f5rep_matMap_normMat_orderEmb (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A)
    (b : Fin k) :
    f5rep_matMap (f5rep_normMat I y) (f5rep_basis A n (I.1.orderEmbOfFin I.2 b)) =
      Pi.single b 1 := by
  rw [f5rep_matMap_basis]
  ext a
  rw [f5rep_normMat_orderEmb, Pi.single_apply]
  simp only [eq_comm]

theorem f5rep_matMap_normMat_surjective (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A) :
    Function.Surjective (f5rep_matMap (f5rep_normMat I y)) := by
  intro c
  refine ⟨∑ b, c b • f5rep_basis A n (I.1.orderEmbOfFin I.2 b), ?_⟩
  simp only [map_sum, map_smul, f5rep_matMap_normMat_orderEmb]
  ext a
  simp [Pi.single_apply]

/-- The chart point with coordinates `y`: the kernel of its normalized matrix.
Source: EGA I, §9.7.3; Stacks Project, Tag 089T. -/
def f5rep_chartPoint (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A) : f5rep_Gr k n A :=
  f5rep_quotOfSurj _ (f5rep_matMap_normMat_surjective I y)

example (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A) :
    (f5rep_chartPoint I y).toSubmodule = LinearMap.ker (f5rep_matMap (f5rep_normMat I y)) := rfl

/-- The quotient of a chart point is `Aᵏ`, through its normalized matrix.
Source: EGA I, §9.7.3; Stacks Project, Tag 089T. -/
def f5rep_chartPointEquiv (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A) :
    ((A ⊗[ℤ] (Fin n → ℤ)) ⧸ (f5rep_chartPoint I y).toSubmodule) ≃ₗ[A] (Fin k → A) :=
  (f5rep_matMap (f5rep_normMat I y)).quotKerEquivOfSurjective
    (f5rep_matMap_normMat_surjective I y)

example (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A) (v : A ⊗[ℤ] (Fin n → ℤ)) :
    f5rep_chartPointEquiv I y ((f5rep_chartPoint I y).toSubmodule.mkQ v) =
      f5rep_matMap (f5rep_normMat I y) v := rfl

theorem f5rep_chartPointEquiv_mk (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A)
    (v : A ⊗[ℤ] (Fin n → ℤ)) :
    f5rep_chartPointEquiv I y ((f5rep_chartPoint I y).toSubmodule.mkQ v) =
      f5rep_matMap (f5rep_normMat I y) v := rfl

theorem f5rep_chartPointEquiv_β (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A)
    (c : Fin k → A) :
    f5rep_chartPointEquiv I y (f5rep_chartβ I (f5rep_chartPoint I y) c) = c := by
  rw [f5rep_chartβ, Fintype.linearCombination_apply, map_sum]
  simp only [map_smul, f5rep_chartPointEquiv_mk, f5rep_matMap_normMat_orderEmb]
  ext a
  simp [Pi.single_apply]

theorem f5rep_chartPoint_inChart (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A) :
    f5rep_InChart I (f5rep_chartPoint I y) := by
  intro q
  refine ⟨f5rep_chartPointEquiv I y q, ?_⟩
  apply (f5rep_chartPointEquiv I y).injective
  rw [f5rep_chartPointEquiv_β]


theorem f5rep_chartβ_single (I : f5_PluckerIndex k n) (N : f5rep_Gr k n A) (b : Fin k) :
    f5rep_chartβ I N (Pi.single b 1) =
      N.toSubmodule.mkQ (f5rep_basis A n (I.1.orderEmbOfFin I.2 b)) := by
  rw [f5rep_chartβ, Fintype.linearCombination_apply]
  simp [Pi.single_apply]

/-- The chart coordinates of a point in the chart of index `I`: the coordinates of the classes
of `eⱼ`, `j ∉ I`, in the basis of the classes of `eᵢ`, `i ∈ I`.
Source: EGA I, §9.7.3; Stacks Project, Tag 089T. -/
def f5rep_chartCoords {I : f5_PluckerIndex k n} {N : f5rep_Gr k n A} (h : f5rep_InChart I N) :
    f5rep_ChartVar k n I → A := fun v =>
  (f5rep_chartβEquiv h).symm (N.toSubmodule.mkQ (f5rep_basis A n v.2.1)) v.1

example {I : f5_PluckerIndex k n} {N : f5rep_Gr k n A} (h : f5rep_InChart I N)
    (v : f5rep_ChartVar k n I) : f5rep_chartCoords h v =
      (f5rep_chartβEquiv h).symm (N.toSubmodule.mkQ (f5rep_basis A n v.2.1)) v.1 := rfl

theorem f5rep_matMap_normMat_chartCoords {I : f5_PluckerIndex k n} {N : f5rep_Gr k n A}
    (h : f5rep_InChart I N) :
    f5rep_matMap (f5rep_normMat I (f5rep_chartCoords h)) =
      (f5rep_chartβEquiv h).symm.toLinearMap ∘ₗ N.toSubmodule.mkQ := by
  apply (f5rep_basis A n).ext
  intro j
  by_cases hj : j ∈ I.1
  · set b := (I.1.orderIsoOfFin I.2).symm ⟨j, hj⟩
    have hjb : I.1.orderEmbOfFin I.2 b = j := by
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    rw [← hjb, f5rep_matMap_normMat_orderEmb, LinearMap.comp_apply, ← f5rep_chartβ_single]
    change _ = (f5rep_chartβEquiv h).symm (f5rep_chartβEquiv h (Pi.single b 1))
    rw [LinearEquiv.symm_apply_apply]
  · rw [f5rep_matMap_basis]
    ext a
    rw [f5rep_normMat_of_not_mem I _ a j hj]
    rfl

theorem f5rep_chartPoint_chartCoords {I : f5_PluckerIndex k n} {N : f5rep_Gr k n A}
    (h : f5rep_InChart I N) : f5rep_chartPoint I (f5rep_chartCoords h) = N := by
  apply Module.Grassmannian.ext
  rw [f5rep_chartPoint, f5rep_quotOfSurj_toSubmodule, f5rep_matMap_normMat_chartCoords,
    LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]

theorem f5rep_chartCoords_chartPoint (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A) :
    f5rep_chartCoords (f5rep_chartPoint_inChart I y) = y := by
  funext ⟨a, j, hj⟩
  have hβ : ∀ q, (f5rep_chartβEquiv (f5rep_chartPoint_inChart I y)).symm q =
      f5rep_chartPointEquiv I y q := by
    intro q
    rw [LinearEquiv.symm_apply_eq]
    apply (f5rep_chartPointEquiv I y).injective
    change _ = f5rep_chartPointEquiv I y (f5rep_chartβ I (f5rep_chartPoint I y) _)
    rw [f5rep_chartPointEquiv_β]
  rw [f5rep_chartCoords, hβ, f5rep_chartPointEquiv_mk, f5rep_matMap_basis]
  exact f5rep_normMat_of_not_mem I y a j hj

/-- The chart of index `I` of the Grassmannian functor is the set of `k(n-k)` coordinates.
Source: EGA I, §9.7.3; Stacks Project, Tag 089T. -/
def f5rep_chartEquiv (I : f5_PluckerIndex k n) :
    {N : f5rep_Gr k n A // f5rep_InChart I N} ≃ (f5rep_ChartVar k n I → A) where
  toFun N := f5rep_chartCoords N.2
  invFun y := ⟨f5rep_chartPoint I y, f5rep_chartPoint_inChart I y⟩
  left_inv N := Subtype.ext (f5rep_chartPoint_chartCoords N.2)
  right_inv y := f5rep_chartCoords_chartPoint I y

example (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A) :
    ((f5rep_chartEquiv I).symm y).1 = f5rep_chartPoint I y := rfl


theorem f5rep_normMat_map {B : Type} [CommRing B] (f : A →+* B) (I : f5_PluckerIndex k n)
    (y : f5rep_ChartVar k n I → A) :
    f5rep_normMat I (f ∘ y) = (f5rep_normMat I y).map f := by
  ext a j
  rw [Matrix.map_apply]
  by_cases hj : j ∈ I.1
  · set b := (I.1.orderIsoOfFin I.2).symm ⟨j, hj⟩
    have hjb : I.1.orderEmbOfFin I.2 b = j := by
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    rw [← hjb, f5rep_normMat_orderEmb, f5rep_normMat_orderEmb]
    split_ifs <;> simp
  · rw [f5rep_normMat_of_not_mem I _ a j hj, f5rep_normMat_of_not_mem I _ a j hj]
    rfl

theorem f5rep_map_chartPoint {B : Type} [CommRing B] (f : A →ₐ[ℤ] B) (I : f5_PluckerIndex k n)
    (y : f5rep_ChartVar k n I → A) :
    Module.Grassmannian.map f (f5rep_chartPoint I y) = f5rep_chartPoint I (f ∘ y) := by
  apply Module.Grassmannian.ext
  rw [Module.Grassmannian.map_toSubmodule]
  letI : Algebra A B := f.toAlgebra
  haveI : IsScalarTower ℤ A B := IsScalarTower.of_algebraMap_eq' (IsScalarTower.algebraMap_eq ℤ A B)
  have key : f5rep_matMap (f5rep_normMat I (f ∘ y)) =
      (TensorProduct.piScalarRight A B B (Fin k)).toLinearMap ∘ₗ
        ((f5rep_chartPointEquiv I y).toLinearMap.baseChange B) ∘ₗ
          Module.Grassmannian.baseChangeMkQ B (f5rep_chartPoint I y).toSubmodule := by
    apply (f5rep_basis B n).ext
    intro j
    rw [f5rep_matMap_basis, f5rep_basis_apply]
    simp only [LinearMap.comp_apply, Module.Grassmannian.baseChangeMkQ,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearEquiv.coe_coe,
      LinearMap.baseChange_tmul, Submodule.mkQ_apply]
    rw [← f5rep_basis_apply, ← Submodule.mkQ_apply, f5rep_chartPointEquiv_mk, f5rep_matMap_basis]
    ext a
    have := congrFun (congrFun (f5rep_normMat_map f.toRingHom I y) a) j
    simp only [Matrix.map_apply] at this
    rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    change _ = _ • (1 : B)
    rw [Algebra.smul_def, mul_one]
    exact this
  change _ = LinearMap.ker (f5rep_matMap (f5rep_normMat I (f ∘ y)))
  rw [key]
  have hinj : Function.Injective ((f5rep_chartPointEquiv I y).toLinearMap.baseChange B) := by
    rw [← LinearEquiv.coe_baseChange]
    exact LinearEquiv.injective _
  ext v
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.map_eq_zero_iff]
  exact ⟨fun h => by rw [h, map_zero], fun h => hinj (by rw [h, map_zero])⟩


/-- The `k × k` submatrix of a `k × n` matrix on the columns `J`.
Source: Bourbaki, Algèbre, Ch. III, §8 (minors of a matrix). -/
def f5rep_cols (Y : Matrix (Fin k) (Fin n) A) (J : f5_PluckerIndex k n) : Matrix (Fin k) (Fin k) A :=
  Matrix.of fun a c => Y a (J.1.orderEmbOfFin J.2 c)

example (Y : Matrix (Fin k) (Fin n) A) (J : f5_PluckerIndex k n) (a c : Fin k) :
    f5rep_cols Y J a c = Y a (J.1.orderEmbOfFin J.2 c) := rfl

theorem f5rep_chartPointEquiv_β_other (I J : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A)
    (c : Fin k → A) :
    f5rep_chartPointEquiv I y (f5rep_chartβ J (f5rep_chartPoint I y) c) =
      (f5rep_cols (f5rep_normMat I y) J).mulVec c := by
  rw [f5rep_chartβ, Fintype.linearCombination_apply, map_sum]
  simp only [map_smul, f5rep_chartPointEquiv_mk, f5rep_matMap_basis]
  ext a
  simp [Matrix.mulVec, dotProduct, f5rep_cols, mul_comm]

theorem f5rep_chartPoint_inChart_iff (I J : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A) :
    f5rep_InChart J (f5rep_chartPoint I y) ↔ IsUnit (f5rep_cols (f5rep_normMat I y) J).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit, f5rep_InChart]
  have : (f5rep_cols (f5rep_normMat I y) J).mulVec =
      (f5rep_chartPointEquiv I y) ∘ (f5rep_chartβ J (f5rep_chartPoint I y)) :=
    funext fun c => (f5rep_chartPointEquiv_β_other I J y c).symm
  rw [this]
  exact (EquivLike.comp_surjective _ _).symm

/-- The transition of chart coordinates: the coordinates in the chart `J` of the point with
coordinates `y` in the chart `I`, the entries of `(Y_J)⁻¹ Y` for the normalized matrix `Y`.
Source: EGA I, §9.7.3 (transition between the standard charts). -/
def f5rep_transition (I J : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A) :
    f5rep_ChartVar k n J → A := fun v =>
  ((f5rep_cols (f5rep_normMat I y) J)⁻¹ * f5rep_normMat I y) v.1 v.2.1

example (I J : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A) (v : f5rep_ChartVar k n J) :
    f5rep_transition I J y v =
      ((f5rep_cols (f5rep_normMat I y) J)⁻¹ * f5rep_normMat I y) v.1 v.2.1 := rfl

theorem f5rep_normMat_transition (I J : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A)
    (h : IsUnit (f5rep_cols (f5rep_normMat I y) J).det) :
    f5rep_normMat J (f5rep_transition I J y) =
      (f5rep_cols (f5rep_normMat I y) J)⁻¹ * f5rep_normMat I y := by
  ext a j
  by_cases hj : j ∈ J.1
  · set b := (J.1.orderIsoOfFin J.2).symm ⟨j, hj⟩
    have hjb : J.1.orderEmbOfFin J.2 b = j := by
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    rw [← hjb, f5rep_normMat_orderEmb]
    have h2 : ((f5rep_cols (f5rep_normMat I y) J)⁻¹ * f5rep_normMat I y) a
        (J.1.orderEmbOfFin J.2 b) =
        ((f5rep_cols (f5rep_normMat I y) J)⁻¹ * f5rep_cols (f5rep_normMat I y) J) a b := by
      simp only [Matrix.mul_apply, f5rep_cols, Matrix.of_apply]
    rw [h2, Matrix.nonsing_inv_mul _ h, Matrix.one_apply]
    simp only [eq_comm]
  · rw [f5rep_normMat_of_not_mem J _ a j hj]
    rfl

theorem f5rep_chartPoint_transition (I J : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A)
    (h : IsUnit (f5rep_cols (f5rep_normMat I y) J).det) :
    f5rep_chartPoint J (f5rep_transition I J y) = f5rep_chartPoint I y := by
  apply Module.Grassmannian.ext
  change LinearMap.ker (f5rep_matMap (f5rep_normMat J (f5rep_transition I J y))) =
    LinearMap.ker (f5rep_matMap (f5rep_normMat I y))
  have hmat : f5rep_matMap (f5rep_normMat J (f5rep_transition I J y)) =
      (Matrix.mulVecLin (f5rep_cols (f5rep_normMat I y) J)⁻¹).restrictScalars A ∘ₗ
        f5rep_matMap (f5rep_normMat I y) := by
    apply (f5rep_basis A n).ext
    intro j
    rw [LinearMap.comp_apply, f5rep_matMap_basis, f5rep_matMap_basis,
      f5rep_normMat_transition I J y h]
    ext a
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hmat, LinearMap.ker_comp]
  have hinj : LinearMap.ker ((Matrix.mulVecLin (f5rep_cols (f5rep_normMat I y) J)⁻¹).restrictScalars
      A) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro u v huv
    have := congrArg (Matrix.mulVec (f5rep_cols (f5rep_normMat I y) J)) huv
    simp only [LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec] at this
    exact this
  rw [hinj, Submodule.comap_bot]

end HodgeLean.Foundations.Algebraic
