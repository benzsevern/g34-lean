module

public import HodgeLean.Adapters.NormalConeB3GrRegular
public import HodgeLean.Adapters.NormalConeB3Deform
public import HodgeLean.Adapters.NormalConeB3ChangeRings
public import HodgeLean.Adapters.NormalConeB3Koszul

@[expose] public section

/-! # Diagonal cone coefficient: the two fibres of the extended Rees algebra

Over `R = D(I)` the extended Rees algebra, a module `S` given by a ring map `ρ : R → S` has fibre
`S ⧸ r S` at an element `r` whose image generates the kernel of a surjection `π' : S → T'`. These
fibres identify the modules `D(J) ⧸ (t - 1)`, `D(J) ⧸ t`, `(B/I)[X] ⧸ (X - 1)` and `(B/I)[X] ⧸ X`
with `B/𝔞`, `gr_J (B/𝔞)` and `B/I` over `B` and over `gr_I B`, and `t - 1` and `t` are regular on
the extended Rees algebras and on `(B/I)[X]`.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory LaurentPolynomial Pointwise

universe u

section fibre
variable {R S T T' : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing T']
  (ρ : R →+* S) (π : R →+* T) (σ : T →+* T') (π' : S →+* T') (hcomm : σ.comp π = π'.comp ρ)

include hcomm in
/-- The surjection `π' : S → T'` as an `R`-linear map, `T'` an `R`-module through `T`. -/
def a3b3_fibreLin :
    (ModuleCat.restrictScalars ρ).obj (ModuleCat.of S S) →ₗ[R]
      (ModuleCat.restrictScalars π).obj ((ModuleCat.restrictScalars σ).obj (ModuleCat.of T' T')) where
  toFun x := π' (show S from x)
  map_add' x y := map_add π' (show S from x) y
  map_smul' a x := by
    change π' (ρ a * (show S from x)) = σ (π a) * π' (show S from x)
    rw [map_mul, ← RingHom.comp_apply σ π, hcomm, RingHom.comp_apply]

variable {ρ π σ π'}

theorem a3b3_fibreLin_surjective (hπ' : Function.Surjective π') :
    Function.Surjective (a3b3_fibreLin ρ π σ π' hcomm) := hπ'

theorem a3b3_fibreLin_ker (r : R) (hker : RingHom.ker π' = Ideal.span {ρ r}) :
    LinearMap.ker (a3b3_fibreLin ρ π σ π' hcomm) =
      r • (⊤ : Submodule R ((ModuleCat.restrictScalars ρ).obj (ModuleCat.of S S))) := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_smul_pointwise_iff_exists]
  have h1 : π' (show S from x) = 0 ↔ ∃ y : S, ρ r * y = x := by
    rw [← RingHom.mem_ker, hker, Ideal.mem_span_singleton']
    simp only [mul_comm]
  refine h1.trans ⟨fun ⟨y, hy⟩ => ⟨y, Submodule.mem_top, hy⟩, fun ⟨y, _, hy⟩ => ⟨y, hy⟩⟩

/-- The fibre `S ⧸ r S` is `T'`, as an `R`-module through `T`. -/
def a3b3_fibreIso (hπ' : Function.Surjective π') (r : R)
    (hker : RingHom.ker π' = Ideal.span {ρ r}) :
    ModuleCat.of R (QuotSMulTop r ((ModuleCat.restrictScalars ρ).obj (ModuleCat.of S S))) ≅
      (ModuleCat.restrictScalars π).obj ((ModuleCat.restrictScalars σ).obj (ModuleCat.of T' T')) :=
  ((Submodule.quotEquivOfEq _ _ (a3b3_fibreLin_ker hcomm r hker).symm).trans
    ((a3b3_fibreLin ρ π σ π' hcomm).quotKerEquivOfSurjective
      (a3b3_fibreLin_surjective hcomm hπ'))).toModuleIso

/-- The extension of scalars of `S` to `T` along `π` with kernel `(r)` is `T'`. -/
def a3b3_extFibreIso (hπ : Function.Surjective π) (r : R) (hkerπ : RingHom.ker π = Ideal.span {r})
    (hπ' : Function.Surjective π') (hker : RingHom.ker π' = Ideal.span {ρ r}) :
    (ModuleCat.extendScalars.{u, u, u} π).obj ((ModuleCat.restrictScalars ρ).obj (ModuleCat.of S S)) ≅
      (ModuleCat.restrictScalars σ).obj (ModuleCat.of T' T') :=
  a3b3_extendScalarsIso π hπ r hkerπ _ _ (a3b3_fibreLin ρ π σ π' hcomm)
    (a3b3_fibreLin_surjective hcomm hπ') (a3b3_fibreLin_ker hcomm r hker)

end fibre

section restrict
variable {R S : Type u} [CommRing R] [CommRing S]

/-- A ring viewed as a module along a surjection is finite. -/
theorem a3b3_finite_restrictScalars (f : R →+* S) (hf : Function.Surjective f) :
    Module.Finite R ((ModuleCat.restrictScalars f).obj (ModuleCat.of S S)) := by
  let o : (ModuleCat.restrictScalars f).obj (ModuleCat.of S S) := (1 : S)
  refine ⟨⟨{o}, eq_top_iff.2 fun x _ => ?_⟩⟩
  obtain ⟨a, ha⟩ := hf (show S from x)
  have hx : x = a • o := by
    change (show S from x) = f a * (1 : S)
    rw [mul_one, ha]
  rw [hx]
  exact Submodule.smul_mem _ a (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_singleton_self o)))

/-- An element whose image is regular on the ring is regular on the restricted module. -/
theorem a3b3_isSMulRegular_restrictScalars (f : R →+* S) (r : R) (h : IsLeftRegular (f r)) :
    IsSMulRegular ((ModuleCat.restrictScalars f).obj (ModuleCat.of S S)) r :=
  fun _ _ hab => h hab

/-- `B/𝔞` as a module along the quotient map is the quotient module. -/
def a3b3_quotRestrictIso (𝔞 : Ideal R) :
    (ModuleCat.restrictScalars (Ideal.Quotient.mk 𝔞)).obj (ModuleCat.of (R ⧸ 𝔞) (R ⧸ 𝔞)) ≅
      ModuleCat.of R (R ⧸ 𝔞) :=
  LinearEquiv.toModuleIso
    { toFun := fun x => (show R ⧸ 𝔞 from x)
      invFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        change Ideal.Quotient.mk 𝔞 a * x = a • x
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end restrict

section regular
variable {R : Type u} [CommRing R]

/-- `T - 1` is a nonzerodivisor on Laurent polynomials. -/
theorem a3b3_laurent_T_sub_one_mul_eq_zero (f : LaurentPolynomial R) (h : (T 1 - 1) * f = 0) :
    f = 0 := by
  obtain ⟨n, p, hp⟩ := exists_T_pow f
  have h1 : Polynomial.toLaurent ((Polynomial.X - 1) * p) = 0 := by
    rw [map_mul, hp, map_sub, Polynomial.toLaurent_X, map_one, ← mul_assoc, h, zero_mul]
  rw [show (0 : LaurentPolynomial R) = Polynomial.toLaurent 0 from (map_zero _).symm,
    Polynomial.toLaurent_inj] at h1
  have h2 : p = 0 := by
    have hm : (Polynomial.X - 1 : Polynomial R).Monic := by
      simpa using Polynomial.monic_X_sub_C (1 : R)
    exact hm.isRegular.left (show (Polynomial.X - 1) * p = (Polynomial.X - 1) * 0 by
      rw [h1, mul_zero])
  rw [h2, map_zero] at hp
  have := congrArg (· * T (-(n : ℤ))) hp.symm
  simpa [mul_T_assoc] using this

/-- `t - 1` is regular on the extended Rees algebra. -/
theorem a3b3_parameter_sub_one_isLeftRegular (I : Ideal R) :
    IsLeftRegular (a3cc3_parameter I - 1) := by
  intro a b hab
  have h : (T 1 - 1) * ((a - b : a3cc3_deformationAlgebra I) : LaurentPolynomial R) = 0 := by
    have := congrArg (fun x : a3cc3_deformationAlgebra I => (x : LaurentPolynomial R))
      (sub_eq_zero.2 hab)
    simpa [mul_sub, a3cc3_parameter] using this
  exact sub_eq_zero.1 (Subtype.ext (by simpa using a3b3_laurent_T_sub_one_mul_eq_zero _ h))

/-- `t` is regular on the extended Rees algebra. -/
theorem a3b3_parameter_isLeftRegular (I : Ideal R) : IsLeftRegular (a3cc3_parameter I) :=
  a3cc3_parameter_mul_injective I

end regular

end HodgeLean.Adapters
