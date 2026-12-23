module

public import HodgeLean.Foundations.Program.PrymParabolicCup
public import Mathlib.RingTheory.Flat.IsBaseChange
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact

@[expose] public section

/-! # Entrywise coefficient maps on tuple quotients -/
noncomputable section
open Matrix HodgeLean.Foundations.Program
namespace HodgeLean.Foundations.Parabolic
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

abbrev extended (T : Fin r → Matrix ι ι K) := fun i => (T i).map (algebraMap K L)

def coeffParam : (Fin r → ι → K) →ₗ[K] (Fin r → ι → L) :=
  { toFun := fun a i j => algebraMap K L (a i j)
    map_add' := by intro a b; ext i j; exact map_add _ _ _
    map_smul' := by
      intro c a
      ext i j
      simpa only [Pi.smul_apply, RingHom.id_apply, Algebra.smul_def, smul_eq_mul, Algebra.algebraMap_self_apply] using
        map_mul (algebraMap K L) c (a i j) }

def coeffZ (T : Fin r → Matrix ι ι K) : pc_Z T →ₗ[K] pc_Z (extended (L := L) T) :=
  (coeffParam.comp (pc_Z T).subtype).codRestrict
    ((pc_Z (extended (L := L) T)).restrictScalars K) (by
      intro a
      change pc_relation (extended T) (fun i j => algebraMap K L (a.1 i j)) = 0
      change pc_relation (fun i => (T i).map (algebraMap K L))
        (fun i => (algebraMap K L) ∘ a.1 i) = 0
      rw [pc_relation_map]
      have ha : pc_relation T a.1 = 0 := a.2
      rw [ha]
      exact funext fun j => map_zero _)

lemma coeff_trivial (T : Fin r → Matrix ι ι K) (a : Fin r → ι → K)
    (ha : a ∈ pc_trivialPart T) : coeffParam (L := L) a ∈ pc_trivialPart (extended T) := by
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp ha
  rw [map_add]
  apply Submodule.add_mem
  · apply (le_sup_left : pc_coboundaries ι r ≤ pc_trivialPart (extended (L := L) T))
    obtain ⟨v, rfl⟩ := hb
    exact ⟨fun j => algebraMap K L (v j), rfl⟩
  · apply (le_sup_right : pc_localPart (extended (L := L) T) ≤ pc_trivialPart (extended T))
    intro i hi
    have hc' : (T i - 1) *ᵥ c i = 0 := hc i hi
    change ((T i).map (algebraMap K L) - 1) *ᵥ ((algebraMap K L) ∘ c i) = 0
    rw [← RingHom.mapMatrix_apply, ← map_one (RingHom.mapMatrix (algebraMap K L)),
      ← map_sub]
    change ((T i - 1).map (algebraMap K L)) *ᵥ ((algebraMap K L) ∘ c i) = 0
    rw [← pc_comp_mulVec, hc']
    exact funext fun j => map_zero _

def coeffV (T : Fin r → Matrix ι ι K) : pc_Vpar T →ₗ[K] pc_Vpar (extended (L := L) T) :=
  ((pc_trivialPart T).comap (pc_Z T).subtype).mapQ
    (((pc_trivialPart (extended (L := L) T)).comap (pc_Z (extended T)).subtype).restrictScalars K)
    (coeffZ T) (fun a ha => coeff_trivial T a.1 ha)

lemma coeffV_mk (T : Fin r → Matrix ι ι K) (a : pc_Z T) :
    coeffV (L := L) T (Submodule.Quotient.mk a) = Submodule.Quotient.mk (coeffZ T a) := rfl

lemma extended_prod (T : Fin r → Matrix ι ι K) (hp : (List.ofFn T).prod = 1) :
    (List.ofFn (extended (L := L) T)).prod = 1 := by
  have h := congrArg (RingHom.mapMatrix (algebraMap K L)) hp
  rw [map_list_prod, map_one, List.map_ofFn] at h
  exact h

lemma coeff_hermitian [StarRing K] [StarRing L]
    (hs : ∀ z, algebraMap K L (star z) = star (algebraMap K L z))
    (H : Matrix ι ι K) (hH : Hᴴ = H) : (H.map (algebraMap K L))ᴴ = H.map (algebraMap K L) := by
  rw [← Matrix.conjTranspose_map _ hs, hH]

lemma coeff_invariant [StarRing K] [StarRing L]
    (hs : ∀ z, algebraMap K L (star z) = star (algebraMap K L z))
    (A H : Matrix ι ι K) (h : Aᴴ * H * A = H) :
    (A.map (algebraMap K L))ᴴ * H.map (algebraMap K L) * A.map (algebraMap K L) =
      H.map (algebraMap K L) := by
  rw [← Matrix.conjTranspose_map _ hs, ← Matrix.map_mul, ← Matrix.map_mul, h]

lemma coeff_pairing [StarRing K] [StarRing L]
    (T : Fin r → Matrix ι ι K) (hp : (List.ofFn T).prod = 1)
    (H : Matrix ι ι K) (hH : Hᴴ = H) (hi : ∀ i, (T i)ᴴ * H * T i = H)
    (hs : ∀ z, algebraMap K L (star z) = star (algebraMap K L z)) (x y : pc_Vpar T) :
    pc_SPar (extended T) (H.map (algebraMap K L)) (coeffV (L := L) T x) (coeffV (L := L) T y) =
      algebraMap K L (pc_SPar T H x y) := by
  induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
      rw [coeffV_mk, coeffV_mk,
        pc_SPar_mk _ _ (extended_prod T hp) (coeff_hermitian hs H hH)
          (fun i => coeff_invariant hs (T i) H (hi i)), pc_SPar_mk T H hp hH hi]
      exact (hg4_pcS_map (algebraMap K L) hs T H a.1 b.1).symm

end HodgeLean.Foundations.Parabolic
