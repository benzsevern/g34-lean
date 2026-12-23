module

public import HodgeLean.Foundations.Program.PrymParabolicCup

@[expose] public section

/-! # Coordinate maps on tuple parameters -/
noncomputable section
open Matrix HodgeLean.Foundations.Program
namespace HodgeLean.Foundations.Parabolic
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
variable {T U : Fin r → Matrix ι ι K} (P : Matrix ι ι K)
variable (hP : ∀ i, U i * P = P * T i)
include hP

lemma coord_prod (l : List (Fin r)) : (l.map U).prod * P = P * (l.map T).prod := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, one_mul, mul_one]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, ih, ← mul_assoc, hP i, mul_assoc]

lemma coord_Q (i : Fin r) : pc_Q U i * P = P * pc_Q T i :=
  coord_prod P hP _

lemma coord_c (a : Fin r → ι → K) (i : Fin r) :
    pc_c U (fun j => P *ᵥ a j) i = P *ᵥ pc_c T a i := by
  simp only [pc_c_unfold, Matrix.mulVec_mulVec]
  congr 1
  rw [sub_mul, mul_sub, one_mul, mul_one, hP i]

lemma coord_relation (a : Fin r → ι → K) :
    pc_relation U (fun i => P *ᵥ a i) = P *ᵥ pc_relation T a := by
  change (∑ i, pc_Q U i *ᵥ pc_c U (fun j => P *ᵥ a j) i) =
    P *ᵥ ∑ i, pc_Q T i *ᵥ pc_c T a i
  simp only [coord_c P hP,
    Matrix.mulVec_sum, Matrix.mulVec_mulVec, coord_Q P hP]

def coordZ : pc_Z T →ₗ[K] pc_Z U where
  toFun a := ⟨fun i => P *ᵥ a.1 i, by
    change pc_relation U _ = 0
    rw [coord_relation P hP]
    have ha : pc_relation T a.1 = 0 := a.2
    rw [ha, Matrix.mulVec_zero]⟩
  map_add' a b := by ext i j; exact congrFun (Matrix.mulVec_add P (a.1 i) (b.1 i)) j
  map_smul' c a := by ext i j; exact congrFun (Matrix.mulVec_smul P c (a.1 i)) j

lemma coord_trivial (a : Fin r → ι → K) (ha : a ∈ pc_trivialPart T) :
    (fun i => P *ᵥ a i) ∈ pc_trivialPart U := by
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp ha
  apply Submodule.mem_sup.mpr
  refine ⟨fun i => P *ᵥ b i, ?_, fun i => P *ᵥ c i, ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := hb
    exact ⟨P *ᵥ v, rfl⟩
  · intro i hi
    have hc' : (T i - 1) *ᵥ c i = 0 := hc i hi
    change (U i - 1) *ᵥ (P *ᵥ c i) = 0
    have he : (U i - 1) * P = P * (T i - 1) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, hP i]
    rw [Matrix.mulVec_mulVec, he, ← Matrix.mulVec_mulVec, hc', Matrix.mulVec_zero]
  · ext i j
    exact (congrFun (Matrix.mulVec_add P (b i) (c i)) j).symm

def coordV : pc_Vpar T →ₗ[K] pc_Vpar U :=
  ((pc_trivialPart T).comap (pc_Z T).subtype).mapQ
    ((pc_trivialPart U).comap (pc_Z U).subtype) (coordZ P hP)
    (fun a ha => coord_trivial P hP a.1 ha)

lemma coordV_mk (a : pc_Z T) :
    coordV P hP (Submodule.Quotient.mk a) = Submodule.Quotient.mk (coordZ P hP a) := rfl

omit hP

lemma coord_inverse_intertwines (P : (Matrix ι ι K)ˣ)
    (hP : ∀ i, U i * (P : Matrix ι ι K) = (P : Matrix ι ι K) * T i) :
    ∀ i, T i * (↑P⁻¹ : Matrix ι ι K) = (↑P⁻¹ : Matrix ι ι K) * U i := by
  intro i
  have h := congrArg (fun M : Matrix ι ι K => (↑P⁻¹ : Matrix ι ι K) * M * (↑P⁻¹ : Matrix ι ι K)) (hP i)
  simpa only [mul_assoc, Units.inv_mul, Units.mul_inv, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left, one_mul, mul_one] using h.symm

def coordEquiv (P : (Matrix ι ι K)ˣ)
    (hP : ∀ i, U i * (P : Matrix ι ι K) = (P : Matrix ι ι K) * T i) :
    pc_Vpar T ≃ₗ[K] pc_Vpar U :=
  { coordV (P : Matrix ι ι K) hP with
    invFun := coordV (↑P⁻¹ : Matrix ι ι K) (coord_inverse_intertwines P hP)
    left_inv := by
      intro x
      induction x using Submodule.Quotient.induction_on with | _ a =>
        change Submodule.Quotient.mk (coordZ _ _ (coordZ _ _ a)) = _
        congr 1
        ext i j
        change ((↑P⁻¹ : Matrix ι ι K) *ᵥ ((P : Matrix ι ι K) *ᵥ a.1 i)) j = a.1 i j
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    right_inv := by
      intro x
      induction x using Submodule.Quotient.induction_on with | _ a =>
        change Submodule.Quotient.mk (coordZ _ _ (coordZ _ _ a)) = _
        congr 1
        ext i j
        change ((P : Matrix ι ι K) *ᵥ ((↑P⁻¹ : Matrix ι ι K) *ᵥ a.1 i)) j = a.1 i j
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] }

lemma coordEquiv_mk (P : (Matrix ι ι K)ˣ)
    (hP : ∀ i, U i * (P : Matrix ι ι K) = (P : Matrix ι ι K) * T i)
    (a : pc_Z T) (b : pc_Z U) (hb : ∀ i, b.1 i = (P : Matrix ι ι K) *ᵥ a.1 i) :
    coordEquiv P hP (Submodule.Quotient.mk a) = Submodule.Quotient.mk b := by
  change Submodule.Quotient.mk (coordZ (P : Matrix ι ι K) hP a) = _
  congr 1
  exact Subtype.ext (funext fun i => (hb i).symm)

lemma coordEquiv_comp {V : Fin r → Matrix ι ι K} (P Q : (Matrix ι ι K)ˣ)
    (hP : ∀ i, U i * (P : Matrix ι ι K) = (P : Matrix ι ι K) * T i)
    (hQ : ∀ i, V i * (Q : Matrix ι ι K) = (Q : Matrix ι ι K) * U i)
    (hQP : ∀ i, V i * (↑(Q * P) : Matrix ι ι K) = (↑(Q * P) : Matrix ι ι K) * T i) :
    (coordEquiv P hP).trans (coordEquiv Q hQ) = coordEquiv (Q * P) hQP := by
  ext x
  induction x using Submodule.Quotient.induction_on with | _ a =>
    change Submodule.Quotient.mk (coordZ (Q : Matrix ι ι K) hQ
      (coordZ (P : Matrix ι ι K) hP a)) =
        Submodule.Quotient.mk (coordZ (↑(Q * P) : Matrix ι ι K) hQP a)
    congr 1
    ext i j
    exact congrFun (Matrix.mulVec_mulVec (a.1 i) (Q : Matrix ι ι K) (P : Matrix ι ι K)) j

end HodgeLean.Foundations.Parabolic
