module

public import HodgeLean.Foundations.Parabolic.TupleCoefficients
public import HodgeLean.Foundations.Parabolic.TupleBaseChange

@[expose] public section

/-! # Scalar extension of the tuple presentation -/
set_option maxHeartbeats 200000

noncomputable section
open Matrix HodgeLean.Foundations.Program
namespace HodgeLean.Foundations.Parabolic
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

abbrev coeffVector : (ι → K) →ₗ[K] (ι → L) := (Algebra.linearMap K L).compLeft ι

lemma vector_baseChange : IsBaseChange L (coeffVector (K := K) (L := L) (ι := ι)) :=
  (IsBaseChange.linearMap K L).finitePow ι

lemma param_baseChange : IsBaseChange L (coeffParam (K := K) (L := L) (ι := ι) (r := r)) := by
  change IsBaseChange L ((coeffVector (K := K) (L := L) (ι := ι)).compLeft (Fin r))
  exact vector_baseChange.finitePow (Fin r)

lemma relation_natural (T : Fin r → Matrix ι ι K) :
    (coeffVector (K := K) (L := L) (ι := ι)).comp (pc_relation T) =
      ((pc_relation (extended (L := L) T)).restrictScalars K).comp (coeffParam (K := K) (L := L) (ι := ι) (r := r)) := by
  apply LinearMap.ext
  intro a
  funext j
  exact (congrFun (pc_relation_map (algebraMap K L) T a) j).symm

lemma Z_baseChange (T : Fin r → Matrix ι ι K) : IsBaseChange L (coeffZ (L := L) T) := by
  exact kernel_baseChange (coeffParam (K := K) (L := L)) (coeffVector (K := K) (L := L)) (pc_relation T)
    (pc_relation (extended (L := L) T)) (relation_natural T) param_baseChange vector_baseChange

def localOperator (T : Fin r → Matrix ι ι K) : (Fin r → ι → K) →ₗ[K] (Fin r → ι → K) :=
  LinearMap.pi fun i => (Matrix.toLin' (T i - 1)).comp (LinearMap.proj i)

lemma localPart_eq_kernel (T : Fin r → Matrix ι ι K) :
    pc_localPart T = (localOperator T).ker := by
  ext a
  simp only [pc_localPart_unfold, Submodule.mem_pi, Set.mem_univ, forall_true_left,
    pc_localFixed_unfold, LinearMap.mem_ker]
  change (∀ i, (T i - 1) *ᵥ a i = 0) ↔ (fun i => (T i - 1) *ᵥ a i) = 0
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

lemma local_natural (T : Fin r → Matrix ι ι K) :
    (coeffParam (K := K) (L := L) (ι := ι) (r := r)).comp (localOperator T) =
      ((localOperator (extended (L := L) T)).restrictScalars K).comp (coeffParam (K := K) (L := L) (ι := ι) (r := r)) := by
  apply LinearMap.ext
  intro a
  funext i j
  change algebraMap K L (((T i - 1) *ᵥ a i) j) =
    (((T i).map (algebraMap K L) - 1) *ᵥ ((algebraMap K L) ∘ a i)) j
  rw [RingHom.map_mulVec]
  have hm : (T i - 1).map (algebraMap K L) = (T i).map (algebraMap K L) - 1 := by
    change (RingHom.mapMatrix (algebraMap K L)) (T i - 1) = _
    rw [map_sub, map_one]
    rfl
  rw [hm]

lemma coeff_local_mem (T : Fin r → Matrix ι ι K) (a : Fin r → ι → K)
    (ha : a ∈ pc_localPart T) : coeffParam (L := L) a ∈ pc_localPart (extended (L := L) T) := by
  rw [localPart_eq_kernel] at ha ⊢
  have h := LinearMap.congr_fun (local_natural (L := L) T) a
  change coeffParam (localOperator T a) = localOperator (extended (L := L) T) (coeffParam a) at h
  rw [LinearMap.mem_ker.mp ha, map_zero] at h
  exact h.symm

def coeffLocal (T : Fin r → Matrix ι ι K) : pc_localPart T →ₗ[K] pc_localPart (extended (L := L) T) :=
  subspaceMap (coeffParam (K := K) (L := L)) _ _ (coeff_local_mem T)

lemma local_baseChange (T : Fin r → Matrix ι ι K) : IsBaseChange L (coeffLocal (L := L) T) := by
  have h := kernel_baseChange (coeffParam (K := K) (L := L)) (coeffParam (K := K) (L := L)) (localOperator T)
    (localOperator (extended (L := L) T)) (local_natural T) param_baseChange param_baseChange
  unfold coeffLocal
  exact subspace_baseChange_congr _ (localPart_eq_kernel T)
    (localPart_eq_kernel (extended T)) _ _ h

def trivialOperator (T : Fin r → Matrix ι ι K) :
    ((ι → K) × pc_localPart T) →ₗ[K] (Fin r → ι → K) :=
  (LinearMap.pi fun _ : Fin r => (LinearMap.id : (ι → K) →ₗ[K] (ι → K))).coprod
    (pc_localPart T).subtype

lemma trivialPart_eq_range (T : Fin r → Matrix ι ι K) :
    pc_trivialPart T = (trivialOperator T).range := by
  rw [trivialOperator, LinearMap.range_coprod, Submodule.range_subtype]
  rfl

lemma trivial_natural (T : Fin r → Matrix ι ι K) :
    (coeffParam (K := K) (L := L) (ι := ι) (r := r)).comp (trivialOperator T) =
      ((trivialOperator (extended (L := L) T)).restrictScalars K).comp
        ((coeffVector (K := K) (L := L) (ι := ι)).prodMap (coeffLocal (L := L) T)) := by
  apply LinearMap.ext
  intro a
  funext i j
  exact map_add (algebraMap K L) (a.1 j) (a.2.1 i j)

def coeffTrivial (T : Fin r → Matrix ι ι K) :
    pc_trivialPart T →ₗ[K] pc_trivialPart (extended (L := L) T) :=
  subspaceMap (coeffParam (K := K) (L := L)) _ _ (coeff_trivial (L := L) T)

lemma trivial_baseChange (T : Fin r → Matrix ι ι K) : IsBaseChange L (coeffTrivial (L := L) T) := by
  have h := range_baseChange ((coeffVector (K := K) (L := L) (ι := ι)).prodMap (coeffLocal (L := L) T)) (coeffParam (K := K) (L := L))
    (trivialOperator T) (trivialOperator (extended (L := L) T)) (trivial_natural T)
    (IsBaseChange.prodMap _ _ vector_baseChange (local_baseChange T)) param_baseChange
  unfold coeffTrivial
  exact subspace_baseChange_congr _ (trivialPart_eq_range T)
    (trivialPart_eq_range (extended T)) _ _ h

abbrev tupleDenom (T : Fin r → Matrix ι ι K) := (pc_trivialPart T).comap (pc_Z T).subtype

def coeffDenom (T : Fin r → Matrix ι ι K) :
    tupleDenom T →ₗ[K] tupleDenom (extended (L := L) T) :=
  subspaceMap (coeffZ (L := L) T) _ _ (fun a ha => coeff_trivial (L := L) T a.1 ha)

lemma denom_baseChange (T : Fin r → Matrix ι ι K) : IsBaseChange L (coeffDenom (L := L) T) := by
  let f := (pc_trivialPart T).mkQ.comp (pc_Z T).subtype
  let g := (pc_trivialPart (extended (L := L) T)).mkQ.comp (pc_Z (extended (L := L) T)).subtype
  let j := quotientMap (coeffParam (K := K) (L := L)) (pc_trivialPart T) (pc_trivialPart (extended (L := L) T))
    (coeff_trivial (L := L) T)
  have hj : IsBaseChange L j := quotient_baseChange (coeffParam (K := K) (L := L)) _ _ (coeff_trivial (L := L) T)
    param_baseChange (trivial_baseChange T)
  have hn : j.comp f = (g.restrictScalars K).comp (coeffZ (L := L) T) := by rfl
  have h := kernel_baseChange (coeffZ (L := L) T) j f g hn (Z_baseChange T) hj
  have hf : f.ker = tupleDenom T := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hg : g.ker = tupleDenom (extended (L := L) T) := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  unfold coeffDenom
  exact subspace_baseChange_congr _ hf.symm hg.symm _ _ h

lemma quotient_scalar_baseChange (T : Fin r → Matrix ι ι K) : IsBaseChange L (coeffV (L := L) T) :=
  quotient_baseChange (coeffZ (L := L) T) (tupleDenom T) (tupleDenom (extended (L := L) T))
    (fun a ha => coeff_trivial (L := L) T a.1 ha) (Z_baseChange T) (denom_baseChange T)

end HodgeLean.Foundations.Parabolic
