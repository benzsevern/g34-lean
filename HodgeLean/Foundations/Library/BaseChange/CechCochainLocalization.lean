module

public import HodgeLean.Foundations.Library.BaseChange.CechSectionLocalization

@[expose] public section

/-! # Uniform denominator clearing for finite native Čech cochains -/
noncomputable section
universe u
open CategoryTheory
namespace AlgebraicGeometry.OModulePresheaf
variable {R : Type u} [CommRing R] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of R)} [IsSeparated f] (F : OModulePresheaf f)
    (K : X.OrderedAffineCover)

/-- A single exponent clears all sections of a finite cochain.
Source: Hartshorne, Algebraic Geometry, III.3.5, finite denominator clearing. -/
theorem exists_cochain_lift_pow (hF : F.IsQuasicoherent) (r : R) (q : ℕ)
    (z : F.cochainOn K (X.basicOpen (F.baseSection ⊤ r)) q) :
    ∃ (n : ℕ) (b : F.cochain K q),
      F.restrictCochain K (X.basicOpen (F.baseSection ⊤ r)) q b = r ^ n • z := by
  classical
  have hh := fun s => F.exists_section_lift_pow hF (K.affineInter f s) r (z s)
  choose n b hb using hh
  let N := Finset.univ.sup n
  have hn (s : K.Idx q) : n s ≤ N := Finset.le_sup (Finset.mem_univ s)
  refine ⟨N, fun s => r ^ (N - n s) • b s, ?_⟩
  funext s
  rw [restrictCochain_apply, map_smul, hb, ← mul_smul, ← pow_add,
    Nat.sub_add_cancel (hn s)]
  rfl

/-- A single exponent kills a finite cochain whose restriction is zero.
Source: Hartshorne, Algebraic Geometry, III.3.5, finite denominator clearing. -/
theorem exists_pow_kills_cochain (hF : F.IsQuasicoherent) (r : R) (q : ℕ)
    (z : F.cochain K q)
    (hz : F.restrictCochain K (X.basicOpen (F.baseSection ⊤ r)) q z = 0) :
    ∃ n : ℕ, r ^ n • z = 0 := by
  classical
  have hh := fun s => F.exists_pow_kills_section hF (K.affineInter f s) r (z s)
    (congrFun hz s)
  choose n hn using hh
  let N := Finset.univ.sup n
  have hnN (s : K.Idx q) : n s ≤ N := Finset.le_sup (Finset.mem_univ s)
  refine ⟨N, ?_⟩
  funext s
  change r ^ N • z s = 0
  rw [← Nat.sub_add_cancel (hnN s), pow_add, mul_smul, hn, smul_zero]

/-- A boundary after distinguished-open restriction becomes a boundary
in the original complex after multiplication by a power of the coefficient.
Source: Hartshorne, Algebraic Geometry, III.3.5, affine acyclicity argument. -/
theorem exists_boundary_pow_of_restricted_boundary (hF : F.IsQuasicoherent)
    (r : R) (q : ℕ) (z : F.cochain K (q + 1))
    (b : F.cochainOn K (X.basicOpen (F.baseSection ⊤ r)) q)
    (hb : F.dOn K (X.basicOpen (F.baseSection ⊤ r)) q b =
      F.restrictCochain K (X.basicOpen (F.baseSection ⊤ r)) (q + 1) z) :
    ∃ (n : ℕ) (c : F.cochain K q), F.d K q c = r ^ n • z := by
  obtain ⟨N, c, hc⟩ := F.exists_cochain_lift_pow K hF r q b
  have he : F.restrictCochain K (X.basicOpen (F.baseSection ⊤ r)) (q + 1)
      (F.d K q c - r ^ N • z) = 0 := by
    rw [map_sub, F.restrictCochain_d, hc, map_smul, hb, map_smul, sub_self]
  obtain ⟨L, hL⟩ := F.exists_pow_kills_cochain K hF r (q + 1) _ he
  refine ⟨L + N, r ^ L • c, ?_⟩
  rw [map_smul, pow_add, mul_smul]
  exact sub_eq_zero.mp (by simpa only [smul_sub, smul_smul] using hL)

#print axioms exists_cochain_lift_pow
#print axioms exists_pow_kills_cochain
#print axioms exists_boundary_pow_of_restricted_boundary
end AlgebraicGeometry.OModulePresheaf
