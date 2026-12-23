module

public import HodgeLean.Foundations.Library.Representation.CoinducedFixedCount

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native.PairedRamificationParity

/-- The cyclic orbits on the cosets over one branch generator.
Source: G34 v1.5 §4, Lemma 4.2, checked against source. -/
abbrev CosetOrbits {G : Type*} [Group G] (H : Subgroup G) (g : G) :=
  Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H))

/-- The return to a representative coset after one orbit.
Source: G34 v1.5 §4, Lemma 4.2, checked against source. -/
def orbitReturn {G : Type*} [Group G] (H : Subgroup G) (g : G) (q : CosetOrbits H g) : H :=
  ⟨q.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) q.out * q.out.out,
    QuotientGroup.out_conj_pow_minimalPeriod_mem H g q.out⟩

/-- The coset orbits with nontrivial return under the character.
Source: G34 v1.5 §4, Lemma 4.2, checked against source. -/
def nontrivialReturns {G : Type*} [Group G] (H : Subgroup G) (χ : H →* ℂˣ) (g : G) : ℕ :=
  Nat.card {q : CosetOrbits H g // χ (orbitReturn H g q) ≠ 1}

/-- The character representation coinduced from a subgroup line.
Source: G34 v1.5 §4.1, Definition 4.1, checked against source. -/
abbrev coinducedLine {G : Type} [Group G] (H : Subgroup G) (χ : H →* ℂˣ) :=
  Representation.coind H.subtype
    ((Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp ((Units.coeHom ℂ).comp χ))

/-- The local rank is the coset defect plus the number of nontrivial returns.
Source: G34 v1.5 §4, paragraph after Definition 4.1, checked against source.
This reformulates `finrank_range_coind_line_sub_one`: fixed and nontrivial
returns partition the cyclic orbits. -/
theorem coind_localRamificationCount {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (χ : H →* ℂˣ) (g : G) :
    (Module.finrank ℂ (LinearMap.range (coinducedLine H χ g - LinearMap.id)) : ℤ) =
      (Nat.card (G ⧸ H) : ℤ) - Nat.card (CosetOrbits H g) + nontrivialReturns H χ g := by
  classical
  letI := Fintype.ofFinite (CosetOrbits H g)
  let p : CosetOrbits H g → Prop := fun q => χ (orbitReturn H g q) = 1
  change _ = _ - _ + (Nat.card {q // ¬p q} : ℤ)
  have hr := finrank_range_coind_line_sub_one H χ g
  change _ = (Nat.card (G ⧸ H) : ℤ) - Nat.card {q // p q} at hr
  have hc : Nat.card {q // p q} + Nat.card {q // ¬p q} = Nat.card (CosetOrbits H g) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_sum] using
      (Fintype.card_congr (Equiv.sumCompl p))
  rw [hr]
  omega

private theorem sum_pairedRoots_even {G : Type*} {n : ℕ}
    (root : Fin (n * 2) → G)
    (hpair : ∀ i : Fin n, root (finProdFinEquiv (i, (0 : Fin 2))) = root (finProdFinEquiv (i, (1 : Fin 2))))
    (f : G → ℤ) :
    Even (∑ j, f (root j)) := by
  rw [← (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n * 2)).sum_comp, Fintype.sum_prod_type]
  refine ⟨∑ i : Fin n, f (root (finProdFinEquiv (i, (1 : Fin 2)))), ?_⟩
  simp only [Fin.sum_univ_two, hpair, Finset.sum_add_distrib]

/-- The coset defects in the Riemann–Hurwitz sum have even total for paired roots.
Source: G34 v1.5, Lemma 4.2 and §9, checked against source. -/
theorem even_cosetDefectSum_of_paired {G : Type*} [Group G] {n : ℕ}
    (root : Fin (n * 2) → G)
    (hpair : ∀ i : Fin n, root (finProdFinEquiv (i, (0 : Fin 2))) = root (finProdFinEquiv (i, (1 : Fin 2))))
    (H : Subgroup G) :
    Even (∑ j, ((Nat.card (G ⧸ H) : ℤ) - Nat.card (CosetOrbits H (root j)))) :=
  sum_pairedRoots_even root hpair (fun g => (Nat.card (G ⧸ H) : ℤ) - Nat.card (CosetOrbits H g))

/-- Chevalley–Weil multiplicities have even rank for paired branch generators.
Source: G34 v1.5, Proposition 3.1, Lemma 4.2 and §9, checked against source. -/
theorem rank_even_of_pairedLocalCount {G : Type} [Group G] [Fintype G] {n : ℕ}
    (root : Fin (n * 2) → G)
    (hpair : ∀ i : Fin n,
      root (finProdFinEquiv (i, (0 : Fin 2))) = root (finProdFinEquiv (i, (1 : Fin 2))))
    (H : Subgroup G) (χ : H →* ℂˣ) (rank dim inv : ℕ)
    (h : (rank : ℤ) =
      (∑ j, (Module.finrank ℂ (LinearMap.range (coinducedLine H χ (root j) - LinearMap.id)) : ℤ)) -
        2 * dim + 2 * inv) :
    Even rank := by
  obtain ⟨a, ha⟩ := sum_pairedRoots_even root hpair
    (fun g => (Module.finrank ℂ (LinearMap.range (coinducedLine H χ g - LinearMap.id)) : ℤ))
  rw [ha] at h
  exact Nat.even_iff.mpr (by omega)

#print axioms CosetOrbits
#print axioms orbitReturn
#print axioms nontrivialReturns
#print axioms coinducedLine
#print axioms coind_localRamificationCount
#print axioms even_cosetDefectSum_of_paired
#print axioms rank_even_of_pairedLocalCount

end HodgeLean.Foundations.Program.G34Native.PairedRamificationParity
