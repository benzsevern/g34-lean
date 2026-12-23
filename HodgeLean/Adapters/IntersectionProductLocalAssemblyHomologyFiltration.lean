module

public import HodgeLean.Adapters.IntersectionProductLocalAssemblyEulerTensor

@[expose] public section

/-! # Local intersection assembly: HomologyFiltration

Declarations extracted in their original order from `IntersectionProductLocalAssembly`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeLean.Adapters

universe u v w x

/-- IntersectionProductSV: homology of a finite module complex over a Noetherian ring
is finite in each degree. -/
theorem a3sv_finite_homology {B : Type} [CommRing B] [IsNoetherianRing B]
    (C : ChainComplex (ModuleCat.{0} B) ℕ) (i : ℕ) [Module.Finite B (C.X i)] :
    Module.Finite B (C.homology i) := by
  have : Module.Finite B (C.cycles i) := Module.Finite.of_injective
    (C.iCycles i).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  exact Module.Finite.of_surjective (C.homologyπ i).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

/-- IntersectionProductSV: proper support makes every Tor group of the homology
pairing have finite length. -/
theorem a3sv_homology_tor_length_ne_top {B : Type} [CommRing B] [IsRegularLocalRing B]
    (C : ChainComplex (ModuleCat.{0} B) ℕ) (N : ModuleCat.{0} B) [Module.Finite B N]
    (hfinite : ∀ i, Module.Finite B (C.X i))
    (hproper : ∀ i, ∀ P ∈ Module.support B (C.homology i),
      Module.annihilator B N ≤ P.asIdeal → P = IsLocalRing.closedPoint B)
    (i j : ℕ) :
    Module.length B (((Tor (ModuleCat.{0} B) j).obj (C.homology i)).obj N) ≠ ⊤ := by
  have := hfinite i
  have := a3sv_finite_homology C i
  exact a3s_length_tor_ne_top (C.homology i) N j fun P hP hN =>
    hproper i P ((Module.mem_support_iff_of_finite).mpr hP) hN

/-- IntersectionProductSV: extending the Euler sum beyond the bound of a complex
does not change its value. -/
theorem a3sv_complexEuler_eq_of_le {B : Type u} [CommRing B]
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (n m : ℕ) (hnm : n ≤ m)
    (hbounded : ∀ i, n < i → IsZero (C.X i)) :
    a3i_complexEuler m C = a3i_complexEuler n C := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    unfold a3i_complexEuler at *
    rw [Finset.sum_range_succ, ih]
    have hz : IsZero (C.homology (k + 1)) :=
      (C.sc (k + 1)).isZero_homology_of_isZero_X₂ (hbounded _ (by omega))
    rw [Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp hz)]
    simp

/-- IntersectionProductSV: flat tensoring commutes with the homology of a complex. -/
def a3sv_tensorHomologyIso {B : Type u} [CommRing B]
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (N : ModuleCat.{u} B) [Module.Flat B N]
    (i : ℕ) : (a3c_tensC N C).homology i ≅
      MonoidalCategory.tensorObj N (C.homology i) :=
  (C.sc i).mapHomologyIso (MonoidalCategory.tensorLeft N)

/-- IntersectionProductSV: positive Tor groups vanish when the first module is flat. -/
theorem a3sv_isZero_tor_succ_flat {B : Type u} [CommRing B]
    (M N : ModuleCat.{u} B) [Module.Flat B M] (i : ℕ) :
    IsZero (((Tor (ModuleCat.{u} B) (i + 1)).obj M).obj N) := by
  let Q := ProjectiveResolution.of N
  apply IsZero.of_iso _ (a3c_torIso M N Q (i + 1))
  apply IsZero.of_iso _ (a3sv_tensorHomologyIso Q.complex M (i + 1))
  apply (MonoidalCategory.tensorLeft M).map_isZero
  exact (Q.complex_exactAt_succ i).isZero_homology

/-- IntersectionProductSV: with a flat second argument the Tor Euler sum is the
length of the ordinary tensor product. -/
theorem a3sv_chi_flat_right {B : Type u} [CommRing B]
    (M N : ModuleCat.{u} B) [Module.Flat B N] (m : ℕ) :
    a3s_chi m M N =
      ((Module.length B (MonoidalCategory.tensorObj N M : ModuleCat.{u} B)).toNat : ℤ) := by
  rw [a3s_chi_symm]
  unfold a3s_chi
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, one_mul]
    rw [(a3c_tor0Iso N M).toLinearEquiv.length_eq]
  · intro i hi hi0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have hz := a3sv_isZero_tor_succ_flat N M j
    rw [Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp hz)]
    simp
  · intro h
    exact (h (by simp)).elim

/-- IntersectionProductSV: the tensor Euler identity for a flat second module,
without a regularity or finite-length assumption. -/
theorem a3sv_tensor_euler_homology_flat {B : Type u} [CommRing B]
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (N : ModuleCat.{u} B) [Module.Flat B N]
    (n m : ℕ) (hbounded : ∀ i, n < i → IsZero (C.X i)) :
    a3i_complexEuler (n + m) (a3c_tensC N C) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * a3s_chi m (C.homology i) N := by
  rw [a3sv_complexEuler_eq_of_le (a3c_tensC N C) n (n + m) (by omega)
    (fun i hi => (MonoidalCategory.tensorLeft N).map_isZero (hbounded i hi))]
  unfold a3i_complexEuler
  apply Finset.sum_congr rfl
  intro i hi
  rw [a3sv_chi_flat_right,
    (a3sv_tensorHomologyIso C N i).toLinearEquiv.length_eq]

/-- IntersectionProductSV: a term decomposes in length into homology and the
images of its two adjacent differentials. -/
theorem a3sv_length_shortComplex {B : Type u} [CommRing B]
    (S : ShortComplex (ModuleCat.{u} B)) :
    Module.length B S.X₂ = Module.length B S.homology +
      Module.length B S.f.hom.range + Module.length B S.g.hom.range := by
  have hr : Module.length B S.moduleCatToCycles.range = Module.length B S.f.hom.range := by
    rw [← S.moduleCatToCycles.quotKerEquivRange.length_eq,
      ← S.f.hom.quotKerEquivRange.length_eq]
    have hk : S.moduleCatToCycles.ker = S.f.hom.ker := by
      ext x
      change S.moduleCatToCycles x = 0 ↔ S.f.hom x = 0
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [hk]
  have hker := Module.length_eq_add_of_exact S.moduleCatToCycles.range.subtype
    S.moduleCatToCycles.range.mkQ (Submodule.injective_subtype _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  rw [a3e_length_eq_ker_add_range S.g.hom, hker, hr]
  rw [S.moduleCatHomologyIso.toLinearEquiv.length_eq]
  change _ + _ + _ = _ + _ + _
  ac_rfl

/-- IntersectionProductSV: finite length turns the homology and boundary
length decomposition into an identity of integers. -/
theorem a3sv_int_length_shortComplex {B : Type u} [CommRing B]
    (S : ShortComplex (ModuleCat.{u} B)) (hfinite : Module.length B S.X₂ ≠ ⊤) :
    ((Module.length B S.X₂).toNat : ℤ) =
      ((Module.length B S.homology).toNat : ℤ) +
      ((Module.length B S.f.hom.range).toNat : ℤ) +
      ((Module.length B S.g.hom.range).toNat : ℤ) := by
  have he := a3sv_length_shortComplex S
  have hpair : Module.length B S.homology + Module.length B S.f.hom.range ≠ ⊤ := by
    intro h
    exact hfinite (he.trans (by rw [h, top_add]))
  have hp := WithTop.add_ne_top.mp hpair
  have hn := a3s_toNat_add he hfinite
  rw [ENat.toNat_add hp.1 hp.2] at hn
  push_cast at hn
  exact hn

/-- IntersectionProductSV: the signed length sum of a finite complex with any
shape equals the signed length sum of its homology. -/
theorem a3sv_euler_finite_shape {B : Type u} [CommRing B] {ι : Type*}
    (c : ComplexShape ι) (C : HomologicalComplex (ModuleCat.{u} B) c)
    (s : Finset ι) (sign : ι → ℤ)
    (hsign : ∀ i j, c.Rel i j → sign i = -sign j)
    (hfinite : ∀ i ∈ s, Module.length B (C.X i) ≠ ⊤)
    (hbounded : ∀ i ∉ s, IsZero (C.X i)) :
    (∑ i ∈ s, sign i * ((Module.length B (C.homology i)).toNat : ℤ)) =
      ∑ i ∈ s, sign i * ((Module.length B (C.X i)).toNat : ℤ) := by
  classical
  let b (i j : ι) : ℤ := ((Module.length B (C.d i j).hom.range).toNat : ℤ)
  have bzero (i j : ι) (h : C.d i j = 0) : b i j = 0 := by
    dsimp only [b]
    rw [h, ModuleCat.hom_zero, LinearMap.range_zero, Module.length_bot]
    rfl
  have hin (i : ι) : (∑ j ∈ s, b j i) = b (c.prev i) i := by
    apply Finset.sum_eq_single (c.prev i)
    · intro j hj hji
      apply bzero
      apply C.shape
      exact fun h => hji (c.prev_eq' h).symm
    · intro hi
      exact bzero _ _ ((hbounded _ hi).eq_of_src _ _)
  have hout (i : ι) : (∑ j ∈ s, b i j) = b i (c.next i) := by
    apply Finset.sum_eq_single (c.next i)
    · intro j hj hji
      apply bzero
      apply C.shape
      exact fun h => hji (c.next_eq' h).symm
    · intro hi
      exact bzero _ _ ((hbounded _ hi).eq_of_tgt _ _)
  have hlen (i : ι) (hi : i ∈ s) :
      ((Module.length B (C.X i)).toNat : ℤ) =
        ((Module.length B (C.homology i)).toNat : ℤ) +
          (∑ j ∈ s, b j i) + ∑ j ∈ s, b i j := by
    rw [hin, hout]
    exact a3sv_int_length_shortComplex (C.sc i) (hfinite i hi)
  have hcancel : (∑ i ∈ s, ∑ j ∈ s, sign i * b j i) =
      -(∑ i ∈ s, ∑ j ∈ s, sign i * b i j) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : c.Rel i j
    · rw [hsign i j h]
      ring
    · rw [bzero i j (C.shape _ _ h)]
      ring
  calc
    _ = (∑ i ∈ s, sign i * ((Module.length B (C.homology i)).toNat : ℤ)) +
        ((∑ i ∈ s, ∑ j ∈ s, sign i * b j i) +
        ∑ i ∈ s, ∑ j ∈ s, sign i * b i j) := by rw [hcancel]; ring
    _ = _ := by
      symm
      calc
        _ = ∑ i ∈ s, sign i * (((Module.length B (C.homology i)).toNat : ℤ) +
            (∑ j ∈ s, b j i) + ∑ j ∈ s, b i j) :=
          Finset.sum_congr rfl (fun i hi => congrArg (sign i * ·) (hlen i hi))
        _ = _ := by simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]; ring

/-- IntersectionProductSV: finite length and finite support of one page pass to
the next page of a spectral sequence. -/
theorem a3sv_spectralSequence_page_finite {B : Type u} [CommRing B] {ι : Type*}
    {c : ℤ → ComplexShape ι} {r₀ : ℤ}
    (E : SpectralSequence (ModuleCat.{u} B) c r₀)
    (r : ℤ) (hr : r₀ ≤ r) (s : Finset ι)
    (hfinite : ∀ i ∈ s, Module.length B ((E.page r hr).X i) ≠ ⊤)
    (hbounded : ∀ i ∉ s, IsZero ((E.page r hr).X i)) :
    (∀ i ∈ s, Module.length B ((E.page (r + 1) (by omega)).X i) ≠ ⊤) ∧
      (∀ i ∉ s, IsZero ((E.page (r + 1) (by omega)).X i)) := by
  constructor
  · intro i hi
    rw [← (E.iso r (r + 1) i rfl hr).toLinearEquiv.length_eq]
    have hf := hfinite i hi
    change Module.length B ((E.page r hr).sc i).X₂ ≠ ⊤ at hf
    rw [a3sv_length_shortComplex ((E.page r hr).sc i)] at hf
    exact (WithTop.add_ne_top.mp (WithTop.add_ne_top.mp hf).1).1
  · intro i hi
    exact IsZero.of_iso
      (((E.page r hr).sc i).isZero_homology_of_isZero_X₂ (hbounded i hi))
      (E.iso r (r + 1) i rfl hr).symm

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: a spectral sequence with finite-length terms and
finite support on its initial page has constant signed length Euler sum. -/
theorem a3sv_spectralSequence_euler {B : Type u} [CommRing B] {ι : Type*}
    {c : ℤ → ComplexShape ι} {r₀ : ℤ}
    (E : SpectralSequence (ModuleCat.{u} B) c r₀)
    (s : Finset ι) (sign : ι → ℤ)
    (hsign : ∀ r, r₀ ≤ r → ∀ i j, (c r).Rel i j → sign i = -sign j)
    (hfinite : ∀ i ∈ s, Module.length B ((E.page r₀ le_rfl).X i) ≠ ⊤)
    (hbounded : ∀ i ∉ s, IsZero ((E.page r₀ le_rfl).X i)) (k : ℕ) :
    (∑ i ∈ s, sign i * ((Module.length B ((E.page (r₀ + k) (by omega)).X i)).toNat : ℤ)) =
      ∑ i ∈ s, sign i * ((Module.length B ((E.page r₀ le_rfl).X i)).toNat : ℤ) := by
  have hdata (j : ℕ) :
      (∀ i ∈ s, Module.length B ((E.page (r₀ + j) (by omega)).X i) ≠ ⊤) ∧
        (∀ i ∉ s, IsZero ((E.page (r₀ + j) (by omega)).X i)) := by
    induction j with
    | zero =>
      constructor
      · intro i hi
        rw [← (E.pageXIsoOfEq i r₀ (r₀ + (0 : ℕ)) (by omega) le_rfl).toLinearEquiv.length_eq]
        exact hfinite i hi
      · intro i hi
        exact IsZero.of_iso (hbounded i hi)
          (E.pageXIsoOfEq i r₀ (r₀ + (0 : ℕ)) (by omega) le_rfl).symm
    | succ j ih =>
      have hh := a3sv_spectralSequence_page_finite E (r₀ + j) (by omega) s ih.1 ih.2
      constructor
      · intro i hi
        rw [← (E.pageXIsoOfEq i (r₀ + j + 1) (r₀ + (j + 1 : ℕ))
          (by omega) (by omega)).toLinearEquiv.length_eq]
        exact hh.1 i hi
      · intro i hi
        exact IsZero.of_iso (hh.2 i hi)
          (E.pageXIsoOfEq i (r₀ + j + 1) (r₀ + (j + 1 : ℕ))
            (by omega) (by omega)).symm
  induction k with
  | zero =>
    apply Finset.sum_congr rfl
    intro i hi
    rw [(E.pageXIsoOfEq i (r₀ + (0 : ℕ)) r₀ (by omega) (by omega)).toLinearEquiv.length_eq]
  | succ k ih =>
    have he := a3sv_euler_finite_shape (c (r₀ + k))
      (E.page (r₀ + k) (by omega)) s sign (hsign _ (by omega)) (hdata k).1 (hdata k).2
    have ht :
        (∑ i ∈ s, sign i *
          ((Module.length B ((E.page (r₀ + k) (by omega)).homology i)).toNat : ℤ)) =
        ∑ i ∈ s, sign i *
          ((Module.length B ((E.page (r₀ + (k + 1 : ℕ)) (by omega)).X i)).toNat : ℤ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(E.iso (r₀ + k) (r₀ + (k + 1 : ℕ)) i (by omega) (by omega)).toLinearEquiv.length_eq]
    exact ht.symm.trans (he.trans ih)


/-- IntersectionProductSV: a homological spectral page supported in a finite
horizontal strip has zero differential once the page exceeds the strip width. -/
theorem a3sv_spectralPage_d_eq_zero {B : Type u} [CommRing B]
    (r : ℤ) (m : ℕ) (hr : (m : ℤ) < r)
    (C : HomologicalComplex (ModuleCat.{u} B)
      (ComplexShape.spectralSequenceNat (-r, r - 1)))
    (hbounded : ∀ p : ℕ × ℕ, m < p.1 → IsZero (C.X p))
    (p q : ℕ × ℕ) : C.d p q = 0 := by
  by_cases hp : m < p.1
  · exact (hbounded p hp).eq_of_src _ _
  · apply C.shape
    intro hpq
    change (p.1 : ℤ) + -r = q.1 ∧ (p.2 : ℤ) + (r - 1) = q.2 at hpq
    omega

/-- IntersectionProductSV: consecutive homological spectral pages are isomorphic
at each index after the page number exceeds the horizontal support width. -/
def a3sv_spectralSequence_stableIso {B : Type u} [CommRing B] {r₀ : ℤ}
    (E : SpectralSequence (ModuleCat.{u} B)
      (fun r => ComplexShape.spectralSequenceNat (-r, r - 1)) r₀)
    (r : ℤ) (hr₀ : r₀ ≤ r) (m : ℕ) (hr : (m : ℤ) < r)
    (hbounded : ∀ p : ℕ × ℕ, m < p.1 → IsZero ((E.page r hr₀).X p))
    (p : ℕ × ℕ) :
    (E.page r hr₀).X p ≅ (E.page (r + 1) (by omega)).X p := by
  let C := E.page r hr₀
  have hd (a b : ℕ × ℕ) : C.d a b = 0 :=
    a3sv_spectralPage_d_eq_zero r m hr C hbounded a b
  exact (ShortComplex.LeftHomologyData.ofZeros (C.sc p)
    (hd _ _) (hd _ _)).homologyIso.symm ≪≫ E.iso r (r + 1) p rfl hr₀

/-- IntersectionProductSV: the length of a finite filtered module is the sum
of the lengths of its successive quotients. -/
theorem a3sv_length_filtration {B : Type u} [CommRing B]
    {M : Type u} [AddCommGroup M] [Module B M]
    (F : ℕ → Submodule B M) (hF : Monotone F) (hzero : F 0 = ⊥)
    (n : ℕ) :
    Module.length B (F n) = ∑ i ∈ Finset.range n,
      Module.length B ((F (i + 1)) ⧸
        LinearMap.range (Submodule.inclusion (hF (Nat.le_succ i)))) := by
  induction n with
  | zero =>
    simpa only [Finset.range_zero, Finset.sum_empty] using
      (congrArg (fun P : Submodule B M => Module.length B P) hzero).trans
        Module.length_bot
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    let f := Submodule.inclusion (hF (Nat.le_succ n))
    exact Module.length_eq_add_of_exact f f.range.mkQ
      (Submodule.inclusion_injective _) (Submodule.mkQ_surjective _)
      (LinearMap.exact_map_mkQ_range f)

/-- IntersectionProductSV: a finite filtration with finite-length successive
quotients computes the integer length of the ambient module. -/
theorem a3sv_int_length_filtration {B : Type u} [CommRing B]
    {M : Type u} [AddCommGroup M] [Module B M]
    (F : ℕ → Submodule B M) (hF : Monotone F) (hzero : F 0 = ⊥)
    (n : ℕ) (htop : F n = ⊤)
    (hfinite : ∀ i < n, Module.length B ((F (i + 1)) ⧸
      LinearMap.range (Submodule.inclusion (hF (Nat.le_succ i)))) ≠ ⊤) :
    ((Module.length B M).toNat : ℤ) = ∑ i ∈ Finset.range n,
      ((Module.length B ((F (i + 1)) ⧸
        LinearMap.range (Submodule.inclusion (hF (Nat.le_succ i))))).toNat : ℤ) := by
  have he := a3sv_length_filtration F hF hzero n
  have ht : Module.length B (F n) = Module.length B M :=
    (congrArg (fun P : Submodule B M => Module.length B P) htop).trans Module.length_top
  rw [ht] at he
  rw [he, ENat.toNat_sum (fun i hi => hfinite i (Finset.mem_range.mp hi)), Nat.cast_sum]

/-- IntersectionProductSV: the filtration on homology induced by submodules of
one term of a complex, using cycle representatives and the homology projection. -/
def a3sv_homologyFiltration {B : Type u} [CommRing B]
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (i : ℕ)
    (F : ℕ →o Submodule B (C.X i)) : ℕ →o Submodule B (C.homology i) where
  toFun p := ((F p).comap (C.iCycles i).hom).map (C.homologyπ i).hom
  monotone' := fun _ _ hpq => Submodule.map_mono (Submodule.comap_mono (F.monotone hpq))

/-- IntersectionProductSV: a filtration starting at zero and exhausting a term
induces a filtration starting at zero and exhausting its homology. -/
theorem a3sv_homologyFiltration_endpoints {B : Type u} [CommRing B]
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (i : ℕ)
    (F : ℕ →o Submodule B (C.X i)) (n : ℕ)
    (hzero : F 0 = ⊥) (htop : F n = ⊤) :
    a3sv_homologyFiltration C i F 0 = ⊥ ∧
      a3sv_homologyFiltration C i F n = ⊤ := by
  constructor
  · change ((F 0).comap (C.iCycles i).hom).map (C.homologyπ i).hom = ⊥
    rw [hzero, Submodule.comap_bot,
      LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective _).mp inferInstance),
      Submodule.map_bot]
  · change ((F n).comap (C.iCycles i).hom).map (C.homologyπ i).hom = ⊤
    rw [htop, Submodule.comap_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp inferInstance)]

/-- IntersectionProductSV: the quotient of two image submodules is the quotient
of the larger source submodule by the smaller submodule and the kernel. -/
def a3sv_imageQuotientEquiv {B : Type u} [CommRing B]
    {M N : Type u} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (f : M →ₗ[B] N) (S T : Submodule B M) (hST : S ≤ T) :
    (T ⧸ (S ⊔ f.ker).comap T.subtype) ≃ₗ[B]
      ((T.map f) ⧸ LinearMap.range
        (Submodule.inclusion (Submodule.map_mono hST) : S.map f →ₗ[B] T.map f)) := by
  let g : T →ₗ[B] T.map f :=
    (f.comp T.subtype).codRestrict (T.map f) (fun x => ⟨x, x.property, rfl⟩)
  let U := LinearMap.range
    (Submodule.inclusion (Submodule.map_mono hST) : S.map f →ₗ[B] T.map f)
  let q := U.mkQ.comp g
  have hg : Function.Surjective g := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hk : q.ker = (S ⊔ f.ker).comap T.subtype := by
    ext x
    change U.mkQ (g x) = 0 ↔ (x : M) ∈ S ⊔ f.ker
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change g x ∈ LinearMap.range (Submodule.inclusion (Submodule.map_mono hST)) ↔ _
    rw [Submodule.range_inclusion]
    change f x ∈ S.map f ↔ (x : M) ∈ S ⊔ f.ker
    exact SetLike.ext_iff.mp (Submodule.comap_map_eq f S) (x : M)
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans
    (q.quotKerEquivOfSurjective (U.mkQ_surjective.comp hg))

/-- IntersectionProductSV: boundaries are exactly the kernel of the homology
projection in a module complex. -/
theorem a3sv_homologyProjection_ker {B : Type u} [CommRing B]
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (i : ℕ) :
    (C.homologyπ i).hom.ker = (C.toCycles (i + 1) i).hom.range := by
  let S := ShortComplex.mk (C.toCycles (i + 1) i) (C.homologyπ i)
    (C.toCycles_comp_homologyπ (i + 1) i)
  exact (S.exact_of_g_is_cokernel
    (C.homologyIsCokernel (i + 1) i (by simp))).moduleCat_range_eq_ker.symm

/-- IntersectionProductSV: cycles of filtration degree at most `p`, modulo
cycles of lower filtration degree and boundaries. -/
def a3sv_filteredHomologyPiece {B : Type u} [CommRing B]
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (i : ℕ)
    (F : ℕ →o Submodule B (C.X i)) (p : ℕ) : ModuleCat.{u} B :=
  let Z := fun q => (F q).comap (C.iCycles i).hom
  ModuleCat.of B ((Z (p + 1)) ⧸
    ((Z p) ⊔ (C.toCycles (i + 1) i).hom.range).comap (Z (p + 1)).subtype)

/-- IntersectionProductSV: the cycle-and-boundary quotient identifies with
the corresponding successive quotient of the induced homology filtration. -/
def a3sv_filteredHomologyPieceIso {B : Type u} [CommRing B]
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (i : ℕ)
    (F : ℕ →o Submodule B (C.X i)) (p : ℕ) :
    a3sv_filteredHomologyPiece C i F p ≅
      ModuleCat.of B ((a3sv_homologyFiltration C i F (p + 1)) ⧸
        LinearMap.range (Submodule.inclusion
          ((a3sv_homologyFiltration C i F).monotone (Nat.le_succ p)))) := by
  unfold a3sv_filteredHomologyPiece
  dsimp only
  rw [← a3sv_homologyProjection_ker]
  exact (a3sv_imageQuotientEquiv (C.homologyπ i).hom
    ((F p).comap (C.iCycles i).hom) ((F (p + 1)).comap (C.iCycles i).hom)
    (Submodule.comap_mono (F.monotone (Nat.le_succ p)))).toModuleIso

/-- IntersectionProductSV: a finite exhaustive filtration computes homology
length from its quotients of filtered cycles by boundaries and lower cycles. -/
theorem a3sv_homology_length_eq_filteredPieces {B : Type u} [CommRing B]
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (i : ℕ)
    (F : ℕ →o Submodule B (C.X i)) (n : ℕ)
    (hzero : F 0 = ⊥) (htop : F n = ⊤) :
    Module.length B (C.homology i) =
      ∑ p ∈ Finset.range n, Module.length B (a3sv_filteredHomologyPiece C i F p) := by
  let H := a3sv_homologyFiltration C i F
  obtain ⟨hH0, hHn⟩ := a3sv_homologyFiltration_endpoints C i F n hzero htop
  have h := a3sv_length_filtration H H.monotone hH0 n
  rw [hHn, Module.length_top] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro p hp
  exact (a3sv_filteredHomologyPieceIso C i F p).toLinearEquiv.length_eq.symm

/-- IntersectionProductSV: the integer homology length is the sum of the
integer lengths of the finite filtered homology pieces. -/
theorem a3sv_int_homology_length_eq_filteredPieces {B : Type u} [CommRing B]
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (i : ℕ)
    (F : ℕ →o Submodule B (C.X i)) (n : ℕ)
    (hzero : F 0 = ⊥) (htop : F n = ⊤)
    (hfinite : ∀ p < n, Module.length B (a3sv_filteredHomologyPiece C i F p) ≠ ⊤) :
    ((Module.length B (C.homology i)).toNat : ℤ) =
      ∑ p ∈ Finset.range n,
        ((Module.length B (a3sv_filteredHomologyPiece C i F p)).toNat : ℤ) := by
  rw [a3sv_homology_length_eq_filteredPieces C i F n hzero htop,
    ENat.toNat_sum (fun p hp => hfinite p (Finset.mem_range.mp hp)), Nat.cast_sum]

/-- IntersectionProductSV: the column filtration of a first-quadrant total
complex, indexed so that filtration degree zero is the zero submodule. -/
def a3sv_totalColumnFiltration {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (i : ℕ) :
    ℕ →o Submodule B ((HomologicalComplex₂.total K (ComplexShape.down ℕ)).X i) where
  toFun p := ⨆ (a : ℕ) (_ : a < p) (b : ℕ) (h : a + b = i),
    LinearMap.range (HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) a b i h).hom
  monotone' := by
    intro p q hpq
    refine iSup_le fun a => iSup_le fun ha => iSup_le fun b => iSup_le fun h => ?_
    exact le_iSup_of_le a (le_iSup_of_le (lt_of_lt_of_le ha hpq)
      (le_iSup_of_le b (le_iSup_of_le h le_rfl)))

/-- IntersectionProductSV: the column filtration of total degree `i` starts
at zero and exhausts the total term by filtration degree `i + 1`. -/
theorem a3sv_totalColumnFiltration_endpoints {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (i : ℕ) :
    a3sv_totalColumnFiltration K i 0 = ⊥ ∧
      a3sv_totalColumnFiltration K i (i + 1) = ⊤ := by
  constructor
  · change (⨆ (a : ℕ) (_ : a < 0) (b : ℕ) (h : a + b = i),
      LinearMap.range (HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) a b i h).hom) = ⊥
    simp only [Nat.not_lt_zero, iSup_of_empty, iSup_bot]
  · let S := a3sv_totalColumnFiltration K i (i + 1)
    have hq : ModuleCat.ofHom S.mkQ = 0 := by
      apply HomologicalComplex₂.total.hom_ext
      intro a b hab
      ext x
      change S.mkQ ((HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) a b i hab).hom x) = 0
      apply (Submodule.Quotient.mk_eq_zero S).mpr
      have ha : a < i + 1 := by change a + b = i at hab; omega
      change _ ∈ ⨆ (a : ℕ) (_ : a < i + 1) (b : ℕ) (h : a + b = i),
        LinearMap.range (HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) a b i h).hom
      exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha
        (Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem hab ⟨x, rfl⟩)))
    apply Submodule.eq_top_iff'.mpr
    intro x
    exact (Submodule.Quotient.mk_eq_zero S).mp
      (congrArg (fun f => f.hom x) hq)

/-- IntersectionProductSV: projection from a total-complex term onto one
specified bicomplex summand. -/
def a3sv_totalColumnProjection {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q i : ℕ) (_h : p + q = i) :
    (HomologicalComplex₂.total K (ComplexShape.down ℕ)).X i ⟶ (K.X p).X q :=
  HomologicalComplex₂.totalDesc (K := K) fun a b _ =>
    if ha : a = p then if hb : b = q then
      (HomologicalComplex₂.XXIsoOfEq (ModuleCat.{u} B) (ComplexShape.down ℕ)
        (ComplexShape.down ℕ) K ha hb).hom else 0 else 0

/-- IntersectionProductSV: projecting the selected total-complex summand is
the identity. -/
theorem a3sv_ιTotal_totalColumnProjection {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q i : ℕ) (h : p + q = i) :
    HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) p q i h ≫
      a3sv_totalColumnProjection K p q i h = 𝟙 _ := by
  simp [a3sv_totalColumnProjection]

/-- IntersectionProductSV: projection onto one column kills every distinct
column summand. -/
theorem a3sv_ιTotal_totalColumnProjection_eq_zero {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (a b p q i : ℕ) (hab : a + b = i) (h : p + q = i) (ha : a ≠ p) :
    HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) a b i hab ≫
      a3sv_totalColumnProjection K p q i h = 0 := by
  simp [a3sv_totalColumnProjection, ha]

/-- IntersectionProductSV: all columns below a selected column lie in the
kernel of its total-complex projection. -/
theorem a3sv_totalColumnFiltration_le_projection_ker {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q i : ℕ) (h : p + q = i) :
    a3sv_totalColumnFiltration K i p ≤
      LinearMap.ker (a3sv_totalColumnProjection K p q i h).hom := by
  change (⨆ (a : ℕ) (_ : a < p) (b : ℕ) (hab : a + b = i),
    LinearMap.range (HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) a b i hab).hom) ≤ _
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun b => iSup_le fun hab => ?_
  rintro _ ⟨x, rfl⟩
  change (a3sv_totalColumnProjection K p q i h).hom
    ((HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) a b i hab).hom x) = 0
  exact ConcreteCategory.congr_hom
    (a3sv_ιTotal_totalColumnProjection_eq_zero K a b p q i hab h (by omega)) x

/-- IntersectionProductSV: adjoining one column to the total filtration adds
exactly the range of that column's summand inclusion. -/
theorem a3sv_totalColumnFiltration_succ {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q i : ℕ) (h : p + q = i) :
    a3sv_totalColumnFiltration K i (p + 1) =
      a3sv_totalColumnFiltration K i p ⊔
        LinearMap.range (HomologicalComplex₂.ιTotal K
          (ComplexShape.down ℕ) p q i h).hom := by
  change (⨆ (a : ℕ) (_ : a < p + 1) (b : ℕ) (hab : a + b = i),
    LinearMap.range (HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) a b i hab).hom) = _
  rw [Nat.iSup_lt_succ]
  congr 1
  apply le_antisymm
  · refine iSup_le fun b => iSup_le fun hab => ?_
    have hb : b = q := by omega
    subst b
    exact le_rfl
  · exact le_iSup_of_le q (le_iSup_of_le h le_rfl)

/-- IntersectionProductSV: projection from a successive column-filtration
term onto its newly adjoined column. -/
def a3sv_totalColumnProjectionRestrict {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q i : ℕ) (h : p + q = i) :
    ModuleCat.of B (a3sv_totalColumnFiltration K i (p + 1)) ⟶ (K.X p).X q :=
  ModuleCat.ofHom ((a3sv_totalColumnProjection K p q i h).hom.comp
    (a3sv_totalColumnFiltration K i (p + 1)).subtype)

/-- IntersectionProductSV: the projection from a successive filtration term
onto its new column is surjective. -/
theorem a3sv_totalColumnProjectionRestrict_surjective {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q i : ℕ) (h : p + q = i) :
    Function.Surjective (a3sv_totalColumnProjectionRestrict K p q i h) := by
  intro x
  let y := (HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) p q i h).hom x
  have hy : y ∈ a3sv_totalColumnFiltration K i (p + 1) := by
    change y ∈ ⨆ (a : ℕ) (_ : a < p + 1) (b : ℕ) (hab : a + b = i),
      LinearMap.range (HomologicalComplex₂.ιTotal K
        (ComplexShape.down ℕ) a b i hab).hom
    exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem (by omega)
      (Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem h ⟨x, rfl⟩)))
  refine ⟨⟨y, hy⟩, ?_⟩
  exact ConcreteCategory.congr_hom
    (a3sv_ιTotal_totalColumnProjection K p q i h) x

/-- IntersectionProductSV: the kernel of the projection from a successive
filtration term is exactly the preceding filtration term. -/
theorem a3sv_totalColumnProjectionRestrict_ker {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q i : ℕ) (h : p + q = i) :
    LinearMap.ker (a3sv_totalColumnProjectionRestrict K p q i h).hom =
      (a3sv_totalColumnFiltration K i p).comap
        (a3sv_totalColumnFiltration K i (p + 1)).subtype := by
  ext x
  constructor
  · intro hx
    rw [LinearMap.mem_ker] at hx
    have hxmem : x.val ∈ a3sv_totalColumnFiltration K i p ⊔
        LinearMap.range (HomologicalComplex₂.ιTotal K
          (ComplexShape.down ℕ) p q i h).hom := by
      rw [← a3sv_totalColumnFiltration_succ K p q i h]
      exact x.property
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hxmem
    obtain ⟨w, rfl⟩ := hz
    have hpy : (a3sv_totalColumnProjection K p q i h).hom y = 0 :=
      a3sv_totalColumnFiltration_le_projection_ker K p q i h hy
    have hpw : (a3sv_totalColumnProjection K p q i h).hom
        ((HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) p q i h).hom w) = w :=
      ConcreteCategory.congr_hom
        (a3sv_ιTotal_totalColumnProjection K p q i h) w
    have hw : w = 0 := by
      have he := congrArg (a3sv_totalColumnProjection K p q i h).hom hyz
      change _ = _ at he
      rw [map_add, hpy, hpw, zero_add] at he
      exact he.trans hx
    rw [hw, map_zero, add_zero] at hyz
    change x.val ∈ a3sv_totalColumnFiltration K i p
    rw [← hyz]
    exact hy
  · intro hx
    rw [LinearMap.mem_ker]
    exact a3sv_totalColumnFiltration_le_projection_ker K p q i h hx

/-- IntersectionProductSV: the quotient of two consecutive column-filtration
terms is the newly adjoined bicomplex summand. -/
def a3sv_totalColumnFiltrationQuotientEquiv {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q i : ℕ) (h : p + q = i) :
    (a3sv_totalColumnFiltration K i (p + 1) ⧸
      (a3sv_totalColumnFiltration K i p).comap
        (a3sv_totalColumnFiltration K i (p + 1)).subtype) ≃ₗ[B]
      (K.X p).X q := by
  let f := (a3sv_totalColumnProjectionRestrict K p q i h).hom
  exact (Submodule.quotEquivOfEq _ _
      (a3sv_totalColumnProjectionRestrict_ker K p q i h).symm).trans
    (f.quotKerEquivOfSurjective
      (a3sv_totalColumnProjectionRestrict_surjective K p q i h))

/-- IntersectionProductSV: the successive-filtration quotient equivalence is
induced by the column projection. -/
theorem a3sv_totalColumnFiltrationQuotientEquiv_mk {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q i : ℕ) (h : p + q = i)
    (x : a3sv_totalColumnFiltration K i (p + 1)) :
    a3sv_totalColumnFiltrationQuotientEquiv K p q i h
        (Submodule.Quotient.mk x) =
      a3sv_totalColumnProjectionRestrict K p q i h x := by
  simp [a3sv_totalColumnFiltrationQuotientEquiv]

/-- IntersectionProductSV: every summand in a column below the filtration bound
maps into the corresponding filtered total term. -/
theorem a3sv_totalColumnFiltration_ιTotalOrZero_mem {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (i p a b : ℕ) (ha : a < p) (x : (K.X a).X b) :
    (HomologicalComplex₂.ιTotalOrZero K (ComplexShape.down ℕ) a b i).hom x ∈
      a3sv_totalColumnFiltration K i p := by
  classical
  by_cases hab : a + b = i
  · rw [HomologicalComplex₂.ιTotalOrZero_eq K (ComplexShape.down ℕ) a b i hab]
    change _ ∈ ⨆ (a : ℕ) (_ : a < p) (b : ℕ) (h : a + b = i),
      LinearMap.range (HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) a b i h).hom
    exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha
      (Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem hab ⟨x, rfl⟩)))
  · rw [HomologicalComplex₂.ιTotalOrZero_eq_zero K (ComplexShape.down ℕ) a b i hab]
    exact (a3sv_totalColumnFiltration K i p).zero_mem

/-- IntersectionProductSV: the total differential preserves the column
filtration of a first-quadrant bicomplex. -/
theorem a3sv_totalColumnFiltration_d {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (i j p : ℕ) :
    a3sv_totalColumnFiltration K i p ≤
      (a3sv_totalColumnFiltration K j p).comap
        ((HomologicalComplex₂.total K (ComplexShape.down ℕ)).d i j).hom := by
  change (⨆ (a : ℕ) (_ : a < p) (b : ℕ) (h : a + b = i),
    LinearMap.range (HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) a b i h).hom) ≤ _
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun b => iSup_le fun hab => ?_
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  change (((HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) a b i hab) ≫
    (HomologicalComplex₂.total K (ComplexShape.down ℕ)).d i j).hom x) ∈ a3sv_totalColumnFiltration K j p
  have he : HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) a b i hab ≫
      (HomologicalComplex₂.total K (ComplexShape.down ℕ)).d i j =
      HomologicalComplex₂.d₁ K (ComplexShape.down ℕ) a b j +
      HomologicalComplex₂.d₂ K (ComplexShape.down ℕ) a b j := by
    change _ ≫ (_ + _) = _
    rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  rw [he]
  apply Submodule.add_mem
  · have ha' : (ComplexShape.down ℕ).next a < p := by
      cases a with
      | zero => simpa only [ChainComplex.next_nat_zero] using ha
      | succ a => simp only [ChainComplex.next_nat_succ]; omega
    change (ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (a, b) : ℤ) •
      (HomologicalComplex₂.ιTotalOrZero K (ComplexShape.down ℕ)
        ((ComplexShape.down ℕ).next a) b j).hom
          (((K.d a ((ComplexShape.down ℕ).next a)).f b).hom x) ∈ a3sv_totalColumnFiltration K j p
    exact (a3sv_totalColumnFiltration K j p).toAddSubgroup.zsmul_mem
      (a3sv_totalColumnFiltration_ιTotalOrZero_mem K j p _ b ha' _) _
  · change (ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (a, b) : ℤ) •
      (HomologicalComplex₂.ιTotalOrZero K (ComplexShape.down ℕ)
        a ((ComplexShape.down ℕ).next b) j).hom
          (((K.X a).d b ((ComplexShape.down ℕ).next b)).hom x) ∈ a3sv_totalColumnFiltration K j p
    exact (a3sv_totalColumnFiltration K j p).toAddSubgroup.zsmul_mem
      (a3sv_totalColumnFiltration_ιTotalOrZero_mem K j p a _ ha _) _

/-- IntersectionProductSV: submodules preserved by the differential form a
module subcomplex. -/
def a3sv_submoduleComplex {B : Type u} [CommRing B]
    (C : ChainComplex (ModuleCat.{u} B) ℕ) (F : ∀ i, Submodule B (C.X i))
    (hd : ∀ i j, F i ≤ (F j).comap (C.d i j).hom) :
    ChainComplex (ModuleCat.{u} B) ℕ where
  X i := ModuleCat.of B (F i)
  d i j := ModuleCat.ofHom (((C.d i j).hom.comp (F i).subtype).codRestrict
    (F j) (fun x => hd i j x.property))
  shape i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (C.d i j).hom x = 0
    rw [C.shape i j h]
    rfl
  d_comp_d' i j k hij hjk := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f => f.hom x.val) (C.d_comp_d i j k)

/-- IntersectionProductSV: the columns below a fixed filtration bound form
a subcomplex of the total complex. -/
def a3sv_totalColumnComplex {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p : ℕ) :
    ChainComplex (ModuleCat.{u} B) ℕ where
  X i := ModuleCat.of B (a3sv_totalColumnFiltration K i p)
  d i j := ModuleCat.ofHom
    ((((HomologicalComplex₂.total K (ComplexShape.down ℕ)).d i j).hom.comp
      (a3sv_totalColumnFiltration K i p).subtype).codRestrict
      (a3sv_totalColumnFiltration K j p)
      (fun x => a3sv_totalColumnFiltration_d K i j p x.property))
  shape i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((HomologicalComplex₂.total K (ComplexShape.down ℕ)).d i j).hom x = 0
    rw [(HomologicalComplex₂.total K (ComplexShape.down ℕ)).shape i j h]
    rfl
  d_comp_d' i j k hij hjk := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f => f.hom x.val)
      ((HomologicalComplex₂.total K (ComplexShape.down ℕ)).d_comp_d i j k)

/-- IntersectionProductSV: inclusion of a column subcomplex into the total
complex. -/
def a3sv_totalColumnInclusion {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p : ℕ) :
    a3sv_totalColumnComplex K p ⟶ HomologicalComplex₂.total K (ComplexShape.down ℕ) where
  f i := ModuleCat.ofHom (a3sv_totalColumnFiltration K i p).subtype
  comm' i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- IntersectionProductSV: cycles from a column subcomplex are precisely
total cycles whose representatives lie in that column filtration level. -/
theorem a3sv_totalColumn_cyclesMap_range {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p i : ℕ) :
    (HomologicalComplex.cyclesMap (a3sv_totalColumnInclusion K p) i).hom.range =
      (a3sv_totalColumnFiltration K i p).comap
        ((HomologicalComplex₂.total K (ComplexShape.down ℕ)).iCycles i).hom := by
  let T := HomologicalComplex₂.total K (ComplexShape.down ℕ)
  let D := a3sv_totalColumnComplex K p
  let ι := a3sv_totalColumnInclusion K p
  let F := a3sv_totalColumnFiltration K i p
  let Z := F.comap (T.iCycles i).hom
  have hnat (x : D.cycles i) :
      (T.iCycles i).hom ((HomologicalComplex.cyclesMap ι i).hom x) =
        ((D.iCycles i).hom x).val :=
    congrArg (fun f => f.hom x) (HomologicalComplex.cyclesMap_i ι i)
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    change (T.iCycles i).hom ((HomologicalComplex.cyclesMap ι i).hom x) ∈ F
    rw [hnat]
    exact ((D.iCycles i).hom x).property
  · intro y hy
    let g : ModuleCat.of B Z ⟶ D.X i := ModuleCat.ofHom
      (((T.iCycles i).hom.comp Z.subtype).codRestrict F (fun x => x.property))
    have hg : g ≫ D.d i ((ComplexShape.down ℕ).next i) = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun f => f.hom x.val)
        (T.iCycles_d i ((ComplexShape.down ℕ).next i))
    let l := D.liftCycles g ((ComplexShape.down ℕ).next i) rfl hg
    refine ⟨l.hom ⟨y, hy⟩, ?_⟩
    apply (ModuleCat.mono_iff_injective (T.iCycles i)).mp inferInstance
    rw [hnat]
    exact congrArg Subtype.val (congrArg (fun f => f.hom ⟨y, hy⟩)
      (D.liftCycles_i g ((ComplexShape.down ℕ).next i) rfl hg))


end HodgeLean.Adapters
