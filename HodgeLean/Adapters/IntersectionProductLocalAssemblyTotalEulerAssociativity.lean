module

public import HodgeLean.Adapters.IntersectionProductLocalAssemblyTensorEuler

@[expose] public section

/-! # Local intersection assembly: TotalEulerAssociativity

Declarations extracted in their original order from `IntersectionProductLocalAssembly`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeLean.Adapters

universe u v w x

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: finite-length iterated homology supported in a
rectangle computes the Euler characteristic of total homology. -/
theorem a3sv_totalEuler_eq_iteratedHomology {B : Type} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{0} B) ℕ) ℕ) (m n : ℕ)
    (hfinite : ∀ p q, Module.length B
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} B) (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homology p) ≠ ⊤)
    (hbounded : ∀ p q, m < p ∨ n < q → IsZero
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} B) (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homology p)) :
    a3i_complexEuler (m + n) (HomologicalComplex₂.total K (ComplexShape.down ℕ)) =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (p + q) * ((Module.length B
          ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} B) (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homology p)).toNat : ℤ) := by
  classical
  let E := a3sv_totalColumnSpectralSequence K
  let s := a3sv_columnRectangle m n
  let sign : ℤ × ℤ → ℤ := fun i => Int.negOnePow (i.1 + i.2)
  have hf : ∀ i ∈ s, Module.length B ((E.page 2).X i) ≠ ⊤ := by
    intro i hi
    dsimp only [s, a3sv_columnRectangle] at hi
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_map.mp hi
    change Module.length B ((E.page 2).X ((p : ℤ), (q : ℤ))) ≠ ⊤
    rw [(a3sv_totalColumnSecondPageIso K p q).toLinearEquiv.length_eq]
    exact hfinite p q
  have hb : ∀ i ∉ s, IsZero ((E.page 2).X i) := by
    rintro ⟨p, q⟩ hi
    by_cases hp : p < 0
    · exact a3sv_totalColumnSecondPage_isZero_of_negative K p q (Or.inl hp)
    by_cases hq : q < 0
    · exact a3sv_totalColumnSecondPage_isZero_of_negative K p q (Or.inr hq)
    lift p to ℕ using (le_of_not_gt hp)
    lift q to ℕ using (le_of_not_gt hq)
    apply IsZero.of_iso _ (a3sv_totalColumnSecondPageIso K p q)
    apply hbounded p q
    by_contra h
    exact hi ((a3sv_mem_columnRectangle m n p q).mpr (by omega))
  let k : ℕ := m + n + 2
  let r : ℤ := 2 + k
  have hr : 1 ≤ r := by dsimp [r, k]; omega
  have hdata := a3sv_spectralSequence_finite_after E 2 (by omega) s hf hb k
  have hfr (i : ℤ × ℤ) : Module.length B ((E.page r hr).X i) ≠ ⊤ := by
    by_cases hi : i ∈ s
    · exact hdata.1 i hi
    · rw [Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp (hdata.2 i hi))]
      simp
  let F : ℕ → ℕ → ℤ := fun p q =>
    (-1 : ℤ) ^ (p + q) * ((Module.length B ((E.page r hr).X ((p : ℤ), (q : ℤ)))).toNat : ℤ)
  have hF : ∀ p q, m < p ∨ n < q → F p q = 0 := by
    intro p q hpq
    have hi : ((p : ℤ), (q : ℤ)) ∉ s := by
      intro hi
      have h := (a3sv_mem_columnRectangle m n p q).mp hi
      omega
    dsimp only [F]
    rw [Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp (hdata.2 _ hi))]
    simp
  have he : (∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (n + 1), F p q) =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (p + q) * ((Module.length B ((E.page 2).X ((p : ℤ), (q : ℤ)))).toNat : ℤ) := by
    have h := a3sv_spectralSequence_euler_from E 2 (by omega) s sign
      (fun t ht i j hij => a3sv_columnPage_sign t i j hij) hf hb k
    simpa only [s, a3sv_columnRectangle_sum, sign, F, ← Nat.cast_add,
      Int.coe_negOnePow_natCast] using h
  calc
    _ = ∑ i ∈ Finset.range (m + n + 1), ∑ p ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ i * ((Module.length B ((E.page r hr).X ((p : ℤ), (i : ℤ) - p))).toNat : ℤ) :=
      a3sv_totalEuler_eq_stablePage_degreewise K (m + n) r hr
        (by dsimp [r, k]; omega) (fun i hi p hp => hfr _)
    _ = ∑ i ∈ Finset.range (m + n + 1), ∑ p ∈ Finset.range (i + 1), F p (i - p) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro p hp
      have hpi : p ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
      have hc : ((i - p : ℕ) : ℤ) = (i : ℤ) - p := by omega
      simp only [F, Nat.add_sub_of_le hpi]
      rw [hc]
    _ = ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (n + 1), F p q :=
      a3sv_triangle_sum_eq_rectangle F m n hF
    _ = _ := by
      rw [he]
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      rw [(a3sv_totalColumnSecondPageIso K p q).toLinearEquiv.length_eq]

/-- IntersectionProductSV: the opposite iterated homology of the resolution
tensor bicomplex has finite length under proper homology support. -/
theorem a3sv_tensorBicomplexHorizontalIteratedHomology_length_ne_top
    {B : Type} [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (N : ModuleCat.{0} B) [Module.Finite B N] (Q : ProjectiveResolution N)
    (C : ChainComplex (ModuleCat.{0} B) ℕ)
    (hproj : ∀ i, Projective (C.X i)) (hfinite : ∀ i, Module.Finite B (C.X i))
    (hproper : ∀ i, ∀ P ∈ Module.support B (C.homology i),
      Module.annihilator B N ≤ P.asIdeal → P = IsLocalRing.closedPoint B)
    (i j : ℕ) :
    Module.length B
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} B)
        (ComplexShape.down ℕ) i).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (a3sv_tensorBicomplex Q.complex C).flip).homology j) ≠ ⊤ := by
  cases i with
  | zero =>
    rw [(HomologicalComplex.homologyMapIso
      (a3sv_tensorBicomplexHorizontalHomologyZeroIso N Q C hproj) j).toLinearEquiv.length_eq]
    exact a3sv_tensor_homology_length_ne_top C N hproj hfinite hproper j
  | succ i =>
    have hz :=
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} B)
        (ComplexShape.down ℕ) (i + 1)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (a3sv_tensorBicomplex Q.complex C).flip).sc j).isZero_homology_of_isZero_X₂
        (a3sv_tensorBicomplexHorizontalHomology_isZero N Q C hproj i j)
    have hlen : Module.length B
        ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} B)
          (ComplexShape.down ℕ) (i + 1)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
            (a3sv_tensorBicomplex Q.complex C).flip).homology j) = 0 :=
      Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp hz)
    rw [hlen]
    simp

/-- IntersectionProductSV: the opposite iterated homology is concentrated in
row zero and in the degrees where the original complex can be nonzero. -/
theorem a3sv_tensorBicomplexHorizontalIteratedHomology_isZero
    {B : Type u} [CommRing B] (N : ModuleCat.{u} B) (Q : ProjectiveResolution N)
    (C : ChainComplex (ModuleCat.{u} B) ℕ)
    (hproj : ∀ i, Projective (C.X i)) (n : ℕ)
    (hbounded : ∀ i, n < i → IsZero (C.X i))
    (i j : ℕ) (hij : 0 < i ∨ n < j) :
    IsZero
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{u} B)
        (ComplexShape.down ℕ) i).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (a3sv_tensorBicomplex Q.complex C).flip).homology j) := by
  cases i with
  | zero =>
    apply IsZero.of_iso _ (HomologicalComplex.homologyMapIso
      (a3sv_tensorBicomplexHorizontalHomologyZeroIso N Q C hproj) j)
    apply ((a3c_tensC N C).sc j).isZero_homology_of_isZero_X₂
    exact (MonoidalCategory.tensorLeft N).map_isZero (hbounded j (by omega))
  | succ i =>
    exact
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{u} B)
        (ComplexShape.down ℕ) (i + 1)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (a3sv_tensorBicomplex Q.complex C).flip).sc j).isZero_homology_of_isZero_X₂
        (a3sv_tensorBicomplexHorizontalHomology_isZero N Q C hproj i j)

/-- IntersectionProductSV: the Koszul sign gives symmetry of natural-degree
total complexes. -/
def a3sv_downNatTotalSymmetry : TotalComplexShapeSymmetry
    (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) where
  symm p q := Nat.add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p * q)
  σ_ε₁ := by
    intro p p' h q
    change p' + 1 = p at h
    subst p
    dsimp
    rw [mul_one, add_mul, one_mul, pow_add, mul_comm]
  σ_ε₂ := by
    intro p q q' h
    change q' + 1 = q at h
    subst q
    dsimp
    rw [one_mul, mul_add, mul_one, pow_add, mul_assoc,
      Int.units_mul_self, mul_one]

/-- IntersectionProductLoc2 S4b: the tensor Euler characteristic is the alternating
homology pairing for a bounded complex of finite projective modules. -/
theorem a3i_tensor_euler_homology {B : Type} [CommRing B] [IsRegularLocalRing B]
    (C : ChainComplex (ModuleCat.{0} B) ℕ) (N : ModuleCat.{0} B) [Module.Finite B N]
    (n m : ℕ) (hm : ringKrullDim B ≤ m)
    (hproj : ∀ i, Projective (C.X i)) (hfinite : ∀ i, Module.Finite B (C.X i))
    (hbounded : ∀ i, n < i → IsZero (C.X i))
    (hproper : ∀ i, ∀ P ∈ Module.support B (C.homology i),
      Module.annihilator B N ≤ P.asIdeal → P = IsLocalRing.closedPoint B) :
    a3i_complexEuler (n + m) (a3c_tensC N C) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * a3s_chi m (C.homology i) N := by
  classical
  letI := a3sv_downNatTotalSymmetry
  let Q := ProjectiveResolution.of N
  let K := a3sv_tensorBicomplex Q.complex C
  have hv := a3sv_totalEuler_eq_iteratedHomology K m n
    (fun p q => a3sv_tensorBicomplexIteratedHomology_length_ne_top
      N Q C hfinite hproper q p)
    (fun p q h => a3sv_tensorBicomplexIteratedHomology_isZero
      N Q C n m hm hbounded q p h.symm)
  have hh := a3sv_totalEuler_eq_iteratedHomology K.flip n m
    (fun p q => a3sv_tensorBicomplexHorizontalIteratedHomology_length_ne_top
      N Q C hproj hfinite hproper q p)
    (fun p q h => a3sv_tensorBicomplexHorizontalIteratedHomology_isZero
      N Q C hproj n hbounded q p (by omega))
  have hflip : a3i_complexEuler (n + m) (K.flip.total (ComplexShape.down ℕ)) =
      a3i_complexEuler (m + n) (K.total (ComplexShape.down ℕ)) := by
    rw [Nat.add_comm n m]
    unfold a3i_complexEuler
    apply Finset.sum_congr rfl
    intro i hi
    rw [(HomologicalComplex.homologyMapIso
      (K.totalFlipIso (ComplexShape.down ℕ)) i).toLinearEquiv.length_eq]
  rw [Finset.sum_comm] at hh
  simp only [Nat.add_comm] at hh
  rw [a3sv_tensorBicomplexHorizontalIteratedHomology_euler N Q C hproj m n] at hh
  rw [a3sv_complexEuler_eq_of_le (a3c_tensC N C) n (n + m) (by omega)
    (fun i hi => (MonoidalCategory.tensorLeft N).map_isZero (hbounded i hi))]
  rw [← hh, hflip, hv, Finset.sum_comm]
  simp only [Nat.add_comm]
  exact a3sv_tensorBicomplexIteratedHomology_euler N Q C n m

/-- IntersectionProductLoc2 S4: the tensor Euler characteristic depends on the
localized homology cycle; primes below the selected dimension contribute zero by S3. -/
theorem a3i_topCycle (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    (T : X.left) (C : ChainComplex (ModuleCat.{0} (X.left.presheaf.stalk T)) ℕ)
    (N : ModuleCat.{0} (X.left.presheaf.stalk T)) [Module.Finite (X.left.presheaf.stalk T) N]
    (n m : ℕ) (hm : ringKrullDim (X.left.presheaf.stalk T) ≤ m)
    (hproj : ∀ i, Projective (C.X i))
    (hfinite : ∀ i, Module.Finite (X.left.presheaf.stalk T) (C.X i))
    (hhom : ∀ i, Module.Finite (X.left.presheaf.stalk T) (C.homology i))
    (hbounded : ∀ i, n < i → IsZero (C.X i))
    (Z : Set (PrimeSpectrum (X.left.presheaf.stalk T)))
    (F : Finset (PrimeSpectrum (X.left.presheaf.stalk T)))
    (hZ : ∀ P ∈ Z, ∀ Q, P ≤ Q → Q ∈ Z)
    (hsupport : ∀ i, Module.support (X.left.presheaf.stalk T) (C.homology i) ⊆ Z)
    (hfin : ∀ P ∈ Z, Module.annihilator (X.left.presheaf.stalk T) N ≤ P.asIdeal →
      P = IsLocalRing.closedPoint (X.left.presheaf.stalk T))
    (hmin : ∀ P ∈ Z, ∀ D ∈ F, P ≤ D → P = D)
    (hdim : ∀ P ∈ Z, P ∉ F → ∀ Q ∈ Module.support (X.left.presheaf.stalk T) N,
      ringKrullDim (X.left.presheaf.stalk T ⧸ P.asIdeal) +
        ringKrullDim (X.left.presheaf.stalk T ⧸ Q.asIdeal) <
          ringKrullDim (X.left.presheaf.stalk T)) :
    a3i_complexEuler (n + m) (a3c_tensC N C) =
      ∑ P ∈ F, a3i_complexCycleCoeff n C P *
        a3s_chi m (ModuleCat.of _ (X.left.presheaf.stalk T ⧸ P.asIdeal)) N := by
  have := a3c_isRegularLocalRing_stalk X T
  rw [a3i_tensor_euler_homology C N n m hm hproj hfinite hbounded
    (fun i P hP => hfin P (hsupport i hP))]
  apply a3i_homology_topCycle m n
    (lt_of_le_of_lt hm (by exact_mod_cast Nat.lt_succ_self m)) N Z F hfin hmin
    ?_ C hhom hsupport
  intro P hP hPF
  apply a3i_local_vanishing X T (X.left.presheaf.stalk T ⧸ P.asIdeal) N
    ?_ ?_ m hm
  · intro Q hQ R hR D hQD hRD
    have hPQ : P ≤ Q := by
      change P.asIdeal ≤ Q.asIdeal
      simpa only [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient] using hQ
    exact hfin D (hZ P hP D (hPQ.trans hQD))
      ((Module.annihilator_le_of_mem_support hR).trans hRD)
  · intro Q hQ R hR
    have hPQ : P ≤ Q := by
      change P.asIdeal ≤ Q.asIdeal
      simpa only [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient] using hQ
    have hQF : Q ∉ F := fun h => hPF ((hmin P hP Q h hPQ).symm ▸ h)
    exact hdim Q (hZ P hP Q hPQ) hQF R hR

/-- IntersectionProductSV: proper intersection with every component of the
second pair bounds the codimension of every common specialization. -/
theorem a3sv_triple_coheight_le (X : Scheme) [IsLocallyNoetherian X]
    (u v w z : X) (hvw : a3i_MeetProperly X v w)
    (ht : ∀ t ∈ a3y_comps v w, a3i_MeetProperly X u t)
    (hu : u ⤳ z) (hv : v ⤳ z) (hw : w ⤳ z) :
    Order.coheight u + Order.coheight v + Order.coheight w ≤ Order.coheight z := by
  obtain ⟨t, htmem, htz⟩ := a3y_exists_comp v w hv hw
  obtain ⟨q, hqmem, hqz⟩ := a3y_exists_comp u t hu htz
  have hq := a3y_coheight_comps u t (ht t htmem) hqmem
  have htc := a3y_coheight_comps v w hvw htmem
  have hle := Order.coheight_anti (Scheme.le_iff_specializes.mpr hqz)
  rw [hq, htc, ← add_assoc] at hle
  exact hle

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: exchanging the two resolution directions while
keeping the middle tensor factor fixed. -/
def a3sv_tensorBicomplexExchangeIso {B : Type u} [CommRing B]
    (P Q : ChainComplex (ModuleCat.{u} B) ℕ) (N : ModuleCat.{u} B) :
    a3sv_tensorBicomplex P (a3c_tensC N Q) ≅
      (a3sv_tensorBicomplex Q (a3c_tensC N P)).flip := by
  refine HomologicalComplex.Hom.isoOfComponents (fun p =>
    HomologicalComplex.Hom.isoOfComponents (fun q =>
      (TensorProduct.assoc B (P.X p) N (Q.X q)).symm.toModuleIso ≪≫
        (TensorProduct.comm B ((P.X p) ⊗[B] N) (Q.X q)).toModuleIso ≪≫
        (TensorProduct.congr (LinearEquiv.refl B (Q.X q))
          (TensorProduct.comm B (P.X p) N)).toModuleIso) ?_) ?_
  · intro q r hqr
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold'
    intro p n q
    rfl
  · intro p r hpr
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold'
    intro p n t
    rfl
/-- IntersectionProductSV: the second page for two resolutions and a middle
module is an iterated Tor module. -/
def a3sv_tripleIteratedHomologyIso {B : Type u} [CommRing B]
    (L M N : ModuleCat.{u} B) (P : ProjectiveResolution L) (Q : ProjectiveResolution M)
    (i j : ℕ) :
    ((((HomologicalComplex.homologyFunctor (ModuleCat.{u} B)
      (ComplexShape.down ℕ) i).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (a3sv_tensorBicomplex P.complex (a3c_tensC N Q.complex))).homology j) ≅
      ((Tor (ModuleCat.{u} B) j).obj (((Tor (ModuleCat.{u} B) i).obj N).obj M)).obj L :=
  a3sv_tensorBicomplexIteratedHomologyIso L P (a3c_tensC N Q.complex) i j ≪≫
    (((Tor (ModuleCat.{u} B) j).mapIso (a3c_torIso N M Q i).symm).app L)

/-- IntersectionProductSV: the total Euler characteristic of two resolutions
around a middle module is the iterated Tor Euler pairing. -/
theorem a3sv_tripleTotalEuler {B : Type} [CommRing B] [IsRegularLocalRing B]
    (L M N : ModuleCat.{0} B) [Module.Finite B L] [Module.Finite B M]
    (P : ProjectiveResolution L) (Q : ProjectiveResolution M) (m : ℕ)
    (hm : ringKrullDim B ≤ m)
    (hfinite : ∀ i j, Module.length B
      (((Tor (ModuleCat.{0} B) j).obj (((Tor (ModuleCat.{0} B) i).obj N).obj M)).obj L) ≠ ⊤) :
    a3i_complexEuler (m + m)
      ((a3sv_tensorBicomplex P.complex (a3c_tensC N Q.complex)).total (ComplexShape.down ℕ)) =
      ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
        a3s_chi m (((Tor (ModuleCat.{0} B) i).obj N).obj M) L := by
  let C := a3c_tensC N Q.complex
  let K := a3sv_tensorBicomplex P.complex C
  have hf (p q : ℕ) : Module.length B
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} B)
        (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homology p) ≠ ⊤ := by
    rw [(a3sv_tripleIteratedHomologyIso L M N P Q q p).toLinearEquiv.length_eq]
    exact hfinite q p
  have hb (p q : ℕ) (h : m < p ∨ m < q) : IsZero
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} B)
        (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homology p) := by
    apply IsZero.of_iso _ (a3sv_tripleIteratedHomologyIso L M N P Q q p)
    rcases h with hp | hq
    · exact a3e_isZero_tor_regular _ L p (lt_of_le_of_lt hm (by exact_mod_cast hp))
    · letI : Subsingleton (((Tor (ModuleCat.{0} B) q).obj N).obj M) :=
        ModuleCat.isZero_iff_subsingleton.mp
          (a3e_isZero_tor_regular N M q (lt_of_le_of_lt hm (by exact_mod_cast hq)))
      exact a3c_isZero_tor_of_subsingleton _ L p
  rw [a3sv_totalEuler_eq_iteratedHomology K m m hf hb, Finset.sum_comm]
  have he := a3sv_tensorBicomplexIteratedHomology_euler L P C m m
  simp only [Nat.add_comm] at he ⊢
  rw [he]
  apply Finset.sum_congr rfl
  intro i hi
  rw [a3s_chi_congr (a3c_torIso N M Q i).symm L m]

/-- IntersectionProductSV: exchanging the outer modules preserves the
iterated Tor Euler pairing when both second pages have finite lengths. -/
theorem a3sv_iteratedTor_euler_exchange {B : Type} [CommRing B] [IsRegularLocalRing B]
    (L M N : ModuleCat.{0} B) [Module.Finite B L] [Module.Finite B M]
    (m : ℕ) (hm : ringKrullDim B ≤ m)
    (hleft : ∀ i j, Module.length B
      (((Tor (ModuleCat.{0} B) j).obj (((Tor (ModuleCat.{0} B) i).obj N).obj M)).obj L) ≠ ⊤)
    (hright : ∀ i j, Module.length B
      (((Tor (ModuleCat.{0} B) j).obj (((Tor (ModuleCat.{0} B) i).obj N).obj L)).obj M) ≠ ⊤) :
    (∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
      a3s_chi m (((Tor (ModuleCat.{0} B) i).obj N).obj M) L) =
    ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
      a3s_chi m (((Tor (ModuleCat.{0} B) i).obj N).obj L) M := by
  letI := a3sv_downNatTotalSymmetry
  let P := ProjectiveResolution.of L
  let Q := ProjectiveResolution.of M
  let K := a3sv_tensorBicomplex P.complex (a3c_tensC N Q.complex)
  let K' := a3sv_tensorBicomplex Q.complex (a3c_tensC N P.complex)
  let e : K.total (ComplexShape.down ℕ) ≅ K'.total (ComplexShape.down ℕ) :=
    HomologicalComplex₂.total.mapIso (a3sv_tensorBicomplexExchangeIso P.complex Q.complex N)
      (ComplexShape.down ℕ) ≪≫ K'.totalFlipIso (ComplexShape.down ℕ)
  have he : a3i_complexEuler (m + m) (K.total (ComplexShape.down ℕ)) =
      a3i_complexEuler (m + m) (K'.total (ComplexShape.down ℕ)) := by
    unfold a3i_complexEuler
    apply Finset.sum_congr rfl
    intro i hi
    rw [(HomologicalComplex.homologyMapIso e i).toLinearEquiv.length_eq]
  rw [a3sv_tripleTotalEuler L M N P Q m hm hleft,
    a3sv_tripleTotalEuler M L N Q P m hm hright] at he
  exact he

/-- IntersectionProductSV: common support at the maximal ideal gives finite
length to the second page of the triple tensor calculation. -/
theorem a3sv_iteratedTor_length_ne_top {B : Type u} [CommRing B]
    [IsNoetherianRing B] [IsLocalRing B]
    (L M N : ModuleCat.{u} B) [Module.Finite B L] [Module.Finite B M] [Module.Finite B N]
    (hproper : ∀ P : PrimeSpectrum B, Module.annihilator B L ≤ P.asIdeal →
      Module.annihilator B M ≤ P.asIdeal → Module.annihilator B N ≤ P.asIdeal →
      P = IsLocalRing.closedPoint B) (i j : ℕ) :
    Module.length B
      (((Tor (ModuleCat.{u} B) j).obj (((Tor (ModuleCat.{u} B) i).obj N).obj M)).obj L) ≠ ⊤ := by
  have := a3e_tor_finite i N M
  apply a3s_length_tor_ne_top _ L j
  intro P hP hL
  have hs := (Module.mem_support_iff_of_finite).mpr hP
  obtain ⟨hN, hM⟩ := a3s_annihilator_le_of_mem_support_tor N M i P hs
  exact hproper P hL hM hN

/-- IntersectionProductSV: proper common support suffices for the exchange
identity of the iterated Tor Euler pairings. -/
theorem a3sv_iteratedTor_euler_exchange_supported {B : Type} [CommRing B]
    [IsRegularLocalRing B] (L M N : ModuleCat.{0} B)
    [Module.Finite B L] [Module.Finite B M] [Module.Finite B N]
    (m : ℕ) (hm : ringKrullDim B ≤ m)
    (hproper : ∀ P : PrimeSpectrum B, Module.annihilator B L ≤ P.asIdeal →
      Module.annihilator B M ≤ P.asIdeal → Module.annihilator B N ≤ P.asIdeal →
      P = IsLocalRing.closedPoint B) :
    (∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
      a3s_chi m (((Tor (ModuleCat.{0} B) i).obj N).obj M) L) =
    ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
      a3s_chi m (((Tor (ModuleCat.{0} B) i).obj N).obj L) M :=
  a3sv_iteratedTor_euler_exchange L M N m hm
    (a3sv_iteratedTor_length_ne_top L M N hproper)
    (a3sv_iteratedTor_length_ne_top M L N (fun P hM hL hN => hproper P hL hM hN))

/-- IntersectionProductSV: a stalk prime contains the ideal of a generization
exactly when its image specializes from that generization. -/
theorem a3sv_stalkIdeal_le_prime_iff (X : Scheme) (T u : X) (hu : u ⤳ T)
    (P : PrimeSpectrum (X.presheaf.stalk T)) :
    a3i_stalkIdeal X T u ≤ P.asIdeal ↔ u ⤳ X.fromSpecStalk T P := by
  change a3y_pt T u hu ≤ P ↔ u ⤳ X.fromSpecStalk T P
  simpa only [a3y_pt_fromSpecStalk] using
    (a3y_pt_le_iff T u (X.fromSpecStalk T P) hu (a3y_specializes_fromSpecStalk T P))

/-- IntersectionProductSV: a triple intersection of the expected codimension
has only maximal common support in its stalk. -/
theorem a3sv_triple_stalk_support (X : Scheme) [IsLocallyNoetherian X]
    (u v w T : X) (hvw : a3i_MeetProperly X v w)
    (ht : ∀ t ∈ a3y_comps v w, a3i_MeetProperly X u t)
    (hu : u ⤳ T) (hv : v ⤳ T) (hw : w ⤳ T)
    (hT : Order.coheight T = Order.coheight u + Order.coheight v + Order.coheight w)
    (P : PrimeSpectrum (X.presheaf.stalk T))
    (hP : a3i_stalkIdeal X T u ≤ P.asIdeal)
    (hQ : a3i_stalkIdeal X T v ≤ P.asIdeal)
    (hR : a3i_stalkIdeal X T w ≤ P.asIdeal) : P = IsLocalRing.closedPoint _ := by
  have huq := (a3sv_stalkIdeal_le_prime_iff X T u hu P).mp hP
  have hvq := (a3sv_stalkIdeal_le_prime_iff X T v hv P).mp hQ
  have hwq := (a3sv_stalkIdeal_le_prime_iff X T w hw P).mp hR
  have hqT := a3y_specializes_fromSpecStalk T P
  have heq : X.fromSpecStalk T P = T :=
    a3y_eq_of_specializes hqT (by
      rw [hT]
      exact a3sv_triple_coheight_le X u v w _ hvw ht huq hvq hwq)
  rw [← a3y_pt_fromSpecStalk T P]
  have he : a3y_pt T (X.fromSpecStalk T P) hqT = a3y_pt T T (specializes_refl T) := by
    apply PrimeSpectrum.ext
    change a3i_stalkIdeal X T (X.fromSpecStalk T P) = a3i_stalkIdeal X T T
    rw [heq]
  rw [he, a3y_pt_self]

/-- IntersectionProductSV: primes outside the components of a proper pair
have too small a quotient dimension to contribute to a proper triple. -/
theorem a3sv_pair_quotient_dimension_lt (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (u v w T : X.left)
    (huv : a3i_MeetProperly X.left u v)
    (hu : u ⤳ T) (hv : v ⤳ T) (hw : w ⤳ T)
    (hT : Order.coheight T = Order.coheight u + Order.coheight v + Order.coheight w)
    (P Q : PrimeSpectrum (X.left.presheaf.stalk T))
    (hPu : a3i_stalkIdeal X.left T u ≤ P.asIdeal)
    (hPv : a3i_stalkIdeal X.left T v ≤ P.asIdeal)
    (hQw : a3i_stalkIdeal X.left T w ≤ Q.asIdeal)
    (hnot : X.left.fromSpecStalk T P ∉ a3y_comps u v) :
    ringKrullDim (X.left.presheaf.stalk T ⧸ P.asIdeal) +
      ringKrullDim (X.left.presheaf.stalk T ⧸ Q.asIdeal) <
      ringKrullDim (X.left.presheaf.stalk T) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hup := (a3sv_stalkIdeal_le_prime_iff X.left T u hu P).mp hPu
  have hvp := (a3sv_stalkIdeal_le_prime_iff X.left T v hv P).mp hPv
  have hwq := (a3sv_stalkIdeal_le_prime_iff X.left T w hw Q).mp hQw
  obtain ⟨s, hs, hsp⟩ := a3y_exists_comp u v hup hvp
  have hne : s ≠ X.left.fromSpecStalk T P := fun he => hnot (he ▸ hs)
  have hlt := a3y_coheight_lt hsp hne
  rw [a3y_coheight_comps u v huv hs] at hlt
  have hle := Order.coheight_anti (Scheme.le_iff_specializes.mpr hwq)
  obtain ⟨cp, ct, dp, hcp, hct, hdp, hpd⟩ :=
    a3y_dims X (a3y_specializes_fromSpecStalk T P)
  obtain ⟨cq, ct', dq, hcq, hct', hdq, hqd⟩ :=
    a3y_dims X (a3y_specializes_fromSpecStalk T Q)
  obtain ⟨cu, hcu⟩ := ENat.ne_top_iff_exists.mp (a3c_coheight_ne_top X.left u)
  obtain ⟨cv, hcv⟩ := ENat.ne_top_iff_exists.mp (a3c_coheight_ne_top X.left v)
  obtain ⟨cw, hcw⟩ := ENat.ne_top_iff_exists.mp (a3c_coheight_ne_top X.left w)
  rw [← hcu, ← hcv, hcp] at hlt
  rw [← hcw, hcq] at hle
  rw [hct, ← hcu, ← hcv, ← hcw] at hT
  have hlt' : cu + cv < cp := by exact_mod_cast hlt
  have hle' : cw ≤ cq := by exact_mod_cast hle
  have hT' : ct = cu + cv + cw := by exact_mod_cast hT
  have hcteq : ct' = ct := by exact_mod_cast (hct'.symm.trans hct)
  have hPi : a3i_stalkIdeal X.left T (X.left.fromSpecStalk T P) = P.asIdeal :=
    congrArg PrimeSpectrum.asIdeal (a3y_pt_fromSpecStalk T P)
  have hQi : a3i_stalkIdeal X.left T (X.left.fromSpecStalk T Q) = Q.asIdeal :=
    congrArg PrimeSpectrum.asIdeal (a3y_pt_fromSpecStalk T Q)
  rw [hPi] at hdp
  rw [hQi] at hdq
  rw [hdp, hdq, ringKrullDim_stalk_eq_coheight, hct]
  exact_mod_cast (show dp + dq < ct by omega)

/-- IntersectionProductSV: the lower-dimensional primes of a proper pair
have zero Tor Euler pairing with the third factor. -/
theorem a3sv_pair_prime_vanishing (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (u v w T : X.left)
    (huv : a3i_MeetProperly X.left u v)
    (hu : u ⤳ T) (hv : v ⤳ T) (hw : w ⤳ T)
    (hT : Order.coheight T = Order.coheight u + Order.coheight v + Order.coheight w)
    (hproper : ∀ D : PrimeSpectrum (X.left.presheaf.stalk T),
      a3i_stalkIdeal X.left T u ≤ D.asIdeal → a3i_stalkIdeal X.left T v ≤ D.asIdeal →
      a3i_stalkIdeal X.left T w ≤ D.asIdeal → D = IsLocalRing.closedPoint _)
    (P : PrimeSpectrum (X.left.presheaf.stalk T))
    (hPu : a3i_stalkIdeal X.left T u ≤ P.asIdeal)
    (hPv : a3i_stalkIdeal X.left T v ≤ P.asIdeal)
    (hnot : X.left.fromSpecStalk T P ∉ a3y_comps u v)
    (m : ℕ) (hm : ringKrullDim (X.left.presheaf.stalk T) ≤ m) :
    a3s_chi m (ModuleCat.of (X.left.presheaf.stalk T) (X.left.presheaf.stalk T ⧸ P.asIdeal))
      (ModuleCat.of (X.left.presheaf.stalk T) (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T w)) = 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  apply a3i_local_vanishing X T _ _ ?_ ?_ m hm
  · intro Q hQ R hR D hQD hRD
    have hPQ : P.asIdeal ≤ Q.asIdeal := by
      simpa only [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient] using hQ
    have hwR : a3i_stalkIdeal X.left T w ≤ R.asIdeal := by
      simpa only [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient] using hR
    exact hproper D
      (hPu.trans (hPQ.trans hQD)) (hPv.trans (hPQ.trans hQD)) (hwR.trans hRD)
  · intro Q hQ R hR
    have hPQ : P.asIdeal ≤ Q.asIdeal := by
      simpa only [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient] using hQ
    have hwR : a3i_stalkIdeal X.left T w ≤ R.asIdeal := by
      simpa only [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient] using hR
    apply a3sv_pair_quotient_dimension_lt X u v w T huv hu hv hw hT Q R
      (hPu.trans hPQ) (hPv.trans hPQ) hwR
    intro hcomp
    have hup := (a3sv_stalkIdeal_le_prime_iff X.left T u hu P).mp hPu
    have hvp := (a3sv_stalkIdeal_le_prime_iff X.left T v hv P).mp hPv
    have hpq : X.left.fromSpecStalk T P ⤳ X.left.fromSpecStalk T Q :=
      ((PrimeSpectrum.le_iff_specializes P Q).mp hPQ).map (X.left.fromSpecStalk T).continuous
    have he := (a3y_comps_spec u v hcomp).2.2 _ hup hvp hpq
    exact hnot (he.symm ▸ hcomp)

/-- IntersectionProductSV: devissage of a finite stalk module onto the
components of a proper pair in a triple intersection. -/
theorem a3sv_stalk_pair_devissage (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (u v w T : X.left)
    (huv : a3i_MeetProperly X.left u v)
    (hu : u ⤳ T) (hv : v ⤳ T) (hw : w ⤳ T)
    (hT : Order.coheight T = Order.coheight u + Order.coheight v + Order.coheight w)
    (hproper : ∀ D : PrimeSpectrum (X.left.presheaf.stalk T),
      a3i_stalkIdeal X.left T u ≤ D.asIdeal → a3i_stalkIdeal X.left T v ≤ D.asIdeal →
      a3i_stalkIdeal X.left T w ≤ D.asIdeal → D = IsLocalRing.closedPoint _)
    (m : ℕ) (hm : ringKrullDim (X.left.presheaf.stalk T) ≤ m)
    (M : ModuleCat.{0} (X.left.presheaf.stalk T)) [Module.Finite (X.left.presheaf.stalk T) M]
    (hM : ∀ P ∈ Module.support (X.left.presheaf.stalk T) M,
      a3i_stalkIdeal X.left T u ≤ P.asIdeal ∧ a3i_stalkIdeal X.left T v ≤ P.asIdeal) :
    a3s_chi m M (ModuleCat.of (X.left.presheaf.stalk T)
      (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T w)) =
      ∑ t ∈ a3y_compsAt X u v T, ((a3e_locLen (a3y_ptOr X T t) M).toNat : ℤ) *
        a3s_chi m (ModuleCat.of (X.left.presheaf.stalk T)
          (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T t))
          (ModuleCat.of (X.left.presheaf.stalk T)
            (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T w)) := by
  classical
  have := a3c_isRegularLocalRing_stalk X T
  let A := X.left.presheaf.stalk T
  let W := ModuleCat.of A (A ⧸ a3i_stalkIdeal X.left T w)
  let Z : Set (PrimeSpectrum A) := {P | a3i_stalkIdeal X.left T u ≤ P.asIdeal ∧
    a3i_stalkIdeal X.left T v ≤ P.asIdeal}
  let F := (a3y_compsAt X u v T).image (a3y_ptOr X T)
  have hmem (t : X.left) (ht : t ∈ a3y_compsAt X u v T) :
      t ∈ a3y_comps u v ∧ t ⤳ T := by
    simpa only [a3y_compsAt, Finset.mem_filter, Set.Finite.mem_toFinset] using ht
  have hpt (t : X.left) (ht : t ⤳ T) : a3y_ptOr X T t = a3y_pt T t ht := by
    simp only [a3y_ptOr, dite_eq_left ht]
  have hmin : ∀ P ∈ Z, ∀ D ∈ F, P ≤ D → P = D := by
    intro P hP D hD hPD
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hD
    rw [hpt t (hmem t ht).2] at hPD ⊢
    have hup := (a3sv_stalkIdeal_le_prime_iff X.left T u hu P).mp hP.1
    have hvp := (a3sv_stalkIdeal_le_prime_iff X.left T v hv P).mp hP.2
    have hpt' : X.left.fromSpecStalk T P ⤳ t := by
      have h := ((PrimeSpectrum.le_iff_specializes _ _).mp hPD).map
        (X.left.fromSpecStalk T).continuous
      simpa only [a3y_fromSpecStalk_pt] using h
    have he := (a3y_comps_spec u v (hmem t ht).1).2.2 _ hup hvp hpt'
    rw [← a3y_pt_fromSpecStalk T P]
    apply PrimeSpectrum.ext
    change a3i_stalkIdeal X.left T (X.left.fromSpecStalk T P) = a3i_stalkIdeal X.left T t
    rw [he]
  have hlow : ∀ P ∈ Z, P ∉ F → a3s_chi m (ModuleCat.of A (A ⧸ P.asIdeal)) W = 0 := by
    intro P hP hPF
    apply a3sv_pair_prime_vanishing X u v w T huv hu hv hw hT hproper P hP.1 hP.2 ?_ m hm
    intro hcomp
    apply hPF
    have ht : X.left.fromSpecStalk T P ∈ a3y_compsAt X u v T := by
      simp only [a3y_compsAt, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨hcomp, a3y_specializes_fromSpecStalk T P⟩
    refine Finset.mem_image.mpr ⟨_, ht, ?_⟩
    rw [hpt _ (a3y_specializes_fromSpecStalk T P), a3y_pt_fromSpecStalk]
  have he := (a3w_chi_devissage_top m
    (lt_of_le_of_lt hm (by exact_mod_cast Nat.lt_succ_self m)) W Z F
    (fun P hP hW => hproper P hP.1 hP.2 (by
      simpa only [W, A, Ideal.annihilator_quotient] using hW)) hmin hlow M hM).1
  rw [he]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro t ht
    rw [hpt t (hmem t ht).2]
    rfl
  · intro t ht t' ht' heq
    rw [hpt t (hmem t ht).2, hpt t' (hmem t' ht').2] at heq
    exact a3y_pt_injective T t t' _ _ heq

/-- IntersectionProductSV: the iterated Tor pairing expands over the Serre
multiplicities of the first intersection. -/
theorem a3sv_iteratedTor_pair_cycle (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (u v w T : X.left)
    (huv : a3i_MeetProperly X.left u v)
    (hu : u ⤳ T) (hv : v ⤳ T) (hw : w ⤳ T)
    (hT : Order.coheight T = Order.coheight u + Order.coheight v + Order.coheight w)
    (hproper : ∀ D : PrimeSpectrum (X.left.presheaf.stalk T),
      a3i_stalkIdeal X.left T u ≤ D.asIdeal → a3i_stalkIdeal X.left T v ≤ D.asIdeal →
      a3i_stalkIdeal X.left T w ≤ D.asIdeal → D = IsLocalRing.closedPoint _)
    (m : ℕ) (hm : ringKrullDim (X.left.presheaf.stalk T) ≤ m) :
    (∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
      a3s_chi m (a3i_torModule X.left T u v i)
        (ModuleCat.of (X.left.presheaf.stalk T)
          (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T w))) =
      ∑ t ∈ a3y_compsAt X u v T, a3i_serreMult X.left t u v *
        a3s_chi m (ModuleCat.of (X.left.presheaf.stalk T)
          (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T t))
          (ModuleCat.of (X.left.presheaf.stalk T)
            (X.left.presheaf.stalk T ⧸ a3i_stalkIdeal X.left T w)) := by
  classical
  have := a3c_isRegularLocalRing_stalk X T
  let A := X.left.presheaf.stalk T
  let U := ModuleCat.of A (A ⧸ a3i_stalkIdeal X.left T u)
  let V := ModuleCat.of A (A ⧸ a3i_stalkIdeal X.left T v)
  let W := ModuleCat.of A (A ⧸ a3i_stalkIdeal X.left T w)
  have hdev (i : ℕ) : a3s_chi m (a3i_torModule X.left T u v i) W =
      ∑ t ∈ a3y_compsAt X u v T,
        ((a3e_locLen (a3y_ptOr X T t) (a3i_torModule X.left T u v i)).toNat : ℤ) *
        a3s_chi m (ModuleCat.of A (A ⧸ a3i_stalkIdeal X.left T t)) W := by
    have : Module.Finite (X.left.presheaf.stalk T) (a3i_torModule X.left T u v i) :=
      a3e_tor_finite i U V
    apply a3sv_stalk_pair_devissage X u v w T huv hu hv hw hT hproper m hm
    intro P hP
    have h := a3s_annihilator_le_of_mem_support_tor U V i P hP
    simpa only [U, V, A, Ideal.annihilator_quotient] using h
  change (∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
    a3s_chi m (a3i_torModule X.left T u v i) W) = _
  simp only [hdev, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t ∈ a3y_comps u v ∧ t ⤳ T := by
    simpa only [a3y_compsAt, Finset.mem_filter, Set.Finite.mem_toFinset] using ht
  obtain ⟨hut, hvt, _⟩ := a3y_comps_spec u v ht'.1
  have htm : Order.coheight t ≤ m := by
    have hle := Order.coheight_anti (Scheme.le_iff_specializes.mpr ht'.2)
    have hTm : Order.coheight T ≤ m := by
      rw [ringKrullDim_stalk_eq_coheight] at hm
      exact_mod_cast hm
    exact hle.trans hTm
  simp only [← mul_assoc, ← Finset.sum_mul]
  congr 1
  rw [a3y_serreMult_comp X ht'.2 hut hvt m htm]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [a3y_ptOr, dite_eq_left ht'.2]
  rfl

/-- IntersectionProductSV: properness for one iterated intersection implies
properness for the other parenthesization. -/
theorem a3sv_meetProperly_components_left (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (u v w : X.left)
    (huv : a3i_MeetProperly X.left u v) (hvw : a3i_MeetProperly X.left v w)
    (ht : ∀ t ∈ a3y_comps v w, a3i_MeetProperly X.left u t)
    (s : X.left) (hs : s ∈ a3y_comps u v) : a3i_MeetProperly X.left s w := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  intro y hy
  apply le_antisymm (a3m_coheight_component_le_of_smooth X s w y hy)
  obtain ⟨hsy, hwy, _⟩ := a3m_component_spec s w y hy
  obtain ⟨hus, hvs, _⟩ := a3y_comps_spec u v hs
  rw [a3y_coheight_comps u v huv hs]
  exact a3sv_triple_coheight_le X.left u v w _ hvw ht
    (hus.trans hsy) (hvs.trans hsy) hwy

/-- IntersectionProductSV: the coefficient of an iterated proper cycle
intersection is a finite sum of products of Serre multiplicities. -/
theorem a3sv_pair_cycle_coeff_sum (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (u v w T : X.left)
    (huv : a3i_MeetProperly X.left u v)
    (htw : ∀ t ∈ a3y_comps u v, a3i_MeetProperly X.left t w)
    (hw : w ⤳ T)
    (hT : Order.coheight T = Order.coheight u + Order.coheight v + Order.coheight w) :
    (∑ᶠ t : X.left, a3i_intersectPrime X.left u v t * a3i_intersectPrime X.left t w T) =
      ∑ t ∈ a3y_compsAt X u v T,
        (a3i_serreMult X.left t u v : ℚ) * (a3i_serreMult X.left T t w : ℚ) := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := a3y_compsAt X u v T)]
  · apply Finset.sum_congr rfl
    intro t ht
    have ht' : t ∈ a3y_comps u v ∧ t ⤳ T := by
      simpa only [a3y_compsAt, Finset.mem_filter, Set.Finite.mem_toFinset] using ht
    have hfirst : a3i_intersectPrime X.left u v t = (a3i_serreMult X.left t u v : ℚ) := by
      rw [a3y_intersectPrime_apply]
      exact ite_eq_left ht'.1
    rw [hfirst, a3z_intersectPrime_apply_of_proper X.left t w T (htw t ht'.1) ht'.2 hw]
    rw [a3y_coheight_comps u v huv ht'.1, hT]
  · intro t ht
    have hne : a3i_intersectPrime X.left u v t ≠ 0 ∧
        a3i_intersectPrime X.left t w T ≠ 0 := mul_ne_zero_iff.mp ht
    have hc := a3z_intersectPrime_ne_zero X.left u v t hne.1
    have hspec := (a3y_comps_spec t w
      (a3z_intersectPrime_ne_zero X.left t w T hne.2)).1
    change t ∈ a3y_compsAt X u v T
    simp only [a3y_compsAt, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨hc, hspec⟩

/-- IntersectionProductSV: the iterated Tor Euler pairing is associative
under proper common support. -/
theorem a3sv_iteratedTor_assoc {B : Type} [CommRing B] [IsRegularLocalRing B]
    (U V W : ModuleCat.{0} B) [Module.Finite B U] [Module.Finite B V] [Module.Finite B W]
    (m : ℕ) (hm : ringKrullDim B ≤ m)
    (hproper : ∀ P : PrimeSpectrum B, Module.annihilator B U ≤ P.asIdeal →
      Module.annihilator B V ≤ P.asIdeal → Module.annihilator B W ≤ P.asIdeal →
      P = IsLocalRing.closedPoint B) :
    (∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
      a3s_chi m (((Tor (ModuleCat.{0} B) i).obj U).obj V) W) =
    ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
      a3s_chi m (((Tor (ModuleCat.{0} B) i).obj V).obj W) U := by
  calc
    _ = ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
        a3s_chi m (((Tor (ModuleCat.{0} B) i).obj V).obj U) W := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨e⟩ := a3c_tor_symm U i V
      rw [a3s_chi_congr e W m]
    _ = _ := a3sv_iteratedTor_euler_exchange_supported W U V m hm
      (fun P hW hU hV => hproper P hU hV hW)

theorem a3i_serreMult_symm_aux (X : Scheme.{u}) (z u v : X) :
    a3i_serreMult X z u v = a3i_serreMult X z v u := by
  unfold a3i_serreMult a3i_torModule
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [a3c_length_tor_symm]

theorem a3i_intersectPrime_symm_aux (X : Scheme.{u}) (u v : X) :
    a3i_intersectPrime X u v = a3i_intersectPrime X v u := by
  classical
  have key : ∀ J K : X.IdealSheafData, J = K → ∀ m₁ m₂ : X → ℚ, m₁ = m₂ →
      (∑ᶠ y : J.subscheme, if closure ({y} : Set J.subscheme) ∈ irreducibleComponents J.subscheme
        then Function.locallyFinsuppWithin.single (J.subschemeι y) (m₁ (J.subschemeι y)) else 0) =
      ∑ᶠ y : K.subscheme, if closure ({y} : Set K.subscheme) ∈ irreducibleComponents K.subscheme
        then Function.locallyFinsuppWithin.single (K.subschemeι y) (m₂ (K.subschemeι y)) else 0 := by
    rintro J K rfl m _ rfl
    rfl
  exact key _ _ (sup_comm _ _) (fun z => ((a3i_serreMult X z u v : ℤ) : ℚ))
    (fun z => ((a3i_serreMult X z v u : ℤ) : ℚ)) (funext fun z => by rw [a3i_serreMult_symm_aux])

/-- IntersectionProductLoc2 S5: the local coefficient identity for three prime cycles.
The last premise imposes properness against every component of the second intersection. -/
theorem a3i_assoc_local (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (u v w z : X.left)
    (huv : a3i_MeetProperly X.left u v) (hvw : a3i_MeetProperly X.left v w)
    (huw : a3i_MeetProperly X.left u w)
    (ht : ∀ t : (ccm3_primeIdeal X.left v ⊔ ccm3_primeIdeal X.left w).subscheme,
      closure ({t} : Set (ccm3_primeIdeal X.left v ⊔ ccm3_primeIdeal X.left w).subscheme) ∈
        irreducibleComponents (ccm3_primeIdeal X.left v ⊔ ccm3_primeIdeal X.left w).subscheme →
      a3i_MeetProperly X.left u
        ((ccm3_primeIdeal X.left v ⊔ ccm3_primeIdeal X.left w).subschemeι t)) :
    (∑ᶠ t : X.left, a3i_intersectPrime X.left u v t * a3i_intersectPrime X.left t w z) =
      ∑ᶠ t : X.left, a3i_intersectPrime X.left v w t * a3i_intersectPrime X.left u t z := by
  classical
  have ht' : ∀ t ∈ a3y_comps v w, a3i_MeetProperly X.left u t := by
    rintro t ⟨y, hy, rfl⟩
    exact ht y hy
  have htw := a3sv_meetProperly_components_left X u v w huv hvw ht'
  have htu : ∀ t ∈ a3y_comps v w, a3i_MeetProperly X.left t u :=
    fun t htmem => IntersectionProductRing.meetProperly_symm X.left u t (ht' t htmem)
  have hrhs : (∑ᶠ t : X.left,
      a3i_intersectPrime X.left v w t * a3i_intersectPrime X.left u t z) =
      ∑ᶠ t : X.left, a3i_intersectPrime X.left v w t * a3i_intersectPrime X.left t u z := by
    apply finsum_congr
    intro t
    rw [a3i_intersectPrime_symm_aux X.left u t]
  rw [hrhs]
  by_cases hg : u ⤳ z ∧ v ⤳ z ∧ w ⤳ z ∧
      Order.coheight z = Order.coheight u + Order.coheight v + Order.coheight w
  · obtain ⟨hu, hv, hw, hdim⟩ := hg
    have := a3c_isRegularLocalRing_stalk X z
    let A := X.left.presheaf.stalk z
    let U := ModuleCat.of A (A ⧸ a3i_stalkIdeal X.left z u)
    let V := ModuleCat.of A (A ⧸ a3i_stalkIdeal X.left z v)
    let W := ModuleCat.of A (A ⧸ a3i_stalkIdeal X.left z w)
    let m := (Order.coheight z).toNat
    have hzm : Order.coheight z = (m : ℕ∞) :=
      (ENat.natCast_toNat (a3c_coheight_ne_top X.left z)).symm
    have hm : ringKrullDim A ≤ m := by
      change ringKrullDim (X.left.presheaf.stalk z) ≤ m
      rw [ringKrullDim_stalk_eq_coheight, hzm]
      rfl
    have hp := a3sv_triple_stalk_support X.left u v w z hvw ht' hu hv hw hdim
    have hp' : ∀ P : PrimeSpectrum A, Module.annihilator A U ≤ P.asIdeal →
        Module.annihilator A V ≤ P.asIdeal → Module.annihilator A W ≤ P.asIdeal →
        P = IsLocalRing.closedPoint A := by
      simpa only [U, V, W, A, Ideal.annihilator_quotient] using hp
    have hd' : Order.coheight z = Order.coheight v + Order.coheight w + Order.coheight u := by
      simpa only [add_comm, add_left_comm, add_assoc] using hdim
    have he₁ := a3sv_iteratedTor_pair_cycle X u v w z huv hu hv hw hdim hp m hm
    have he₂ := a3sv_iteratedTor_pair_cycle X v w u z hvw hv hw hu hd'
      (fun P hV hW hU => hp P hU hV hW) m hm
    have ha := a3sv_iteratedTor_assoc U V W m hm hp'
    change (∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
      a3s_chi m (a3i_torModule X.left z u v i) W) =
      ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
        a3s_chi m (a3i_torModule X.left z v w i) U at ha
    rw [he₁, he₂] at ha
    change (∑ t ∈ a3y_compsAt X u v z,
      a3i_serreMult X.left t u v * a3i_serreMult X.left z t w) =
      ∑ t ∈ a3y_compsAt X v w z,
        a3i_serreMult X.left t v w * a3i_serreMult X.left z t u at ha
    rw [a3sv_pair_cycle_coeff_sum X u v w z huv htw hw hdim,
      a3sv_pair_cycle_coeff_sum X v w u z hvw htu hu hd']
    exact_mod_cast ha
  · have hz₁ : ∀ t : X.left,
        a3i_intersectPrime X.left u v t * a3i_intersectPrime X.left t w z = 0 := by
      intro t
      by_contra hn
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hn
      have hc₁ := a3z_intersectPrime_ne_zero X.left u v t h₁
      have hc₂ := a3z_intersectPrime_ne_zero X.left t w z h₂
      obtain ⟨hut, hvt, _⟩ := a3y_comps_spec u v hc₁
      obtain ⟨htz, hwz, _⟩ := a3y_comps_spec t w hc₂
      apply hg
      refine ⟨hut.trans htz, hvt.trans htz, hwz, ?_⟩
      rw [a3y_coheight_comps t w (htw t hc₁) hc₂,
        a3y_coheight_comps u v huv hc₁]
    have hz₂ : ∀ t : X.left,
        a3i_intersectPrime X.left v w t * a3i_intersectPrime X.left t u z = 0 := by
      intro t
      by_contra hn
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hn
      have hc₁ := a3z_intersectPrime_ne_zero X.left v w t h₁
      have hc₂ := a3z_intersectPrime_ne_zero X.left t u z h₂
      obtain ⟨hvt, hwt, _⟩ := a3y_comps_spec v w hc₁
      obtain ⟨htz, huz, _⟩ := a3y_comps_spec t u hc₂
      apply hg
      refine ⟨huz, hvt.trans htz, hwt.trans htz, ?_⟩
      rw [a3y_coheight_comps t u (htu t hc₁) hc₂,
        a3y_coheight_comps v w hvw hc₁]
      ac_rfl
    rw [finsum_eq_zero_of_forall_eq_zero hz₁, finsum_eq_zero_of_forall_eq_zero hz₂]


end HodgeLean.Adapters
