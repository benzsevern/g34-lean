module

public import HodgeLean.Adapters.IntersectionProductDefs
public import HodgeLean.Adapters.IntersectionProductDivisorLocal
public import HodgeLean.Adapters.IntersectionProductDivisorCycle
public import HodgeLean.Adapters.IntersectionProductFibreTor
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import HodgeLean.Adapters.IntersectionProductLocalBaseChange
public import HodgeLean.Adapters.IntersectionProductMovingRoberts
public import HodgeLean.Adapters.IntersectionProductCycle
public import HodgeLean.Adapters.IntersectionProductSpectralHelpers
public import HodgeLean.Adapters.IntersectionProductDivisorCycle
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Data.Finset.NatAntidiagonal

@[expose] public section

/-! # Local intersection assembly: EulerTensor

Declarations extracted in their original order from `IntersectionProductLocalAssembly`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeLean.Adapters

universe u v w x

/-- IntersectionProductLoc2 S1: the length Euler characteristic through degree `m`.
For homology supported in degrees at most `m`, this is the full Euler characteristic. -/
def a3i_complexEuler {R : Type u} [CommRing R]
    (m : ℕ) (C : ChainComplex (ModuleCat.{u} R) ℕ) : ℤ :=
  ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
    ((Module.length R (C.homology i)).toNat : ℤ)

/-- IntersectionProductLoc2 S1: additivity for a short exact sequence of complexes,
with finite homology lengths and vanishing of the upper boundary term. -/
theorem a3i_complex_euler {R : Type u} [CommRing R]
    (S : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ)) (hS : S.ShortExact) (m : ℕ)
    (h₁ : ∀ i ≤ m, Module.length R (S.X₁.homology i) ≠ ⊤)
    (h₂ : ∀ i ≤ m, Module.length R (S.X₂.homology i) ≠ ⊤)
    (h₃ : ∀ i ≤ m, Module.length R (S.X₃.homology i) ≠ ⊤)
    (htop : IsZero (S.X₃.homology (m + 1))) :
    a3i_complexEuler m S.X₂ = a3i_complexEuler m S.X₁ + a3i_complexEuler m S.X₃ := by
  unfold a3i_complexEuler
  let f := fun i : ℕ => (HomologicalComplex.homologyMap S.f i).hom
  let g := fun i : ℕ => (HomologicalComplex.homologyMap S.g i).hom
  let δ := fun i : ℕ => (hS.δ (i + 1) i (by simp)).hom
  have ex₁ : ∀ i, LinearMap.range (δ i) = LinearMap.ker (f i) := fun i =>
    (hS.homology_exact₁ (i + 1) i (by simp)).moduleCat_range_eq_ker
  have ex₂ : ∀ i, LinearMap.range (f i) = LinearMap.ker (g i) := fun i =>
    (hS.homology_exact₂ i).moduleCat_range_eq_ker
  have ex₃ : ∀ i, LinearMap.range (g (i + 1)) = LinearMap.ker (δ i) := fun i =>
    (hS.homology_exact₃ (i + 1) i (by simp)).moduleCat_range_eq_ker
  let k : ℕ → ℤ := fun i => ((Module.length R (LinearMap.ker (f i))).toNat : ℤ)
  let p : ℕ → ℤ := fun i => ((Module.length R (LinearMap.range (f i))).toNat : ℤ)
  let q : ℕ → ℤ := fun i => ((Module.length R (LinearMap.range (g i))).toNat : ℤ)
  have key := a3s_alt_sum3
    (fun i => ((Module.length R (S.X₁.homology i)).toNat : ℤ))
    (fun i => ((Module.length R (S.X₂.homology i)).toNat : ℤ))
    (fun i => ((Module.length R (S.X₃.homology i)).toNat : ℤ))
    k p q m
    (fun i hi => a3s_toNat_add (a3e_length_eq_ker_add_range (f i)) (h₁ i hi))
    (fun i hi => by
      have := a3s_toNat_add (a3e_length_eq_ker_add_range (g i)) (h₂ i hi)
      rw [this, ← ex₂ i])
    (by
      have : Epi S.g := hS.epi_g
      have : Epi (S.g.f 0) := inferInstance
      have : Epi (HomologicalComplex.homologyMap S.g 0) :=
        HomologicalComplex.epi_homologyMap_of_epi_of_not_rel S.g 0 (by simp)
      have hsurj := (ModuleCat.epi_iff_surjective (HomologicalComplex.homologyMap S.g 0)).1 inferInstance
      change _ = ((Module.length R (LinearMap.range (g 0))).toNat : ℤ)
      rw [LinearMap.range_eq_top.mpr hsurj, Module.length_top])
    (fun i hi => by
      refine (a3s_toNat_add (a3e_length_eq_ker_add_range (δ i)) (h₃ (i + 1) hi)).trans ?_
      rw [← ex₃ i, ex₁ i])
    m le_rfl
  have hk : k m = 0 := by
    have hδ : hS.δ (m + 1) m (by simp) = 0 := htop.eq_of_src _ _
    have : LinearMap.ker (f m) = ⊥ := by
      rw [← ex₁ m]
      change LinearMap.range (hS.δ (m + 1) m (by simp)).hom = ⊥
      rw [hδ, ModuleCat.hom_zero, LinearMap.range_zero]
    have h0 : Module.length R (LinearMap.ker (f m)) = 0 := by
      rw [this]
      exact Module.length_bot
    simp only [k, h0, ENat.toNat_zero, Nat.cast_zero]
  rw [key, hk, mul_zero, sub_zero]


/-- IntersectionProductLoc2 S2: a projective resolution computes the length Euler
characteristic defining the Tor pairing. -/
theorem a3i_tor_eq_euler {R : Type u} [CommRing R] (M N : ModuleCat.{u} R)
    (Q : ProjectiveResolution N) (m : ℕ) :
    a3s_chi m M N = a3i_complexEuler m (a3c_tensC M Q.complex) := by
  unfold a3s_chi a3i_complexEuler
  exact Finset.sum_congr rfl fun i _ => by
    rw [(a3c_torIso M N Q i).toLinearEquiv.length_eq]

/-- IntersectionProductLoc2 S2: the multiplicity is the Euler characteristic
of a quotient tensored with a resolution of the other quotient. -/
theorem a3i_serreMult_eq_euler (X : Scheme.{u}) (z v w : X)
    (Q : ProjectiveResolution
      (ModuleCat.of (X.presheaf.stalk z) (X.presheaf.stalk z ⧸ a3i_stalkIdeal X z w))) :
    a3i_serreMult X z v w = a3i_complexEuler (Order.coheight z).toNat
      (a3c_tensC (ModuleCat.of (X.presheaf.stalk z)
        (X.presheaf.stalk z ⧸ a3i_stalkIdeal X z v)) Q.complex) :=
  a3i_tor_eq_euler _ _ Q _

/-- IntersectionProductLoc2 P1: flat extension of both Tor arguments. -/
theorem a3i_local_flat_tor_basechange {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.Flat) (M N : ModuleCat.{u} A) (i : ℕ) :
    Nonempty (((Tor (ModuleCat.{u} B) i).obj
      ((ModuleCat.extendScalars.{u, u, u} f).obj M)).obj
        ((ModuleCat.extendScalars.{u, u, u} f).obj N) ≅
      (ModuleCat.extendScalars.{u, u, u} f).obj
        (((Tor (ModuleCat.{u} A) i).obj M).obj N)) :=
  a3i_flat_tor_basechange f hf M N i

/-- IntersectionProductLoc2 S3: equicharacteristic vanishing for the local rings of
smooth complex varieties, through the diagonal and regular-sequence argument. -/
theorem a3i_local_vanishing (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    (T : X.left) (M N : Type) [AddCommGroup M] [Module (X.left.presheaf.stalk T) M]
    [Module.Finite (X.left.presheaf.stalk T) M] [AddCommGroup N]
    [Module (X.left.presheaf.stalk T) N] [Module.Finite (X.left.presheaf.stalk T) N]
    (hsupp : ∀ P ∈ Module.support (X.left.presheaf.stalk T) M,
      ∀ Q ∈ Module.support (X.left.presheaf.stalk T) N,
      ∀ 𝔓 : PrimeSpectrum (X.left.presheaf.stalk T), P ≤ 𝔓 → Q ≤ 𝔓 →
        𝔓 = IsLocalRing.closedPoint (X.left.presheaf.stalk T))
    (hdimMN : ∀ P ∈ Module.support (X.left.presheaf.stalk T) M,
      ∀ Q ∈ Module.support (X.left.presheaf.stalk T) N,
      ringKrullDim (X.left.presheaf.stalk T ⧸ P.asIdeal) +
          ringKrullDim (X.left.presheaf.stalk T ⧸ Q.asIdeal) <
        ringKrullDim (X.left.presheaf.stalk T))
    (m : ℕ) (hm : ringKrullDim (X.left.presheaf.stalk T) ≤ m) :
    a3s_chi m (ModuleCat.of (X.left.presheaf.stalk T) M)
      (ModuleCat.of (X.left.presheaf.stalk T) N) = 0 :=
  a3w_vanishing_stalk X T M N hsupp hdimMN m hm

/-- IntersectionProductLoc2 S4: the coefficient of the homology cycle of a complex
at a prime, with degrees truncated at `n`. -/
def a3i_complexCycleCoeff {B : Type} [CommRing B] (n : ℕ)
    (C : ChainComplex (ModuleCat.{0} B) ℕ) (P : PrimeSpectrum B) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * ((a3e_locLen P (C.homology i)).toNat : ℤ)

/-- IntersectionProductLoc2 S4a: prime-filtration expansion of the homology pairing.
The vanishing input is supplied by S3 when the omitted primes have smaller dimension. -/
theorem a3i_homology_topCycle {B : Type} [CommRing B] [IsRegularLocalRing B]
    (m n : ℕ) (hm : ringKrullDim B < (m + 1 : ℕ)) (N : ModuleCat.{0} B)
    [Module.Finite B N] (Z : Set (PrimeSpectrum B)) (F : Finset (PrimeSpectrum B))
    (hfin : ∀ P ∈ Z, Module.annihilator B N ≤ P.asIdeal → P = IsLocalRing.closedPoint B)
    (hmin : ∀ P ∈ Z, ∀ D ∈ F, P ≤ D → P = D)
    (hlow : ∀ P ∈ Z, P ∉ F → a3s_chi m (ModuleCat.of B (B ⧸ P.asIdeal)) N = 0)
    (C : ChainComplex (ModuleCat.{0} B) ℕ)
    (hfinite : ∀ i, Module.Finite B (C.homology i))
    (hsupport : ∀ i, Module.support B (C.homology i) ⊆ Z) :
    (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * a3s_chi m (C.homology i) N) =
      ∑ P ∈ F, a3i_complexCycleCoeff n C P * a3s_chi m (ModuleCat.of B (B ⧸ P.asIdeal)) N := by
  classical
  have hdev (i : ℕ) := by
    have := hfinite i
    exact (a3w_chi_devissage_top m hm N Z F hfin hmin hlow
      (C.homology i) (hsupport i)).1
  simp only [hdev, Finset.mul_sum, a3i_complexCycleCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P hP
  apply Finset.sum_congr rfl
  intro i hi
  ring

namespace IntersectionProductRing

theorem meetProperly_symm (X : Scheme.{u}) (u v : X) (h : a3i_MeetProperly X u v) :
    a3i_MeetProperly X v u := by
  unfold a3i_MeetProperly at *
  rw [sup_comm]
  intro w hw
  rw [add_comm]
  exact h w hw

theorem cyclesMeetProperly_symm (X : Scheme.{u}) (c d : AlgebraicCycle X ℚ)
    (h : a3i_CyclesMeetProperly X c d) : a3i_CyclesMeetProperly X d c := by
  intro u v hu hv
  exact meetProperly_symm X v u (h v u hv hu)

theorem cyclesMeetProperly_sum_left (X : Scheme.{u}) {s : Finset X}
    (g : X → AlgebraicCycle X ℚ) (d : AlgebraicCycle X ℚ)
    (h : ∀ x ∈ s, a3i_CyclesMeetProperly X (g x) d) :
    a3i_CyclesMeetProperly X (∑ x ∈ s, g x) d := by
  intro u v hu hv
  obtain ⟨x, hx, hxu⟩ := a3m_exists_of_sum_apply_ne_zero s g u hu
  exact h x hx u v (fun h0 => hxu (by simp [h0])) hv

theorem cyclesMeetProperly_add_left (X : Scheme.{u}) (c c' d : AlgebraicCycle X ℚ)
    (h : a3i_CyclesMeetProperly X c d) (h' : a3i_CyclesMeetProperly X c' d) :
    a3i_CyclesMeetProperly X (c + c') d := by
  intro u v hu hv
  by_cases hcu : c u = 0
  · exact h' u v (fun h0 => hu (by simp [hcu, h0])) hv
  · exact h u v hcu hv

theorem moving_total (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (α β : AlgebraicCycle X.left ℚ) :
    ∃ α', α' - α ∈ a3i_ratAll X.left ∧ a3i_CyclesMeetProperly X.left α' β := by
  classical
  set s := (a3c_support_finite α).toFinset
  have hs : ∀ x ∉ s, α x = 0 := fun x hx => by simpa [s] using hx
  have hp : ∀ x : X.left,
      Function.locallyFinsuppWithin.single x (α x) ∈
        a3i_codimCycles X.left ℚ (Order.coheight x).toNat := by
    intro x y hy
    rw [Function.locallyFinsuppWithin.single_apply] at hy
    split_ifs at hy with hxy
    · subst y
      exact (ENat.coe_toNat (a3c_coheight_ne_top X.left x)).symm
    · exact (hy rfl).elim
  choose g hgcod hgrat hgproper using fun x =>
    a3m_moving X (Order.coheight x).toNat
      (Function.locallyFinsuppWithin.single x (α x)) β (hp x)
  refine ⟨∑ x ∈ s, g x, ?_, cyclesMeetProperly_sum_left X.left g β fun x _ => hgproper x⟩
  have hdec := a3m_eq_sum_single α s hs
  have hsingle : ∀ x : X.left,
      a3m_smul (α x) (Function.locallyFinsuppWithin.single x 1) =
        Function.locallyFinsuppWithin.single x (α x) := by
    intro x
    ext y
    simp [a3m_smul, Function.locallyFinsuppWithin.single_apply]
  rw [hdec]
  simp_rw [hsingle]
  rw [← Finset.sum_sub_distrib]
  exact AddSubgroup.sum_mem _ fun x hx => hgrat x

theorem moving_total_pair (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (α β γ : AlgebraicCycle X.left ℚ) :
    ∃ α', α' - α ∈ a3i_ratAll X.left ∧
      a3i_CyclesMeetProperly X.left α' β ∧ a3i_CyclesMeetProperly X.left α' γ := by
  classical
  let s := ((a3c_support_finite β).union (a3c_support_finite γ)).toFinset
  let d : AlgebraicCycle X.left ℚ :=
    ∑ x ∈ s, Function.locallyFinsuppWithin.single x 1
  obtain ⟨α', hr, hp⟩ := moving_total X α d
  refine ⟨α', hr, ?_, ?_⟩ <;> intro x y hx hy <;> apply hp x y hx
  · have hyS : y ∈ s := by
      simp only [s, Set.Finite.mem_toFinset, Set.mem_union, Function.mem_support]
      exact Or.inl hy
    simp only [d, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single y (fun z _ hzy => by
      simp [Function.locallyFinsuppWithin.single_apply, Ne.symm hzy]) (fun h => (h hyS).elim)]
    simp
  · have hyS : y ∈ s := by
      simp only [s, Set.Finite.mem_toFinset, Set.mem_union, Function.mem_support]
      exact Or.inr hy
    simp only [d, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single y (fun z _ hzy => by
      simp [Function.locallyFinsuppWithin.single_apply, Ne.symm hzy]) (fun h => (h hyS).elim)]
    simp

/-- Move one cycle so that it meets each of three prescribed cycles properly. -/
theorem IntersectionProductProj_moving_total_triple (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (α β γ δ : AlgebraicCycle X.left ℚ) :
    ∃ α', α' - α ∈ a3i_ratAll X.left ∧
      a3i_CyclesMeetProperly X.left α' β ∧
      a3i_CyclesMeetProperly X.left α' γ ∧
      a3i_CyclesMeetProperly X.left α' δ := by
  classical
  let s := (((a3c_support_finite β).union (a3c_support_finite γ)).union
    (a3c_support_finite δ)).toFinset
  let d : AlgebraicCycle X.left ℚ :=
    ∑ x ∈ s, Function.locallyFinsuppWithin.single x 1
  obtain ⟨α', hr, hp⟩ := moving_total X α d
  refine ⟨α', hr, ?_, ?_, ?_⟩ <;> intro x y hx hy <;> apply hp x y hx
  · have hyS : y ∈ s := by
      simp only [s, Set.Finite.mem_toFinset, Set.mem_union, Function.mem_support]
      exact Or.inl (Or.inl hy)
    simp only [d, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single y (fun z _ hzy => by
      simp [Function.locallyFinsuppWithin.single_apply, Ne.symm hzy]) (fun h => (h hyS).elim)]
    simp
  · have hyS : y ∈ s := by
      simp only [s, Set.Finite.mem_toFinset, Set.mem_union, Function.mem_support]
      exact Or.inl (Or.inr hy)
    simp only [d, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single y (fun z _ hzy => by
      simp [Function.locallyFinsuppWithin.single_apply, Ne.symm hzy]) (fun h => (h hyS).elim)]
    simp
  · have hyS : y ∈ s := by
      simp only [s, Set.Finite.mem_toFinset, Set.mem_union, Function.mem_support]
      exact Or.inr hy
    simp only [d, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single y (fun z _ hzy => by
      simp [Function.locallyFinsuppWithin.single_apply, Ne.symm hzy]) (fun h => (h hyS).elim)]
    simp

end IntersectionProductRing

/-- A quasi-isomorphism preserves every truncated length Euler characteristic.
IntersectionProductSE. -/
theorem a3i_complexEuler_eq_of_quasiIso {R : Type u} [CommRing R]
    {C D : ChainComplex (ModuleCat.{u} R) ℕ} (f : C ⟶ D) [QuasiIso f] (m : ℕ) :
    a3i_complexEuler m C = a3i_complexEuler m D := by
  unfold a3i_complexEuler
  apply Finset.sum_congr rfl
  intro i _
  rw [(isoOfQuasiIsoAt f i).toLinearEquiv.length_eq]

open MonoidalCategory HomologicalComplex in
set_option backward.isDefEq.respectTransparency false in
/-- The degreewise tensor with a complex concentrated in degree zero.
IntersectionProductSE. -/
def a3i_singleTensorDegreeIso {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    (HomologicalComplex.tensorObj ((single (ModuleCat.{u} R) (ComplexShape.down ℕ) 0).obj M) C).X n ≅
      M ⊗ C.X n := by
  let S := (single (ModuleCat.{u} R) (ComplexShape.down ℕ) 0).obj M
  let f : (HomologicalComplex.tensorObj S C).X n ⟶ M ⊗ C.X n :=
    mapBifunctorDesc (fun i j h => if hi : i = 0 then
      ((singleObjXIsoOfEq (ComplexShape.down ℕ) 0 M i hi).hom ▷ C.X j) ≫
        (M ◁ (C.XIsoOfEq (by simpa [hi] using h)).hom) else 0)
  let g : M ⊗ C.X n ⟶ (HomologicalComplex.tensorObj S C).X n :=
    ((singleObjXSelf (ComplexShape.down ℕ) 0 M).inv ▷ C.X n) ≫
      ιTensorObj S C 0 n n (zero_add n)
  refine ⟨f, g, ?_, ?_⟩
  · apply mapBifunctor.hom_ext
    intro i j h
    dsimp only [f]
    rw [← Category.assoc, ι_mapBifunctorDesc]
    by_cases hi : i = 0
    · subst i
      have hj : j = n := by simpa using h
      subst j
      simp [g, S, singleObjXIsoOfEq]
    · rw [dite_eq_right hi, zero_comp]
      have hz := (tensorRight (C.X j)).map_isZero
        (isZero_single_obj_X (ComplexShape.down ℕ) 0 M i hi)
      exact hz.eq_of_src _ _
  · dsimp only [g, f]
    rw [Category.assoc, ι_mapBifunctorDesc, dite_eq_left rfl]
    simp [singleObjXIsoOfEq]

open MonoidalCategory HomologicalComplex in
set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero tensor identification respects differentials.
IntersectionProductSE. -/
theorem a3i_singleTensorDegreeIso_inv_comm {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) (C : ChainComplex (ModuleCat.{u} R) ℕ) (i j : ℕ) :
    (a3i_singleTensorDegreeIso M C i).inv ≫
        (HomologicalComplex.tensorObj
          ((single (ModuleCat.{u} R) (ComplexShape.down ℕ) 0).obj M) C).d i j =
      (a3c_tensC M C).d i j ≫ (a3i_singleTensorDegreeIso M C j).inv := by
  let S := (single (ModuleCat.{u} R) (ComplexShape.down ℕ) 0).obj M
  simp only [a3i_singleTensorDegreeIso, singleObjXSelf, singleObjXIsoOfEq,
    eqToIso_refl, Iso.refl_inv]
  erw [id_whiskerRight, id_whiskerRight]
  simp only [Category.id_comp]
  change ιTensorObj S C 0 i i (zero_add i) ≫ (HomologicalComplex.tensorObj S C).d i j =
    (M ◁ C.d i j) ≫ ιTensorObj S C 0 j j (zero_add j)
  by_cases hij : (ComplexShape.down ℕ).Rel i j
  · rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
      mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by simp), zero_add,
      mapBifunctor.d₂_eq _ _ _ _ _ hij _ (by simp)]
    simp
    rfl
  · rw [HomologicalComplex.shape _ _ _ hij, HomologicalComplex.shape C _ _ hij]
    simp

/-- Tensoring a degree-zero complex agrees with termwise tensoring.
IntersectionProductSE. -/
def a3i_singleTensorIso {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    (C : ChainComplex (ModuleCat.{u} R) ℕ) :
    HomologicalComplex.tensorObj
      ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℕ) 0).obj M) C ≅
      a3c_tensC M C :=
  (HomologicalComplex.Hom.isoOfComponents (fun i => (a3i_singleTensorDegreeIso M C i).symm)
    (fun i j _ => a3i_singleTensorDegreeIso_inv_comm M C i j)).symm

/-- The augmentation from the tensor of a resolution with a complex to
termwise tensoring with the resolved module. IntersectionProductSE. -/
def a3i_tensorResolutionAugmentation {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) (P : ProjectiveResolution M)
    (C : ChainComplex (ModuleCat.{u} R) ℕ) :
    HomologicalComplex.tensorObj P.complex C ⟶ a3c_tensC M C :=
  HomologicalComplex.tensorHom P.π (𝟙 C) ≫ (a3i_singleTensorIso M C).hom

open MonoidalCategory in
/-- Tensoring a resolution augmentation with a projective module preserves its
quasi-isomorphism. IntersectionProductSE. -/
theorem a3i_tensorRight_resolution_quasiIso {R : Type u} [CommRing R]
    (M V : ModuleCat.{u} R) (P : ProjectiveResolution M) [Projective V] :
    QuasiIso (((tensorRight V).mapHomologicalComplex (ComplexShape.down ℕ)).map P.π) := by
  infer_instance

open MonoidalCategory HomologicalComplex in
/-- Projection onto one bidegree of a tensor complex. IntersectionProductSE. -/
def a3i_tensorProjection {R : Type u} [CommRing R]
    (C D : ChainComplex (ModuleCat.{u} R) ℕ) (i j n : ℕ) :
    (HomologicalComplex.tensorObj C D).X n ⟶ C.X i ⊗ D.X j :=
  mapBifunctorDesc (fun a b _ => if h : a = i ∧ b = j then
    eqToHom (by obtain ⟨rfl, rfl⟩ := h; rfl) else 0)

open MonoidalCategory HomologicalComplex in
/-- A tensor summand projects identically onto its own bidegree and to zero
onto every other bidegree. IntersectionProductSE. -/
theorem a3i_ι_tensorProjection {R : Type u} [CommRing R]
    (C D : ChainComplex (ModuleCat.{u} R) ℕ) (a b i j n : ℕ) (h : a + b = n) :
    ιTensorObj C D a b n h ≫ a3i_tensorProjection C D i j n =
      if e : a = i ∧ b = j then eqToHom (by obtain ⟨rfl, rfl⟩ := e; rfl) else 0 := by
  apply ι_mapBifunctorDesc

open MonoidalCategory HomologicalComplex in
/-- The bidegree inclusions and projections reconstruct a tensor degree.
IntersectionProductSE. -/
theorem a3i_tensor_sum_projection {R : Type u} [CommRing R]
    (C D : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).attach,
      a3i_tensorProjection C D p.val.1 p.val.2 n ≫
        ιTensorObj C D p.val.1 p.val.2 n (Finset.HasAntidiagonal.mem_antidiagonal.mp p.property)) =
      𝟙 ((HomologicalComplex.tensorObj C D).X n) := by
  classical
  apply mapBifunctor.hom_ext
  intro a b h
  rw [Preadditive.comp_sum]
  rw [Finset.sum_eq_single ⟨(a, b), Finset.HasAntidiagonal.mem_antidiagonal.mpr h⟩]
  · rw [← Category.assoc, a3i_ι_tensorProjection]
    simp
  · intro p _ hp
    rw [← Category.assoc, a3i_ι_tensorProjection, dite_eq_right, zero_comp]
    intro e
    apply hp
    apply Subtype.ext
    exact Prod.ext e.1.symm e.2.symm
  · intro hnot
    exact (hnot (Finset.mem_attach _ _)).elim

open MonoidalCategory HomologicalComplex in
/-- Horizontal differentiation followed by a bidegree projection.
IntersectionProductSE. -/
theorem a3i_tensor_D₁_projection {R : Type u} [CommRing R]
    (C D : ChainComplex (ModuleCat.{u} R) ℕ) (i j n : ℕ) (h : i + j = n) :
    mapBifunctor.D₁ C D (curriedTensor _) (ComplexShape.down ℕ) (n + 1) n ≫
      a3i_tensorProjection C D i j n =
    a3i_tensorProjection C D (i + 1) j (n + 1) ≫ (C.d (i + 1) i ▷ D.X j) := by
  apply mapBifunctor.hom_ext
  intro a b hab
  rw [← Category.assoc, mapBifunctor.ι_D₁, ← Category.assoc, a3i_ι_tensorProjection]
  cases a with
  | zero =>
    rw [mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by simp)]
    simp
  | succ a =>
    have hab' : a + b = n := by change a + 1 + b = n + 1 at hab; omega
    rw [mapBifunctor.d₁_eq _ _ _ _ (by simp) b n hab']
    change ((1 : ℤˣ) • ((C.d (a + 1) a ▷ D.X b) ≫ ιTensorObj C D a b n hab')) ≫
      a3i_tensorProjection C D i j n = _
    rw [one_smul, Category.assoc, a3i_ι_tensorProjection]
    by_cases ha : a = i
    · subst a
      have hb : b = j := by omega
      subst b
      simp
    · simp [ha]

open MonoidalCategory HomologicalComplex in
/-- Vertical differentiation followed by a bidegree projection.
IntersectionProductSE. -/
theorem a3i_tensor_D₂_projection {R : Type u} [CommRing R]
    (C D : ChainComplex (ModuleCat.{u} R) ℕ) (i j n : ℕ) (h : i + j = n) :
    mapBifunctor.D₂ C D (curriedTensor _) (ComplexShape.down ℕ) (n + 1) n ≫
      a3i_tensorProjection C D i j n =
    ((-1 : ℤˣ) ^ i) • (a3i_tensorProjection C D i (j + 1) (n + 1) ≫
      (C.X i ◁ D.d (j + 1) j)) := by
  apply mapBifunctor.hom_ext
  intro a b hab
  rw [← Category.assoc, mapBifunctor.ι_D₂, Linear.comp_units_smul,
    ← Category.assoc, a3i_ι_tensorProjection]
  cases b with
  | zero =>
    rw [mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by simp)]
    simp
  | succ b =>
    have hab' : a + b = n := by change a + (b + 1) = n + 1 at hab; omega
    rw [mapBifunctor.d₂_eq _ _ _ _ a (by simp) n hab']
    change (((-1 : ℤˣ) ^ a) • ((C.X a ◁ D.d (b + 1) b) ≫
      ιTensorObj C D a b n hab')) ≫ a3i_tensorProjection C D i j n = _
    rw [Linear.units_smul_comp, Category.assoc, a3i_ι_tensorProjection]
    by_cases ha : a = i
    · subst a
      have hb : b = j := by omega
      subst b
      simp
    · simp [ha]

open MonoidalCategory HomologicalComplex in
/-- The two adjacent bidegrees contributing to a tensor differential.
IntersectionProductSE. -/
theorem a3i_tensor_d_projection {R : Type u} [CommRing R]
    (C D : ChainComplex (ModuleCat.{u} R) ℕ) (i j n m : ℕ)
    (h : i + j = m) (hn : m + 1 = n) :
    (HomologicalComplex.tensorObj C D).d n m ≫ a3i_tensorProjection C D i j m =
      a3i_tensorProjection C D (i + 1) j n ≫ (C.d (i + 1) i ▷ D.X j) +
      ((-1 : ℤˣ) ^ i) • (a3i_tensorProjection C D i (j + 1) n ≫
        (C.X i ◁ D.d (j + 1) j)) := by
  subst n
  rw [mapBifunctor.d_eq, Preadditive.add_comp,
    a3i_tensor_D₁_projection C D i j m h, a3i_tensor_D₂_projection C D i j m h]

open HomologicalComplex in
/-- An element of a tensor degree vanishes when all its components vanish.
IntersectionProductSE. -/
theorem a3i_tensor_eq_zero {R : Type u} [CommRing R]
    (C D : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ)
    (x : (HomologicalComplex.tensorObj C D).X n)
    (hx : ∀ i j, i + j = n → a3i_tensorProjection C D i j n x = 0) : x = 0 := by
  have he := congrArg (fun f : (HomologicalComplex.tensorObj C D).X n ⟶
      (HomologicalComplex.tensorObj C D).X n => f.hom x)
    (a3i_tensor_sum_projection C D n)
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at he
  have hz : (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).attach,
      (ιTensorObj C D p.val.1 p.val.2 n
        (Finset.HasAntidiagonal.mem_antidiagonal.mp p.property))
        (a3i_tensorProjection C D p.val.1 p.val.2 n x)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    rw [hx _ _ (Finset.HasAntidiagonal.mem_antidiagonal.mp p.property)]
    exact map_zero _
  exact he.symm.trans hz

open MonoidalCategory HomologicalComplex in
set_option backward.isDefEq.respectTransparency false in
/-- The tensor augmentation is the degree-zero horizontal projection followed
by the module augmentation. IntersectionProductSE. -/
theorem a3i_tensorResolutionAugmentation_f {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) (P : ProjectiveResolution M)
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    (a3i_tensorResolutionAugmentation M P C).f n =
      a3i_tensorProjection P.complex C 0 n n ≫ (P.π.f 0 ▷ C.X n) := by
  apply mapBifunctor.hom_ext
  intro a b hab
  change ιTensorObj P.complex C a b n hab ≫
      ((HomologicalComplex.tensorHom P.π (𝟙 C)).f n ≫ (a3i_singleTensorDegreeIso M C n).hom) = _
  conv_rhs => rw [← Category.assoc, a3i_ι_tensorProjection]
  rw [← Category.assoc, ι_mapBifunctorMap, Category.assoc]
  cases a with
  | zero =>
    have hb : b = n := by simpa using hab
    subst b
    simp [a3i_singleTensorDegreeIso, singleObjXIsoOfEq]
  | succ a =>
    rw [P.π_f_succ]
    simp

open MonoidalCategory HomologicalComplex in
/-- The horizontal leading component of a boundary from one tensor summand.
IntersectionProductSE. -/
theorem a3i_tensor_boundary_same {R : Type u} [CommRing R]
    (C D : ChainComplex (ModuleCat.{u} R) ℕ) (k j n : ℕ) (h : k + j = n) :
    ιTensorObj C D (k + 1) j (n + 1) (by omega) ≫
      (HomologicalComplex.tensorObj C D).d (n + 1) n ≫
        a3i_tensorProjection C D k j n = C.d (k + 1) k ▷ D.X j := by
  rw [a3i_tensor_d_projection C D k j (n + 1) n h rfl,
    Preadditive.comp_add, Linear.comp_units_smul,
    ← Category.assoc, a3i_ι_tensorProjection,
    ← Category.assoc, a3i_ι_tensorProjection]
  simp

open MonoidalCategory HomologicalComplex in
/-- A boundary from horizontal degree `k + 1` has no components below `k`.
IntersectionProductSE. -/
theorem a3i_tensor_boundary_below {R : Type u} [CommRing R]
    (C D : ChainComplex (ModuleCat.{u} R) ℕ) (k j n : ℕ) (h : k + j = n)
    (i b : ℕ) (hib : i + b = n) (hik : i < k) :
    ιTensorObj C D (k + 1) j (n + 1) (by omega) ≫
      (HomologicalComplex.tensorObj C D).d (n + 1) n ≫
        a3i_tensorProjection C D i b n = 0 := by
  rw [a3i_tensor_d_projection C D i b (n + 1) n hib rfl,
    Preadditive.comp_add, Linear.comp_units_smul,
    ← Category.assoc, a3i_ι_tensorProjection,
    ← Category.assoc, a3i_ι_tensorProjection]
  simp [show k ≠ i by omega, show k + 1 ≠ i by omega]

open MonoidalCategory HomologicalComplex in
set_option backward.isDefEq.respectTransparency false in
/-- Positive horizontal summands vanish under the tensor augmentation.
IntersectionProductSE. -/
theorem a3i_tensorResolutionAugmentation_ι_succ {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) (P : ProjectiveResolution M)
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (k j n : ℕ) (h : k + 1 + j = n) :
    ιTensorObj P.complex C (k + 1) j n h ≫
      (a3i_tensorResolutionAugmentation M P C).f n = 0 := by
  rw [a3i_tensorResolutionAugmentation_f, ← Category.assoc, a3i_ι_tensorProjection]
  simp

open MonoidalCategory HomologicalComplex in
set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Cycles in the kernel of the tensor augmentation are boundaries in that
kernel. IntersectionProductSE. -/
theorem a3i_tensorResolution_kernel_lift {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) (P : ProjectiveResolution M)
    (D : ChainComplex (ModuleCat.{u} R) ℕ) (hD : ∀ j, Projective (D.X j))
    (n : ℕ) (x : (HomologicalComplex.tensorObj P.complex D).X n)
    (hc : ∀ t, (HomologicalComplex.tensorObj P.complex D).d n t x = 0)
    (ha : (a3i_tensorResolutionAugmentation M P D).f n x = 0) :
    ∃ y : (HomologicalComplex.tensorObj P.complex D).X (n + 1),
      (HomologicalComplex.tensorObj P.complex D).d (n + 1) n y = x ∧
      (a3i_tensorResolutionAugmentation M P D).f (n + 1) y = 0 := by
  let T := HomologicalComplex.tensorObj P.complex D
  let A := a3i_tensorResolutionAugmentation M P D
  have aux : ∀ l k : ℕ, k + l = n + 1 → ∀ z : T.X n,
      (∀ t, T.d n t z = 0) → A.f n z = 0 →
      (∀ i j, i + j = n → i < k → a3i_tensorProjection P.complex D i j n z = 0) →
      ∃ y : T.X (n + 1), T.d (n + 1) n y = z ∧ A.f (n + 1) y = 0 := by
    intro l
    induction l with
    | zero =>
      intro k hk z _ _ hz
      have hzero : z = 0 := a3i_tensor_eq_zero P.complex D n z
        (fun i j hij => hz i j hij (by omega))
      subst z
      exact ⟨0, map_zero _, map_zero _⟩
    | succ l ih =>
      intro k hk z hzc hza hz
      let j := n - k
      have hkj : k + j = n := by dsimp [j]; omega
      letI := hD j
      obtain ⟨u, hu⟩ : ∃ u : (P.complex.X (k + 1) ⊗ D.X j : ModuleCat R),
          (P.complex.d (k + 1) k ▷ D.X j) u =
            a3i_tensorProjection P.complex D k j n z := by
        cases k with
        | zero =>
          have he := Module.Flat.rTensor_shortComplex_exact (D.X j) _ P.exact₀
          apply (ShortComplex.moduleCat_exact_iff _).mp he
          change (P.π.f 0 ▷ D.X j) (a3i_tensorProjection P.complex D 0 j n z) = 0
          have hj : j = n := by omega
          subst j
          dsimp only [A] at hza
          rw [a3i_tensorResolutionAugmentation_f] at hza
          change (P.π.f 0 ▷ D.X n) (a3i_tensorProjection P.complex D 0 n n z) = 0 at hza
          simpa only [Nat.sub_zero] using hza
        | succ k =>
          have he := Module.Flat.rTensor_shortComplex_exact (D.X j) _ (P.exact_succ k)
          apply (ShortComplex.moduleCat_exact_iff _).mp he
          change (P.complex.d (k + 1) k ▷ D.X j)
            (a3i_tensorProjection P.complex D (k + 1) j n z) = 0
          have hp := ConcreteCategory.congr_hom
            (a3i_tensor_d_projection P.complex D k j n (n - 1)
              (by omega) (by omega)) z
          have hzv := hz k (j + 1) (by omega) (by omega)
          have hzc' := hzc (n - 1)
          change a3i_tensorProjection P.complex D k j (n - 1) (T.d n (n - 1) z) =
            (P.complex.d (k + 1) k ▷ D.X j)
              (a3i_tensorProjection P.complex D (k + 1) j n z) +
            ((-1 : ℤˣ) ^ k) • ((P.complex.X k ◁ D.d (j + 1) j)
              (a3i_tensorProjection P.complex D k (j + 1) n z)) at hp
          rw [hzc', map_zero, hzv, map_zero, smul_zero, add_zero] at hp
          exact hp.symm
      let y₀ : T.X (n + 1) := ιTensorObj P.complex D (k + 1) j (n + 1) (by omega) u
      have hy₀ : A.f (n + 1) y₀ = 0 := by
        exact ConcreteCategory.congr_hom
          (a3i_tensorResolutionAugmentation_ι_succ M P D k j (n + 1) (by omega)) u
      have hdy₀ : A.f n (T.d (n + 1) n y₀) = 0 := by
        have hh := ConcreteCategory.congr_hom (A.comm (n + 1) n) y₀
        change (a3c_tensC M D).d (n + 1) n (A.f (n + 1) y₀) =
          A.f n (T.d (n + 1) n y₀) at hh
        rw [hy₀, map_zero] at hh
        exact hh.symm
      have hzc' : ∀ t, T.d n t (z - T.d (n + 1) n y₀) = 0 := by
        intro t
        rw [map_sub, hzc]
        have hh := ConcreteCategory.congr_hom (T.d_comp_d (n + 1) n t) y₀
        change T.d n t (T.d (n + 1) n y₀) = 0 at hh
        rw [hh, sub_self]
      have hza' : A.f n (z - T.d (n + 1) n y₀) = 0 := by
        rw [map_sub, hza, hdy₀, sub_self]
      have hz' : ∀ i b, i + b = n → i < k + 1 →
          a3i_tensorProjection P.complex D i b n (z - T.d (n + 1) n y₀) = 0 := by
        intro i b hib hik
        rw [map_sub]
        by_cases hi : i = k
        · subst i
          have hb : b = j := by omega
          subst b
          have hh := ConcreteCategory.congr_hom
            (a3i_tensor_boundary_same P.complex D k j n hkj) u
          change a3i_tensorProjection P.complex D k j n (T.d (n + 1) n y₀) =
            (P.complex.d (k + 1) k ▷ D.X j) u at hh
          rw [hh, hu, sub_self]
        · have hil : i < k := by omega
          rw [hz i b hib hil]
          have hh := ConcreteCategory.congr_hom
            (a3i_tensor_boundary_below P.complex D k j n hkj i b hib hil) u
          change a3i_tensorProjection P.complex D i b n (T.d (n + 1) n y₀) = 0 at hh
          rw [hh, sub_self]
      obtain ⟨y, hy, hya⟩ := ih (k + 1) (by omega)
        (z - T.d (n + 1) n y₀) hzc' hza' hz'
      refine ⟨y + y₀, ?_, ?_⟩
      · rw [map_add, hy, sub_add_cancel]
      · rw [map_add, hya, hy₀, add_zero]
  exact aux (n + 1) 0 (by omega) x hc ha (fun i _ _ hi => (Nat.not_lt_zero i hi).elim)

/-- Surjectivity on cycles and reflection of boundaries imply a
quasi-isomorphism of module short complexes. IntersectionProductSE. -/
theorem a3i_shortComplex_quasiIso_of_cycles {R : Type u} [CommRing R]
    {S T : ShortComplex (ModuleCat.{u} R)} (f : S ⟶ T)
    (hcycles : ∀ y : T.X₂, T.g y = 0 →
      ∃ x : S.X₂, S.g x = 0 ∧ f.τ₂ x = y)
    (hboundaries : ∀ x : S.X₂, S.g x = 0 →
      (∃ y : T.X₁, T.f y = f.τ₂ x) → ∃ z : S.X₁, S.f z = x) :
    ShortComplex.QuasiIso f := by
  have liftCycle (U : ShortComplex (ModuleCat.{u} R)) (x : U.X₂) (hx : U.g x = 0) :
      ∃ c : U.cycles, U.iCycles c = x := by
    exact (ShortComplex.moduleCat_exact_iff _).mp
      (ShortComplex.exact_of_f_is_kernel
        (ShortComplex.mk U.iCycles U.g U.iCycles_g) U.cyclesIsKernel) x hx
  have liftBoundary (U : ShortComplex (ModuleCat.{u} R)) (c : U.cycles)
      (hc : U.homologyπ c = 0) : ∃ x : U.X₁, U.toCycles x = c := by
    exact (ShortComplex.moduleCat_exact_iff _).mp
      (ShortComplex.exact_of_g_is_cokernel
        (ShortComplex.mk U.toCycles U.homologyπ U.toCycles_comp_homologyπ)
        U.homologyIsCokernel) c hc
  rw [ShortComplex.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  constructor
  · apply (injective_iff_map_eq_zero (ShortComplex.homologyMap f).hom).mpr
    intro v hv
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance v
    have hzero : T.homologyπ (ShortComplex.cyclesMap f c) = 0 := by
      have hh := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality f) c
      exact hh.symm.trans hv
    obtain ⟨y, hy⟩ := liftBoundary T _ hzero
    have hcx : S.g (S.iCycles c) = 0 := ConcreteCategory.congr_hom S.iCycles_g c
    have hy' : T.f y = f.τ₂ (S.iCycles c) := by
      calc
        T.f y = T.iCycles (T.toCycles y) :=
          (ConcreteCategory.congr_hom T.toCycles_i y).symm
        _ = T.iCycles (ShortComplex.cyclesMap f c) := congrArg T.iCycles hy
        _ = f.τ₂ (S.iCycles c) :=
          ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i f) c
    obtain ⟨z, hz⟩ := hboundaries _ hcx ⟨y, hy'⟩
    have hz' : S.toCycles z = c := by
      apply (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance
      exact (ConcreteCategory.congr_hom S.toCycles_i z).trans hz
    rw [← hz']
    exact ConcreteCategory.congr_hom S.toCycles_comp_homologyπ z
  · intro v
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective T.homologyπ).mp inferInstance v
    obtain ⟨x, hx, hfx⟩ := hcycles (T.iCycles c)
      (ConcreteCategory.congr_hom T.iCycles_g c)
    obtain ⟨c', hc'⟩ := liftCycle S x hx
    have hc : ShortComplex.cyclesMap f c' = c := by
      apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
      exact (ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i f) c').trans
        ((congrArg f.τ₂ hc').trans hfx)
    refine ⟨S.homologyπ c', ?_⟩
    exact (ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality f) c').trans
      (congrArg T.homologyπ hc)

/-- For a natural chain complex, the outgoing differential detects cycles.
IntersectionProductSE. -/
theorem a3i_chain_cycle_all {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) (x : C.X n)
    (hx : C.d n (n - 1) x = 0) : ∀ t, C.d n t x = 0 := by
  intro t
  by_cases ht : t = n - 1
  · subst t
    exact hx
  · rw [C.shape n t (by change ¬t + 1 = n; omega)]
    rfl

/-- A surjective chain map with acyclic kernel is a quasi-isomorphism,
expressed through lifts of kernel cycles. IntersectionProductSE. -/
theorem a3i_chain_quasiIso_of_kernel_lift {R : Type u} [CommRing R]
    {C D : ChainComplex (ModuleCat.{u} R) ℕ} (f : C ⟶ D)
    (hs : ∀ n, Function.Surjective (f.f n))
    (hk : ∀ n (x : C.X n), (∀ t, C.d n t x = 0) → f.f n x = 0 →
      ∃ y : C.X (n + 1), C.d (n + 1) n y = x ∧ f.f (n + 1) y = 0) :
    QuasiIso f := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff' f (n + 1) n (n - 1) (by simp) (by cases n <;> simp)]
  apply a3i_shortComplex_quasiIso_of_cycles
  · intro y hy
    change D.d n (n - 1) y = 0 at hy
    obtain ⟨z, hz⟩ := hs n y
    change ∃ x : C.X n, C.d n (n - 1) x = 0 ∧ f.f n x = y
    cases n with
    | zero =>
      refine ⟨z, ?_, hz⟩
      rw [C.shape 0 0 (by simp)]
      rfl
    | succ n =>
      have hc : ∀ t, C.d n t (C.d (n + 1) n z) = 0 := fun t =>
        ConcreteCategory.congr_hom (C.d_comp_d (n + 1) n t) z
      have hf : f.f n (C.d (n + 1) n z) = 0 := by
        have hh := ConcreteCategory.congr_hom (f.comm (n + 1) n) z
        change D.d (n + 1) n (f.f (n + 1) z) = f.f n (C.d (n + 1) n z) at hh
        rw [hz] at hh
        exact hh.symm.trans hy
      obtain ⟨w, hw, hfw⟩ := hk n _ hc hf
      refine ⟨z - w, ?_, ?_⟩
      · change C.d (n + 1) n (z - w) = 0
        rw [map_sub, hw, sub_self]
      · rw [map_sub, hz, hfw, sub_zero]
  · intro x hx hb
    change C.X n at x
    change C.d n (n - 1) x = 0 at hx
    obtain ⟨y, hy⟩ := hb
    change D.d (n + 1) n y = f.f n x at hy
    obtain ⟨z, hz⟩ := hs (n + 1) y
    have hxc := a3i_chain_cycle_all C n x hx
    have hc : ∀ t, C.d n t (x - C.d (n + 1) n z) = 0 := by
      intro t
      rw [map_sub, hxc]
      have hh := ConcreteCategory.congr_hom (C.d_comp_d (n + 1) n t) z
      change C.d n t (C.d (n + 1) n z) = 0 at hh
      rw [hh, sub_self]
    have hf : f.f n (x - C.d (n + 1) n z) = 0 := by
      rw [map_sub]
      have hh := ConcreteCategory.congr_hom (f.comm (n + 1) n) z
      change D.d (n + 1) n (f.f (n + 1) z) = f.f n (C.d (n + 1) n z) at hh
      rw [hz, hy] at hh
      rw [← hh, sub_self]
    obtain ⟨w, hw, _⟩ := hk n _ hc hf
    refine ⟨w + z, ?_⟩
    change C.d (n + 1) n (w + z) = x
    rw [map_add, hw, sub_add_cancel]

open MonoidalCategory HomologicalComplex in
set_option backward.isDefEq.respectTransparency false in
/-- Each component of the tensor augmentation is surjective.
IntersectionProductSE. -/
theorem a3i_tensorResolutionAugmentation_surjective {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) (P : ProjectiveResolution M)
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    Function.Surjective ((a3i_tensorResolutionAugmentation M P C).f n) := by
  have he : Epi (P.π.f 0 ▷ C.X n) := inferInstance
  intro y
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (P.π.f 0 ▷ C.X n)).mp he y
  refine ⟨ιTensorObj P.complex C 0 n n (by simp) x, ?_⟩
  have hh : ιTensorObj P.complex C 0 n n (by simp) ≫
      (a3i_tensorResolutionAugmentation M P C).f n = P.π.f 0 ▷ C.X n := by
    rw [a3i_tensorResolutionAugmentation_f, ← Category.assoc, a3i_ι_tensorProjection]
    simp
  exact (ConcreteCategory.congr_hom hh x).trans hx

/-- Tensoring a resolution augmentation with a complex of projective modules
is a quasi-isomorphism. IntersectionProductSE. -/
theorem a3i_tensorResolutionAugmentation_quasiIso {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) (P : ProjectiveResolution M)
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (hC : ∀ j, Projective (C.X j)) :
    QuasiIso (a3i_tensorResolutionAugmentation M P C) :=
  a3i_chain_quasiIso_of_kernel_lift (a3i_tensorResolutionAugmentation M P C)
    (a3i_tensorResolutionAugmentation_surjective M P C)
    (a3i_tensorResolution_kernel_lift M P C hC)

/-- IntersectionProductLoc2 S2b: tensoring two projective resolutions computes Tor. -/
theorem a3i_resolutions_euler {R : Type u} [CommRing R] (M N : ModuleCat.{u} R)
    (P : ProjectiveResolution M) (Q : ProjectiveResolution N) (m : ℕ) :
    a3i_complexEuler m (HomologicalComplex.tensorObj P.complex Q.complex) =
      a3s_chi m M N := by
  letI : QuasiIso (a3i_tensorResolutionAugmentation M P Q.complex) :=
    a3i_tensorResolutionAugmentation_quasiIso M P Q.complex (fun j => Q.projective j)
  rw [a3i_tor_eq_euler M N Q m]
  exact a3i_complexEuler_eq_of_quasiIso (a3i_tensorResolutionAugmentation M P Q.complex) m


end HodgeLean.Adapters
