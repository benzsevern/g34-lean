module

public import HodgeLean.Adapters.IntersectionProductLocalAssemblyConeConnectingMaps

@[expose] public section

/-! # Local intersection assembly: ColumnIntervals

Declarations extracted in their original order from `IntersectionProductLocalAssembly`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeLean.Adapters

universe u v w x

open CategoryTheory.ComposableArrows in
/-- IntersectionProductSV: spectral intervals starting below zero compute the chain homology of the upper column level. -/
def a3sv_totalColumnIntervalHomologyIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q : ℤ) (hpq : p ≤ q) (hp : p ≤ 0) (i : ℕ) :
    ((a3sv_totalColumnSpectralObject K).H (-(i : ℤ))).obj (mk₁ (homOfLE hpq)) ≅
      ((a3sv_totalColumnFunctor K).obj q.toNat).homology i := by
  let F := (show Monotone Int.toNat from fun _ _ h => Int.toNat_le_toNat h).functor ⋙
    a3sv_totalColumnFunctor K ⋙ ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} B)
  have hz : IsZero (F.obj p) := by
    change IsZero ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} B)).obj
      ((a3sv_totalColumnFunctor K).obj p.toNat))
    rw [Int.toNat_eq_zero.mpr hp]
    apply (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} B)).map_isZero
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.Hom.ext
    funext j
    have hzj : IsZero (((a3sv_totalColumnFunctor K).obj 0).X j) := by
      apply ModuleCat.isZero_iff_subsingleton.mpr
      change Subsingleton (a3sv_totalColumnFiltration K j 0)
      rw [(a3sv_totalColumnFiltration_endpoints K j).1]
      infer_instance
    exact hzj.eq_of_src _ _
  exact a3sv_spectralIntervalFromZeroIso F (homOfLE hpq) hz (-(i : ℤ)) ≪≫
    ((a3sv_totalColumnFunctor K).obj q.toNat).extendHomologyIso
      ComplexShape.embeddingDownNat (by rfl)

/-- IntersectionProductSV: the filtration functor and the explicit column complex have the same terms and differentials. -/
def a3sv_totalColumnFunctorObjIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p : ℕ) :
    (a3sv_totalColumnFunctor K).obj p ≅ a3sv_totalColumnComplex K p :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    rfl)

/-- IntersectionProductSV: the column-complex comparison is the identity in every degree. -/
theorem a3sv_totalColumnFunctorObjIso_hom_f {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p i : ℕ) :
    (a3sv_totalColumnFunctorObjIso K p).hom.f i =
      𝟙 (ModuleCat.of B (a3sv_totalColumnFiltration K i p)) := rfl

/-- IntersectionProductSV: each component of a column filtration transition is the inclusion of the corresponding submodules. -/
theorem a3sv_totalColumnFunctor_map_f {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q : ℕ) (hpq : p ≤ q) (i : ℕ) :
    ((a3sv_totalColumnFunctor K).map (homOfLE hpq)).f i =
      ModuleCat.ofHom (Submodule.inclusion ((a3sv_totalColumnFiltration K i).monotone hpq)) := rfl

/-- IntersectionProductSV: the cokernel of a consecutive column-filtration
transition is the newly adjoined bicomplex summand in each total degree. -/
def a3sv_totalColumnTransitionCokernelIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q i : ℕ) (h : p + q = i) :
    cokernel (((a3sv_totalColumnFunctor K).map
      (homOfLE (Nat.le_succ p))).f i) ≅ (K.X p).X q := by
  let f := ((a3sv_totalColumnFunctor K).map
    (homOfLE (Nat.le_succ p))).f i
  let g : ((a3sv_totalColumnFunctor K).obj (p + 1)).X i ⟶ (K.X p).X q :=
    a3sv_totalColumnProjectionRestrict K p q i h
  have hfg : LinearMap.range f.hom = LinearMap.ker g.hom := by
    dsimp [f, g, a3sv_totalColumnFunctor, a3sv_submoduleComplexFunctor,
      a3sv_submoduleComplexMap, a3sv_submoduleComplex]
    exact (Submodule.range_inclusion _ _ _).trans
      (a3sv_totalColumnProjectionRestrict_ker K p q i h).symm
  let e : (↥(((a3sv_totalColumnFunctor K).obj (p + 1)).X i) ⧸
      LinearMap.range f.hom) ≃ₗ[B] (K.X p).X q :=
    (Submodule.quotEquivOfEq _ _ hfg).trans
      (g.hom.quotKerEquivOfSurjective
        (a3sv_totalColumnProjectionRestrict_surjective K p q i h))
  exact ModuleCat.cokernelIsoRangeQuotient _ ≪≫
    e.toModuleIso

/-- IntersectionProductSV: the consecutive-transition cokernel comparison is
induced by projection onto the newly adjoined column. -/
theorem a3sv_totalColumnTransitionCokernelIso_π {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q i : ℕ) (h : p + q = i) :
    cokernel.π (((a3sv_totalColumnFunctor K).map
      (homOfLE (Nat.le_succ p))).f i) ≫
        (a3sv_totalColumnTransitionCokernelIso K p q i h).hom =
      a3sv_totalColumnProjectionRestrict K p q i h := by
  dsimp only [a3sv_totalColumnTransitionCokernelIso]
  rw [Iso.trans_hom, ← Category.assoc,
    ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- IntersectionProductSV: below the new column, consecutive filtration
transitions have zero cokernel components. -/
theorem a3sv_totalColumnTransitionCokernel_isZero_of_lt
    {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p i : ℕ) (hi : i < p) :
    IsZero ((cokernel ((a3sv_totalColumnFunctor K).map
      (homOfLE (Nat.le_succ p)))).X i) := by
  have hp : a3sv_totalColumnFiltration K i p = ⊤ := by
    apply le_antisymm le_top
    rw [← (a3sv_totalColumnFiltration_endpoints K i).2]
    exact (a3sv_totalColumnFiltration K i).monotone (by omega)
  have hepi : Epi (((a3sv_totalColumnFunctor K).map
      (homOfLE (Nat.le_succ p))).f i) := by
    rw [a3sv_totalColumnFunctor_map_f K p (p + 1) (Nat.le_succ p) i]
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro x
    dsimp [a3sv_totalColumnFunctor, a3sv_submoduleComplexFunctor,
      a3sv_submoduleComplex] at x ⊢
    refine ⟨⟨x.val, ?_⟩, ?_⟩
    · rw [hp]
      trivial
    · apply Subtype.ext
      rfl
  exact IsZero.of_iso (isZero_cokernel_of_epi
      (((a3sv_totalColumnFunctor K).map
        (homOfLE (Nat.le_succ p))).f i))
    (PreservesCokernel.iso
      (HomologicalComplex.eval (ModuleCat.{u} B) (ComplexShape.down ℕ) i)
      ((a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p))))

/-- IntersectionProductSV: the cokernel of two consecutive column complexes,
reindexed so degree `q` is total degree `p + q`. -/
def a3sv_totalColumnCokernelComplex {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p : ℕ) :
    ChainComplex (ModuleCat.{u} B) ℕ := by
  let C := cokernel ((a3sv_totalColumnFunctor K).map
    (homOfLE (Nat.le_succ p)))
  exact
    { X := fun q => C.X (p + q)
      d := fun q r => C.d (p + q) (p + r)
      shape := by
        intro q r hqr
        apply C.shape
        intro hsum
        apply hqr
        change r + 1 = q
        change p + r + 1 = p + q at hsum
        omega
      d_comp_d' := by
        intro q r s _ _
        exact C.d_comp_d (p + q) (p + r) (p + s) }

/-- IntersectionProductSV: one bicomplex column with the vertical sign used by
the total-complex convention. -/
def a3sv_signedColumn {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p : ℕ) :
    ChainComplex (ModuleCat.{u} B) ℕ where
  X := (K.X p).X
  d q r := (ComplexShape.down ℕ).ε p • (K.X p).d q r
  shape q r h := by rw [(K.X p).shape q r h, smul_zero]
  d_comp_d' q r s hqr hrs := by
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, ← smul_smul,
      (K.X p).d_comp_d q r s, smul_zero]

/-- IntersectionProductSV: on the newly adjoined column, the total differential
followed by column projection is the signed vertical differential. -/
theorem a3sv_ιTotal_d_totalColumnProjection {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q r : ℕ) (hqr : (ComplexShape.down ℕ).Rel q r) :
    HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) p q (p + q) rfl ≫
        (HomologicalComplex₂.total K (ComplexShape.down ℕ)).d (p + q) (p + r) ≫
        a3sv_totalColumnProjection K p r (p + r) rfl =
      (ComplexShape.down ℕ).ε p • (K.X p).d q r := by
  change r + 1 = q at hqr
  rw [← Category.assoc]
  change (_ ≫ (HomologicalComplex₂.D₁ K (ComplexShape.down ℕ) (p + q) (p + r) +
    HomologicalComplex₂.D₂ K (ComplexShape.down ℕ) (p + q) (p + r))) ≫ _ = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂, Preadditive.add_comp]
  cases p with
  | zero =>
      rw [HomologicalComplex₂.d₁_eq_zero K (ComplexShape.down ℕ) 0 q (0 + r) (by simp)]
      rw [HomologicalComplex₂.d₂_eq K (ComplexShape.down ℕ) 0 hqr (0 + r) (by simp)]
      simp [a3sv_ιTotal_totalColumnProjection]
  | succ p =>
      rw [HomologicalComplex₂.d₁_eq K (ComplexShape.down ℕ) (i₁' := p) (by simp) q
        (p + 1 + r) (by change p + q = p + 1 + r; omega)]
      rw [HomologicalComplex₂.d₂_eq K (ComplexShape.down ℕ) (p + 1) hqr
        (p + 1 + r) (by simp)]
      simp only [Linear.units_smul_comp, Category.assoc]
      rw [a3sv_ιTotal_totalColumnProjection_eq_zero K p q (p + 1) r
        (p + 1 + r) (by omega) rfl (by omega), comp_zero, smul_zero, zero_add]
      rw [a3sv_ιTotal_totalColumnProjection, Category.comp_id]
      rfl

/-- IntersectionProductSV: the adjacent lower column of the total differential
is the horizontal differential of the bicomplex. -/
theorem a3sv_ιTotal_d_lowerColumnProjection {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) (p + 1) q (p + 1 + q) rfl ≫
        (HomologicalComplex₂.total K (ComplexShape.down ℕ)).d (p + 1 + q) (p + q) ≫
        a3sv_totalColumnProjection K p q (p + q) rfl =
      (K.d (p + 1) p).f q := by
  rw [← Category.assoc]
  change (_ ≫ (HomologicalComplex₂.D₁ K (ComplexShape.down ℕ) (p + 1 + q) (p + q) +
    HomologicalComplex₂.D₂ K (ComplexShape.down ℕ) (p + 1 + q) (p + q))) ≫ _ = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂, Preadditive.add_comp]
  rw [HomologicalComplex₂.d₁_eq K (ComplexShape.down ℕ) (i₁' := p) (by simp) q
    (p + q) rfl]
  cases q with
  | zero =>
      rw [HomologicalComplex₂.d₂_eq_zero K (ComplexShape.down ℕ) (p + 1) 0 (p + 0)
        (by simp)]
      simp [a3sv_ιTotal_totalColumnProjection]
  | succ q =>
      rw [HomologicalComplex₂.d₂_eq K (ComplexShape.down ℕ) (p + 1)
        (show (ComplexShape.down ℕ).Rel (q + 1) q by rfl)
        (p + (q + 1)) (by change p + 1 + q = p + (q + 1); omega)]
      simp only [Linear.units_smul_comp, Category.assoc]
      rw [a3sv_ιTotal_totalColumnProjection_eq_zero K (p + 1) q p (q + 1)
        (p + (q + 1)) (by omega) rfl (by omega), comp_zero, smul_zero, add_zero]
      rw [a3sv_ιTotal_totalColumnProjection, Category.comp_id]
      simp

/-- IntersectionProductSV: on vertical cycles, the total differential of a
column summand is precisely its horizontal differential. -/
theorem a3sv_iCycles_ιTotal_d {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    (K.X (p + 1)).iCycles q ≫
      HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) (p + 1) q (p + 1 + q) rfl ≫
        (HomologicalComplex₂.total K (ComplexShape.down ℕ)).d (p + 1 + q) (p + q) =
      (K.X (p + 1)).iCycles q ≫ (K.d (p + 1) p).f q ≫
        HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) p q (p + q) rfl := by
  change _ ≫ _ ≫ (HomologicalComplex₂.D₁ K (ComplexShape.down ℕ) (p + 1 + q) (p + q) +
    HomologicalComplex₂.D₂ K (ComplexShape.down ℕ) (p + 1 + q) (p + q)) = _
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂, Preadditive.comp_add]
  rw [HomologicalComplex₂.d₁_eq K (ComplexShape.down ℕ) (i₁' := p) (by simp) q
    (p + q) rfl]
  cases q with
  | zero =>
      rw [HomologicalComplex₂.d₂_eq_zero K (ComplexShape.down ℕ) (p + 1) 0 (p + 0)
        (by simp)]
      simp
  | succ q =>
      rw [HomologicalComplex₂.d₂_eq K (ComplexShape.down ℕ) (p + 1)
        (show (ComplexShape.down ℕ).Rel (q + 1) q by rfl)
        (p + (q + 1)) (by change p + 1 + q = p + (q + 1); omega)]
      simp [Linear.comp_units_smul, ← Category.assoc]

/-- IntersectionProductSV: the differential of a lifted vertical cycle is its
horizontal differential lifted into the same filtration term. -/
theorem a3sv_iCycles_totalColumnSummandInclusion_d {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (b p q : ℕ)
    (hp : p + 1 < b) :
    (K.X (p + 1)).iCycles q ≫
      a3sv_totalColumnSummandInclusion K b (p + 1) q (p + 1 + q) hp rfl ≫
        ((a3sv_totalColumnFunctor K).obj b).d (p + 1 + q) (p + q) =
      (K.X (p + 1)).iCycles q ≫ (K.d (p + 1) p).f q ≫
        a3sv_totalColumnSummandInclusion K b p q (p + q) (by omega) rfl := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (a3sv_iCycles_ιTotal_d K p q) x

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: vertical cycles in the zeroth column have zero total differential. -/
theorem a3sv_iCycles_zeroColumn_d {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (q : ℕ) :
    (K.X 0).iCycles q ≫
      HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ) 0 q (0 + q) rfl ≫
      (HomologicalComplex₂.total K (ComplexShape.down ℕ)).d (0 + q) (0 + q - 1) = 0 := by
  cases q with
  | zero => simp
  | succ q =>
    change _ ≫ _ ≫ (HomologicalComplex₂.D₁ K (ComplexShape.down ℕ) (0 + (q + 1)) (0 + (q + 1) - 1) +
      HomologicalComplex₂.D₂ K (ComplexShape.down ℕ) (0 + (q + 1)) (0 + (q + 1) - 1)) = _
    rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
      HomologicalComplex₂.ι_D₂, Preadditive.comp_add]
    rw [HomologicalComplex₂.d₁_eq_zero K (ComplexShape.down ℕ) 0 (q + 1) (0 + (q + 1) - 1) (by simp)]
    rw [HomologicalComplex₂.d₂_eq K (ComplexShape.down ℕ) 0
      (show (ComplexShape.down ℕ).Rel (q + 1) q by rfl) (0 + (q + 1) - 1)
      (by change 0 + q = 0 + (q + 1) - 1; omega)]
    simp [Linear.comp_units_smul, ← Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: a vertical cycle in a positive column represents
a cycle in that column's consecutive filtration quotient. -/
theorem a3sv_columnQuotient_cycle {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    let g := (a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ (p + 1)))
    (K.X (p + 1)).iCycles q ≫
      a3sv_totalColumnSummandInclusion K (p + 2) (p + 1) q (p + 1 + q) (by omega) rfl ≫
      (cokernel.π g).f (p + 1 + q) ≫ (cokernel g).d (p + 1 + q) (p + q) = 0 := by
  dsimp only
  let g := (a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ (p + 1)))
  rw [(cokernel.π g).comm]
  rw [reassoc_of% (a3sv_iCycles_totalColumnSummandInclusion_d K (p + 2) p q (by omega))]
  have hinc : a3sv_totalColumnSummandInclusion K (p + 2) p q (p + q) (by omega) rfl =
      a3sv_totalColumnSummandInclusion K (p + 1) p q (p + q) (by omega) rfl ≫
        g.f (p + q) := by
    rfl
  have hg : g.f (p + q) ≫ (cokernel.π g).f (p + q) = 0 :=
    congrArg (fun t => t.f (p + q)) (cokernel.condition g)
  rw [hinc]
  simp only [Category.assoc, hg, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: vertical cycles in any column descend to cycles
in the corresponding consecutive filtration quotient. -/
theorem a3sv_columnQuotient_cycle_all {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    let g := (a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p))
    (K.X p).iCycles q ≫
      a3sv_totalColumnSummandInclusion K (p + 1) p q (p + q) (by omega) rfl ≫
      (cokernel.π g).f (p + q) ≫ (cokernel g).d (p + q) (p + q - 1) = 0 := by
  cases p with
  | zero =>
    dsimp only
    let g := (a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ 0))
    have hh : (K.X 0).iCycles q ≫
        a3sv_totalColumnSummandInclusion K 1 0 q (0 + q) (by omega) rfl ≫
        ((a3sv_totalColumnFunctor K).obj 1).d (0 + q) (0 + q - 1) = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact ConcreteCategory.congr_hom (a3sv_iCycles_zeroColumn_d K q) x
    rw [(cokernel.π g).comm, reassoc_of% hh, zero_comp]
  | succ p =>
    dsimp only
    rw [show p.succ + q - 1 = p + q by omega]
    exact a3sv_columnQuotient_cycle K p q

/-- IntersectionProductSV: the canonical map from vertical cycles to cycles
of a consecutive column-filtration quotient. -/
def a3sv_columnQuotientCycles {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    (K.X p).cycles q ⟶
      (cokernel ((a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p)))).cycles (p + q) :=
  (cokernel ((a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p)))).liftCycles
    ((K.X p).iCycles q ≫
      a3sv_totalColumnSummandInclusion K (p + 1) p q (p + q) (by omega) rfl ≫
      (cokernel.π ((a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p)))).f (p + q))
    (p + q - 1)
    (by cases h : p + q <;> simp [ChainComplex.next_nat_zero, ChainComplex.next_nat_succ])
    (by simpa only [Category.assoc] using a3sv_columnQuotient_cycle_all K p q)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: on vertical cycle representatives, the connecting
map of consecutive column quotients is the horizontal homology differential. -/
theorem a3sv_columnQuotientCycles_delta {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    let f := (a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p))
    let g := (a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ (p + 1)))
    a3sv_columnQuotientCycles K (p + 1) q ≫ (cokernel g).homologyπ (p + 1 + q) ≫
        (a3sv_cokernelCompShortComplex_shortExact f g).δ (p + 1 + q) (p + q)
          (by change p + q + 1 = p + 1 + q; omega) =
      HomologicalComplex.cyclesMap (K.d (p + 1) p) q ≫
        a3sv_columnQuotientCycles K p q ≫ (cokernel f).homologyπ (p + q) := by
  dsimp only
  let f := (a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p))
  let g := (a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ (p + 1)))
  simpa only [Category.assoc] using
    (a3sv_cokernelComp_delta_representatives f g (p + 1 + q) (p + q)
      (by change p + q + 1 = p + 1 + q; omega)
      (a3sv_columnQuotientCycles K (p + 1) q)
      (HomologicalComplex.cyclesMap (K.d (p + 1) p) q ≫ a3sv_columnQuotientCycles K p q)
      ((K.X (p + 1)).iCycles q ≫
        a3sv_totalColumnSummandInclusion K (p + 2) (p + 1) q (p + 1 + q) (by omega) rfl)
      ((K.X (p + 1)).iCycles q ≫ (K.d (p + 1) p).f q ≫
        a3sv_totalColumnSummandInclusion K (p + 1) p q (p + q) (by omega) rfl)
      (by simp only [f, g, a3sv_columnQuotientCycles, HomologicalComplex.liftCycles_i,
        Category.assoc])
      (by simp only [f, g, a3sv_columnQuotientCycles, Category.assoc,
        HomologicalComplex.liftCycles_i, HomologicalComplex.cyclesMap_i_assoc])
      (by
        simp only [Category.assoc]
        rw [a3sv_iCycles_totalColumnSummandInclusion_d]
        rfl))

/-- IntersectionProductSV: projection from a successive filtration term
intertwines its total differential with the signed vertical differential. -/
theorem a3sv_totalColumnProjectionRestrict_d {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q r : ℕ) (hqr : (ComplexShape.down ℕ).Rel q r) :
    (a3sv_totalColumnComplex K (p + 1)).d (p + q) (p + r) ≫
        a3sv_totalColumnProjectionRestrict K p r (p + r) rfl =
      a3sv_totalColumnProjectionRestrict K p q (p + q) rfl ≫
        (a3sv_signedColumn K p).d q r := by
  dsimp [a3sv_totalColumnComplex, a3sv_submoduleComplex]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hxmem : x.val ∈ a3sv_totalColumnFiltration K (p + q) p ⊔
      LinearMap.range (HomologicalComplex₂.ιTotal K
        (ComplexShape.down ℕ) p q (p + q) rfl).hom := by
    rw [← a3sv_totalColumnFiltration_succ K p q (p + q) rfl]
    exact x.property
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hxmem
  obtain ⟨w, rfl⟩ := hz
  have hy' : y ∈ a3sv_totalColumnFiltration K (p + q) (p + 1) :=
    (a3sv_totalColumnFiltration K (p + q)).monotone (Nat.le_succ p) hy
  have hz' : (HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ)
      p q (p + q) rfl).hom w ∈ a3sv_totalColumnFiltration K (p + q) (p + 1) := by
    rw [a3sv_totalColumnFiltration_succ K p q (p + q) rfl]
    exact Submodule.mem_sup_right ⟨w, rfl⟩
  let y' : a3sv_totalColumnFiltration K (p + q) (p + 1) := ⟨y, hy'⟩
  let z' : a3sv_totalColumnFiltration K (p + q) (p + 1) :=
    ⟨(HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ)
      p q (p + q) rfl).hom w, hz'⟩
  have hx : x = y' + z' := by
    apply Subtype.ext
    exact hyz.symm
  subst x
  simp only [map_add]
  dsimp [y', z']
  congr 1
  · change (a3sv_totalColumnProjection K p r (p + r) rfl).hom
        ((HomologicalComplex₂.total K (ComplexShape.down ℕ)).d (p + q) (p + r) y) =
      (ComplexShape.down ℕ).ε p • (K.X p).d q r
        ((a3sv_totalColumnProjection K p q (p + q) rfl).hom y)
    rw [a3sv_totalColumnFiltration_le_projection_ker K p q (p + q) rfl hy,
      map_zero, smul_zero]
    exact a3sv_totalColumnFiltration_le_projection_ker K p r (p + r) rfl
      (a3sv_totalColumnFiltration_d K (p + q) (p + r) p hy)
  · change (a3sv_totalColumnProjection K p r (p + r) rfl).hom
        ((HomologicalComplex₂.total K (ComplexShape.down ℕ)).d (p + q) (p + r)
          ((HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ)
            p q (p + q) rfl).hom w)) =
      ((ComplexShape.down ℕ).ε p • (K.X p).d q r).hom
        ((a3sv_totalColumnProjection K p q (p + q) rfl).hom
          ((HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ)
            p q (p + q) rfl).hom w))
    have hpw := ConcreteCategory.congr_hom
      (a3sv_ιTotal_totalColumnProjection K p q (p + q) rfl) w
    change (a3sv_totalColumnProjection K p q (p + q) rfl).hom
      ((HomologicalComplex₂.ιTotal K (ComplexShape.down ℕ)
        p q (p + q) rfl).hom w) = w at hpw
    rw [hpw]
    have he := ConcreteCategory.congr_hom
      (a3sv_ιTotal_d_totalColumnProjection K p q r hqr) w
    simpa only [ModuleCat.comp_apply, LinearMap.coe_comp, Function.comp_apply] using he

/-- IntersectionProductSV: each term of the reindexed consecutive-column
cokernel identifies with the corresponding signed-column term. -/
def a3sv_totalColumnCokernelComponentIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    (a3sv_totalColumnCokernelComplex K p).X q ≅ (a3sv_signedColumn K p).X q := by
  exact PreservesCokernel.iso
      (HomologicalComplex.eval (ModuleCat.{u} B) (ComplexShape.down ℕ) (p + q))
      ((a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p))) ≪≫
    a3sv_totalColumnTransitionCokernelIso K p q (p + q) rfl

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: projection of a canonical quotient cycle is its
original vertical cycle representative. -/
theorem a3sv_columnQuotientCycles_component {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    a3sv_columnQuotientCycles K p q ≫
      (cokernel ((a3sv_totalColumnFunctor K).map
        (homOfLE (Nat.le_succ p)))).iCycles (p + q) ≫
      (a3sv_totalColumnCokernelComponentIso K p q).hom = (K.X p).iCycles q := by
  dsimp only [a3sv_columnQuotientCycles]
  rw [HomologicalComplex.liftCycles_i_assoc]
  dsimp only [a3sv_totalColumnCokernelComponentIso, Iso.trans_hom]
  have hπ := PreservesCokernel.π_iso_hom
    (G := HomologicalComplex.eval (ModuleCat.{u} B) (ComplexShape.down ℕ) (p + q))
    (f := (a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p)))
  change (cokernel.π ((a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p)))).f (p + q) ≫
      (PreservesCokernel.iso
        (HomologicalComplex.eval (ModuleCat.{u} B) (ComplexShape.down ℕ) (p + q))
        ((a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p)))).hom =
    cokernel.π (((a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p))).f (p + q)) at hπ
  simp only [Category.assoc]
  rw [reassoc_of% hπ, a3sv_totalColumnTransitionCokernelIso_π,
    a3sv_totalColumnSummandInclusion_projection, Category.comp_id]

/-- IntersectionProductSV: the degreewise consecutive-cokernel comparisons
commute with the reindexed and signed differentials. -/
theorem a3sv_totalColumnCokernelComponentIso_naturality {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ)
    (p q r : ℕ) (hqr : (ComplexShape.down ℕ).Rel q r) :
    (a3sv_totalColumnCokernelComponentIso K p q).hom ≫
        (a3sv_signedColumn K p).d q r =
      (a3sv_totalColumnCokernelComplex K p).d q r ≫
        (a3sv_totalColumnCokernelComponentIso K p r).hom := by
  dsimp [a3sv_totalColumnCokernelComplex,
    a3sv_totalColumnCokernelComponentIso, a3sv_signedColumn]
  let f := (a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p))
  apply (cancel_epi ((cokernel.π f).f (p + q))).1
  dsimp [f]
  have hq := PreservesCokernel.π_iso_hom
    (G := HomologicalComplex.eval (ModuleCat.{u} B) (ComplexShape.down ℕ) (p + q))
    (f := (a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p)))
  change (cokernel.π ((a3sv_totalColumnFunctor K).map
      (homOfLE (Nat.le_succ p)))).f (p + q) ≫
      (PreservesCokernel.iso
        (HomologicalComplex.eval (ModuleCat.{u} B) (ComplexShape.down ℕ) (p + q))
        ((a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p)))).hom =
    cokernel.π (((a3sv_totalColumnFunctor K).map
      (homOfLE (Nat.le_succ p))).f (p + q)) at hq
  simp only [← Category.assoc]
  rw [hq]
  have htq := a3sv_totalColumnTransitionCokernelIso_π K p q (p + q) rfl
  rw [htq]
  have hc := (cokernel.π ((a3sv_totalColumnFunctor K).map
    (homOfLE (Nat.le_succ p)))).comm (p + q) (p + r)
  rw [hc]
  have hr := PreservesCokernel.π_iso_hom
    (G := HomologicalComplex.eval (ModuleCat.{u} B) (ComplexShape.down ℕ) (p + r))
    (f := (a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p)))
  change (cokernel.π ((a3sv_totalColumnFunctor K).map
      (homOfLE (Nat.le_succ p)))).f (p + r) ≫
      (PreservesCokernel.iso
        (HomologicalComplex.eval (ModuleCat.{u} B) (ComplexShape.down ℕ) (p + r))
        ((a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p)))).hom =
    cokernel.π (((a3sv_totalColumnFunctor K).map
      (homOfLE (Nat.le_succ p))).f (p + r)) at hr
  have htr := a3sv_totalColumnTransitionCokernelIso_π K p r (p + r) rfl
  simp only [Category.assoc]
  rw [reassoc_of% hr, htr]
  exact (a3sv_totalColumnProjectionRestrict_d K p q r hqr).symm

/-- IntersectionProductSV: the reindexed cokernel of a consecutive column
filtration transition is the corresponding signed vertical column complex. -/
def a3sv_totalColumnCokernelComplexIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p : ℕ) :
    a3sv_totalColumnCokernelComplex K p ≅ a3sv_signedColumn K p :=
  HomologicalComplex.Hom.isoOfComponents
    (a3sv_totalColumnCokernelComponentIso K p)
    (fun q r hqr => a3sv_totalColumnCokernelComponentIso_naturality K p q r hqr)

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: reindexing a consecutive column quotient gives a
comparison of its local homology diagrams, with identity in the middle term. -/
def a3sv_totalColumnReindexShortComplex {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    (cokernel ((a3sv_totalColumnFunctor K).map
      (homOfLE (Nat.le_succ p)))).sc (p + q) ⟶
        (a3sv_totalColumnCokernelComplex K p).sc q := by
  let C := cokernel ((a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p)))
  let R := a3sv_totalColumnCokernelComplex K p
  let e1 : (C.sc (p + q)).X₁ ≅ (R.sc q).X₁ := by
    change C.X _ ≅ C.X _
    exact C.XIsoOfEq (by simp only [ChainComplex.prev]; omega)
  cases q with
  | succ q =>
    let e3 : (C.sc (p + (q + 1))).X₃ ≅ (R.sc (q + 1)).X₃ := by
      change C.X _ ≅ C.X _
      exact C.XIsoOfEq (by
        rw [show p + (q + 1) = (p + q) + 1 by omega,
          ChainComplex.next_nat_succ]
        simp only [ChainComplex.next_nat_succ])
    refine (ShortComplex.isoMk e1 (Iso.refl _) e3 ?_ ?_).hom
    · dsimp [e1, R, a3sv_totalColumnCokernelComplex]
      rw [Category.comp_id]
      apply C.XIsoOfEq_hom_comp_d
    · dsimp [e3, R, a3sv_totalColumnCokernelComplex]
      rw [Category.id_comp]
      exact (C.d_comp_XIsoOfEq_hom _ _).symm
  | zero =>
    by_cases hp : p = 0
    · subst p
      let e3 : (C.sc 0).X₃ ≅ (R.sc 0).X₃ := by
        change C.X _ ≅ C.X _
        exact C.XIsoOfEq (by simp only [Nat.zero_add])
      refine (ShortComplex.isoMk e1 (Iso.refl _) e3 ?_ ?_).hom
      · dsimp [e1, R, a3sv_totalColumnCokernelComplex]
        rw [Category.comp_id]
        exact C.XIsoOfEq_hom_comp_d _ _
      · have hC : (C.sc 0).g = 0 := by
          change C.d 0 ((ComplexShape.down ℕ).next 0) = 0
          rw [ChainComplex.next_nat_zero]
          exact C.shape 0 0 (by simp)
        have hR : (R.sc 0).g = 0 := by
          change R.d 0 ((ComplexShape.down ℕ).next 0) = 0
          rw [ChainComplex.next_nat_zero]
          exact R.shape 0 0 (by simp)
        change (𝟙 _) ≫ (R.sc 0).g = (C.sc 0).g ≫ e3.hom
        rw [hC, hR, comp_zero, zero_comp]
    · refine ShortComplex.homMk e1.hom (𝟙 _) 0 ?_ ?_
      · dsimp [e1, R, a3sv_totalColumnCokernelComplex]
        rw [Category.comp_id]
        exact C.XIsoOfEq_hom_comp_d _ _
      · change (𝟙 _) ≫ R.d 0 ((ComplexShape.down ℕ).next 0) = _ ≫ 0
        rw [ChainComplex.next_nat_zero, R.shape 0 0 (by simp), comp_zero, comp_zero]

/-- IntersectionProductSV: the quotient reindexing comparison is the identity
on the term whose homology is being computed. -/
theorem a3sv_totalColumnReindexShortComplex_τ₂ {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    (a3sv_totalColumnReindexShortComplex K p q).τ₂ = 𝟙 _ := by
  cases q with
  | zero =>
    by_cases hp : p = 0
    · subst p; simp only [a3sv_totalColumnReindexShortComplex, dite_eq_left rfl]; rfl
    · simp only [a3sv_totalColumnReindexShortComplex, dite_eq_right hp]; rfl
  | succ q => rfl

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: quotient reindexing induces an isomorphism on homology. -/
instance a3sv_totalColumnReindexShortComplex_homologyMap_isIso
    {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    IsIso (ShortComplex.homologyMap (a3sv_totalColumnReindexShortComplex K p q)) := by
  cases q with
  | succ q =>
    dsimp [a3sv_totalColumnReindexShortComplex]
    infer_instance
  | zero =>
    by_cases hp : p = 0
    · subst p
      dsimp [a3sv_totalColumnReindexShortComplex, Nat.casesAuxOn]
      infer_instance
    · let C := cokernel ((a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p)))
      apply ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono'
      · dsimp only [a3sv_totalColumnReindexShortComplex, Nat.casesAuxOn]
        simp only [dite_eq_right hp]
        change Epi (C.XIsoOfEq (show (ComplexShape.down ℕ).prev (p + 0) =
          p + (ComplexShape.down ℕ).prev 0 by simp [ChainComplex.prev])).hom
        infer_instance
      · dsimp only [a3sv_totalColumnReindexShortComplex, Nat.casesAuxOn]
        simp only [dite_eq_right hp]
        change IsIso (𝟙 (C.X (p + 0)))
        infer_instance
      · have hz : IsZero ((C.sc (p + 0)).X₃) := by
          change IsZero (C.X ((ComplexShape.down ℕ).next p))
          obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
          rw [ChainComplex.next_nat_succ]
          exact a3sv_totalColumnTransitionCokernel_isZero_of_lt K (p' + 1) p' (by omega)
        letI := ModuleCat.isZero_iff_subsingleton.mp hz
        exact (ModuleCat.mono_iff_injective _).mpr (Function.injective_of_subsingleton _)

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: a signed column has the same local homology diagram
as its unsigned column, with identity comparison in the middle degree. -/
def a3sv_signedColumnShortComplexIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    (a3sv_signedColumn K p).sc q ≅ (K.X p).sc q := by
  let e (r : ℕ) : (K.X p).X r ≅ (K.X p).X r :=
    { hom := (ComplexShape.down ℕ).ε p • 𝟙 _
      inv := (ComplexShape.down ℕ).ε p • 𝟙 _
      hom_inv_id := by
        simp only [Linear.comp_units_smul, Category.comp_id, smul_smul,
          Int.units_mul_self, one_smul]
      inv_hom_id := by
        simp only [Linear.comp_units_smul, Category.comp_id, smul_smul,
          Int.units_mul_self, one_smul] }
  refine ShortComplex.isoMk (e _) (Iso.refl _) (e _) ?_ ?_
  · change ((ComplexShape.down ℕ).ε p • 𝟙 _) ≫
        (K.X p).d ((ComplexShape.down ℕ).prev q) q =
      ((ComplexShape.down ℕ).ε p • (K.X p).d ((ComplexShape.down ℕ).prev q) q) ≫ 𝟙 _
    simp only [Linear.units_smul_comp, Category.id_comp, Category.comp_id]
  · change (𝟙 _) ≫ (K.X p).d q ((ComplexShape.down ℕ).next q) =
      ((ComplexShape.down ℕ).ε p • (K.X p).d q ((ComplexShape.down ℕ).next q)) ≫
        ((ComplexShape.down ℕ).ε p • 𝟙 _)
    simp only [Linear.units_smul_comp, Linear.comp_units_smul,
      Category.id_comp, Category.comp_id, smul_smul, Int.units_mul_self, one_smul]

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: consecutive-column quotient homology identifies
with vertical homology by a comparison preserving middle-degree representatives. -/
def a3sv_columnQuotientHomologyIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    (cokernel ((a3sv_totalColumnFunctor K).map
      (homOfLE (Nat.le_succ p)))).homology (p + q) ≅ (K.X p).homology q := by
  letI := a3sv_totalColumnReindexShortComplex_homologyMap_isIso K p q
  exact asIso (ShortComplex.homologyMap (a3sv_totalColumnReindexShortComplex K p q)) ≪≫
    ShortComplex.homologyMapIso
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} B) (ComplexShape.down ℕ) q).mapIso
        (a3sv_totalColumnCokernelComplexIso K p)) ≪≫
    ShortComplex.homologyMapIso (a3sv_signedColumnShortComplexIso K p q)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the canonical quotient homology comparison sends
a lifted vertical cycle to its original homology class. -/
theorem a3sv_columnQuotientHomologyIso_cycles {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    a3sv_columnQuotientCycles K p q ≫
      (cokernel ((a3sv_totalColumnFunctor K).map
        (homOfLE (Nat.le_succ p)))).homologyπ (p + q) ≫
      (a3sv_columnQuotientHomologyIso K p q).hom = (K.X p).homologyπ q := by
  let C := cokernel ((a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p)))
  let φ : C.sc (p + q) ⟶ (K.X p).sc q :=
    a3sv_totalColumnReindexShortComplex K p q ≫
      (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} B) (ComplexShape.down ℕ) q).map
        (a3sv_totalColumnCokernelComplexIso K p).hom ≫
      (a3sv_signedColumnShortComplexIso K p q).hom
  have hφ : φ.τ₂ = (a3sv_totalColumnCokernelComponentIso K p q).hom := by
    change (a3sv_totalColumnReindexShortComplex K p q).τ₂ ≫
      (a3sv_totalColumnCokernelComponentIso K p q).hom ≫ 𝟙 _ = _
    rw [a3sv_totalColumnReindexShortComplex_τ₂, Category.id_comp, Category.comp_id]
  have he : (a3sv_columnQuotientHomologyIso K p q).hom = ShortComplex.homologyMap φ := by
    simp only [a3sv_columnQuotientHomologyIso, Iso.trans_hom, asIso_hom,
      ShortComplex.homologyMapIso_hom, Functor.mapIso_hom, φ, ShortComplex.homologyMap_comp]
  have hc : a3sv_columnQuotientCycles K p q ≫ ShortComplex.cyclesMap φ =
      𝟙 ((K.X p).cycles q) := by
    apply (cancel_mono ((K.X p).iCycles q)).mp
    change (a3sv_columnQuotientCycles K p q ≫ ShortComplex.cyclesMap φ) ≫
      ((K.X p).sc q).iCycles = (𝟙 _) ≫ ((K.X p).sc q).iCycles
    rw [Category.assoc, ShortComplex.cyclesMap_i, hφ, Category.id_comp]
    exact a3sv_columnQuotientCycles_component K p q
  rw [he]
  change a3sv_columnQuotientCycles K p q ≫ (C.sc (p + q)).homologyπ ≫
    ShortComplex.homologyMap φ = ((K.X p).sc q).homologyπ
  rw [ShortComplex.homologyπ_naturality, ← Category.assoc, hc, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: the quotient connecting map is the horizontal map
on vertical homology under the canonical homology comparisons. -/
theorem a3sv_columnQuotientHomologyIso_delta {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    let f := (a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ p))
    let g := (a3sv_totalColumnFunctor K).map (homOfLE (Nat.le_succ (p + 1)))
    (a3sv_columnQuotientHomologyIso K (p + 1) q).inv ≫
      (a3sv_cokernelCompShortComplex_shortExact f g).δ (p + 1 + q) (p + q)
        (by change p + q + 1 = p + 1 + q; omega) ≫
      (a3sv_columnQuotientHomologyIso K p q).hom =
        HomologicalComplex.homologyMap (K.d (p + 1) p) q := by
  dsimp only
  apply (cancel_epi ((K.X (p + 1)).homologyπ q)).mp
  have hs : (K.X (p + 1)).homologyπ q ≫
      (a3sv_columnQuotientHomologyIso K (p + 1) q).inv =
    a3sv_columnQuotientCycles K (p + 1) q ≫
      (cokernel ((a3sv_totalColumnFunctor K).map
        (homOfLE (Nat.le_succ (p + 1))))).homologyπ (p + 1 + q) := by
    rw [← a3sv_columnQuotientHomologyIso_cycles K (p + 1) q]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% hs, reassoc_of% (a3sv_columnQuotientCycles_delta K p q),
    a3sv_columnQuotientHomologyIso_cycles]
  exact (HomologicalComplex.homologyπ_naturality (K.d (p + 1) p) q).symm

/-- IntersectionProductSV: the degreewise sign correction from a signed
vertical column to its underlying bicomplex column. -/
def a3sv_signedColumnComponentIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    (a3sv_signedColumn K p).X q ≅ (K.X p).X q := by
  dsimp [a3sv_signedColumn]
  exact
    { hom := ((ComplexShape.down ℕ).ε p ^ q) • 𝟙 _
      inv := ((ComplexShape.down ℕ).ε p ^ q)⁻¹ • 𝟙 _
      hom_inv_id := by
        simp only [Linear.comp_units_smul, Category.comp_id, smul_smul]
        simp
      inv_hom_id := by
        simp only [Linear.comp_units_smul, Category.comp_id, smul_smul]
        simp }

/-- IntersectionProductSV: a signed vertical column is isomorphic to the
original bicomplex column by alternating degreewise sign corrections. -/
def a3sv_signedColumnIso {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p : ℕ) :
    a3sv_signedColumn K p ≅ K.X p :=
  HomologicalComplex.Hom.isoOfComponents (a3sv_signedColumnComponentIso K p) (by
    intro q r hqr
    dsimp [a3sv_signedColumnComponentIso, a3sv_signedColumn]
    change r + 1 = q at hqr
    subst q
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.id_comp,
      Category.comp_id, pow_succ', smul_smul, mul_comm])

/-- IntersectionProductSV: the horizontal differential between adjacent signed
columns is obtained by conjugating the bicomplex horizontal differential by the
degreewise sign corrections. -/
def a3sv_signedColumnHorizontal {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p : ℕ) :
    a3sv_signedColumn K (p + 1) ⟶ a3sv_signedColumn K p :=
  (a3sv_signedColumnIso K (p + 1)).hom ≫ K.d (p + 1) p ≫
    (a3sv_signedColumnIso K p).inv

set_option backward.isDefEq.respectTransparency false in
/-- IntersectionProductSV: in vertical degree `q`, the signed-column
horizontal map is the bicomplex horizontal differential with sign `(-1)^q`. -/
theorem a3sv_signedColumnHorizontal_f {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    (a3sv_signedColumnHorizontal K p).f q =
      ((ComplexShape.down ℕ).ε q) • (K.d (p + 1) p).f q := by
  dsimp [a3sv_signedColumnHorizontal, a3sv_signedColumnIso,
    a3sv_signedColumnComponentIso]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul,
    Category.comp_id, smul_smul]
  congr 1
  rw [pow_add, neg_pow]
  simp [← mul_pow]

/-- IntersectionProductSV: after removing the column signs, the map on
homology induced by the signed horizontal differential is the original
horizontal homology map. -/
theorem a3sv_signedColumnHorizontal_homology {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    (HomologicalComplex.homologyMapIso (a3sv_signedColumnIso K (p + 1)) q).inv ≫
        HomologicalComplex.homologyMap (a3sv_signedColumnHorizontal K p) q ≫
        (HomologicalComplex.homologyMapIso (a3sv_signedColumnIso K p) q).hom =
      HomologicalComplex.homologyMap (K.d (p + 1) p) q := by
  dsimp only [a3sv_signedColumnHorizontal, HomologicalComplex.homologyMapIso,
    Iso.symm_hom]
  rw [HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp]
  simp

/-- IntersectionProductSV: consecutive quotient-column complexes are linked by
the horizontal differential of the underlying bicomplex. -/
def a3sv_totalColumnCokernelHorizontal {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p : ℕ) :
    a3sv_totalColumnCokernelComplex K (p + 1) ⟶
      a3sv_totalColumnCokernelComplex K p :=
  (a3sv_totalColumnCokernelComplexIso K (p + 1)).hom ≫
    a3sv_signedColumnHorizontal K p ≫
    (a3sv_totalColumnCokernelComplexIso K p).inv

/-- IntersectionProductSV: the quotient-column comparison intertwines the
packaged quotient horizontal map with the signed column map degreewise. -/
theorem a3sv_totalColumnCokernelHorizontal_f {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    (a3sv_totalColumnCokernelComponentIso K (p + 1) q).inv ≫
        (a3sv_totalColumnCokernelHorizontal K p).f q ≫
        (a3sv_totalColumnCokernelComponentIso K p q).hom =
      (a3sv_signedColumnHorizontal K p).f q := by
  dsimp [a3sv_totalColumnCokernelHorizontal,
    a3sv_totalColumnCokernelComplexIso]
  simp

/-- IntersectionProductSV: the quotient-column horizontal map induces the
usual horizontal map after both quotient and sign comparisons. -/
theorem a3sv_totalColumnCokernelHorizontal_homology {B : Type u} [CommRing B]
    (K : ChainComplex (ChainComplex (ModuleCat.{u} B) ℕ) ℕ) (p q : ℕ) :
    (HomologicalComplex.homologyMapIso
          (a3sv_totalColumnCokernelComplexIso K (p + 1) ≪≫
            a3sv_signedColumnIso K (p + 1)) q).inv ≫
        HomologicalComplex.homologyMap
          (a3sv_totalColumnCokernelHorizontal K p) q ≫
        (HomologicalComplex.homologyMapIso
          (a3sv_totalColumnCokernelComplexIso K p ≪≫
            a3sv_signedColumnIso K p) q).hom =
      HomologicalComplex.homologyMap (K.d (p + 1) p) q := by
  dsimp only [a3sv_totalColumnCokernelHorizontal, Iso.trans_hom,
    Iso.trans_inv, HomologicalComplex.homologyMapIso, Iso.symm_hom]
  simp only [Category.assoc, ← HomologicalComplex.homologyMap_comp]
  rw [show
    (a3sv_signedColumnIso K (p + 1)).inv ≫
        (a3sv_totalColumnCokernelComplexIso K (p + 1)).inv ≫
        (a3sv_totalColumnCokernelComplexIso K (p + 1)).hom ≫
        a3sv_signedColumnHorizontal K p ≫
        (a3sv_totalColumnCokernelComplexIso K p).inv ≫
        (a3sv_totalColumnCokernelComplexIso K p).hom ≫
        (a3sv_signedColumnIso K p).hom =
      (a3sv_signedColumnIso K (p + 1)).inv ≫
        a3sv_signedColumnHorizontal K p ≫
        (a3sv_signedColumnIso K p).hom by simp]
  rw [HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp]
  change (HomologicalComplex.homologyMapIso
      (a3sv_signedColumnIso K (p + 1)) q).inv ≫
        HomologicalComplex.homologyMap (a3sv_signedColumnHorizontal K p) q ≫
        (HomologicalComplex.homologyMapIso
          (a3sv_signedColumnIso K p) q).hom = _
  exact a3sv_signedColumnHorizontal_homology K p q

/-- IntersectionProductSV: extension's opcycle comparison is natural in complex maps. -/
theorem a3sv_extendOpcyclesIso_hom_naturality
    {D : Type u} [Category D] [Abelian D]
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    {K L : HomologicalComplex D c} (φ : K ⟶ L) (e : c.Embedding c')
    {j : ι} {j' : ι'} (hj : e.f j = j') :
    HomologicalComplex.opcyclesMap (HomologicalComplex.extendMap φ e) j' ≫
        (L.extendOpcyclesIso e hj).hom =
      (K.extendOpcyclesIso e hj).hom ≫ HomologicalComplex.opcyclesMap φ j := by
  simp [← cancel_epi ((K.extend e).pOpcycles j'),
    HomologicalComplex.extendMap_f φ e hj]

/-- IntersectionProductSV: extension's cycle and opcycle comparisons
intertwine the differential factored through opcycles and cycles. -/
theorem a3sv_extend_opcyclesToCycles
    {D : Type u} [Category D] [Abelian D]
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex D c) (e : c.Embedding c')
    {i j : ι} {i' j' : ι'} (hi : e.f i = i') (hj : e.f j = j') :
    (K.extend e).opcyclesToCycles i' j' ≫ (K.extendCyclesIso e hj).hom =
      (K.extendOpcyclesIso e hi).hom ≫ K.opcyclesToCycles i j := by
  rw [← cancel_epi ((K.extend e).pOpcycles i'),
    ← cancel_mono (K.iCycles j)]
  simp only [Category.assoc, HomologicalComplex.extendCyclesIso_hom_iCycles,
    HomologicalComplex.opcyclesToCycles_iCycles_assoc,
    HomologicalComplex.p_fromOpcycles_assoc,
    HomologicalComplex.pOpcycles_extendOpcyclesIso_hom_assoc,
    HomologicalComplex.opcyclesToCycles_iCycles,
    HomologicalComplex.p_fromOpcycles]
  rw [K.extend_d_eq e hi hj]
  simp


end HodgeLean.Adapters
