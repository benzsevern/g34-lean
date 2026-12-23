module

public import HodgeLean.Foundations.Library.Hilbert.EquationQuotientProofs

@[expose] public section

/-! # F5 classification and equation fibres

Implication from a supplied locally free quotient and the comparison and realization of its fibres.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Foundations.Algebraic

namespace HodgeLean.Foundations.Library.Hilbert

/-- Classify the supplied locally free quotient over an arbitrary base scheme in universe zero.
Source: EGA I, §9.7.4 and §9.8; f5sheaf_exists_hom_quotIso. -/
theorem hilb_f5_classify_quotient
    {S : Scheme.{0}} {T : Over S} {k N : ℕ} {F : T.left.Modules}
    (s : S ⟶ Spec (CommRingCat.of ℤ))
    (q : f5sheaf_free T.left (Fin N) ⟶ F) [Epi q]
    (hF : f5_IsLocallyFreeOfRank k F) :
    ∃ f : T ⟶ f5_grassmannianOver k N S s,
      f5sheaf_QuotIso
        (f5sheaf_pb (f.left ≫ pullback.snd _ _) (f5sheaf_univπ k N)) q :=
  hilb_f5_classify_quotient_aux s q hF

example {S : Scheme.{0}} {T : Over S} {k N : ℕ} {F : T.left.Modules}
    (s : S ⟶ Spec (CommRingCat.of ℤ))
    (q : f5sheaf_free T.left (Fin N) ⟶ F) [Epi q]
    (hF : f5_IsLocallyFreeOfRank k F) :
    ∃ f : T ⟶ f5_grassmannianOver k N S s,
      f5sheaf_QuotIso
        (f5sheaf_pb (f.left ≫ pullback.snd _ _) (f5sheaf_univπ k N)) q :=
  hilb_f5_classify_quotient s q hF

/-- Read the canonical F5 point coordinates as the kernel of the actual quotient fibre.
Source: EGA I, §9.7; f5sheaf_pb_comp, f5sheaf_pb_univπ, f5rep_toGr_chartMor, and f5rep_complexEquiv_apply. -/
theorem hilb_f5_point_kernel {T : Over (Spec ↧ℂ)} {k N : ℕ} {F : T.left.Modules}
    (q : f5sheaf_free T.left (Fin N) ⟶ F)
    (f : T ⟶ (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure))
    (hf : f5sheaf_QuotIso
        (f5sheaf_pb (f.left ≫ pullback.snd _ _) (f5sheaf_univπ k N)) q)
    (t : ComplexPoint T) :
    (f5rep_complexEquiv (Point.map f t) : Submodule ℂ (Fin N → ℂ)) =
      hilb_fibreKernel q t :=
  hilb_f5_point_kernel_aux q f hf t

example {T : Over (Spec ↧ℂ)} {k N : ℕ} {F : T.left.Modules}
    (q : f5sheaf_free T.left (Fin N) ⟶ F)
    (f : T ⟶ (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure))
    (hf : f5sheaf_QuotIso
        (f5sheaf_pb (f.left ≫ pullback.snd _ _) (f5sheaf_univπ k N)) q)
    (t : ComplexPoint T) :
    (f5rep_complexEquiv (Point.map f t) : Submodule ℂ (Fin N → ℂ)) =
      hilb_fibreKernel q t :=
  hilb_f5_point_kernel q f hf t

private theorem fibreKernel_rankOneRow {T : Over (Spec ↧ℂ)} {F : T.left.Modules}
    (q : f5sheaf_free T.left (Fin 2) ⟶ F) (t : ComplexPoint T)
    (row : Matrix (Fin 1) (Fin 2) ℂ)
    (hrow : f5sheaf_QuotIso (f5sheaf_pb t.left q)
      (f5sheaf_matHom (row.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom))) :
    ∀ v : Fin 2 → ℂ, v ∈ hilb_fibreKernel q t ↔
      v 0 * row 0 0 + v 1 * row 0 1 = 0 := by
  let C := CommRingCat.of ℂ
  let X := Spec C
  let φ : ℂ →+* ↥Γ(X, ⊤) := (Scheme.ΓSpecIso C).inv.hom
  let fibre := f5sheaf_pb t.left q
  obtain ⟨iso, hiso⟩ := hrow
  let proj := f5sheaf_freeProj (X := X) (0 : Fin 1)
  have hprojection : f5sheaf_ιFree (0 : Fin 1) ≫ proj = 𝟙 _ :=
    (f5sheaf_ιFree_freeProj 0 0).trans (if_pos rfl)
  let projectionIso : f5sheaf_free X (Fin 1) ≅ f5sheaf_unit X :=
    { hom := proj
      inv := f5sheaf_ιFree (0 : Fin 1)
      hom_inv_id := by
        simpa only [Fin.sum_univ_one] using
          (f5sheaf_sum_freeProj (X := X) (κ := Fin 1))
      inv_hom_id := hprojection }
  let G := (Scheme.Modules.pullback t.left).obj F
  letI := Module.compHom (G.val.obj (Opposite.op ⊤)) φ
  let gen (j : Fin 2) : G.val.obj (Opposite.op ⊤) :=
    (G.freeHomEquiv fibre j).val (Opposite.op ⊤)
  let ev := ((SheafOfModules.evaluation X.ringCatSheaf (Opposite.op ⊤)).mapIso
    (iso ≪≫ projectionIso)).toLinearEquiv
  have hgen (j : Fin 2) : ev (gen j) = (row.map φ) 0 j := by
    change ((f5sheaf_ιFree j ≫ (fibre ≫ iso.hom)) ≫ proj).val.app _
      (1 : Γ(X, ⊤)) = _
    have hfibre : fibre ≫ iso.hom = f5sheaf_matHom (row.map φ) := hiso
    rw [hfibre, f5sheaf_ιFree_matHom, Fin.sum_univ_one, Category.assoc, hprojection]
    have hcomp : f5sheaf_scal (X := X) ((row.map φ) 0 j) ≫ 𝟙 _ =
        f5sheaf_scal (X := X) ((row.map φ) 0 j) := Category.comp_id _
    have heval : (f5sheaf_scal (X := X) ((row.map φ) 0 j)).val.app
        (Opposite.op ⊤) (1 : Γ(X, ⊤)) = (row.map φ) 0 j := by
      rw [f5sheaf_scal_top, one_mul]
    first
    | exact heval
    | exact (congrArg (fun a : f5sheaf_unit X ⟶ f5sheaf_unit X =>
        a.val.app (Opposite.op ⊤) (1 : Γ(X, ⊤))) hcomp).trans heval
  intro v
  change Fintype.linearCombination ℂ gen v = 0 ↔ _
  have hzero (w : G.val.obj (Opposite.op ⊤)) : ev w = 0 ↔ w = 0 := by
    calc
      ev w = 0 ↔ ev w = ev 0 := by rw [map_zero]
      _ ↔ w = 0 := ev.injective.eq_iff
  rw [← hzero (Fintype.linearCombination ℂ gen v), Fintype.linearCombination_apply,
    Fin.sum_univ_two]
  change ev (φ (v 0) • gen 0 + φ (v 1) • gen 1) = 0 ↔ _
  have heval :
      ev (φ (v 0) • gen 0 + φ (v 1) • gen 1) =
        φ (v 0) * (row.map φ) 0 0 + φ (v 1) * (row.map φ) 0 1 := by
    calc
      _ = ev (φ (v 0) • gen 0) + ev (φ (v 1) • gen 1) := ev.map_add _ _
      _ = φ (v 0) • ev (gen 0) + φ (v 1) • ev (gen 1) :=
        congrArg₂ (· + ·) (ev.map_smul (φ (v 0)) (gen 0)) (ev.map_smul (φ (v 1)) (gen 1))
      _ = _ := by rw [hgen 0, hgen 1]; rfl
  rw [heval]
  change φ (v 0) * φ (row 0 0) +
    φ (v 1) * φ (row 0 1) = 0 ↔ _
  rw [← map_mul, ← map_mul, ← map_add, ← map_zero φ]
  exact (Scheme.ΓSpecIso C).symm.commRingCatIsoToRingEquiv.injective.eq_iff

-- Supply the first-coordinate projection as the rank-one quotient fixture.
example {T : Over (Spec ↧ℂ)} (t : ComplexPoint T)
    (hF : f5_IsLocallyFreeOfRank 1 (f5sheaf_free T.left (Fin 1))) :
    let q := f5sheaf_matHom (X := T.left)
      (Matrix.of fun (_ : Fin 1) (j : Fin 2) => if j = 0 then 1 else 0)
    ∀ [Epi q],
    ∃ f : T ⟶ f5_grassmannianOver 1 2 (Spec ↧ℂ) f5_complexStructure,
      f5sheaf_QuotIso
        (f5sheaf_pb (f.left ≫ pullback.snd _ _) (f5sheaf_univπ 1 2)) q ∧
      ∀ v : Fin 2 → ℂ,
        v ∈ (f5rep_complexEquiv (Point.map f t) : Submodule ℂ (Fin 2 → ℂ)) ↔
          v 0 = 0 := by
  intro q inst
  obtain ⟨f, hf⟩ := hilb_f5_classify_quotient (k := 1) f5_complexStructure q hF
  refine ⟨f, hf, ?_⟩
  rw [hilb_f5_point_kernel q f hf t]
  let row : Matrix (Fin 1) (Fin 2) ℂ :=
    Matrix.of fun _ j => if j = 0 then 1 else 0
  have hmatrix : f5sheaf_matPullback t.left
      (Matrix.of fun (_ : Fin 1) (j : Fin 2) => if j = 0 then 1 else 0) =
      row.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom := by
    ext a j
    fin_cases j <;> simp [f5sheaf_matPullback, row, Matrix.map_apply, Matrix.of_apply]
  have hrow := f5sheaf_pb_matHom t.left
    (Matrix.of fun (_ : Fin 1) (j : Fin 2) => if j = 0 then 1 else 0)
  rw [hmatrix] at hrow
  intro v
  simpa [row, Matrix.of_apply] using fibreKernel_rankOneRow q t row hrow v

-- The first pivot chart with off-pivot coordinate 2 has normalized row (1, 2).
example (I : f5_PluckerIndex 1 2) (hI : I.val = {0}) :
    let g := f5rep_complexPointEquiv.symm (f5rep_chartMor I (fun _ => (2 : ℂ)))
    let q := f5sheaf_pb (g.left ≫ pullback.snd _ _) (f5sheaf_univπ 1 2)
    (∀ v : Fin 2 → ℂ, v ∈ (f5rep_complexEquiv g : Submodule ℂ (Fin 2 → ℂ)) ↔
      v 0 + 2 * v 1 = 0) ∧
    (∀ v : Fin 2 → ℂ, v ∈ hilb_fibreKernel q (𝟙 _) ↔ v 0 + 2 * v 1 = 0) := by
  intro g q
  let y : f5rep_ChartVar 1 2 I → ℂ := fun _ => 2
  have hw : g.left ≫ pullback.snd _ _ = f5rep_chartMor I y :=
    f5rep_complexPointEquiv.apply_symm_apply _
  have hpivot : I.val.orderEmbOfFin I.property (0 : Fin 1) = 0 := by
    have hm := Finset.orderEmbOfFin_mem I.val I.property (0 : Fin 1)
    have hs := congrArg
      (fun S : Finset (Fin 2) => I.val.orderEmbOfFin I.property (0 : Fin 1) ∈ S) hI
    exact Finset.mem_singleton.mp (Eq.mp hs hm)
  have hnonpivot : (1 : Fin 2) ∉ I.val := by simp [hI]
  have hcol₀ (a : Fin 1) : f5rep_normMat I y a 0 = 1 := by
    rw [← hpivot, f5rep_normMat_orderEmb, if_pos (Subsingleton.elim _ a)]
  have hcol₁ (a : Fin 1) : f5rep_normMat I y a 1 = 2 :=
    f5rep_normMat_of_not_mem I y a 1 hnonpivot
  have hchart (v : Fin 2 → ℂ) :
      v ∈ (f5rep_complexEquiv g : Submodule ℂ (Fin 2 → ℂ)) ↔ v 0 + 2 * v 1 = 0 := by
    have hpoint : f5rep_toGr 1 2 ℂ (g.left ≫ pullback.snd _ _) = f5rep_chartPoint I y :=
      (congrArg (f5rep_toGr 1 2 ℂ) hw).trans (f5rep_toGr_chartMor I y)
    have he : f5rep_complexEquiv g =
        f5rep_grassmannianCongr (f5rep_coordEquiv ℂ 2) (f5rep_chartPoint I y) :=
      (f5rep_complexEquiv_apply g).trans
        (congrArg (f5rep_grassmannianCongr (f5rep_coordEquiv ℂ 2)) hpoint)
    rw [he]
    change v ∈ (LinearMap.ker (f5rep_matMap (f5rep_normMat I y))).map
      (f5rep_coordEquiv ℂ 2).toLinearMap ↔ _
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker]
    have hv : (f5rep_coordEquiv ℂ 2).symm v =
        v 0 • f5rep_basis ℂ 2 0 + v 1 • f5rep_basis ℂ 2 1 := by
      apply (f5rep_coordEquiv ℂ 2).injective
      rw [LinearEquiv.apply_symm_apply, map_add, map_smul, map_smul,
        f5rep_coordEquiv_basis, f5rep_coordEquiv_basis]
      funext j
      fin_cases j <;> simp [Pi.single_apply]
    rw [hv, map_add, map_smul, map_smul, f5rep_matMap_basis, f5rep_matMap_basis]
    constructor
    · intro hz
      have ha := congrFun hz (0 : Fin 1)
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcol₀, hcol₁,
        mul_one, mul_comm (v 1), Pi.zero_apply] using ha
    · intro hz
      funext a
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcol₀, hcol₁,
        mul_one, mul_comm (v 1), Pi.zero_apply] using hz
  refine ⟨hchart, fun v => ?_⟩
  let C := CommRingCat.of ℂ
  let X := Spec C
  let φ : ℂ →+* ↥Γ(X, ⊤) := (Scheme.ΓSpecIso C).inv.hom
  let yΓ : f5rep_ChartVar 1 2 I → Γ(X, ⊤) := φ ∘ y
  have hwΓ : X.toSpecΓ ≫ f5rep_chartMor (B := ↥Γ(X, ⊤)) I yΓ = g.left ≫ pullback.snd _ _ := by
    rw [hw, ← f5rep_SpecMap_chartMor (B := ℂ) (C := ↥Γ(X, ⊤)) φ I y, ← Category.assoc]
    change (X.toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso C).inv) ≫ f5rep_chartMor I y =
      f5rep_chartMor I y
    rw [toSpecΓ_SpecMap_ΓSpecIso_inv, Category.id_comp]
  have hq : f5sheaf_QuotIso q (f5sheaf_matHom (f5rep_normMat I yΓ)) := by
    have h := f5sheaf_pb_univπ X I yΓ
    rw [hwΓ] at h
    exact h
  have hpb := f5sheaf_pb_comp (𝟙 X) (g.left ≫ pullback.snd _ _) (f5sheaf_univπ 1 2)
  rw [Category.id_comp] at hpb
  have hmatrix : f5rep_normMat I yΓ = (f5rep_normMat I y).map φ :=
    f5rep_normMat_map φ I y
  rw [hmatrix] at hq
  simpa only [hcol₀ 0, hcol₁ 0, mul_one, mul_comm (v 1)] using
    fibreKernel_rankOneRow q (𝟙 _) (f5rep_normMat I y) (hpb.symm.trans hq) v

/-- Identify the image complex points using the supplied comparison and realization of fibres.
Source: Nitsure, Construction of Hilbert and Quot Schemes, §5, proof of Theorem 5.1. -/
theorem hilb_f5_equation_point_range {T : Over (Spec ↧ℂ)} {n m k N : ℕ}
    {F : T.left.Modules} (q : f5sheaf_free T.left (Fin N) ⟶ F)
    (f : T ⟶ (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure))
    (hf : f5sheaf_QuotIso
        (f5sheaf_pb (f.left ≫ pullback.snd _ _) (f5sheaf_univπ k N)) q)
    (P : Polynomial ℚ)
    (e : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ m ≃ₗ[ℂ] (Fin N → ℂ))
    (hpoints : ∀ t : ComplexPoint T, ∃ I : SaturatedIdeal n,
      (∃ d₀ : ℕ, ∀ d ≥ d₀,
        (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) ∧
      hilb_fibreKernel q t = (equationSpace n I.ideal m).map e.toLinearMap)
    (hrealize : ∀ I : SaturatedIdeal n,
      (∃ d₀ : ℕ, ∀ d ≥ d₀,
        (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
      ∃ t : ComplexPoint T,
        hilb_fibreKernel q t = (equationSpace n I.ideal m).map e.toLinearMap)
    (g : ComplexPoint (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure)) :
    (∃ t : ComplexPoint T, Point.map f t = g) ↔
      ∃ I : SaturatedIdeal n,
        (∃ d₀ : ℕ, ∀ d ≥ d₀,
          (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) ∧
        (f5rep_complexEquiv g : Submodule ℂ (Fin N → ℂ)) =
          (equationSpace n I.ideal m).map e.toLinearMap :=
  hilb_f5_equation_point_range_aux q f hf P e hpoints hrealize g

example {T : Over (Spec ↧ℂ)} {n m k N : ℕ}
    {F : T.left.Modules} (q : f5sheaf_free T.left (Fin N) ⟶ F)
    (f : T ⟶ (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure))
    (hf : f5sheaf_QuotIso
        (f5sheaf_pb (f.left ≫ pullback.snd _ _) (f5sheaf_univπ k N)) q)
    (P : Polynomial ℚ)
    (e : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ m ≃ₗ[ℂ] (Fin N → ℂ))
    (hpoints : ∀ t : ComplexPoint T, ∃ I : SaturatedIdeal n,
      (∃ d₀ : ℕ, ∀ d ≥ d₀,
        (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) ∧
      hilb_fibreKernel q t = (equationSpace n I.ideal m).map e.toLinearMap)
    (hrealize : ∀ I : SaturatedIdeal n,
      (∃ d₀ : ℕ, ∀ d ≥ d₀,
        (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
      ∃ t : ComplexPoint T,
        hilb_fibreKernel q t = (equationSpace n I.ideal m).map e.toLinearMap)
    (g : ComplexPoint (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure)) :
    (∃ t : ComplexPoint T, Point.map f t = g) ↔
      ∃ I : SaturatedIdeal n,
        (∃ d₀ : ℕ, ∀ d ≥ d₀,
          (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) ∧
        (f5rep_complexEquiv g : Submodule ℂ (Fin N → ℂ)) =
          (equationSpace n I.ideal m).map e.toLinearMap :=
  hilb_f5_equation_point_range q f hf P e hpoints hrealize g

-- The ideals of the two coordinate points give distinct points of the range.
example {T : Over (Spec ↧ℂ)} {F : T.left.Modules}
    (q : f5sheaf_free T.left (Fin 2) ⟶ F)
    (f : T ⟶ f5_grassmannianOver 1 2 (Spec ↧ℂ) f5_complexStructure)
    (hf : f5sheaf_QuotIso
      (f5sheaf_pb (f.left ≫ pullback.snd _ _) (f5sheaf_univπ 1 2)) q)
    (e : MvPolynomial.homogeneousSubmodule (Fin 2) ℂ 1 ≃ₗ[ℂ] (Fin 2 → ℂ))
    (hpoints : ∀ t : ComplexPoint T, ∃ I : SaturatedIdeal 1,
      (∃ d₀ : ℕ, ∀ d ≥ d₀,
        (quotientHilbertFunction 1 I.ideal d : ℚ) = (1 : Polynomial ℚ).eval (d : ℚ)) ∧
      hilb_fibreKernel q t = (equationSpace 1 I.ideal 1).map e.toLinearMap)
    (hrealize : ∀ I : SaturatedIdeal 1,
      (∃ d₀ : ℕ, ∀ d ≥ d₀,
        (quotientHilbertFunction 1 I.ideal d : ℚ) = (1 : Polynomial ℚ).eval (d : ℚ)) →
      ∃ t : ComplexPoint T,
        hilb_fibreKernel q t = (equationSpace 1 I.ideal 1).map e.toLinearMap)
    (I : Fin 2 → SaturatedIdeal 1)
    (hpoly : ∀ j, ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (quotientHilbertFunction 1 (I j).ideal d : ℚ) = (1 : Polynomial ℚ).eval (d : ℚ))
    (g₀ g₁ : ComplexPoint (f5_grassmannianOver 1 2 (Spec ↧ℂ) f5_complexStructure))
    (hg₀ : (f5rep_complexEquiv g₀ : Submodule ℂ (Fin 2 → ℂ)) =
      (equationSpace 1 (I 0).ideal 1).map e.toLinearMap)
    (hg₁ : (f5rep_complexEquiv g₁ : Submodule ℂ (Fin 2 → ℂ)) =
      (equationSpace 1 (I 1).ideal 1).map e.toLinearMap)
    (hsep : (fun j : Fin 2 => if j = 0 then (1 : ℂ) else 0) ∈
        (equationSpace 1 (I 0).ideal 1).map e.toLinearMap ∧
      (fun j : Fin 2 => if j = 0 then (1 : ℂ) else 0) ∉
        (equationSpace 1 (I 1).ideal 1).map e.toLinearMap) :
    ∃ t₀ t₁ : ComplexPoint T, Point.map f t₀ = g₀ ∧ Point.map f t₁ = g₁ ∧ t₀ ≠ t₁ := by
  obtain ⟨t₀, ht₀⟩ :=
    (hilb_f5_equation_point_range q f hf 1 e hpoints hrealize g₀).2 ⟨I 0, hpoly 0, hg₀⟩
  obtain ⟨t₁, ht₁⟩ :=
    (hilb_f5_equation_point_range q f hf 1 e hpoints hrealize g₁).2 ⟨I 1, hpoly 1, hg₁⟩
  refine ⟨t₀, t₁, ht₀, ht₁, ?_⟩
  intro ht
  have hg : g₀ = g₁ := ht₀.symm.trans ((congrArg (Point.map f) ht).trans ht₁)
  have heq : (equationSpace 1 (I 0).ideal 1).map e.toLinearMap =
      (equationSpace 1 (I 1).ideal 1).map e.toLinearMap :=
    hg₀.symm.trans ((congrArg
      (fun g => (f5rep_complexEquiv g : Submodule ℂ (Fin 2 → ℂ))) hg).trans hg₁)
  exact hsep.2 (heq ▸ hsep.1)

end HodgeLean.Foundations.Library.Hilbert
