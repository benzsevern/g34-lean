module

public import HodgeLean.Foundations.Library.Families.ThetaCubeProjective
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheaf
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
import HodgeLean.Foundations.Program.TorusAlgebraizationB56Analytic
import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Cover
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_projPresentation_pullback_sigma_eq_toProj_eq
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_of_iso

/-! # Sections of the reference theta hyperplane

The theta cover tests membership in the projective charts and evaluates their
coordinate ratios. The reference hyperplane supplies the algebraic frames. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaComparison
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaReductions
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeThetaReferenceSections

variable {A : Scheme.{0}} {f : A ⟶ Spec ↧ℂ}
    {Λ : Type} [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
    {F : Submodule ℂ (ℂ ⊗[ℤ] Λ)} {hF : b2_IsWeightOne Λ F}
    {Q : LinearMap.BilinForm ℤ Λ} (hQ : b2_IsRiemannForm Λ F Q)
    (e : Over.mk f ≅ b5_model Λ F hF Q)

/-- Evaluation on the universal cover, transported across the specified scheme isomorphism.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 4.5.1
(checked against source). -/
abbrev referenceCover (z : b5_V Λ F) : ComplexPoint (Over.mk f) :=
  Point.map e.inv (b5_thetaCover Λ F hF Q hQ z)

private theorem cover_surjective : Function.Surjective (referenceCover hQ e) := by
  intro p
  obtain ⟨v, hv⟩ := (b5_theta_homeomorph Λ F hF Q hQ).surjective (Point.map e.hom p)
  refine ⟨b2_coord _ (Quotient.out v), ?_⟩
  change Point.map e.inv (b5_theta Λ F hF Q hQ v) = p
  rw [hv]
  change (p ≫ e.hom) ≫ e.inv = p
  simp only [Category.assoc, e.hom_inv_id, Category.comp_id]

private theorem cover_translate (l : Λ) (z : b5_V Λ F) :
    referenceCover hQ e (z + b5_lattice Λ F l) = referenceCover hQ e z := by
  exact congrArg (Point.map e.inv) (b54_thetaCover_translate Λ F hF Q hQ l z).symm

private abbrev coords {n : ℕ} (_b : Module.Basis (Fin (n + 1)) ℂ (b5_sections Λ F hF Q 3)) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ

/-- The preimage of a standard projective chart under the given theta-basis map.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §4.1
(checked against source). -/
abbrev basisChart {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℂ (b5_sections Λ F hF Q 3))
    (i : Fin (n + 1)) : A.Opens :=
  (e.hom.left ≫ thetaBasisMap Λ F hF Q hQ b) ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i)

/-- The regular coordinate ratio on the preimage of a standard chart.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §4.1
(checked against source). -/
abbrev basisRatioSection {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℂ (b5_sections Λ F hF Q 3)) (i j : Fin (n + 1)) :
    Γ(A, basisChart hQ e b i) :=
  (e.hom.left ≫ thetaBasisMap Λ F hF Q hQ b).app
    (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i))
    (Proj.awayToSection _ (MvPolynomial.X i) (ProjSpace.ratio ℂ n i j))

private theorem eval_generator {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℂ (b5_sections Λ F hF Q 3)) (i : Fin (n + 1))
    (z : b5_V Λ F) : b5_eval Λ F hF Q z (b54_basisGenerator Λ F hF Q b i) = (b i).val z := by
  simp [b54_basisGenerator, b5_eval]

private theorem theta_mem_chart {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℂ (b5_sections Λ F hF Q 3)) (i : Fin (n + 1))
    (z : b5_V Λ F) :
    referenceCover hQ e z ∈ Point.overOpen (basisChart hQ e b i) ↔ (b i).val z ≠ 0 := by
  let G := b5_grade Λ F hF Q
  let v := b54_basisGenerator Λ F hF Q b
  have hv : ∀ j, v j ∈ G 1 := fun j ↦ ⟨b j, rfl⟩
  let φ := b54_gradedAeval G v hv
  have hφ := b54_irrelevant_le_map_of_surjective φ (thetaBasis_aeval_surjective Λ F hF Q hQ b)
  have hXi : φ (MvPolynomial.X i) = v i := MvPolynomial.aeval_X v i
  change ((b5_thetaCover Λ F hF Q hQ z).left ≫ e.inv.left)
    (IsLocalRing.closedPoint ℂ) ∈
      (e.hom.left ≫ Proj.map φ hφ) ⁻¹ᵁ Proj.basicOpen (coords b) (MvPolynomial.X i) ↔ _
  have hc : (e.hom.left ≫ Proj.map φ hφ) ⁻¹ᵁ Proj.basicOpen (coords b) (MvPolynomial.X i) =
      e.hom.left ⁻¹ᵁ Proj.basicOpen G (v i) := by
    change e.hom.left ⁻¹ᵁ ((Proj.map φ hφ) ⁻¹ᵁ Proj.basicOpen (coords b) (MvPolynomial.X i)) = _
    change e.hom.left ⁻¹ᵁ Proj.basicOpen G (φ (MvPolynomial.X i)) = _
    exact congrArg (fun a ↦ e.hom.left ⁻¹ᵁ Proj.basicOpen G a) hXi
  rw [hc]
  change ((b5_thetaCover Λ F hF Q hQ z).left ≫ e.inv.left ≫ e.hom.left)
      (IsLocalRing.closedPoint ℂ) ∈ Proj.basicOpen G (v i) ↔ _
  have he : e.inv.left ≫ e.hom.left = 𝟙 _ := (Over.forget _).congr_map e.inv_hom_id
  rw [he, Category.comp_id]
  change IsLocalRing.closedPoint ℂ ∈
      (Proj.fromOfGlobalSections G (b5_evalGlobal Λ F hF Q z)
        (b5_evaluation_irrelevant_aux Λ F hF Q hQ z)) ⁻¹ᵁ Proj.basicOpen G (v i) ↔ _
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ Nat.one_pos (hv i)]
  have hx : (b5_evalGlobal Λ F hF Q z) (v i) =
      (Scheme.ΓSpecIso ↧ℂ).inv ((b i).val z) := by
    change (Scheme.ΓSpecIso ↧ℂ).inv (b5_eval Λ F hF Q z (v i)) = _
    rw [eval_generator]
  rw [hx]
  constructor
  · intro h hz
    rw [hz, map_zero, Scheme.basicOpen_zero] at h
    exact h
  · intro hz
    rw [Scheme.basicOpen_of_isUnit _ ((Ne.isUnit hz).map (Scheme.ΓSpecIso ↧ℂ).inv.hom)]
    trivial

private theorem theta_ratio_value {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℂ (b5_sections Λ F hF Q 3))
    (i j : Fin (n + 1)) (z : b5_V Λ F) (hz : (b i).val z ≠ 0) :
    Point.evaluate (basisChart hQ e b i) (basisRatioSection hQ e b i j) (referenceCover hQ e z) =
      (b j).val z / (b i).val z := by
  let G := b5_grade Λ F hF Q
  let v := b54_basisGenerator Λ F hF Q b
  have hv : ∀ k, v k ∈ G 1 := fun k ↦ ⟨b k, rfl⟩
  let φ := b54_gradedAeval G v hv
  have hφ := b54_irrelevant_le_map_of_surjective φ (thetaBasis_aeval_surjective Λ F hF Q hQ b)
  let W := Proj.basicOpen (coords b) (MvPolynomial.X i)
  let a := Proj.awayToSection (coords b) (MvPolynomial.X i) (ProjSpace.ratio ℂ n i j)
  let g : b5_model Λ F hF Q ⟶ Over.mk (ProjSpace.π ℂ n) :=
    Over.homMk (thetaBasisMap Λ F hF Q hQ b) (thetaBasisMap_comp_π Λ F hF Q hQ b)
  let p := b5_thetaCover Λ F hF Q hQ z
  have he : Point.map e.hom (referenceCover hQ e z) = p := by
    change (p ≫ e.inv) ≫ e.hom = p
    simp only [Category.assoc, e.inv_hom_id, Category.comp_id]
  calc
    _ = Point.evaluate _ (g.left.app W a) p := by
      change Point.evaluate _ ((e.hom.left ≫ g.left).app W a) (referenceCover hQ e z) = _
      rw [Scheme.Hom.comp_app]
      have heval := Point.evaluate_map e.hom (g.left ⁻¹ᵁ W) (g.left.app W a) (referenceCover hQ e z)
      rw [he] at heval
      exact heval.symm
    _ = (b j).val z / (b i).val z := by
      have hXi : φ (MvPolynomial.X i) = v i := MvPolynomial.aeval_X v i
      have hXj : φ (MvPolynomial.X j) = v j := MvPolynomial.aeval_X v j
      have hchart :=
        Proj.awayToSection_comp_appLE φ hφ (ProjSpace.X_mem_one ℂ n i)
      have hmap := congrArg (fun k => k (ProjSpace.ratio ℂ n i j)) hchart
      change (Proj.map φ hφ).app W a = _ at hmap
      change Point.evaluate _ ((Proj.map φ hφ).app W a) p = _
      rw [hmap]
      change Point.evaluate _ (Proj.awayToSection G (φ (MvPolynomial.X i))
        (Away.map φ (MvPolynomial.X i) (ProjSpace.ratio ℂ n i j))) p = _
      rw [ProjSpace.ratio, Away.map_mk]
      have hden : b5_eval Λ F hF Q z (φ (MvPolynomial.X i)) = (b i).val z :=
        (congrArg (b5_eval Λ F hF Q z) hXi).trans (eval_generator b i z)
      have hnum : b5_eval Λ F hF Q z (φ (MvPolynomial.X j)) = (b j).val z :=
        (congrArg (b5_eval Λ F hF Q z) hXj).trans (eval_generator b j z)
      have hz' : b5_eval Λ F hF Q z (φ (MvPolynomial.X i)) ≠ 0 := hden.trans_ne hz
      have hd : φ (MvPolynomial.X i) ∈ G 1 := φ.map_mem (ProjSpace.X_mem_one ℂ n i)
      rw [b56_evaluate_awayToSection z (b5_evaluation_irrelevant_aux Λ F hF Q hQ z) p rfl hz'
        Nat.one_pos hd, eq_div_iff hz, mul_comm]
      have hr := b56_awayEval_mk Λ F hF Q z hz' hd 1 (φ (MvPolynomial.X j))
        (φ.map_mem (by simpa only [one_smul] using ProjSpace.X_mem_one ℂ n j))
      simpa only [pow_one, hden, hnum] using hr

private theorem cover_differentiableOn (W : A.Opens) (a : Γ(A, W)) :
    DifferentiableOn ℂ (fun z ↦ Point.evaluate W a (referenceCover hQ e z))
      (referenceCover hQ e ⁻¹' Point.overOpen W) := by
  let q := b5_thetaCover Λ F hF Q hQ
  have hq (z : b5_V Λ F) : (q z).left =
      Proj.fromOfGlobalSections (b5_grade Λ F hF Q) (b5_evalGlobal Λ F hF Q z)
        (b5_evaluation_irrelevant_aux Λ F hF Q hQ z) := rfl
  have hfree (z : b5_V Λ F) : ∃ t ∈ b5_grade Λ F hF Q 1, b5_eval Λ F hF Q z t ≠ 0 := by
    obtain ⟨s, hs⟩ := b5_Lcube_basepointFree Λ F hF Q hQ z
    exact ⟨DirectSum.of _ 1 s, ⟨s, rfl⟩, by simpa [b5_eval] using hs⟩
  have hdom : referenceCover hQ e ⁻¹' Point.overOpen W = q ⁻¹' Point.overOpen (e.inv.left ⁻¹ᵁ W) := by
    ext z
    exact Point.mem_overOpen_map_iff e.inv (q z) W
  rw [hdom]
  exact (b56_differentiableOn_evaluate (b5_evaluation_irrelevant_aux Λ F hF Q hQ)
    q hq hfree (e.inv.left ⁻¹ᵁ W) (e.inv.left.app W a)).congr
      (fun z _ ↦ Point.evaluate_map e.inv W a (q z))

private theorem charts_cover {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℂ (b5_sections Λ F hF Q 3)) :
    ⨆ i, basisChart hQ e b i = ⊤ := by
  apply top_unique
  intro x _
  have htop : (⊤ : (Proj (coords b)).Opens) ≤
      ⨆ i, (ProjSpace.stdCover ℂ n).U i :=
    ge_of_eq (ProjSpace.stdCover ℂ n).iSup_eq_top
  have hx : (e.hom.left ≫ thetaBasisMap Λ F hF Q hQ b) x ∈
      ⨆ i, (ProjSpace.stdCover ℂ n).U i := htop trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact Opens.mem_iSup.mpr ⟨i.down, hi⟩

/-- The reference hyperplane pullback presents its actual line by coordinate sections.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §4.1
(checked against source), and the FLT (2026) projective-presentation pullback theorem. -/
theorem pullbackReferencePresentation {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℂ (b5_sections Λ F hF Q 3)) (M : A.Modules)
    (hM : (Scheme.Modules.pullback (e.hom.left ≫ thetaBasisMap Λ F hF Q hQ b)).obj
      (ProjSpace.twistingSheaf ℂ n) ≅ M) :
    ∃ P : M.ProjPresentation f n, P.toProj = e.hom.left ≫ thetaBasisMap Λ F hF Q hQ b := by
  let m := e.hom.left ≫ thetaBasisMap Λ F hF Q hQ b
  have hm : m ≫ ProjSpace.π ℂ n = f := by
    rw [Category.assoc, thetaBasisMap_comp_π]
    exact Over.w e.hom
  obtain ⟨P, _, hP⟩ :=
    HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq
      m (ProjSpace.twistingSheafPresentation ℂ n)
  obtain ⟨P', hP', _⟩ := P.exists_of_iso hM
  let T : M.ProjPresentation f n :=
    ⟨P'.σ, P'.toProj, P'.toProj_π.trans hm, P'.frame, P'.app_ratio_smul⟩
  exact ⟨T, hP'.trans hP⟩


/-- Reading a regular function in a theta chart gives a holomorphic function on its
inverse image. The coordinate ratios on each chart give the theta ratios there.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §§3.1 and 4.1
(checked against source). -/
structure ReferenceChartComparison : Prop where
  surjective : Function.Surjective (referenceCover hQ e)
  translate : ∀ l z, referenceCover hQ e (z + b5_lattice Λ F l) = referenceCover hQ e z
  differentiableOn : ∀ (W : A.Opens) (a : Γ(A, W)),
    DifferentiableOn ℂ (fun z ↦ Point.evaluate W a (referenceCover hQ e z))
      (referenceCover hQ e ⁻¹' Point.overOpen W)
  charts_cover : ∀ {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℂ (b5_sections Λ F hF Q 3)),
    (⨆ i, basisChart hQ e b i) = ⊤
  chart_mem : ∀ {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℂ (b5_sections Λ F hF Q 3)) i z,
    referenceCover hQ e z ∈ Point.overOpen (basisChart hQ e b i) ↔ (b i).val z ≠ 0
  ratio_value : ∀ {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℂ (b5_sections Λ F hF Q 3))
    (i j : Fin (n + 1)) (z : b5_V Λ F), (b i).val z ≠ 0 →
    Point.evaluate (basisChart hQ e b i) (basisRatioSection hQ e b i j)
      (referenceCover hQ e z) = (b j).val z / (b i).val z

/-- The graded evaluation construction has the reference chart comparison.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §4.1 and Thm. 4.5.1
(checked against source). -/
theorem referenceThetaCharts : ReferenceChartComparison hQ e :=
  ⟨cover_surjective hQ e, cover_translate hQ e, cover_differentiableOn hQ e,
    charts_cover hQ e, theta_mem_chart hQ e, theta_ratio_value hQ e⟩

/-- In a reference frame, the associated theta function equals the regular
coefficient evaluated on the cover, multiplied by the reference basis vector.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §§3.1 and 4.1
(checked against source). -/
def SectionEquivInFrames {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℂ (b5_sections Λ F hF Q 3))
    {M : A.Modules} (P : M.ProjPresentation f n)
    (t : Scheme.Modules.sectionModuleOverBase f M ⊤ ≃ₗ[ℂ] b5_sections Λ F hF Q 3) : Prop :=
  ∀ (s : Γ(M, ⊤)) (i : Fin (n + 1)) (r : Γ(A, basisChart hQ e b i)),
    r • M.presheaf.map (homOfLE (le_top : basisChart hQ e b i ≤ ⊤)).op (P.σ i) =
      M.presheaf.map (homOfLE (le_top : basisChart hQ e b i ≤ ⊤)).op s →
    ∀ z : b5_V Λ F, (b i).val z ≠ 0 →
      (t s).val z = (b i).val z * Point.evaluate (basisChart hQ e b i) r (referenceCover hQ e z)

end HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeThetaReferenceSections

end

#print axioms HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeThetaReferenceSections.pullbackReferencePresentation
#print axioms HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeThetaReferenceSections.referenceThetaCharts
#print axioms HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeThetaReferenceSections.SectionEquivInFrames
