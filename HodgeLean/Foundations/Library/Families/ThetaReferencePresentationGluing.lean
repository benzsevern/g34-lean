module

public import HodgeLean.Foundations.Library.Families.ThetaReferencePresentationOverlap
import HodgeLean.Foundations.Library.Families.ThetaReferencePresentationFrames
import HodgeLean.Foundations.Program.TorusAlgebraizationB54AnalyticCoordinates
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Gluing the normalized reference theta coordinates -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Opposite TopologicalSpace
open scoped Topology
open HodgeLean.Foundations.Analytic HodgeLean.Foundations.AutomorphyLineBundle
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.ThetaAmpleComparison
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeCubeThetaComparison

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Families.ThetaReferencePresentationGluing

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  {u : MarkedUniformization X} {Q : LinearMap.BilinForm ℤ (Fin u.rank → ℤ)}
  {hQ : b2_IsRiemannForm (Fin u.rank → ℤ) u.filtration Q}
  {a : b5_V (Fin u.rank → ℤ) u.filtration}
  {e : X ≅ b5_model (Fin u.rank → ℤ) u.filtration u.weightOne Q}
  {n : ℕ} {b : Module.Basis (Fin (n + 1)) ℂ
    (b5_sections (Fin u.rank → ℤ) u.filtration u.weightOne Q 3)}
  {M : X.left.Modules} (P : M.ProjPresentation X.hom n)
  (he : ∀ z, Point.map e.hom (u.cover (z + a)) =
    b5_thetaCover (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ z)
  (hP : P.toProj = e.hom.left ≫ thetaBasisMap (Fin u.rank → ℤ) u.filtration u.weightOne Q hQ b)

local notation "Λ" => (Fin u.rank → ℤ)
local notation "V" => (b5_V Λ u.filtration)
local notation "O" => (ObjectProperty.FullSubcategory.obj (analyticRing X))
local notation "A" => (SheafOfModules.val (Functor.obj (analytifyModules X) M))
local notation "chart" => ThetaReferencePresentationOverlap.chart
local notation "generator" => ThetaReferencePresentationOverlap.generator
local notation "scalarValue" => ThetaReferencePresentationOverlap.scalarValue

private abbrev restrictSection {U W : Opens (ComplexPoint X)} (h : W ≤ U)
    (s : (A).obj (op U)) : (A).obj (op W) := (A).map (homOfLE h).op s

private abbrev restrictScalar {U W : Opens (ComplexPoint X)} (h : W ≤ U)
    (g : (O).obj (op U)) : (O).obj (op W) := (O).map (homOfLE h).op g

private theorem restrictSection_comp {U W T : Opens (ComplexPoint X)}
    (h : W ≤ U) (k : T ≤ W) (s : (A).obj (op U)) :
    restrictSection k (restrictSection h s) = restrictSection (k.trans h) s :=
  ((A).map_comp_apply (homOfLE h).op (homOfLE k).op s).symm

private theorem restrictSection_smul {U W : Opens (ComplexPoint X)} (h : W ≤ U)
    (g : (O).obj (op U)) (s : (A).obj (op U)) :
    restrictSection h (g • s) = restrictScalar h g • restrictSection h s :=
  (A).map_smul (homOfLE h).op g s

private theorem restrictSection_add {U W : Opens (ComplexPoint X)} (h : W ≤ U)
    (s t : (A).obj (op U)) :
    restrictSection h (s + t) = restrictSection h s + restrictSection h t :=
  ((A).map (homOfLE h).op).hom.map_add s t

private theorem restrict_generator (i : Fin (n + 1)) {U W : Opens (ComplexPoint X)}
    (h : W ≤ U) : restrictSection h (generator P i U) = generator P i W :=
  restrictSection_comp (le_top : U ≤ ⊤) h _

private def frameEquiv (i : Fin (n + 1)) {U : Opens (ComplexPoint X)} (hi : U ≤ chart P i) :
    (O).obj (op U) ≃+ (A).obj (op U) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun g : (O).obj (op U) ↦ g • generator P i U)
      (fun g k ↦ add_smul g k _))
    (ThetaReferencePresentationFrames.analytifyGlobalSection_chart_smul_bijective X P i U hi)

private abbrev coefficient (i : Fin (n + 1)) {U : Opens (ComplexPoint X)}
    (hi : U ≤ chart P i) (s : (A).obj (op U)) : (O).obj (op U) :=
  (frameEquiv P i hi).symm s

private theorem coefficient_spec (i : Fin (n + 1)) {U : Opens (ComplexPoint X)}
    (hi : U ≤ chart P i) (s : (A).obj (op U)) : coefficient P i hi s • generator P i U = s :=
  (frameEquiv P i hi).apply_symm_apply s

private theorem coefficient_eq (i : Fin (n + 1)) {U : Opens (ComplexPoint X)}
    (hi : U ≤ chart P i) (s : (A).obj (op U)) (g : (O).obj (op U))
    (hg : g • generator P i U = s) : coefficient P i hi s = g :=
  (Equiv.symm_apply_eq (frameEquiv P i hi).toEquiv).mpr hg.symm

private theorem coefficient_restrict (i : Fin (n + 1)) {U W : Opens (ComplexPoint X)}
    (h : W ≤ U) (hi : U ≤ chart P i) (s : (A).obj (op U)) :
    coefficient P i (h.trans hi) (restrictSection h s) = restrictScalar h (coefficient P i hi s) := by
  apply coefficient_eq
  rw [← restrict_generator P i h, ← restrictSection_smul, coefficient_spec]

private theorem coefficient_add (i : Fin (n + 1)) {U : Opens (ComplexPoint X)}
    (hi : U ≤ chart P i) (s t : (A).obj (op U)) :
    coefficient P i hi (s + t) = coefficient P i hi s + coefficient P i hi t :=
  (frameEquiv P i hi).symm.map_add s t

private theorem coefficient_smul (i : Fin (n + 1)) {U : Opens (ComplexPoint X)}
    (hi : U ≤ chart P i) (g : (O).obj (op U)) (s : (A).obj (op U)) :
    coefficient P i hi (g • s) = g * coefficient P i hi s := by
  apply coefficient_eq
  rw [mul_smul, coefficient_spec]

private def localValue (b : Module.Basis (Fin (n + 1)) ℂ
    (b5_sections Λ u.filtration u.weightOne Q 3)) (i : Fin (n + 1))
    {U : Opens (ComplexPoint X)} (hi : U ≤ chart P i) (s : (A).obj (op U))
    (z : u.domain a U) : ℂ :=
  scalarValue (coefficient P i hi s) ⟨u.cover (z.val + a), z.2⟩ * (b i).val z

private theorem localValue_restrict (i : Fin (n + 1)) {U W : Opens (ComplexPoint X)}
    (h : W ≤ U) (hi : U ≤ chart P i) (s : (A).obj (op U)) (z : u.domain a W) :
    localValue P b i (h.trans hi) (restrictSection h s) z =
      localValue P b i hi s ⟨z.val, h z.2⟩ := by
  have hval :
      scalarValue (restrictScalar h (coefficient P i hi s)) ⟨u.cover (z.val + a), z.2⟩ =
        scalarValue (coefficient P i hi s) ⟨u.cover (z.val + a), h z.2⟩ := rfl
  unfold localValue
  rw [coefficient_restrict P i h hi s]
  exact congrArg (· * (b i).val z) hval

include he hP in
private theorem localValue_overlap {U : Opens (ComplexPoint X)} (i j : Fin (n + 1))
    (hi : U ≤ chart P i) (hj : U ≤ chart P j) (s : (A).obj (op U)) (z : u.domain a U) :
    localValue P b i hi s z = localValue P b j hj s z := by
  obtain ⟨g, hg, hval⟩ := ThetaReferencePresentationOverlap.exists_chart_ratio P he hP i j
  have hr : restrictScalar hi g • generator P i U = generator P j U := by
    rw [← restrict_generator P i hi, ← restrictSection_smul, hg, restrict_generator]
  have hc : coefficient P i hi s = coefficient P j hj s * restrictScalar hi g := by
    apply coefficient_eq
    rw [mul_smul, hr, coefficient_spec]
  have hn := (ThetaReferencePresentationOverlap.mem_chart_iff P he hP i z.val).mp (hi z.2)
  unfold localValue
  rw [hc]
  change (scalarValue (coefficient P j hj s) ⟨u.cover (z.val + a), z.2⟩ *
    scalarValue g ⟨u.cover (z.val + a), hi z.2⟩) * (b i).val z = _
  rw [hval ⟨z.val, hi z.2⟩, mul_assoc, div_mul_cancel₀ _ hn]

include he hP in
private theorem localValue_injective {U : Opens (ComplexPoint X)} (i : Fin (n + 1))
    (hi : U ≤ chart P i) : Function.Injective (localValue (a := a) P b i hi) := by
  intro s t h
  have hc : coefficient P i hi s = coefficient P i hi t := by
    apply Subtype.ext
    funext x
    obtain ⟨z, hz⟩ := ThetaReferencePresentationOverlap.translated_cover_surjective u a x.val
    change u.cover (z + a) = x.val at hz
    have hzU : z ∈ u.domain a U := by
      change u.cover (z + a) ∈ U
      rw [hz]
      exact x.2
    let w : u.domain a U := ⟨z, hzU⟩
    have hx : (⟨u.cover (w.val + a), w.2⟩ : U) = x := Subtype.ext hz
    have hn := (ThetaReferencePresentationOverlap.mem_chart_iff P he hP i w.val).mp (hi w.2)
    have hv := congrFun h w
    unfold localValue at hv
    rw [hx] at hv
    exact mul_right_cancel₀ hn hv
  exact ((frameEquiv P i hi).symm).injective hc

include he hP in
/-- The cubed theta basis covers the translated lift by its projective charts.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Cor. 4.5.3
(checked against source). -/
theorem exists_chart_at (z : V) : ∃ i, u.cover (z + a) ∈ chart P i := by
  classical
  by_contra h
  apply b54_sectionCoordinates_ne_zero Λ u.filtration u.weightOne Q b z
    (b5_Lcube_basepointFree Λ u.filtration u.weightOne Q hQ z)
  funext i
  by_contra hn
  exact h ⟨i, (ThetaReferencePresentationOverlap.mem_chart_iff P he hP i z).mpr hn⟩

include he hP in
private def normalizedValue (U : Opens (ComplexPoint X)) (s : (A).obj (op U))
    (z : u.domain a U) : ℂ :=
  let i := (exists_chart_at P he hP z.val).choose
  let W := U ⊓ chart P i
  localValue P b i (inf_le_right : W ≤ chart P i) (restrictSection (inf_le_left : W ≤ U) s)
    ⟨z.val, ⟨z.2, (exists_chart_at P he hP z.val).choose_spec⟩⟩

private theorem normalizedValue_local {U W : Opens (ComplexPoint X)} (hW : W ≤ U)
    (i : Fin (n + 1)) (hi : W ≤ chart P i) (s : (A).obj (op U)) (z : u.domain a W) :
    normalizedValue P he hP U s ⟨z.val, hW z.2⟩ =
      localValue P b i hi (restrictSection hW s) z := by
  let j := (exists_chart_at P he hP z.val).choose
  let T := W ⊓ chart P j
  let hT : T ≤ W := inf_le_left
  let hTj : T ≤ chart P j := inf_le_right
  let hUj : U ⊓ chart P j ≤ U := inf_le_left
  let hJ : T ≤ U ⊓ chart P j := le_inf (hT.trans hW) hTj
  let zT : u.domain a T := ⟨z.val, ⟨z.2, (exists_chart_at P he hP z.val).choose_spec⟩⟩
  have hj := localValue_restrict P (b := b) j hJ inf_le_right (restrictSection hUj s) zT
  have hi' := localValue_restrict P (b := b) i hT hi (restrictSection hW s) zT
  rw [restrictSection_comp] at hj hi'
  exact hj.symm.trans
    ((localValue_overlap P he hP j i hTj (hT.trans hi) _ zT).trans hi')

include he hP in
private theorem cover_by_charts (U : Opens (ComplexPoint X)) : U ≤ ⨆ i, U ⊓ chart P i := by
  intro x hx
  obtain ⟨z, rfl⟩ := ThetaReferencePresentationOverlap.translated_cover_surjective u a x
  obtain ⟨i, hi⟩ := exists_chart_at P he hP z
  exact Opens.mem_iSup.mpr ⟨i, ⟨hx, hi⟩⟩

private theorem normalizedValue_holomorphic (U : Opens (ComplexPoint X)) (s : (A).obj (op U)) :
    normalizedValue P he hP U s ∈ holomorphicOn (u.domain a U) := by
  classical
  let G (z : V) : ℂ := if hz : z ∈ u.domain a U then normalizedValue P he hP U s ⟨z, hz⟩ else 0
  refine ⟨G, ?_, ?_⟩
  swap
  · intro z
    change normalizedValue P he hP U s z =
      (if hz : z.val ∈ u.domain a U then normalizedValue P he hP U s ⟨z.val, hz⟩ else 0)
    rw [dite_eq_left z.2]
  intro z hz
  obtain ⟨i, hi⟩ := exists_chart_at P he hP z
  let W := U ⊓ chart P i
  let g := coefficient P i (inf_le_right : W ≤ chart P i)
    (restrictSection (inf_le_left : W ≤ U) s)
  have hg : (f4_analytification X).IsHolFun (scalarValue g) := g.prop
  obtain ⟨F, hF, hval⟩ := (ThetaReferencePresentationOverlap.holomorphic_iff_translated
    u a W (scalarValue g)).mp hg
  have hW : IsOpen (u.domain a W) :=
    W.isOpen.preimage (u.continuous_cover.comp (continuous_id.add continuous_const))
  have hzW : z ∈ u.domain a W := ⟨hz, hi⟩
  have hlocal := (hF z hzW).differentiableAt (hW.mem_nhds hzW)
  have heq : G =ᶠ[𝓝 z] fun w ↦ F w * (b i).val w := by
    filter_upwards [hW.mem_nhds hzW] with w hw
    have hU : w ∈ u.domain a U := hw.1
    change (if h : w ∈ u.domain a U then normalizedValue P he hP U s ⟨w, h⟩ else 0) = _
    rw [dite_eq_left hU, normalizedValue_local P he hP (inf_le_left : W ≤ U) i inf_le_right s ⟨w, hw⟩]
    exact congrArg (· * (b i).val w) (hval ⟨w, hw⟩)
  exact ((hlocal.mul ((b i).prop.1 z)).congr_of_eventuallyEq heq).differentiableWithinAt

private theorem normalizedValue_shift (U : Opens (ComplexPoint X)) (s : (A).obj (op U))
    (l : Λ) (z : u.domain a U) :
    normalizedValue P he hP U s (u.shift l z) =
      b5_factor Λ u.filtration u.weightOne Q l z.val ^ 3 * normalizedValue P he hP U s z := by
  obtain ⟨i, hi⟩ := exists_chart_at P he hP z.val
  let W := U ⊓ chart P i
  let w : u.domain a W := ⟨z.val, ⟨z.2, hi⟩⟩
  have hq : u.cover ((u.shift l w).val + a) = u.cover (w.val + a) :=
    ((u.fibres (w.val + a) ((u.shift l w).val + a)).mpr
      ⟨l, add_right_comm w.val (b5_lattice Λ u.filtration l) a⟩).symm
  have hx : (⟨u.cover ((u.shift l w).val + a), (u.shift l w).2⟩ : W) =
      ⟨u.cover (w.val + a), w.2⟩ := Subtype.ext hq
  have hshift := normalizedValue_local P he hP (inf_le_left : W ≤ U) i inf_le_right s
    (u.shift l w)
  have hbase := normalizedValue_local P he hP (inf_le_left : W ≤ U) i inf_le_right s w
  change normalizedValue P he hP U s (u.shift l z) = _ at hshift
  change normalizedValue P he hP U s z = _ at hbase
  rw [hshift, hbase]
  unfold localValue
  rw [hx]
  change _ * (b i).val (w.val + b5_lattice Λ u.filtration l) = _
  rw [(b i).prop.2 l w.val, mul_left_comm]

include he hP in
private def normalizedSection (U : Opens (ComplexPoint X)) (s : (A).obj (op U)) :
    u.factorSectionsOn Q 3 a U :=
  ⟨normalizedValue P he hP U s, normalizedValue_holomorphic P he hP U s,
    normalizedValue_shift P he hP U s⟩

private def restrictFactor {U W : Opens (ComplexPoint X)} (h : W ≤ U)
    (s : u.factorSectionsOn Q 3 a U) : u.factorSectionsOn Q 3 a W := by
  refine ⟨fun z ↦ s.val ⟨z.val, h z.2⟩, ?_, ?_⟩
  · obtain ⟨F, hF, hval⟩ := s.prop.1
    exact ⟨F, hF.mono (fun _ hz ↦ h hz), fun z ↦ hval ⟨z.val, h z.2⟩⟩
  · intro l z
    exact s.prop.2 l ⟨z.val, h z.2⟩

private theorem normalizedSection_injective (U : Opens (ComplexPoint X)) :
    Function.Injective (normalizedSection P he hP U) := by
  intro s t h
  let W (i : Fin (n + 1)) := U ⊓ chart P i
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X)) :=
    (SheafOfModules.toSheaf (analyticRing X)).obj ((analytifyModules X).obj M)
  refine TopCat.Sheaf.eq_of_locally_eq' F W U (fun _ ↦ homOfLE inf_le_left)
    (cover_by_charts P he hP U) s t (fun i ↦ ?_)
  apply localValue_injective P he hP i inf_le_right
  funext z
  have hv := congrArg (fun r : u.factorSectionsOn Q 3 a U ↦ r.val ⟨z.val, z.2.1⟩) h
  exact (normalizedValue_local P he hP (inf_le_left : W i ≤ U) i inf_le_right s z).symm.trans
    (hv.trans (normalizedValue_local P he hP (inf_le_left : W i ≤ U) i inf_le_right t z))

private theorem normalizedSection_surjective (U : Opens (ComplexPoint X)) :
    Function.Surjective (normalizedSection P he hP U) := by
  intro f
  let W (i : Fin (n + 1)) := U ⊓ chart P i
  let hW (i : Fin (n + 1)) : W i ≤ U := inf_le_left
  let hi (i : Fin (n + 1)) : W i ≤ chart P i := inf_le_right
  have hn (i : Fin (n + 1)) (z : u.domain a (W i)) : (b i).val z ≠ 0 :=
    (ThetaReferencePresentationOverlap.mem_chart_iff P he hP i z.val).mp (hi i z.2)
  have hd (i : Fin (n + 1)) := ThetaReferencePresentationOverlap.exists_descended_quotient
    u Q a (W i) (restrictFactor (hW i) f) (b i) (hn i)
  let t (i : Fin (n + 1)) : (A).obj (op (W i)) := (hd i).choose • generator P i (W i)
  have ht (i : Fin (n + 1)) (z : u.domain a (W i)) :
      localValue P b i (hi i) (t i) z = f.val ⟨z.val, hW i z.2⟩ := by
    unfold localValue
    rw [coefficient_eq P i (hi i) (t i) (hd i).choose rfl, (hd i).choose_spec z]
    exact div_mul_cancel₀ _ (hn i z)
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of (ComplexPoint X)) :=
    (SheafOfModules.toSheaf (analyticRing X)).obj ((analytifyModules X).obj M)
  have hc : TopCat.Presheaf.IsCompatible F.1 W t := by
    intro i j
    let T := W i ⊓ W j
    let ki : T ≤ W i := inf_le_left
    let kj : T ≤ W j := inf_le_right
    change restrictSection ki (t i) = restrictSection kj (t j)
    apply localValue_injective P he hP i (ki.trans (hi i))
    funext z
    calc
      _ = f.val ⟨z.val, hW i (ki z.2)⟩ :=
        (localValue_restrict P i ki (hi i) (t i) z).trans (ht i _)
      _ = localValue P b j (kj.trans (hi j)) (restrictSection kj (t j)) z :=
        ((localValue_restrict P j kj (hi j) (t j) z).trans (ht j _)).symm
      _ = _ := localValue_overlap P he hP j i (kj.trans (hi j)) (ki.trans (hi i)) _ z
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' F W U (fun i ↦ homOfLE (hW i))
    (cover_by_charts P he hP U) t hc
  refine ⟨s, Subtype.ext (funext fun z ↦ ?_)⟩
  obtain ⟨i, hz⟩ := exists_chart_at P he hP z.val
  let w : u.domain a (W i) := ⟨z.val, ⟨z.2, hz⟩⟩
  have hh : restrictSection (hW i) s = t i := hs i
  change normalizedValue P he hP U s z = _
  rw [normalizedValue_local P he hP (hW i) i (hi i) s w, hh]
  exact ht i w

private theorem normalizedSection_add (U : Opens (ComplexPoint X)) (s t : (A).obj (op U)) :
    normalizedSection P he hP U (s + t) =
      normalizedSection P he hP U s + normalizedSection P he hP U t := by
  apply Subtype.ext
  funext z
  obtain ⟨i, hi⟩ := exists_chart_at P he hP z.val
  let W := U ⊓ chart P i
  let w : u.domain a W := ⟨z.val, ⟨z.2, hi⟩⟩
  change normalizedValue P he hP U (s + t) z =
    normalizedValue P he hP U s z + normalizedValue P he hP U t z
  rw [normalizedValue_local P he hP (inf_le_left : W ≤ U) i inf_le_right (s + t) w,
    normalizedValue_local P he hP (inf_le_left : W ≤ U) i inf_le_right s w,
    normalizedValue_local P he hP (inf_le_left : W ≤ U) i inf_le_right t w]
  unfold localValue
  rw [restrictSection_add, coefficient_add P i (inf_le_right : W ≤ chart P i)]
  exact add_mul _ _ _

private theorem normalizedSection_restrict {U W : Opens (ComplexPoint X)} (h : W ≤ U)
    (s : (A).obj (op U)) (z : u.domain a W) :
    (normalizedSection P he hP W (restrictSection h s)).val z =
      (normalizedSection P he hP U s).val ⟨z.val, h z.2⟩ := by
  obtain ⟨i, hi⟩ := exists_chart_at P he hP z.val
  let T := W ⊓ chart P i
  let w : u.domain a T := ⟨z.val, ⟨z.2, hi⟩⟩
  let k : T ≤ W := inf_le_left
  change normalizedValue P he hP W (restrictSection h s) z =
    normalizedValue P he hP U s ⟨z.val, h z.2⟩
  rw [normalizedValue_local P he hP k i inf_le_right (restrictSection h s) w,
    normalizedValue_local P he hP (k.trans h) i inf_le_right s w, restrictSection_comp]

private theorem normalizedSection_smul (U : Opens (ComplexPoint X)) (g : (O).obj (op U))
    (s : (A).obj (op U)) (z : u.domain a U) :
    (normalizedSection P he hP U (g • s)).val z =
      scalarValue g ⟨u.cover (z.val + a), z.2⟩ * (normalizedSection P he hP U s).val z := by
  obtain ⟨i, hi⟩ := exists_chart_at P he hP z.val
  let W := U ⊓ chart P i
  let w : u.domain a W := ⟨z.val, ⟨z.2, hi⟩⟩
  let k : W ≤ U := inf_le_left
  change normalizedValue P he hP U (g • s) z =
    scalarValue g ⟨u.cover (z.val + a), z.2⟩ * normalizedValue P he hP U s z
  rw [normalizedValue_local P he hP k i inf_le_right (g • s) w,
    normalizedValue_local P he hP k i inf_le_right s w]
  unfold localValue
  rw [restrictSection_smul, coefficient_smul]
  exact mul_assoc _ _ _

include he hP in
/-- Gluing the normalized theta functions over the chart cover gives factor
coordinates on every open, with the pointwise value in any chart frame.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), Thm. 2.2.3
and §§3.2 and 4.5 (checked against source). -/
theorem exists_factorCoordinates :
    ∃ C : HasFactorCoordinates X M u Q 3 a,
      ∀ (U W : Opens (ComplexPoint X)) (h : W ≤ U) (i : Fin (n + 1)) (_hi : W ≤ chart P i)
        (s : (A).obj (op U)) (g : (O).obj (op W)),
        g • generator P i W = (A).map (homOfLE h).op s →
        ∀ z : u.domain a W, (C.sections U s).val ⟨z.val, h z.2⟩ =
          scalarValue g ⟨u.cover (z.val + a), z.2⟩ * (b i).val z := by
  let C : HasFactorCoordinates X M u Q 3 a :=
    { sections := fun U ↦ AddEquiv.ofBijective
        (AddMonoidHom.mk' (normalizedSection P he hP U) (normalizedSection_add P he hP U))
        ⟨normalizedSection_injective P he hP U, normalizedSection_surjective P he hP U⟩
      restrict := fun h ↦ normalizedSection_restrict P he hP h
      smul := normalizedSection_smul P he hP }
  refine ⟨C, fun U W h i hi s g hg z ↦ ?_⟩
  change normalizedValue P he hP U s ⟨z.val, h z.2⟩ = _
  rw [normalizedValue_local P he hP h i hi s z]
  unfold localValue
  rw [coefficient_eq P i hi (restrictSection h s) g hg]

end HodgeLean.Foundations.Library.Families.ThetaReferencePresentationGluing

#print axioms HodgeLean.Foundations.Library.Families.ThetaReferencePresentationGluing.exists_chart_at
#print axioms HodgeLean.Foundations.Library.Families.ThetaReferencePresentationGluing.exists_factorCoordinates
