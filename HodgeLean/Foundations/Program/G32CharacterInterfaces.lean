module

public import HodgeLean.Foundations.Program.CyclotomicWeilDefs
public import HodgeLean.Foundations.Program.G32AssemblyInterfaces
public import HodgeLean.Foundations.Program.G32SupplierDefs

@[expose] public section


noncomputable section

open CategoryTheory HodgeLean.Papers

namespace HodgeLean.Foundations.Program

theorem g32p_root_primitive (S : g32p_Supplier) :
    IsPrimitiveRoot (g32p_root S.m) S.m :=
  Complex.isPrimitiveRoot_exp S.m (NeZero.ne S.m)

def g32p_complexEmbedding (S : g32p_Supplier) :
    HodgeLean.Foundations.cyc_Field S.m →ₐ[ℚ] ℂ :=
  ((IsCyclotomicExtension.zeta_spec S.m ℚ
    (HodgeLean.Foundations.cyc_Field S.m)).embeddingsEquivPrimitiveRoots ℂ
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos S.m))).symm
    ⟨g32p_root S.m, (mem_primitiveRoots (NeZero.pos S.m)).mpr (g32p_root_primitive S)⟩

theorem g32p_complexEmbedding_zeta (S : g32p_Supplier) :
    g32p_complexEmbedding S (g32p_zeta S) = g32p_root S.m := by
  have he := ((IsCyclotomicExtension.zeta_spec S.m ℚ
    (HodgeLean.Foundations.cyc_Field S.m)).embeddingsEquivPrimitiveRoots ℂ
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos S.m))).apply_symm_apply
    ⟨g32p_root S.m, (mem_primitiveRoots (NeZero.pos S.m)).mpr (g32p_root_primitive S)⟩
  have hv := congrArg (fun x : ↥(primitiveRoots S.m ℂ) => (x : ℂ)) he
  simpa only [g32p_complexEmbedding, g32p_zeta,
    IsPrimitiveRoot.embeddingsEquivPrimitiveRoots_apply_coe] using hv

end HodgeLean.Foundations.Program
