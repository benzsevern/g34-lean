/-
CraftBuilds: small altered builds, the negative controls of the kernel replay (`controls.py` runs them).

  lean --run CraftBuilds.lean OUTDIR

Writes one directory per case, OUTDIR/CASE/build/lib/lean, with the compiled files of a toy library: HodgeLean.K, HodgeLean.N,
HodgeLean.M and the root HodgeLean. Every constant is first accepted by the kernel (`addDeclCore`); then the files are
altered as the case says. In the cases marked FALSE the module HodgeLean.M contains a theorem `HodgeLean.bad` that is
false in the library that the files describe, so a sound check of the whole build must refuse it somewhere.
Nothing here is part of the library.
-/
import Lean
open Lean

abbrev KEnv := Kernel.Environment

def add (env : KEnv) (d : Declaration) : IO KEnv := do
  match env.addDeclCore 0 0 d (cancelTk? := none) with
  | .ok e => return e
  | .error e => throw <| IO.userError s!"craft: the kernel refused a starting declaration: {← (e.toMessageData {}).toString}"

def nat : Expr := .const ``Nat []
def lit (n : Nat) : Expr := .lit (.natVal n)
def false' : Expr := .const ``False []
def eqN (a b : Expr) : Expr := mkApp3 (.const ``Eq [1]) nat a b
def reflN (a : Expr) : Expr := mkApp2 (.const ``Eq.refl [1]) nat a
def c (n : Name) : Expr := .const n []
def nm (s : String) : Name := `HodgeLean ++ s.toName

def defn (n : Name) (type value : Expr) : Declaration :=
  .defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe }
def thm (n : Name) (type value : Expr) : Declaration :=
  .thmDecl { name := n, levelParams := [], type, value }

/-- The exported form of a constant whose body is hidden. -/
def hide (ci : ConstantInfo) : ConstantInfo :=
  .axiomInfo { name := ci.name, levelParams := ci.levelParams, type := ci.type, isUnsafe := ci.isUnsafe }

structure ToyMod where
  name : Name
  imports : Array Import := #[{ module := `Init }]
  priv : Array ConstantInfo
  pub : Array ConstantInfo
  /-- constants placed in the `.ir` file; Lean writes none there -/
  ir : Array ConstantInfo := #[]
  isModule : Bool := true

def dataOf (m : ToyMod) (cs : Array ConstantInfo) : ModuleData :=
  { isModule := m.isModule, imports := m.imports, constNames := cs.map (·.name), constants := cs, extraConstNames := #[], entries := #[] }

def write (lib : System.FilePath) (m : ToyMod) : IO Unit := do
  let f := (m.name.components.foldl (fun p s => p / s.toString) lib).addExtension "olean"
  if let some d := f.parent then IO.FS.createDirAll d
  if m.isModule then
    saveModuleDataParts m.name #[(OLeanLevel.exported.adjustFileName f, dataOf m m.pub),
      (OLeanLevel.server.adjustFileName f, dataOf m m.pub), (OLeanLevel.private.adjustFileName f, dataOf m m.priv)]
    saveModuleDataParts (m.name ++ `ir) #[(f.withExtension "ir.sig", dataOf m #[]), (f.withExtension "ir", dataOf m m.ir)]
  else saveModuleData f m.name (dataOf m m.priv)

/-- Adds the declarations in order and returns the constants they make, by name. -/
def build (env : KEnv) (ds : List Declaration) (names : List Name) : IO (KEnv × Array ConstantInfo) := do
  let mut env := env
  for d in ds do env ← add env d
  let mut out := #[]
  for n in names do
    let some ci := env.find? n | throw <| IO.userError s!"craft: no constant {n}"
    out := out.push ci
  return (env, out)

def imp (s : String) (isExported := true) (isMeta := false) : Import := { module := nm s, isExported, isMeta }
def init : Import := { module := `Init }

/-- Hides the constants with the given names. -/
def hideIn (ns : List Name) (cs : Array ConstantInfo) : Array ConstantInfo :=
  cs.map fun ci => if ns.contains ci.name then hide ci else ci

def alter (n : Name) (g : ConstantInfo → ConstantInfo) (cs : Array ConstantInfo) : Array ConstantInfo :=
  cs.map fun ci => if ci.name == n then g ci else ci

def retype (t : Expr) : ConstantInfo → ConstantInfo
  | .axiomInfo v => .axiomInfo { v with type := t } | ci => ci
def revalue (v' : Expr) : ConstantInfo → ConstantInfo
  | .defnInfo v => .defnInfo { v with value := v' } | .thmInfo v => .thmInfo { v with value := v' } | ci => ci

/-- A build from the modules N and M (and K), with the trivial rest. -/
def writeCase (out : System.FilePath) (case : String) (n m : ToyMod) (k : Option ToyMod := none) (triv : ConstantInfo) : IO Unit := do
  let lib := out / case / "build" / "lib" / "lean"
  let k := k.getD { name := nm "K", priv := #[triv], pub := #[hide triv] }
  for x in [k, n, m] do write lib x
  write lib { name := `HodgeLean, isModule := false, imports := #[init, imp "K", imp "M"], priv := #[], pub := #[] }
  IO.println s!"case {case} written"

/-- The value kept in the file for the application `e`, with the range of loose variables set to 0. -/
def forged (e : Expr) : UInt64 := let d : UInt64 := e.data; d &&& 0xFFFFFFFFFFF

def bytes (x : UInt64) : ByteArray := ⟨(Array.range 8).map fun i => (x >>> (8 * i.toUInt64)).toUInt8⟩

/-- Replaces the only occurrence of the 8 bytes of `a` by those of `b`. -/
def patch (f : System.FilePath) (a b : UInt64) : IO Unit := do
  let s ← IO.FS.readBinFile f; let x := bytes a; let y := bytes b
  let at' := (List.range (s.size / 8)).filter fun i => (List.range 8).all fun j => s.get! (8 * i + j) == x.get! j
  let [i] := at' | throw <| IO.userError s!"craft: {at'.length} places for the stored value"
  IO.setAccessRights f { user := { read := true, write := true } }
  IO.FS.writeBinFile f ((List.range 8).foldl (fun s j => s.set! (8 * i + j) (y.get! j)) s)

unsafe def main (args : List String) : IO UInt32 := do
  let [out] := args | throw <| IO.userError "usage: CraftBuilds.lean OUTDIR"
  let out : System.FilePath := out
  initSearchPath (← findSysroot)
  let base := (← importModules #[init] {} 0 (loadExts := false)).toKernelEnv
  let f := nm "f"; let hf := nm "hf"; let bad := nm "bad"
  let (_, t) ← build base [thm (nm "triv") (c ``True) (c ``True.intro)] [nm "triv"]
  let triv := t[0]!
  let impM := #[init, imp "N"]
  let mod (s : String) (priv pub : Array ConstantInfo) (imports := #[init]) : ToyMod := { name := nm s, imports, priv, pub }
  let one (n : Name) (type value : Expr) (env : KEnv) := build env [thm n type value] [n]
  -- N0: f := 0 and hf : f = 0; hf1 : f = 1 belongs to f := 1.
  let (e0, n0) ← build base [defn f nat (lit 0), thm hf (eqN (c f) (lit 0)) (reflN (lit 0))] [f, hf]
  let (e1, n1) ← build base [defn f nat (lit 1), thm hf (eqN (c f) (lit 1)) (reflN (lit 1))] [f, hf]

  -- good: nothing altered.
  let (_, m0) ← one (nm "fine") (eqN (c f) (lit 0)) (c hf) e0
  writeCase out "good" (mod "N" n0 (hideIn [f, hf] n0)) (mod "M" m0 (hideIn [nm "fine"] m0) impM) none triv

  -- exported-body: the private f is 0, the exported f is 1 (same name and type). FALSE: bad : 1 = 0.
  -- M is accepted where f := 1 and hf : f = 0 is an axiom, as an importer sees them.
  let (eb, _) ← build base [defn f nat (lit 1), .axiomDecl { name := hf, levelParams := [], type := eqN (c f) (lit 0), isUnsafe := false }] []
  let (_, mb) ← one bad (eqN (lit 1) (lit 0)) (c hf) eb
  writeCase out "exported-body" (mod "N" n0 (alter f (revalue (lit 1)) (hideIn [hf] n0))) (mod "M" mb (hideIn [bad] mb) impM) none triv

  -- hidden-body: f is hidden; its private body is 0, while the exported hf says f = 1 (true for the body 1). FALSE in M: f = 1.
  let (_, mh) ← one bad (eqN (c f) (lit 1)) (c hf) e1
  let n01 := #[n0[0]!, n1[1]!]
  writeCase out "hidden-body" (mod "N" n01 (hideIn [f, hf] n01)) (mod "M" mh (hideIn [bad] mh) impM) none triv

  -- other-build: the same names and the same types of f, with the body 1 throughout. A good build by itself; with the log
  -- of N from `good` it is the body that differs from the one checked elsewhere.
  let (_, mo) ← one (nm "fine") (eqN (c f) (lit 1)) (c hf) e1
  writeCase out "other-build" (mod "N" n1 (hideIn [f, hf] n1)) (mod "M" mo (hideIn [nm "fine"] mo) impM) none triv

  -- exported-type: hf is exported with the type 1 = 0. FALSE: bad : 1 = 0.
  let (ea, _) ← build base [defn f nat (lit 0), .axiomDecl { name := hf, levelParams := [], type := eqN (lit 1) (lit 0), isUnsafe := false }] []
  let (_, mt) ← one bad (eqN (lit 1) (lit 0)) (c hf) ea
  writeCase out "exported-type" (mod "N" n0 (alter hf (retype (eqN (lit 1) (lit 0))) (hideIn [f, hf] n0))) (mod "M" mt (hideIn [bad] mt) impM) none triv

  -- sorry: the hidden body of hf : 1 = 0 uses sorryAx. FALSE: bad : 1 = 0.
  let (es, ns) ← one hf (eqN (lit 1) (lit 0)) (mkApp2 (.const ``sorryAx [0]) (eqN (lit 1) (lit 0)) (c ``Bool.false)) base
  let (_, ms) ← one bad (eqN (lit 1) (lit 0)) (c hf) es
  writeCase out "sorry" (mod "N" ns (hideIn [hf] ns)) (mod "M" ms (hideIn [bad] ms) impM) none triv

  -- own-axiom: the hidden proof of hf uses an axiom declared in N and not exported. FALSE: bad : 1 = 0.
  let ax := nm "ax"
  let (ex, nx) ← build base [.axiomDecl { name := ax, levelParams := [], type := false', isUnsafe := false },
    thm hf (eqN (lit 1) (lit 0)) (mkApp2 (.const ``False.elim [0]) (eqN (lit 1) (lit 0)) (c ax))] [ax, hf]
  let (_, mx) ← one bad (eqN (lit 1) (lit 0)) (c hf) ex
  writeCase out "own-axiom" (mod "N" nx (hideIn [hf] #[nx[1]!])) (mod "M" mx (hideIn [bad] mx) impM) none triv

  -- hidden-sort: I : HS with HS := Prop hidden. An importer that does not see that I is a proposition could project the
  -- number out of a proof. FALSE: bad : 0 = 1.
  let hs := nm "HS"; let i := nm "I"; let d := nm "D"; let a := nm "a"; let b := nm "b"; let hab := nm "hab"
  let mk := i ++ `mk
  let (_, nh) ← build base [defn hs (.sort 1) (.sort 0),
    .inductDecl [] 0 [{ name := i, type := c hs, ctors := [{ name := mk, type := mkForall `n .default nat (c i) }] }] false,
    defn d (.sort 0) (c i), defn a (c d) (.app (c mk) (lit 0)), defn b (c d) (.app (c mk) (lit 1)),
    thm hab (mkApp3 (.const ``Eq [0]) (c d) (c a) (c b)) (mkApp2 (.const ``Eq.refl [0]) (c d) (c a))]
    [hs, i, mk, i ++ `rec, d, a, b, hab]
  let pr := nm "pr"
  let mp : Array ConstantInfo := #[
    .defnInfo { name := pr, levelParams := [], type := mkForall `x .default (c d) nat, value := mkLambda `x .default (c d) (.proj i 0 (.bvar 0)), hints := .abbrev, safety := .safe },
    .thmInfo { name := bad, levelParams := [], type := eqN (lit 0) (lit 1),
               value := mkAppN (.const ``congrArg [0, 1]) #[c d, nat, c a, c b, c pr, c hab] }]
  writeCase out "hidden-sort" (mod "N" nh (hideIn [hs, hab] nh)) (mod "M" mp (hideIn [bad] mp) impM) none triv

  -- ir-constant: the `.ir` file of K holds an axiom K0 : False. M sees K through `meta import` of N only, so the importer
  -- takes K's constants from that file. FALSE: bad : False.
  let k0 := nm "K0"
  let boom : ConstantInfo := .axiomInfo { name := k0, levelParams := [], type := false', isUnsafe := false }
  let mi : Array ConstantInfo := #[.thmInfo { name := bad, levelParams := [], type := false', value := c k0 }]
  let kk : ToyMod := { name := nm "K", priv := #[triv], pub := #[hide triv], ir := #[boom] }
  writeCase out "ir-constant" (mod "N" n0 (hideIn [f, hf] n0) #[init, imp "K" (isExported := false)])
    (mod "M" mi (hideIn [bad] mi) #[init, imp "N" (isExported := false) (isMeta := true)]) (some kk) triv

  -- mutual-header: a mutual pair A, J with J : Nat → Type and J.mk : (k : Nat) → (k = 0 → False) → J 0. In the files the
  -- index of J is counted as a parameter (numParams 1, numIndices 0). FALSE: bad : False.
  let ne (k : Expr) : Expr := mkForall `h .default (eqN k (lit 0)) false'
  let mut j := nm "J"; let mut cA := nm "A0"; let mut idx := 0
  -- Lean's replay takes numParams from the member it meets first (`Name.quickCmp` order); choose names so that this is A.
  while !([j, j ++ `mk, j ++ `rec, cA ++ `rec].all fun x => (Name.quickCmp cA x).isLT || (Name.quickCmp (cA ++ `mk) x).isLT) do
    idx := idx + 1; cA := nm s!"A{idx}"
  let hne := nm "hne"; let x := nm "x"
  let (_, nj) ← build base [
    .inductDecl [] 0 [{ name := cA, type := .sort 1, ctors := [{ name := cA ++ `mk, type := c cA }] },
      { name := j, type := mkForall `n .default nat (.sort 1),
        ctors := [{ name := j ++ `mk, type := mkForall `k .default nat (mkForall `h .default (ne (.bvar 0)) (.app (c j) (lit 0))) }] }] false,
    thm hne (ne (lit 1)) (mkLambda `h .default (eqN (lit 1) (lit 0)) (mkApp2 (c ``Nat.succ_ne_zero) (lit 0) (.bvar 0))),
    defn x (.app (c j) (lit 0)) (mkApp2 (c (j ++ `mk)) (lit 1) (c hne))]
    [cA, cA ++ `mk, cA ++ `rec, j, j ++ `mk, j ++ `rec, hne, x]
  let nj := alter j (fun | .inductInfo v => .inductInfo { v with numParams := 1, numIndices := 0 } | ci => ci) nj
  let mj : Array ConstantInfo := #[.thmInfo { name := bad, levelParams := [], type := false', value := .app (.proj j 0 (c x)) (reflN (lit 0)) }]
  writeCase out "mutual-header" (mod "N" nj (hideIn [hne] nj)) (mod "M" mj (hideIn [bad] mj) impM) none triv

  -- unsafe-recursor: the recursor of a two-element type T is stored as unsafe, with the results of its two rules exchanged.
  -- FALSE: bad : 1 = 0.
  let ty := nm "T"; let ta := ty ++ `a; let tb := ty ++ `b; let r := ty ++ `rec
  let (_, nr) ← build base [.inductDecl [] 0 [{ name := ty, type := .sort 1, ctors := [{ name := ta, type := c ty }, { name := tb, type := c ty }] }] false,
    defn f (mkForall `t .default (c ty) nat)
      (mkLambda `t .default (c ty) (mkAppN (.const r [1]) #[mkLambda `t .default (c ty) nat, lit 0, lit 1, .bvar 0])),
    thm hf (eqN (.app (c f) (c ta)) (lit 0)) (reflN (lit 0))] [ty, ta, tb, r, f, hf]
  let swap : ConstantInfo → ConstantInfo
    | .recInfo v => match v.rules with
      | [p, q] => .recInfo { v with isUnsafe := true, rules := [{ p with rhs := q.rhs }, { q with rhs := p.rhs }] }
      | _ => .recInfo v
    | ci => ci
  let nr := alter r swap nr
  let mr : Array ConstantInfo := #[.thmInfo { name := bad, levelParams := [], type := eqN (lit 1) (lit 0), value := c hf }]
  writeCase out "unsafe-recursor" (mod "N" nr (hideIn [hf] nr)) (mod "M" mr (hideIn [bad] mr) impM) none triv

  -- name-clash: N has cc := 0, not exported at all, and exports hc : cc = 0. M declares its own cc := 1. FALSE: bad : 1 = 0.
  let cc := nm "cc"; let hc := nm "hc"
  let (_, nc) ← build base [defn cc nat (lit 0), thm hc (eqN (c cc) (lit 0)) (reflN (lit 0))] [cc, hc]
  let (_, m1) ← build base [defn cc nat (lit 1)] [cc]
  let mc := m1.push (.thmInfo { name := bad, levelParams := [], type := eqN (lit 1) (lit 0), value := c hc })
  writeCase out "name-clash" (mod "N" nc #[hide nc[1]!]) (mod "M" mc (hideIn [bad] mc) impM) none triv

  -- cycle: N and M import each other; each states the false 1 = 0 and proves it from the other's theorem.
  let q := nm "p"; let q' := nm "q"; let t10 := eqN (lit 1) (lit 0)
  let cn : Array ConstantInfo := #[.thmInfo { name := q, levelParams := [], type := t10, value := c q' }]
  let cm : Array ConstantInfo := #[.thmInfo { name := q', levelParams := [], type := t10, value := c q }]
  writeCase out "cycle" (mod "N" cn (hideIn [q] cn) #[init, imp "M"]) (mod "M" cm (hideIn [q'] cm) impM) none triv

  -- trusted-name: the archive has one more module, Verso.X, under a root name of the trusted list. Its proof is wrong.
  let wrong : ConstantInfo := .thmInfo { name := hf, levelParams := [], type := eqN (lit 1) (lit 0), value := reflN (lit 1) }
  let badM : Array ConstantInfo := #[.thmInfo { name := bad, levelParams := [], type := eqN (lit 1) (lit 0), value := c hf }]
  let (_, nf0) ← build base [defn f nat (lit 0)] [f]
  let vx : Name := `Verso.X
  let vm : ToyMod := { name := vx, priv := #[wrong], pub := #[hide wrong] }
  write (out / "trusted-name" / "build" / "lib" / "lean") vm
  writeCase out "trusted-name" (mod "N" nf0 (hideIn [f] nf0)) (mod "M" badM (hideIn [bad] badM) #[init, imp "N", { module := vx }]) none triv

  -- stored-range: f n = n, exported with its body and with the true theorem hid : f n = n. In the exported file only, the value stored
  -- with the body says that it has no loose variable, so that the kernel does not put the argument in. FALSE: bad : 5 = 6.
  let body (y : Name) : Expr := .app (.lam y nat (.bvar 1) .default) (.bvar 0)
  let fv (y : Name) : Expr := .lam `x nat (body y) .default
  let hid := nm "hid"
  let ft := mkForall `x .default nat nat
  let (_, nf) ← build base [defn f ft (fv `private), thm hid (mkForall `n .default nat (eqN (.app (c f) (.bvar 0)) (.bvar 0))) (mkLambda `n .default nat (reflN (.bvar 0)))] [f, hid]
  let fa (n : Nat) : Expr := .app (c f) (lit n)
  let h (n : Nat) : Expr := .app (c hid) (lit n)
  let trans (x y z p q : Expr) : Expr := mkAppN (.const ``Eq.trans [1]) #[nat, x, y, z, p, q]
  let symm (x y p : Expr) : Expr := mkAppN (.const ``Eq.symm [1]) #[nat, x, y, p]
  let bv : ConstantInfo := .thmInfo <| (fun type value => { name := bad, levelParams := [], type, value }) (eqN (lit 5) (lit 6)) (trans (lit 5) (fa 5) (lit 6) (symm (fa 5) (lit 5) (h 5)) (trans (fa 5) (fa 6) (lit 6) (reflN (fa 5)) (h 6)))
  writeCase out "stored-range" (mod "N" nf (alter f (revalue (fv `exported)) (hideIn [hid] nf))) (mod "M" #[bv] #[hide bv] impM) none triv
  patch (out / "stored-range" / "build" / "lib" / "lean" / "HodgeLean" / "N.olean") (body `exported).data (forged (body `exported))

  return 0
