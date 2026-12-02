import Lean
import RowlandMod15.PrefixData
import RowlandMod15.Mod15
/-
T-0014: turn the packed certificate into literal Lean terms.

The command `define_literal` runs the decoder of `Replay.lean` at elaboration time and
adds a definition whose value is the decoded data as a literal term, built directly as an
`Expr` (the elaborator is far too slow on such a literal). The kernel type-checks the
definition as usual. Nothing here is trusted: the theorems in `Prefix.lean` only use that
the kernel evaluates `treeOK` and `stepsOK` to `true` on these terms.
-/
namespace RowlandMod15
open Lean Elab Command

def facExpr (f : Fac) : Expr := toExpr f

def certExpr (x : Cert) : Expr := toExpr x

def CTree.toLit : CTree → Expr
  | .leaf => mkConst ``CTree.leaf
  | .node x l r => mkApp3 (mkConst ``CTree.node) (certExpr x) l.toLit r.toLit

def PStep.toLit : PStep → Expr
  | .small p => mkApp (mkConst ``PStep.small) (toExpr p)
  | .fac fs => mkApp (mkConst ``PStep.fac) (toExpr fs)

def defineLit (name : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .defnDecl {
    name, levelParams := [], type, value, hints := .regular 0, safety := .safe }

/-- Adds `certTree : CTree`, `prefixSteps : List PStep` and `w2Witness : List Nat` as literal terms. -/
elab "define_literal_prefix" : command => do
  let tree := buildTree 24 (parseCerts 4000 (unpackAll certChunks))
  defineLit `RowlandMod15.certTree (mkConst ``CTree) tree.toLit
  let steps := parseSteps 3000 (unpackAll stepChunks)
  let stepsE := steps.foldr (fun st acc => mkApp3 (mkConst ``List.cons [.zero])
    (mkConst ``PStep) st.toLit acc) (mkApp (mkConst ``List.nil [.zero]) (mkConst ``PStep))
  defineLit `RowlandMod15.prefixSteps (mkApp (mkConst ``List [.zero]) (mkConst ``PStep)) stepsE
  -- for each triple of W2, the first index of a window equal to it (the kernel re-checks)
  let R := (states 5 steps).map (· % 15)
  let ws := W2.map (fun t => (windows3 R).findIdx (· == t))
  defineLit `RowlandMod15.w2Witness (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) (toExpr ws)

define_literal_prefix

end RowlandMod15
