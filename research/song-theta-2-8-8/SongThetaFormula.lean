import SongThetaOrbit
import ThrackleFormula.Theorem

namespace Thrackle
namespace SongTheta

/-- The three nonidentity operations in Song's Appendix A formula. -/
inductive Symmetry where
  | exchange | reversal | exchangeReversal
  deriving DecidableEq

def Symmetry.edge : Symmetry → Nat → Nat
  | .exchange => swapPathsEdge
  | .reversal => reversePathsEdge
  | .exchangeReversal => swapPathsEdge ∘ reversePathsEdge

def Symmetry.mirrored : Symmetry → Bool
  | .exchange | .reversal => true
  | .exchangeReversal => false

def Symmetry.reversed : Symmetry → Bool
  | .exchange => false
  | .reversal | .exchangeReversal => true

def Symmetry.pattern (g : Symmetry) (P : Diagram) : Diagram :=
  match g with
  | .exchange => swapPattern P
  | .reversal => reversePattern P
  | .exchangeReversal => swapPattern (reversePattern P)

def atomKeys : List Var :=
  (signPairs.map fun (e, f) => Var.s e f) ++
    (orderTriples.map fun (e, f, h) => Var.o e f h)

def signNode (e f : Nat) : M Node :=
  if e < f then mkVar (.s e f) else mkVar (.s f e) >>= mkNot

def imageNode (g : Symmetry) (key : Var) : M Node := do
  match key with
  | .s e f =>
    let node ← signNode (g.edge e) (g.edge f)
    if g.mirrored then mkNot node else pure node
  | .o e f h =>
    let node ← before (g.edge e) (g.edge f) (g.edge h)
    if g.reversed then mkNot node else pure node
  | _ => mkVar key

def extendPrefix (previous : Option Node) (same : Node) : M Node :=
  match previous with
  | none => pure same
  | some prior => mkAnd [prior, same]

/-- Each comparison uses the shared prefix of equal coordinates, exactly
in the order used by the published symmetry encoder. -/
def lexSteps : List (Node × Node) → Option Node → M (List Node)
  | [], previous => pure [previous.getD tt]
  | (a, b) :: rest, previous => do
    let na ← mkNot a
    let less ← mkAnd (previous.toList ++ [na, b])
    let different ← mkXor a b
    let same ← mkNot different
    let equalSoFar ← extendPrefix previous same
    let terms ← lexSteps rest (some equalSoFar)
    pure (less :: terms)

def lexConstraint (left right : List Node) : M Node := do
  let terms ← lexSteps (left.zip right) none
  mkOr terms

def addSymmetry (left : List Node) (g : Symmetry) : M Node := do
  let image ← atomKeys.mapM (imageNode g)
  lexConstraint left image

def constrainedStatements : M (List Node) := do
  let base ← statements graph
  let originals ← atomKeys.mapM mkVar
  let constraints ← [Symmetry.exchange, .reversal, .exchangeReversal].mapM (addSymmetry originals)
  pure (base ++ constraints)

def constrainedCnf : Cnf :=
  Cnf.ofStatements (constrainedStatements Table.initial).1

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let cnf := constrainedCnf
    IO.FS.writeFile path cnf.dimacs
    IO.println s!"{cnf.nv} variables, {cnf.clauses.size} clauses"
    return 0
  | _ =>
    IO.eprintln "Expected the output DIMACS path."
    return 2

end SongTheta
end Thrackle
