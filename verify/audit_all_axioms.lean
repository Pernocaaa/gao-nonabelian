import Lean
import GaoNonabelian

open Lean

def allowedAxioms : Array Name := #[`propext, `Quot.sound, `Classical.choice]

private def collectAxiomsPure (env : Environment) (constName : Name) : Array Name :=
  letI : MonadEnv (ReaderM Environment) := {
    getEnv := read
    modifyEnv := fun _ => pure ()
  }
  (Lean.collectAxioms (m := ReaderM Environment) constName).run env

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `GaoNonabelian }] {} 0
  let mut total := 0
  let mut thms := 0
  let mut defns := 0
  let mut others := 0
  let mut usedAxioms : NameSet := {}
  let mut unsafeCompilerInternals : Array String := #[]
  let mut badDecls : Array String := #[]

  for (name, ci) in env.constants.map₁ do
    if name.getRoot == `GaoNonabelian then
      total := total + 1
      match ci with
      | .axiomInfo _ =>
        badDecls := badDecls.push s!"AXIOM: {name}"
      | .thmInfo _ => thms := thms + 1
      | .defnInfo _ => defns := defns + 1
      | _ => others := others + 1
      let isCompilerArtifact := match name with
        | .str (.str _ "ctorIdx") "_impl" => true
        | .str _ "_unsafe_rec" => true
        | _ => false
      if ci.isUnsafe then
        if isCompilerArtifact then
          unsafeCompilerInternals := unsafeCompilerInternals.push s!"{name}"
        else
          badDecls := badDecls.push s!"UNSAFE: {name}"
      if ci.isPartial && !isCompilerArtifact then
        badDecls := badDecls.push s!"PARTIAL: {name}"
      let axioms := collectAxiomsPure env name
      for a in axioms do
        usedAxioms := usedAxioms.insert a
        if a ∉ allowedAxioms then
          badDecls := badDecls.push s!"DISALLOWED_AXIOM {a} in {name}"

  IO.println s!"GaoNonabelian declarations: total={total}, theorems={thms}, defs={defns}, others={others}"
  let axiomList := usedAxioms.foldl (init := #[]) fun acc n => acc.push n.toString
  IO.println s!"Union of axioms used across entire GaoNonabelian library: {axiomList}"
  IO.println s!"Lean-generated inductive ctorIdx._impl artifacts (isUnsafe): {unsafeCompilerInternals}"
  if !badDecls.isEmpty then
    for b in badDecls do
      IO.println s!"VIOLATION: {b}"
    throw <| IO.userError s!"Full-database audit found {badDecls.size} violation(s)."
  IO.println "Full-database axiom & safety audit passed with 0 violations."
