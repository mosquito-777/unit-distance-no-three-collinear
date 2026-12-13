import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let top := (args.headD "UnitDistance").toName
  let env ← importModules #[{module := top}] {}
  let mut names : NameSet := {}
  for m in env.header.modules, d in env.header.moduleData do
    if (`UnitDistance).isPrefixOf m.module || m.module == top then
      for c in d.constants do names := names.insert c.name
  for m in env.header.modules, d in env.header.moduleData do
    if (`UnitDistance).isPrefixOf m.module || m.module == top then
      for c in d.constants do
        let kind := if c.isUnsafe || c.isPartial then "exec" else match c with | .thmInfo _ => "thm" | _ => "decl"
        let deps := c.getUsedConstantsAsSet.toList.filter fun n => names.contains n
        IO.println (String.intercalate "\t" (m.module.toString :: kind :: c.name.toString :: (deps.map Name.toString).mergeSort))
