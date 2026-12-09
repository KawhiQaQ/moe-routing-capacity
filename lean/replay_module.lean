import LeanChecker

/- The CLI treats a module name as a prefix. Calling its own single-module
   procedure directly gives each replay a separate address space, including
   the package entry point whose name is a prefix of every project module. -/
#eval show IO Unit from do
  let some moduleName ← IO.getEnv "MOE_REPLAY_MODULE"
    | throw <| IO.userError "Set MOE_REPLAY_MODULE to the exact Lean module name"
  Lean.initSearchPath (← Lean.findSysroot)
  replayFromImports moduleName.toName
  IO.println s!"Kernel replayed {moduleName}"
