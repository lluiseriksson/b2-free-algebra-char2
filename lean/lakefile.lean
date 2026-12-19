import Lake
open Lake DSL

package b2char2 where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib B2Char2 where
  roots := #[`B2Char2]

lean_lib AuditAxioms where
  roots := #[`AuditAxioms]
