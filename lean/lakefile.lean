import Lake
open Lake DSL

/-! Lean formalization of the paper *Superdiffusion and contour lines in planar random flows* (`../paper`).
Dependencies are pinned to exact commits. -/

package «PlanarASD» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.unusedSectionVars, true⟩,
    ⟨`linter.unusedSimpArgs, true⟩,
    ⟨`linter.unnecessarySimpa, true⟩,
    ⟨`linter.deprecated, true⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "065356127b1dc0016f66b7283ce0ce2c4055aa55"

/-! Two libraries which are used in proofs only: CoarseGraining in `PlanarASD/Bridge/` and MarkovProcess in
`PlanarASD/Proofs/Process/`. No definition and no statement uses them. -/

require «CoarseGraining» from git
  "https://github.com/scottnarmstrong/CoarseGraining" @ "310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be"

require «MarkovProcess» from git
  "https://github.com/scottnarmstrong/MarkovProcess" @ "666cda029098a1106914fc9fa7abd1727573284a"

@[default_target]
lean_lib «PlanarASD» where
  globs := #[.andSubmodules `PlanarASD]

lean_lib «Comparator» where
  globs := #[.submodules `Comparator]
