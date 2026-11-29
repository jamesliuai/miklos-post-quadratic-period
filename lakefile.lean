import Lake
open Lake DSL

package «quadratic-period» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "065356127b1dc0016f66b7283ce0ce2c4055aa55"

@[default_target]
lean_lib Research where
  roots := #[`QuadraticPeriod, `ExactCover, `SeedBridge, `AdditiveLocal,
    `AdditiveConnected, `AdditiveAlgebra, `AdditivePeriod, `AdditiveLift,
    `AdditiveSeeded, `GeneralConnected, `GeneralFinite, `GeneralLocal,
    `GeneralCyclicBridge, `GeneralCommutation, `GeneralSnakeProduct,
    `GeneralBounds, `GeneralStructure, `GeneralSeeded,
    `PaperStatementAudit, `Solution]

-- Comparator must be able to build the independent specification by name.
-- It is not part of the default proved-development target.
lean_lib Challenge where
  roots := #[`Challenge]
