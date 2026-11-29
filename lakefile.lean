import Lake
open Lake DSL

package «quadratic-period» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "c44e0c8ee63ca166450922a373c7409c5d26b00b"

@[default_target]
lean_lib Research where
  roots := #[`QuadraticPeriod, `ExactCover, `SeedBridge, `AdditiveLocal,
    `AdditiveConnected, `AdditiveAlgebra, `AdditivePeriod, `AdditiveLift,
    `AdditiveSeeded, `GeneralConnected, `GeneralFinite, `GeneralLocal,
    `GeneralCyclicBridge, `GeneralCommutation, `GeneralSnakeProduct,
    `GeneralBounds, `GeneralStructure, `GeneralSeeded,
    `PaperStatementAudit, `Solution]
