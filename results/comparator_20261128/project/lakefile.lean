import Lake
open Lake DSL
package comparatorAudit where
require mathlib from "../../../.tools/mathlib4"
@[default_target] lean_lib Audit where
  roots := #[`QuadraticPeriod, `ExactCover, `SeedBridge, `AdditiveLocal, `AdditiveConnected, `AdditiveAlgebra, `AdditivePeriod, `AdditiveLift, `AdditiveSeeded, `GeneralConnected, `GeneralFinite, `GeneralLocal, `GeneralCyclicBridge, `GeneralCommutation, `GeneralSnakeProduct, `GeneralBounds, `GeneralStructure, `GeneralSeeded, `PaperStatementAudit, `Challenge, `Solution, `MismatchSolution, `AxiomSolution]
