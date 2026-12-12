import JCA.OffsetRun.CoupledPrefix
import JCA.OffsetRun.CoupledMinimum
import JCA.OffsetRun.Certificates
import JCA.OffsetRun.ShortControls
import JCA.OffsetRun.CurveControls
import JCA.OffsetRun.CoupledControls
import JCA.OffsetRun.CoupledForecast
import JCA.OffsetRun.Document
import JCA.OffsetRun.CoupledFlat
import JCA.OffsetRun.FlatControls

/-!
# Metered compilation to two ordinary monadic rows

The main results are `JCA.OffsetRun.Coupled.three_sat`,
`JCA.OffsetRun.Coupled.prefix_reduction` and `JCA.OffsetRun.Output.verified`.
See `JCA/OffsetRun/README.md` for the offset bounds and the other constructions.
-/
