# A dated prediction: the τ mass from Koide's relation

*Written 2026-12-03. This file states a falsifiable number before the next measurements; it will
not be edited after them (corrections go below a dated line).*

Koide's relation `Q = (m_e + m_μ + m_τ)/(√m_e + √m_μ + √m_τ)² = 2/3`, taken as exact, with the
CODATA/PDG electron and muon masses (`m_e = 0.51099895000 MeV`, `m_μ = 105.6583755 MeV`), gives

```
m_τ (Koide) = 1776.9690 MeV      (input uncertainty < 0.0001 MeV)
```

Comparison with the measurements available on this date (computed, not fitted):

| measurement | value, MeV | pull from 1776.9690 |
|---|---|---|
| BESIII 2014 (threshold scan) | 1776.91 ± 0.12 | −0.5 σ |
| Belle II 2023 (pseudomass endpoint, PRD 108, 032006) | 1777.09 ± 0.14 | +0.9 σ |
| PDG average before Belle II 2023 | 1776.86 ± 0.12 | −0.9 σ |
| unofficial weighted average including Belle II (Physics Forums) | ≈ 1776.97 ± 0.11 | 0.0 σ |

**What would falsify it.** A world average whose central value differs from `1776.969 MeV` by
more than three of its own standard errors. With an uncertainty of `0.05 MeV` (the scale expected
from Belle II with its full data set and from a future super tau-charm factory) the relation is
tested at the level `|m_τ − 1776.969| > 0.15 MeV`.

**What this is not.** It is a test of the relation, not of any mechanism. Nothing in this project
derives `Q = 2/3` or the phase `δ = 2/9`; see `AMPLITUDE_RING_EN.md`, section 0.
