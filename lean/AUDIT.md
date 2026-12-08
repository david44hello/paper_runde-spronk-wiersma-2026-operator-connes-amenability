# Kernel axiom audit

Lean reported dependencies for 20 distinct declarations in 20 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 1.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Rsw084.additiveQuotientData_nonempty` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rsw084.connectedIdealSplitting_nonempty` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rsw084.discreteCswSystem_nonempty` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rsw084.dualBanachAlg_nonempty` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rsw084.lem_2_1_quotient` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rsw084.lem_3_1_levi_lift` | 8 | `Quot.sound`, `propext` |
| `Rsw084.lem_3_2_mautner` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rsw084.lem_4_1_Fk` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rsw084.lem_b_1_n1` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rsw084.prop_2_2_sl2r` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rsw084.prop_3_3_case1` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rsw084.prop_4_2_slow_dual` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rsw084.prop_4_3_additivity` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rsw084.prop_4_4_spectral_gap` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rsw084.prop_4_5_case2` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rsw084.prop_4_sl3z` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rsw084.sl3zObstructionSystem_nonempty` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rsw084.thm_1_connected` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rsw084.thm_2_discrete` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rsw084.thm_3_vdiag` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
