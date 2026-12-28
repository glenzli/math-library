# The actual cone of the mod-two augmentation

- Exact source: [books/homological-algebra/03_shifts_mapping_cones_and_long_exact_sequences.md:141–145](../../../books/homological-algebra/03_shifts_mapping_cones_and_long_exact_sequences.md#L141-L145), SHA256 `c157268e230aaf1c2e17f6c9b458ed832bfa3127fb11408e5e324c4c61b9a443`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:103–107](../../../books/homological-algebra/SOLUTIONS.md#L103-L107), SHA256 `fa7bcad9817c710c38fc9777eb5253907f683e082ea192c83d6d32e448b08515`.
- Fixed Git revision: `bda8991d8c2259f6c57c27e07300d730ae1b01b6`; independently audited source tree `29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6`; complete marked blocks and chapter 3 context 5–30 and chapter 2 context 26–32 byte-identical in current source.
- Context SHA256: chapter 3 `3c9a70ea68dc8fa22ed70c03ca950424c7dc63c89cf52de9dd36f04dc8e96394`, chapter 2 `6d81c76d8e3fead20a1409490c530450c3dd3ba7c2a39d465ea3491fb3f2941e`.

## Mathematical scope

精确原题141–145、题解103–107和定义上下文第3章5–30、第2章26–32在固定HEAD、独立数学审核 R01树 29e2eae6b0cc2bc1bd6b5ce346b5296e054f88d6 和当前逐字一致。P(2) 由已发布实际自由两项整数投射分解 resolution 沿 e 延拓到整数上次数（原降次数 n 对应上次数 -n），Pneg/Pzero/P_outside 和 P_d 证明两项确是整数模与乘2微分；S 是真实零次单项复形的延拓，singleIso/Szero/S_outside 给出真实坐标。aug 是分解增广的真正延拓，aug_zero 和 aug_neg_zero 核验模二约化与零，aug_quasiIso 是 Mathlib 真实 QuasiIso；H0coordinate 由真实 homologyMap aug 及集中零次复形同调坐标构造，P_homology_other 证明其余同调为零。cone 就是 Mathlib 真正的 CochainComplex.mappingCone aug；coneTwo/One/Zero 由实际双积的规范坐标且另一个分量确为零构造，cone_outside 证明其他所有项为零。cone_d21 核验定义中的真正差分是负乘2，cone_d10 核验模二约化。signed_exact 证明负乘2和约化在整数/模二的真实函数层面正合，middleExact 传回真正锥的对应短复形；cone_d21_mono 和 cone_d10_epi 证明两个端点正合。cone_acyclic 与 cone_homology_zero 核证真正锥在每个整数次数同调为零。完整原题及配对题解，不声称可缩或额外普遍性。已发布依赖 HEAD/live SHA256一致：{'FlatModules': 'a837af486c9ac5dfe572754df61c5762ae30d77b76b7017d1774933bf52d9e0b', 'IntegerResolutions': '5fb012b9cc4c8106f1dacf6b9d9769a3e32d7e8a7ca3a8e7d9808632e416f898'}。

## Verification

All 42 named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports: no axioms outside propext, Classical.choice, Quot.sound. No placeholders. Only this module and two source records are owned. No shared files, commit, or push.
