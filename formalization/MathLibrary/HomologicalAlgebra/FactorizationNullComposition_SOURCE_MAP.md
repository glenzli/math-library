# 矩阵分解零同伦的两侧复合（练习19.5）

来源：《同调代数》第19章 [练习19.5](../../../books/homological-algebra/19_factorization_homotopy_and_stable_module_maps.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，90–94行，`ch19-ex05`，区间 SHA256 `23f3792ede876473793add07b4429d9b5f686dc0fc83d09463ac925611fe39b5`，固定修订整章 SHA256 `8cd85b494489d344828f75e26c4bcfdf130e23a2e1544daf67314dc2812dc746`。

配对 [练习19.5 解答](../../../books/homological-algebra/SOLUTIONS.md#第十九章)，623–627行，`ch19-ex05-answer`，区间 SHA256 `2494a64a4492dcd489a0066600341fabb740f27db9fcd9bc7cd93e612240b39d`，固定修订整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。同伦定义24–30行 SHA256 `68460d2d6379178e69aa60d16beb6adc3eec4787b2ac50deb82d91d2b35c8632`。题答、同伦定义在 HEAD、独立严格数学审校冻结树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 和当前均逐字一致；其他19.3/19.4差异不动。

[Lean 源码](FactorizationNullComposition.lean) · [局部来源索引](FactorizationNullComposition_SOURCE_INDEX.jsonl)

- 复用 [MatrixFactorizationLifting](MatrixFactorizationLifting.lean) 真实商模及诱导余核映射；WorkResult tree `beaeb4959c1a570e993ea5d549820bd768e9dfd4`，Lean SHA256 `bc27a33428672e2c24d0b6483ba19ff5fc19db9496e7e8f021219054568cc8b5`，冻结及当前完全一致。
- `postcompose_null/precompose_null` 分别证明实际奇偶映射两式，见证为后复合的 v₁s₀,v₀s₁ 与前复合的 s₀v₀,s₁v₁；`compose_first/second` 证明复合仍满足两张真实兼容式。
- `induced_composition` 核证真实 S/(f)-线性余核诱导映射保复合。 `FactorsFiniteFree` 使用实际 R^n，`factor_arbitrary_free` 经任一真实有限自由模块的有限基涵盖全部自由因子。 `factor_pre/postcompose` 保持同一自由因子，`factor_add/smul` 给实际子模。
- `StableHom` 是真实模商，`stable_equal_iff` 确认差经有限自由模的同类关系，`stableCompose` 实际定义在商上且代表元任意选择不变；`stable_induced_composition` 在真实商上核证与诱导复合一致。
- 完整配对，限练习19.5的复合兼容。不冒认定理19.2的全部零同伦分类/一般双射(19.3)或18.1。20 个声明实际内核与标准公理核验，仅本地冻结，不提交推送。
