# 由短正合分解唯一恢复第二矩阵（命题18.2）

来源：《同调代数》第18章 [命题18.2](../../../books/homological-algebra/18_hypersurface_matrix_factorizations_and_periodicity.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，31–37行，完整命题及证明区间 SHA256 `24a27fc8d39a1eaedc6101dca33d1cd5ec97638306c3190bcabc5e925c8257d1`，固定修订整章 SHA256 `c9799081f6f783988810a8f2e9a34c7df248f11da67cab979c29caea923b9b14`。6–15行矩阵分解上下文 SHA256 `efd1277e738a0e5c6f368522403e5a7f05b126f262be7257ec84f831a8f6163e`。上述两精确区间在固定 HEAD、独立严格数学审校冻结树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 和当前均逐字一致。独审及当前整章 SHA256 `d5a43988f0f41024bd4c882e39300f7ce2aff9395e26e830082dae0792c2527f`；与 HEAD 的唯一章内变化是例18.3明示域 k，不涉及此次命题。

[Lean 源码](ShortExactMatrixFactorization.lean) · [局部来源索引](ShortExactMatrixFactorization_SOURCE_INDEX.jsonl)

- `scalar_in_range` 由真实正合关系和 f 杀 M 得到 fP₀≤range A。`companion` 复用 Mathlib 的 `LinearMap.codRestrictOfInjective` 构造真正 S-线性第二矩阵，`left_factor/companion_preimage` 证原像与 AB=fI。
- `right_factor_of_left/right_factor` 消去 A 得 BA=fI；`companion_unique` 不预设唯一性，直接用 A 单射性证明任何两个满足左等式的线性映射相等。
- `quotient_module_killed` 对真正商环 S/(f) 上的模，用兼容标量塔推出 f 杀 M。 `unique_factorization_of_short_exact` 对实际 S-线性短正合列证存在唯一 B 同时满足两条等式；不需要额外自由性、有限性或 f 的正则性、非单位性，因此包含原命题有限自由情形。
- 完整命题 18.2；不冒认第18.1定理的整个周期分解、Ext/Tor 或局部最小性。10 个实际核验证声明，公理均标准。仅独立本地冻结，无提交推送。
