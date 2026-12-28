# 群平均与模 p 不变量函子的反例（练习15.5）

来源：[同调代数第15章练习15.5](../../../books/homological-algebra/15_bar_resolution_and_shapiro.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，166–170行，`ha-averaging-failure`，区间 SHA256 `5f99d408db651364fa9cb0f9bb0f76d04ed070f6deb808cdd4e16bb5060918dd`，固定整章 SHA256 `f9c53d82c81421bb08588384f1072dd6d715387dd04644045427a7e00846b675`。

配对 [解答15.5](../../../books/homological-algebra/SOLUTIONS.md#第十五章)，444–450行，`ha-averaging-failure-solution`，区间 SHA256 `fb44950adfe00117f9a8dee5c92f1b7920fcf29e9e8aec8501292fe4912cda2b`，固定整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。平均投影及群阶可逆条件上下文114行 SHA256 `cec16ebdec6567d5270ec5899664faa9779a629e207ff565b352ced30a7b7a32`；全部精确区间在 HEAD、独立数学审校冻结树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 和当前逐字一致。

[Lean 源码](ModularInvariantAugmentation.lean) · [局部来源索引](ModularInvariantAugmentation_SOURCE_INDEX.jsonl)

- 直接复用 Mathlib 真实 `Representation.averageMap`、平均不变量与固定元恒等性，不重写库通用定理。`onInvariants` 为真实等变映射的固定子模限制；`average_formula/average_natural/surj_invariants` 证明在群阶可逆时平均可恢复固定的满射原像。
- `regular` 是真实 `Representation.leftRegular`，空间实际系数 Finsupp。`normVector` 是群元素和，`norm_coeff/regular_coeff/invariant_coeff_constant` 给系数一致性；`norm_invariant/norm_nonzero` 证明它固定非零，`invariantEquiv` 给固定子模与 k 的真实线性等价（逆为范数向量标量倍）。
- `augmentation` 是实际满等变增广，每基元取1；`trivialInvariantEquiv` 给目标全部固定子模。`augmentationFixed_coordinate` 证明这两个一维线性等价下增广为乘群阶。
- 正式 Cp=Multiplicative(ZMod p)、系数 ZMod p、[Fact p.Prime] 下，`prime_card_zero` 核实群阶成为零，`modular_fixed_zero` 证实际固定子模增广为零，`modular_fixed_not_surjective` 证实际不满。
- 完整具体题答；27 个真实 Lean 声明、标准公理和精确来源核验，仅本地冻结，无提交推送。
