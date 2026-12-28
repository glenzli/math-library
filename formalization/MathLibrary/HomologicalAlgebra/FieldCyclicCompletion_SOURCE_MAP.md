# 域的真实正规化 Hochschild 完成及全部负循环、周期循环群（练习25.1）

来源：《同调代数》第25章 [练习25.1](../../../books/homological-algebra/25_negative_periodic_cyclic_and_de_rham.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，60–64行，`ch25-ex01`，区间 SHA256 `4cc04c1ed819b4bb964f466fee7654b781007a176369288a4e1b8ffe057131f1`，整章 SHA256 `116179ddb19564b2208f1ed1086c31cc4187129983145a0e5f959d3c06335592`。

配对 [练习25.1 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十五章)，863–867行，`ch25-ex01-answer`，区间 SHA256 `fd4f1c1f0e0ff176df015b8cea47d91165a62f04f0008f3c50a6bf16080a9205`，整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。正文8–12行（公式25.1、逐层与 Laurent 描述）区间 SHA256 `43117e62fa720e0d6c5deed673e709271f66000b64d3c6ef7123423cbad01b03`。以上精确区间在固定 HEAD、严格独立数学审校冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726` 及当前逐字一致。引入行7审校树额外声明 k 为域，这与本题已给定域一致；该行未计为逐字相同。

[Lean 源码](FieldCyclicCompletion.lean) · [局部来源索引](FieldCyclicCompletion_SOURCE_INDEX.jsonl)

- `scalarSub_top/bar_subsingleton` 真实证明 A/k·1=0。`C` 是真 k⊗(A/k·1)^⊗n，`C_succ_subsingleton/CZ_nonzero_degree` 以实际张量消去正次、负次也为零。`adjacent_map_zero/b_forced_zero/B_forced_zero` 证明相邻次数所有真实态射必为零，故此例的 Hochschild b 和 Connes B 必为零，不需 HKR。
- `NegChain/PerChain` 是实际完成直积，`perChain_lower_bound` 证明每个周期链满足有限负幂。`negD_first/next/perD_layer` 核证逐系数 D=b+uB。`perShift` 为真实整数 u^r 移位线性同构，`negEmbed` 为非负层延拓单射，`negShift_compatible/periodic_from_negative` 核证实际负循环移位与周期兼容及本例的周期链均经非负 u 移位来自负循环。
- `negIso/perIso` 给唯一非零系数的真实线性同构；`negDegrees/perDegrees` 证明所有允许指数正是非正偶数及全部偶数。`Neg/Per` 是真整数 ChainComplex，`negH/perH` 是实际同调与 k 同构，其他次数 `negH_zero/perH_zero` 给实际零对象。`negU/perU` 给实际唯一指数的系数1、其余零，`negClass/perClass` 为真实同调类，坐标1且非零。
- 完整题答，64 个声明实际核验证，仅标准公理；不冒认一般 HKR、混合完成或局部化比较定理。只本地冻结，无提交推送。
