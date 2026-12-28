# 二格混合复形的真实负循环与周期循环计算（练习25.4）

来源：《同调代数》第25章 [练习25.4](../../../books/homological-algebra/25_negative_periodic_cyclic_and_de_rham.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，78–82行，`ch25-ex04`，区间 SHA256 `5108c6b5b4b3642a85f324268a916d680d3f462f1de2c8902388962b39d558f3`，整章 SHA256 `116179ddb19564b2208f1ed1086c31cc4187129983145a0e5f959d3c06335592`。

配对 [练习25.4 解答](../../../books/homological-algebra/SOLUTIONS.md#第二十五章)，890–894行，`ch25-ex04-answer`，区间 SHA256 `9915d4efaa445935329871f9f6f78f02e22030c009cd7b9582ae408c4388c5ee`，整册 SHA256 `36f6f217746918694680dcf932730f3472c447953dcef696737e43a8d27fbbd9`。正文8–12行（公式25.1，逐层及 Laurent 描述）区间 SHA256 `43117e62fa720e0d6c5deed673e709271f66000b64d3c6ef7123423cbad01b03`。以上精确区间在固定 HEAD、严格独立数学审校冻结树 `073b282e641563457cc9cb02eb5a400fa84bf726` 及当前逐字一致。

[Lean 源码](TwoCellCyclicMixed.lean) · [局部来源索引](TwoCellCyclicMixed_SOURCE_INDEX.jsonl)

- 复用已冻结的 [FieldCyclicCompletion](FieldCyclicCompletion.lean) 实际单格链和指数完成/移位工具。独立 WorkResult tree `7084dbf9517a1aba15dc05c06c4b55980db6e582`、Lean SHA `7c196fc7e94a402af68e6aa12f84854933467bcdb418f5d8bf1d2c6628a87880`，冻结树与当前逐字一致，无改动前置。
- `M/B0/B_square` 是真实二格混合模块与实际 B 作用、平方零，b 为0。`FullNeg/FullPer` 为真完成直积，`FullPer_lower_bound` 给真实 Laurent 下界，`splitNeg/splitPer` 真实线性同构至两分量。`dNeg/dPer` 使用真实 u 指数移位；`fullDNeg_first/fullDNeg_next/fullDPer_layer` 对任意真实系数验证实际 D=b+uB 的逐层公式。`squareNeg/Per` 验证真实平方零。
- `NegMixed/PerMixed` 是真整数 ChainComplex，`negUB_injective/negUB_surj_except` 给具体移位实际单满。`negExact/perExact` 证明真实像核相等，`negativeHomology_zero` 除1外全部真零，`periodicHomology_zero` 全部真零。`negativeHomology_one` 是实际 homology 与 k 同构，`survivingF_class` 真实坐标1且非零。
- `eLayer_not_closed/fLayer_closed/e_to_fNext` 对所有非负指数给实际 e、f 层及 D(eu^j)=fu^(j+1)，`period_f_boundary` 核证真正周期 D(u^(-1)e)=f。
- 完整题答，68 个声明实际核验证，仅标准公理；只此二格例子，不冒认一般混合完成或 HKR 比较。只本地冻结，无提交推送。
