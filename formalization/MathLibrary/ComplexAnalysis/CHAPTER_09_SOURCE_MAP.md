# 《复分析》第九章的连续辐角与绕数

本批定位于教材修订 `83557766cc91383beb8d514e1de88083b5494b33` 的[第九章原文](../../../books/complex-analysis/09_rouche_and_zero_counting.md)。整章 SHA-256 为 `da6f88b6b06b7000fb820bf954bf23e08e2a9c73380cf17024dbec18edc10862`。逐对象散列、公理和声明见[来源索引](../../source-anchors/book-complex-analysis/SOURCE_INDEX.jsonl)，稳定标识见[锚文稿](../../source-anchors/book-complex-analysis/09-rouche-and-zero-counting.md)。

| 正文 | 原文行 | Lean 核对 |
| --- | --- | --- |
| 定义 9.1　连续辐角与绕数 | 9–13 | 连续实辐角满足去心曲线的极坐标等式。辐角增量取端点差，除以 $2\pi$ 得绕数。 |
| 命题 9.2　绕数的积分式 | 17–29 | 在已有分段 $C^1$ 曲线接口上，证明对数速度的积分连续，并逐段构造 $w(s)=w(a)e^{L(s)}$。由此得到连续辐角。任意两个连续辐角的差恒定。闭合曲线的绕数等于 $L(b)/(2\pi i)$，且为整数。 |

固定 Lean `4.29.1` 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 可复核。

```sh
lake --no-cache --no-ansi --wfail build MathLibrary.ComplexAnalysis.Chapter9Winding
python3 verify_sources.py --index source-anchors/book-complex-analysis/SOURCE_INDEX.jsonl
```
