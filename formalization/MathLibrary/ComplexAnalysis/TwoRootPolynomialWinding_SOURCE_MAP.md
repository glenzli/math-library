# 《复分析》两个重根的三个同心圆

教材修订 `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a` 的[第九章练习](../../../books/complex-analysis/09_rouche_and_zero_counting.md) 第140–148行和[配答](../../../books/complex-analysis/SOLUTIONS.md#第九章) 第698–715行，与当前工作树两段字节一致。来源、题解散列和逐声明公理见[索引](../../source-anchors/book-complex-analysis/two-root-polynomial-winding.jsonl)，稳定标识与[锚文稿](../../source-anchors/book-complex-analysis/appendix-b-two-root-polynomial-winding.md)对应。

实际 $Q$ 的两个根的阶、归一化圆周积分、总辐角增量、坏半径一及二的边界根、连续辐角不存在及对数导数简单极点均得到严格证明。仅用圆内圆外的精确标准核积分及已经证明的命题 9.2；不宣称一般 Jordan 域辐角原理覆盖。

```sh
lake --no-cache --no-ansi --wfail build MathLibrary.ComplexAnalysis.TwoRootPolynomialWinding
python3 verify_sources.py --index source-anchors/book-complex-analysis/two-root-polynomial-winding.jsonl
```
