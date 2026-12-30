# 《复分析》Rouché 定理的严格边界条件反例

来源：教材 revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a` 的[第九章](../../../books/complex-analysis/09_rouche_and_zero_counting.md) 第 130–134 行；该区间与当前工作树字节一致。稳定标识与[独立来源锚](../../source-anchors/book-complex-analysis/appendix-a-rouche-boundary-equality-counterexample.md)对应；[索引](../../source-anchors/book-complex-analysis/rouche-boundary-equality-counterexample.jsonl)记录精确散列和逐声明传递公理。

实际函数均整全纯。证明单位圆上模长比较式及等号恰在负实点；唯一零点位置与原函数的零点阶分别给出一个与零个内部零点。验证整族同伦中，原点碰撞当且仅当参数为一且边界点为负一。计算终点的真实导数及商，在该点用标准 meromorphic order 精确证明其为简单极点，不应用未验证的一般辐角原理。本批反例仅覆盖此对象，不宣称一般 Jordan 域辐角原理或 Rouché 定理完成。

复验（固定 Lean 4.29.1 / Mathlib 5e932f97）：

```sh
lake --no-cache --no-ansi --wfail build MathLibrary.ComplexAnalysis.RoucheBoundaryEquality
python3 verify_sources.py --index source-anchors/book-complex-analysis/rouche-boundary-equality-counterexample.jsonl
```
