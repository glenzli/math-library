# 《复分析》有限 Blaschke 因子及高阶导数

教材修订 `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a` 的[第十章练习10.3](../../../books/complex-analysis/10_open_mapping_and_schwarz_pick.md) 第147–155行及[配答](../../../books/complex-analysis/SOLUTIONS.md#第十章) 第798–810行与当前工作树区间逐字节一致。来源与公理见[索引](../../source-anchors/book-complex-analysis/finite-blaschke-factorization.jsonl)，稳定标识见[锚文稿](../../source-anchors/book-complex-analysis/appendix-e-finite-blaschke-factorization.md)。

真实有限列表乘积、逐因子除法的实际 dslope 补值和其全纯性、零点阶及列表重数递降（包括重复零点与∞）、剩余函数界、全域模积上界、非给定零点处等号的刚性及旋转逆向全部证明。全部因子位置在零点时，给出实际 m 阶导数等于阶乘乘剩余函数中心值及其界。采用已有 Mathlib 差商全纯与高阶 Leibniz、已证 Möbius 真实映射、最大模原理与 Schwarz–Pick。

```sh
lake --no-cache --no-ansi --wfail build MathLibrary.ComplexAnalysis.FiniteBlaschkeFactorization
python3 verify_sources.py --index source-anchors/book-complex-analysis/finite-blaschke-factorization.jsonl
```
