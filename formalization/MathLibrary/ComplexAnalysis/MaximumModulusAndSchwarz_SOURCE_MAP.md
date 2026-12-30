# 《复分析》最大模原理与 Schwarz 引理

教材修订 `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a` 的[第十章](../../../books/complex-analysis/10_open_mapping_and_schwarz_pick.md) 第50–52、54–59、65–74行。三段来源与当前工作树逐字节一致。散列、声明及公理证据见[独立索引](../../source-anchors/book-complex-analysis/maximum-modulus-and-schwarz.jsonl)；对应[锚文稿](../../source-anchors/book-complex-analysis/10-maximum-modulus-and-schwarz.md)。

- 定理 10.4：直接复用 Mathlib 局部常值及解析唯一性定理，将二者连成教材的全域结论。
- 推论 10.5：Mathlib 已精确给出边界点处的闭包最大值。以边界包含于闭包即得两个最大值相同；不复制标准定理或人为制造新 Lean 声明。
- 定理 10.6：标准估计与刚性定理直接组合，核对两种等号条件及逆向。仅开盘全纯及自映射，不假设闭盘连续延拓。

固定 Lean 4.29.1 / Mathlib 5e932f97：

```sh
lake --no-cache --no-ansi --wfail build MathLibrary.ComplexAnalysis.MaximumModulusAndSchwarz
python3 verify_sources.py --index source-anchors/book-complex-analysis/maximum-modulus-and-schwarz.jsonl
```
