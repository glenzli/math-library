# 《复分析》圆盘的精确可达值与闭环域模极值

教材修订 `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a` 的[第十章](../../../books/complex-analysis/10_open_mapping_and_schwarz_pick.md) 第119–129及141–145行、[题解](../../../books/complex-analysis/SOLUTIONS.md#第十章) 第786–796行，与当前工作树上述区间逐字节一致。来源及公理证据见[独立索引](../../source-anchors/book-complex-analysis/disk-reachability-annulus-extrema.jsonl)，稳定标识见[锚文稿](../../source-anchors/book-complex-analysis/appendix-d-disk-reachability-annulus-extrema.md)。

- 例10.9：实际 Schwarz–Pick 界、真实 φ_{−1/2} 取等、完整可达闭盘的两向证明及实际全纯映射构造。
- 练习10.2：实际 z+z⁻¹ 在固定半径的极坐标模平方与全部等号点、闭环域最大值及唯一取等半径、外圆极值、所有零点和极小值。已知最小点内含根，不能使用要求闭包非零的最小模边界原理。

固定 Lean 4.29.1 / Mathlib 5e932f97：

```sh
lake --no-cache --no-ansi --wfail build MathLibrary.ComplexAnalysis.DiskReachabilityAndAnnulusExtrema
python3 verify_sources.py --index source-anchors/book-complex-analysis/disk-reachability-annulus-extrema.jsonl
```
