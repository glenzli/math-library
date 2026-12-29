# 《数值分析》第 7 章复合 Simpson 余项与练习 7.1

[局部逐对象索引](SOURCE_INDEX.jsonl)记录定理 7.5、练习 7.1 及其配对题解在教材修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 中的精确行区间、哈希和 Lean 声明。[稳定锚文稿](../../../../../source-anchors/book-numerical-analysis/07-simpson-composite-error.md)连接定理、题面与答案。

- `simpsonComposite_remainder` 把实际积分和求积和分为同一批相邻单元，调用定理 7.3。有限个四阶导数值的平均值由开区间内的介值定理实现，给出式（7.5）中的严格内点。
- `simpsonComposite_max_error` 证明闭区间上的实际最大值达到，并以此给出式（7.6）。`simpsonComposite_precision` 对全部次数不超过三的实多项式证明精确性，再用教材的移位四次多项式见证精度恰为三。
- `simpsonComposite_quartic_unit_small_meshes` 直接用式（7.4）算出两个求积值、精确积分、两个带符号误差及其比例。`simpsonComposite_quartic_unit_of_even` 通过定理 7.5 对任意正偶数 `n` 推出通式，细网格含 `n` 段，实际单元数为 `n/2`。
