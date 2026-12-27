# 自由结合代数的两项双模分解

来源：《同调代数》，Git 修订 `249ad7078c02f10018d18a209937d21e722cb67f`，第 26 章 [由相邻切口生成乘法的核](../../../books/homological-algebra/26_tensor_algebra_hochschild_and_cyclic_words.md)；原文定理 26.1 的完整局部定义、公式与证明范围为第 7–23 行。该章在先前独立审校结果 `laplace-audit-s4-homological-ch25-36-20261227`（结果树 `073b282e641563457cc9cb02eb5a400fa84bf726`）中已核对，章源的 SHA-256 为 `d38f6030ca16d02a790f306db1d75e8fac2498c36fd4a26a8f035eeb3823ffbc`，当前与固定修订一致。独立审校的历史证据不计为新 Lean 对象。

[独立来源索引](FreeAlgebraWordCutResolution_SOURCE_INDEX.jsonl)；[Lean 源码](FreeAlgebraWordCutResolution.lean)。

## 语义对应

- 对任意域、选定基的向量空间建立实际 `TensorAlgebra`。字母集不限于有限集，故覆盖原书有限维情形，包括零维和任意特征。
- `multiply_cuts` 将两个切口词拼接；`mark_boundary` 是相邻两个切口的差。前缀扫过算子 `sweep_cuts` 和单位切口 `left_section` 明确构造收缩，得到 `sweep_after_boundary`、`multiply_after_section`、`multiply_after_boundary` 与 `boundary_after_sweep`，没有将目标精确性作为前提。
- `FreeAlgebra.equivMonoidAlgebraFreeMonoid`、词基的张量积和 `TensorAlgebra.equivFreeAlgebra` 是复用的 Mathlib 标准接口。两层实际张量积同构传递收缩所证的精确性。
- `tensor_algebra_two_term_resolution_exact` 证明实际张量代数的增广三项：边界单射、边界的像等于乘法的核、乘法满射。两个纯张量公式由 `algebra_boundary_tmul`、`algebra_multiplication_tmul` 对任意输入核实；`algebra_boundary_outer`、`algebra_multiplication_outer` 验证与任意外侧左右乘相交换。
- 这是一条定理的精确性与箭头语义，不是五个源对象。未包装范畴论 `ProjectiveResolution` 结构，未把后一节的 Hochschild 同调及循环同调一并算作完成。

正文尚无稳定 `h-*` 锚；原有标题和固定字节区间保留在来源索引，不发明新锚或修改全局登记。公理仅限 `propext`、`Classical.choice`、`Quot.sound`。
