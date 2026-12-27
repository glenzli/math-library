# Singer 迹零商类的平移交

来源为教材 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 的定理 2.3 证明中的陪集与交集部分。索引保存原文行区间、整文件与区间 SHA-256。[教材第二章](../../../../../books/msc-05-cyclic-difference-sets-and-symmetric-designs/02_singer_difference_sets_from_trace.md) · [本批来源索引](SOURCE_INDEX.jsonl)

`base_units` 是底域单位群在扩域单位群中的像，`SingerQuotient` 是 Mathlib 的实际商群。集合 `trace_zero_cosets` 由所有迹零单位的商类组成。`unit_class_eq_iff_scalar` 把商类相等写为相差一个非零底域标量。`unit_class_mem_trace_zero_cosets_iff` 用迹的线性性证明，任取一个单位代表元就能判断它的商类是否属于集合。

`unit_class_eq_one_iff` 将非恒等商类条件还原为代表元落在底域像之外。`unit_class_mem_inter_translate_iff` 核对 `[x] ∈ C ∩ [a]C` 当且仅当 `T(x) = T(a⁻¹x) = 0`。在有限域情形，隔离 Lean 检查用 Mathlib 的 `FiniteField.algebraMap_trace_eq_sum_pow` 将两处迹都展开成教材的三项 Frobenius 幂和。

`trace_zero_cosets_inter_translate_ncard` 复用[公共迹核维数定理](../TraceKernel.lean)。给定三次可分扩张和非恒等商类 `g`，先取一个代表元，由该定理得到公共核恰为一维。它的非零生成元给出交集中的一个商类，任何其他单位代表元都和该生成元相差一个非零的底域标量，故 `(C ∩ g • C).ncard = 1`。独立枚举核对了二元域和三元域的三次扩张中共 18 个非平凡商类平移。

本批索引登记两条已复核的商群证明分项。原型区组的基数与循环编号下的整条差集定理仍由定理 2.3 的整体验收跟踪。

对原样教材快照运行 Math Workspace 的 `prepare`、`lean verify` 和 `lean coverage` 得到零个原生稳定锚点。复核使用 Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 及已释放的迹核模块，后者的结果树为 `aa535685e6ede8a87ac81077823be6c47fc394ec`。编译产物可用时，从 Lake 根运行下面的源码和公理重放。[项目复核流程](../../../../README.md)

```sh
python3 verify_sources.py --index MathLibrary/Combinatorics/Singer/QuotientIntersection/SOURCE_INDEX.jsonl
```
