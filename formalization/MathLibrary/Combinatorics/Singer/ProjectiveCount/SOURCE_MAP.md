# Singer 构造的迹零支撑计数

本条覆盖教材定理 2.3 证明中第 48–51 行的支撑构造与计数，固定源修订为 `60824fdc9169614e9c27d38686b90b4f7387a47f`。索引保存原文区间与整文件的字节 SHA-256。原先从第 41 行开始的定理级条目仍为 `partial`。[教材第二章](../../../../../books/msc-05-cyclic-difference-sets-and-symmetric-designs/02_singer_difference_sets_from_trace.md)

| 原文对象 | Lean 对应 |
| --- | --- |
| `C` 是迹零非零元在 `Lˣ/Kˣ` 中的像 | `trace_kernel_support` 取实际迹核的非零子类型，送到由 `algebraMap` 诱导的单位子群的商，再取值域。 |
| 支撑类是迹核的一维方向 | `trace_kernel_coset_eq_iff` 证明两个非零迹核向量的商群类相等当且仅当它们相差一个基域单位倍数。`projective_equiv_trace_kernel_support` 得到迹核射影化与该值域的双射。 |
| 每方向 `q - 1` 个代表元，共 `(q² - 1)/(q - 1) = q + 1` 类 | `trace_kernel_support_fiber_card` 通过乘以基域单位给出每个支撑类的代表元计数。`trace_kernel_support_card` 给出两个等价的支撑基数表达式。 |

迹核维数复用先前已释放的 `trace_kernel_finrank`。有限基域的完美性提供可分性。射影空间的除法计数与二维计数分别直接使用 Mathlib 的 `Projectivization.card''` 和 `Projectivization.card_of_finrank_two`。新证明负责实际商群支撑及其每个纤维与计数定理中对象的对应。[迹核模块](../TraceKernel.lean)

本地验证重放了迹核模块结果树 `aa535685e6ede8a87ac81077823be6c47fc394ec` 的 Lean 原字节。固定教材快照与隔离项目原生 `h-*` 锚点数均为零，来源对应按 Git 修订、区间双哈希与 Lean 签名核查。校验使用 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。[复核流程](../../../../README.md)
