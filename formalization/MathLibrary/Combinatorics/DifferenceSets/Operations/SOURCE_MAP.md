# 循环差集的补集与重标记

来源为教材 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 的第一章第 25–31 行，涵盖命题 1.1 的陈述和两段证明。索引保存整文件与该区间的字节 SHA-256。[教材第一章](../../../../../books/msc-05-cyclic-difference-sets-and-symmetric-designs/01_cyclic_difference_sets_and_development.md)

| 原文内容 | Lean 对应 |
| --- | --- |
| 补集计数与参数 | `difference_count_compl_add` 证明补集计数的加法恒等式。`difference_count_compl_int` 给出原文的整数公式。`is_difference_set_compl` 给出非负性与补集差集参数，`cyclic_difference_set_compl` 专门取底集为 `ZMod v`。 |
| 可逆模乘和平移 | `affine_relabel` 用加法等价与平移的复合映射区组。`difference_count_affine_relabel` 对每个差给出保持计数的配对双射。`is_difference_set_affine_relabel` 保留参数，`cyclic_difference_set_mul_add` 将其应用到 `ZMod v` 的任意单位和任意平移量。 |

平移与取补集可交换。由 De Morgan 律，补集与其平移的交是原区组与其平移之并的补集。由交集计数与容斥，得到整数恒等式 `N_{Dᶜ}(t) = v - 2k + N_D(t)`。对任意一个非零差应用加法恒等式，推出 `2k ≤ v + λ`，从而自然数参数 `(v + λ) - 2k` 与这个整数公式一致。循环群特化使用教材的 `v ≥ 2`。

若加法等价为 `e`，复合平移后的映射把有序差 `t` 送到 `e t`。用逆映射逐坐标还原有序对，得到配对双射。`Units.mulLeft` 给出乘以单位的底层等价，由乘法对加法的分配律得到加法等价。这个构造允许复合模数。

差集定义和交集计数复用先前已释放的模块，结果树为 `278bd7331d097651ace2e3987bdfeedc23047dbd`。本地从该结果树重放确切的依赖 Lean 字节。[先前模块](../Development.lean)

固定教材快照的原生 `h-*` 锚点数为零。隔离 Math Workspace 的配置项目数为零。源码对应按 Git 版本、原文标题、区间哈希、整文件哈希与 Lean 签名复核。工具链为 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。[复核流程](../../../../README.md)
