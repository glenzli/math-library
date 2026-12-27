# 射影联络的双线性判据

对应《射影联络与测地线换参》已发布修订 `52d7801ff36a4ba02015b22094f0aeae19832771` 的引理 1.1。[逐对象索引](SOURCE_INDEX.jsonl)固定原文行段和 SHA-256。[来源对象](SOURCE_OBJECTS.md)保留原命题及 Math Workspace 锚点。

`projective_bilinear_iff` 给出逐方向共线条件与存在唯一一形式的等价关系。`projective_covector_eq_trace` 证明迹公式，并复用 Mathlib 的秩一线性算子迹。Lean 的表述用柯里化线性映射表示双线性，涵盖原文的维数假设。

Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 隔离构建成功。一个来源锚点匹配两条 Lean 声明。内核公理审计覆盖本模块 8 条声明。
