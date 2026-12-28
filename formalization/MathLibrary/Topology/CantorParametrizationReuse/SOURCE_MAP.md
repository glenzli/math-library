# 《点集拓扑》Cantor 参数化紧度量空间：Mathlib 直接复用

固定教材对象为第159章定理159.1（第33–46行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核
`math1227-audit-point-set-topology-second-pass-157-168-done`
（结果树 `8ef7aa0796b60b14d6d6e907f56359c0bc508f54`）及当前稿整页字节一致。
整文件 SHA-256 `f9df734394d4a98ee8dfe9d2dd59f5c837fdf8c4574e6b671ae74e0d3901e8e1`；
原定理与完整证明、闭和商映射33–46行 SHA-256
`3f467912d28c45c20bdc0996370be8981dc421f4f66b9d767eddaa49759aa4a4`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定锚 h-e66bf0eebb17d074](../../../source-anchors/book-point-set-topology/15901-cantor-parametrization-reuse.md)。

## 直接标准复用

Mathlib 已有完整的 Hausdorff–Alexandroff 定理
`exists_nat_bool_continuous_surjective_of_compact`
（`Mathlib.Topology.MetricSpace.HausdorffAlexandroff`）。
其确切类型：任意非空紧度量空间 X，存在真实函数
`f : (ℕ → Bool) → X` 同时连续且满射；
标准离散两点空间的可数积就是原 Cantor 空间。
这是原文定理159.1的**完整陈述**，不另造同义命名定理。
Mathlib 已有证明经 Hilbert 立方体及闭子集收缩，
不复现原证中指定统一二进制块长度 (L_n) 或特定构造的 (159.1) 模；
这里只计最终定理和46行实际闭商映射，不计未编号反向结论或例子。

[匿名 Lean 语义复核模块](../CantorParametrizationReuse.lean) 仅四个匿名例：

1. 原教材准确的非空、紧、度量三假设，真实标准 Cantor 积出发的连续满射存在；
   直接调用原 Mathlib 声明。
2. 同一函数同时真实连续、满射、闭和商；
   复用 `Continuous.isClosedMap` 和 `IsQuotientMap.of_surjective_continuous`。
3. 真任意目标集合开当且仅当其原像开（`Topology.IsQuotientMap.isOpen_preimage`）。
4. 任意真实目标点的纤维非空（满射）、闭（连续与单点闭）且紧（紧源闭子集）。

七个已有 Mathlib 声明准确模块及实际公理集合列在来源索引。
1个完整编号对象的 **Mathlib 直接复用**，0个新增命名声明，不把重复证明计入项目产出。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
1762 jobs 实际构建通过，无源警告；4个匿名语义例全部真实编译。
7个已有声明的实际公理回放经来源索引核验，6个标准三公理，1个无公理。
Math Workspace独立页 `book-point-set-topology/15901` 正式结构无错误警告、issueCount=0。
没有添加任何具名声明，因此不存在本地具名 Lean 匹配或本地 BuildPassed 锚；
采用来源索引 `status: mathlib` 和匿名实际编译验证标准直接复用，
不冒充新项目证明。
仅新增独立四本地工件，不提交推送，不改旧批、共享入口、受限范围或旧结构冲突。
