# 《点集拓扑》有限点集超空间的连续参数化

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 183 章的命题 183.1（第 23–29 行；参数化与集合定义见第 7–21 行）。
原文件 SHA-256 `90fe04a531f4ef9281ac8b8bd60b0cbd5f56293039e8269eb7986e2bbc4c6233`
精确匹配独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
的结果树，也与当前稿源逐字一致。[原文来源索引](SOURCE_INDEX.jsonl)。

主体 [FiniteHyperspace.lean](../FiniteHyperspace.lean) 对应
[稳定锚 h-9b370336ed753984](../../../source-anchors/topology-finite-hyperspace/01-finite-hyperspace.md)。
Mathlib 的 `NonemptyCompacts X` 提供非空紧子集及 Hausdorff 度量；
有限坐标空间采用 Mathlib 的标准最大度量。`finiteFamily` 要求显式有限性及
`Nat.card` 上界（因此不误收基数约定为零的无限集合）；`tupleCompact`
为非空坐标组的取值集合。正整数条件由 `NeZero k` 表达。

五个定理分别证明 1-Lipschitz 性、像恰为有限点集族、紧性、连通性、道路连通性。
对任意有限非空目标集合，借其有限基数的等价嵌入指标集合，并取嵌入的左逆作为
填充坐标的满射；两向 Hausdorff 距离界逐坐标成立。后面三个性质沿用 Mathlib 的
连续像定理及积空间性质；道路连通性的有限积直接由 `Path.pi` 组合各坐标道路，
不额外引入全局实例。后两个结论并不要求紧性。未发现 Mathlib 或本库已有与这一
完整参数化相同的声明；未复制已有基础结构、连续像性质或积路径构造。
不宣称参数映射为单射，也不将有限子集族道路连通性延伸为整个超空间道路连通性。
只计本命题；两个支持性定义不作为额外教材对象或定理计数。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
精确 Lean 模块编译及隔离 `lake build MathLibrary.Topology.FiniteHyperspace`
成功。共享 `verify_sources.py` 在隔离项目核对一个原文对象的双哈希及五个公开
Lean 定理的类型和传递公理；两个定义亦逐一打印公理。均只有标准的
`propext`、`Classical.choice`、`Quot.sound`。
无 `sorry`、`admit` 或人为添加公理。

Math Workspace 隔离 `prepare`、`lean verify`、`lean capture`、`lean build`、
`lean coverage`、`lean dependencies` 成功：一个锚、五个公开声明匹配，
零未知锚、零漂移，一个构建通过。本次仅形成独立模块及来源对齐资料，
不改变原文及公共导出入口。
