# 《点集拓扑》双不变度量蕴含 SIN 及可数邻域基

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 193 章命题 193.1（第 19–25 行；相关定义见第 7–15 行）。
原文文件 SHA-256
`4e3fbb5d554a53eedeb55f5c6af92657f3c07d32989cd6a02a6cb3fdb80074e5`
与独立第二轮审核的精确基线 `084d74a79e7e64dd80d77ee0eb3a00630ffeca20`
及当前稿源逐字一致；该册第 1–196 章的第二轮核验依据累积清单
`392c65e664944f11b1111cca2b6a973548cbfcd5a69954be4636126548869c44`。
[精确来源索引](SOURCE_INDEX.jsonl)。

主体 [BiinvariantMetricSIN.lean](../BiinvariantMetricSIN.lean)
对应 [稳定锚 h-cfa750565a6dbdee](../../../source-anchors/topology-biinvariant-metric-sin/01-biinvariant-metric-sin.md)。
直接使用先前已发布 [CompactSINGroup.lean](../CompactSINGroup.lean) 中的 `SIN`
精确定义，成果 `math1228-topo-compact-sin-group-validated`，
模块 SHA-256 `d8ea07987dbcfe99e87457242e766665c05f744fb9fd9472747ebf531b002e7b`。
两侧不变性用原文实际逐点距离等式表达，度量相容性由同一 `MetricSpace`
自带的诱导拓扑表达。查验 pinned Mathlib 和本库未发现已经证明的 SIN 及可数共轭不变基
判据；既有等距作用、度量开球和度量邻域基等基础事实直接采用，不重复定义或实现。

实际证明共轭保持距单位元的距离，先右乘消去再左乘消去。
公开 `conjugate_image_ball_one` 给出任意单位元中心开球的共轭像恰等于自身，
真的以逆元共轭建立反向包含。第二个公开定理
`sin_and_countable_basis_of_biinvariant_metric` 对每个包含单位元的开邻域
利用 Metric.isOpen_iff 取得正半径开球，再使用上项的共轭不变性，得 SIN。
同时复用 Mathlib 的精确度量邻域基定理 `nhds_basis_ball_inv_nat_pos`，
返回由半径 1/n（n 为正自然数）开球给出的真实 `HasBasis`；
自然数索引本身保证可数。外部导入实例加入教材拓扑群假设，
将两条公开定理实际组合为可数共轭不变邻域基。
未假定另外给定的拓扑与度量相容，也不声称逆方向的双不变度量构造已形式化。
只计原文命题 193.1 一个对象、两个公开 Lean 定理和一个私有支持定理，
不把已有基定理或前一成果重复计数。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
在隔离项目逐字复制已发布的只读依赖，真实
`lake build MathLibrary.Topology.BiinvariantMetricSIN` 通过（1380 jobs）。
逐项打印两个公开声明及私有支持定理的公理，仅依赖
`propext`、`Classical.choice`、`Quot.sound`，无 `sorry`、
`admit` 或人为添加公理。
共享 `verify_sources.py` 验证一个原文对象双哈希及两个公开声明具体类型与传递公理。
Math Workspace 隔离 prepare、lean verify、lean capture、lean build、
lean coverage、lean dependencies 通过；本次与一项只读依赖共两个锚、四条公开声明，
全部匹配、零未知锚、零漂移、真实构建通过。只在临时隔离目录调整依赖锚文件名，
内容与仓库原件逐字一致。未修改原文、已发布成果或共享导出入口。
