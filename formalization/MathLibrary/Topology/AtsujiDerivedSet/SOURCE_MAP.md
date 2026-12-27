# 《点集拓扑》Atsuji 空间的导集刻画

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 196 章定理 196.2（第 42–53 行；非孤立点和外部统一隔离见第 36–40 行）。
原文件 SHA-256 `915f25430c501f605be3d43453adc3332ecb537f16820e39abc4a1ace0b0e66e`
与独立第二轮审核覆盖 01–196 章的固定基线
`084d74a79e7e64dd80d77ee0eb3a00630ffeca20` 及当前稿源逐字一致；
独审累积清单 SHA-256 为 `392c65e664944f11b1111cca2b6a973548cbfcd5a69954be4636126548869c44`。
[原文来源索引](SOURCE_INDEX.jsonl)。

主体 [AtsujiDerivedSet.lean](../AtsujiDerivedSet.lean) 对应
[稳定锚 h-8d8f5e1581d5abe6](../../../source-anchors/topology-atsuji-derived-set/01-atsuji-derived-set.md)。
公开定理 `atsuji_iff_compact_derived_isolation` 以 Mathlib 现有
`derivedSet univ` 表示全空间非孤立点集，不另造导集；定义 `UniformlyIsolatedAway`
把距导集下确界至少为正数 `ε` 表达为到每个导集点的距离均至少 `ε`。
对非空导集，这由 Mathlib 的 `Metric.le_infDist` 精确等价；导集为空时，
该条件真值自动成立，精确符合教材空导集距离为无穷大的约定，而非使用 Lean
的空集实值 `infDist` 约定。隔离要求中的另一点取自整个原空间，不要求其同样远离导集。

沿用已释放 [AtsujiSpace.lean](../AtsujiSpace.lean) 的公开定理
`atsuji_characterization`（定理 196.1），不复制证明或改变其文件。
原版本 SHA-256 `e0c7e6f1941d3f2e6ac6fad3dd2b42d3113f134bca52985ac09d5363e14b7813`，
对应此前独立验证成果 `math1228-topo-atsuji-validated`。本定理证明从接近点对性质
推出导集序列紧及统一隔离：导集点列配以不同且距离趋零的邻近点列，给出共同收敛子列，
由导集闭性保证极限在导集中；若隔离性失败，选择始终远离导集的接近点对，证明
共同极限必非孤立，得到矛盾。反向从统一隔离性得到接近点对的第一坐标最终在
每个正距离内命中导集，特别导集不为空（空集情形在此产生矛盾），紧性给最近点
及其收敛子列。利用距离趋零条件，同指标的原两坐标同时收敛于同一原空间内的点，
再用前一定理得到 Atsuji 性。未查到 pinned Mathlib 或本库已有此完整刻画。
仅计定理 196.2；一个支持定义、五个私有辅助数学定理不作为额外教材对象。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
精确复制已释放的前一模块作为只读依赖，真实模块编译及隔离
`lake build MathLibrary.Topology.AtsujiDerivedSet` 成功。共享 `verify_sources.py`
在隔离项目核验本次一个原文对象的双哈希、一个公开 Lean 定理的类型与传递公理；
另逐一打印本次一个定义、五个私有辅助定理及公开定理的公理。
七个声明均只依赖 `propext`、`Classical.choice`、`Quot.sound`，
无 `sorry`、`admit` 或人为添加公理。

Math Workspace 隔离 `prepare`、`lean verify`、`lean capture`、`lean build`、
`lean coverage`、`lean dependencies` 成功。因真实复用前一模块，隔离项目中
同时存在两个锚与两个公开声明，其中一个为前一定理、另一个为本次新增定理。
仅在临时隔离目录调整依赖锚文件的章节文件名以避免两个同名章号冲突，
其内容和锚 ID 未变。两锚均匹配，零未知锚、零漂移，构建通过；依赖查询成功。
本次只形成独立 Lean 模块及来源对齐资料，不改变原文、共享导出入口或前一模块与锚点。
