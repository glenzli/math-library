# 《点集拓扑》Atsuji 空间的接近点对刻画

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 196 章定理 196.1（第 11–30 行，术语定义见第 7–9 行）。
原文件 SHA-256 `915f25430c501f605be3d43453adc3332ecb537f16820e39abc4a1ace0b0e66e`
与独立第二轮审核覆盖 01–196 章的固定基线
`084d74a79e7e64dd80d77ee0eb3a00630ffeca20` 及当前稿源逐字一致；
独审累积清单 SHA-256 为 `392c65e664944f11b1111cca2b6a973548cbfcd5a69954be4636126548869c44`。
[原文来源索引](SOURCE_INDEX.jsonl)。

主体 [AtsujiSpace.lean](../AtsujiSpace.lean) 对应
[稳定锚 h-1bb9f1499669a46d](../../../source-anchors/topology-atsuji-space/01-atsuji-space.md)。
三个条件由 `Atsuji`、`BoundedUC`、`ClosePairCompact` 定义，使用 Mathlib 的
实值连续函数、一致连续性、实区间 `Icc 0 1` 与序列收敛表达原文概念。
`atsuji_characterization` 断言第一项与第二、第三项等价，故完整给出三项等价。
第三项显式要求两序列每对不同且距离趋零，并对同一严格递增子列收敛到同一原空间中的点。
不要求原空间紧、完备或可分；空空间上的断言也成立，故 Lean 不额外假设非空。

证明第二项推出第三项时，先证明不存在收敛子列的序列的任一固定点最终不出现，
及其值域闭（若闭包外加点出现，则避开有限前缀的任意邻域仍命中值域，经
`MapClusterPt` 及第一可数性取得收敛子列）。利用两列的最终避开性质构造递归提取
指标，保证两类坐标值域不交。用 Mathlib 已有 Urysohn 引理取得分离函数：
连续、值域在单位区间、对应两类值域的值各为 0 和 1。因此在越来越近的原点对
上函数距离恒为 1，违反一致连续。这里不另行复制教材显式距离比值公式。
第三项推出第一项时，否定一致连续的量词条件实际选出距离小于 `1/(n+1)`、
函数值距离有固定正下界的不同点对；共同收敛子列与连续性令函数值距离趋零，
产生矛盾。第一项推出第二项直接限制值域即可。
查验 pinned Mathlib 与本库未发现相同 Atsuji 三条件刻画。
只计定理 196.1，不计定理 196.2、公式或习题；四个定义、七个私有辅助定理
不作为额外教材对象。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实 Lean 模块编译及隔离 `lake build MathLibrary.Topology.AtsujiSpace` 成功。
共享 `verify_sources.py` 在隔离项目校验一个原文对象的双哈希、一个公开 Lean 定理
的类型与传递公理；另逐一打印四个定义、七个私有辅助定理及公开定理的公理，
全部仅依赖 `propext`、`Classical.choice`、`Quot.sound`。
无 `sorry`、`admit` 或人为添加公理。

Math Workspace 隔离 `prepare`、`lean verify`、`lean capture`、`lean build`、
`lean coverage`、`lean dependencies` 成功：一个锚、一个公开声明匹配，零未知锚、
零漂移，一个构建通过。依赖查询成功，不将锚点匹配当作数学语义证明。
本次仅形成独立 Lean 模块及来源对齐资料，不改变原文和公共导出入口。
