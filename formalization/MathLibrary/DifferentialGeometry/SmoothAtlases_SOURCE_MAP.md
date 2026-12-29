# 光滑图册与换图：冻结来源核对

《微分几何》第二章命题 2.3、2.6（来源修订 `37c3c1b29ead8fc126872ee508b73188422f7a03`）；Lean 4.29.1 / Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。标准光滑阶为 `∞`，非解析阶 `ω`。

- 2.3：实际坐标图是 `OpenPartialHomeomorph`，兼容由真正 `contDiffGroupoid ∞ 𝓘(ℝ,E)` 定义，`mem_smooth_groupoid_iff` 证明它恰是正反向光滑。原书只收非空源的图，候选与原始图册均明确采用这一条件。从覆盖真实构造 ChartedSpace，证明候选相容；`candidates_greatest` 强于唯一极大，`same_structure_iff` 给跨图册条件的双向。
- 2.6：对任意给定的实际 maximalAtlas 开图，定义坐标域为源图与目标图原像交在源图中的像，`smooth_on_chart_iff` 和 `smooth_at_chart_iff` 比较真正 `ContMDiff` 与 `ContDiff`；`smooth_switch_charts`、`smooth_exists_iff_all` 对应局部不依赖图及整域的任意图对条件。正文证明的导数公式还由 `coordinate_derivative_switch` 核证，使用真实重叠坐标域开性、局部等式、Fréchet 链式法则。实际模型包含所有有限维实欧氏空间；不额外要求解析性。

本模块严格编译，来源索引各指向所证明的全部相关声明。未改动其他章节与公共入口。
