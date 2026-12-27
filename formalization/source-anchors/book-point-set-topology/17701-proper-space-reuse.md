# #h-8a26b78145c7ab97 真度量空间的局部紧、σ 紧、完备与可分（Mathlib 直接复用）

教材《点集拓扑》第177章命题177.1；固定原文及哈希见来源索引。本对象四个标准结果均直接复用 Mathlib 已有声明，不新增同义命名定理。

命题 #h-1efffbb554fe505b（真度量空间的四个基础性质）：设 $X$ 为非空度量空间，且所有有限半径闭球均紧（即真实真度量空间）。则 $X$ 局部紧、$\sigma$ 紧、完备并且可分。

证明（标准库直接复用）。真实 ProperSpace 以所有闭球紧为定义。Mathlib 已有 locallyCompact_of_proper、secondCountable_of_proper、sigmaCompactSpace_of_locallyCompact_secondCountable、complete_of_proper 和 TopologicalSpace.SecondCountableTopology.to_separableSpace 标准实例，因此四个性质全部直接成立。固定原点 $o$ 的整数半径闭球各紧，由 isCompact_closedBall；它们的并等于全空间，由 Metric.iUnion_closedBall_nat，确切给原文可数紧覆盖。SigmaCompactSpace.exists_compact_covering 将实际 $\sigma$ 紧性质展开为真实可数紧覆盖见证。由 complete_of_proper 及 cauchySeq_tendsto_of_complete，任意实际 Cauchy 序列均具有极限。由 secondCountable_of_proper 和 SecondCountableTopology.to_separableSpace，再用 exists_countable_dense，得到真实可数且稠密的集合。匿名 Lean 例完整检验四性质的实际合取、明确整数紧球覆盖、一般可数紧覆盖、真实 Cauchy 序列收敛及真实可数稠密集。源索引记录已有 Mathlib 标准声明和公理，无新增命名包装定理。
