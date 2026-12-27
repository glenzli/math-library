# #h-fa11b263cc62f36f 真度量的距离函数及逃离紧集（Mathlib 直接复用）

教材《点集拓扑》第177章命题177.3；固定原文及哈希见来源索引。此对象采用 Mathlib 已有标准声明直接复用，不新增同义命名定理。

命题 #h-e97ebeabbc246c21（真度量的距离函数和逃离紧集）：设 $X$ 为真度量空间，固定 $o\in X$。函数 $x\mapsto d(o,x)$ 非负、连续，且其每个实数子水平集 $\{x:d(o,x)\le b\}$ 都紧。对任意真实序列 $(x_n)_{n\in\mathbb N}$，以下二者等价：对每个紧集 $K\subseteq X$，存在 $n_0$ 使所有 $n\ge n_0$ 均有 $x_n\notin K$；距离 $d(o,x_n)$ 真实趋于正无穷远。

证明（标准库直接复用）。dist_nonneg 给距离非负；isProperMap_dist 已证固定中心距离是真映射，IsProperMap.continuous 给真实连续性，Metric.mem_closedBall' 识别每个距离子水平集为实际闭球，而 ProperSpace.isCompact_closedBall 给其紧性。Filter.hasBasis_cocompact 以紧集的补集为余紧滤子的基；Filter.HasBasis.tendsto_right_iff 和 Filter.eventually_atTop 把实际序列收敛于余紧滤子精确展开为原文对任意紧集及所有足够大自然数的全称量词。comap_dist_left_atTop_eq_cocompact 是真实固定中心距离拉回正无穷远滤子等于余紧滤子的精确等式，再用 Filter.tendsto_comap_iff 即得到距离趋于无穷远的等价。用该等式也可见更换中心不会改变此逃离性质。匿名 Lean 例逐句核验教材两个结论及中心无关性；来源索引直接列全部所复用的实际标准声明和公理，不新增命名包装定理。
