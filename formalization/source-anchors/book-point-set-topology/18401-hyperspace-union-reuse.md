# #h-9bd129c1bb2e131b 紧超空间并运算的 Lipschitz 控制（Mathlib 直接复用）

教材《点集拓扑》第184章命题184.1，固定原文及严格独审哈希见来源索引。实际非空紧子集的 Hausdorff 度量和二元并运算均直接采用 Mathlib 已有结构，不新增同义命名定理。

命题 #h-a266863a97b895d7（非空紧子集并运算为1-Lipschitz）：设 $X$ 为非空紧度量空间，其非空紧子集超空间 $\mathcal K(X)$ 采用 Hausdorff 度量 $d_H$。则任意 $A,B,C,D\in\mathcal K(X)$ 有
$$d_H(A\cup B,C\cup D)\le\max(d_H(A,C),d_H(B,D)).$$
因此并运算 $J(A,B)=A\cup B$ 在最大乘积度量下为1-Lipschitz，特别连续。

证明（标准库直接复用）。真实 NonemptyCompacts 的 sup 操作由 TopologicalSpace.NonemptyCompacts.coe_sup 精确等于底层集合并集，该类型的实际距离由 Metric.NonemptyCompacts.dist_eq 精确等于实数 Hausdorff 距离。已有 TopologicalSpace.NonemptyCompacts.lipschitz_sup 直接给乘积上的1-Lipschitz；LipschitzWith.dist_le_mul 与 Prod.dist_eq 立刻给上述真实实数最大值估计，LipschitzWith.continuous 给连续性。四个匿名 Lean 例分别检查真实1-Lipschitz、显式不等式、连续性与实际底层并集。事实上不必要求环境度量空间自身紧；所涉及的每个超空间元素仍是非空紧集。源索引记录已有标准声明、公理与原文，不新增同义命名定理。
