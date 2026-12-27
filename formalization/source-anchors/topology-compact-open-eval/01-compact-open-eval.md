# #h-76519b8ba3d40c64 紧开拓扑中求值的不连续反例

教材《点集拓扑》第一百六十八章的原文、源哈希与 Lean 声明保存在对应来源索引。

命题 #h-35138081928c0b0a（有理数线上的求值反例）：将 $C(\mathbb Q,\mathbb R)$ 赋予紧开拓扑，有理数线赋予通常拓扑。求值映射 $\operatorname{ev}:C(\mathbb Q,\mathbb R)\times\mathbb Q\to\mathbb R$，$(f,x)\mapsto f(x)$，在常值零函数与数值零的点对处不连续。

证明。若连续，则 $\operatorname{ev}^{-1}(( -\infty,1/2))$ 含该点对的某个乘积邻域 $W\times O$。紧开拓扑中常值零映射的邻域基保证存在紧集 $K\subseteq\mathbb Q$ 及含零的开集 $U\subseteq\mathbb R$，使所有满足 $f(K)\subseteq U$ 的连续函数都属于 $W$。有理数线任何紧集的内点集合为空，故 $O$ 不可能包含在 $K$ 中；取 $q\in O\setminus K$。有理数线正规且为 Hausdorff 空间，紧集 $K$ 与单点 $\{q\}$ 是不交闭集，Urysohn 引理给出在 $K$ 上为零且在 $q$ 处取一的连续实函数 $g$。因此 $g\in W$ 且 $q\in O$，而 $g(q)=1$ 违反求值小于 $1/2$，矛盾。实际障碍更一般：正规 Hausdorff 空间中某点没有紧邻域，则常值零函数与该点处的紧开求值不能连续。
