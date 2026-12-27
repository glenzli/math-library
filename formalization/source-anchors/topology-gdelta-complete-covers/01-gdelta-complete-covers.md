# #h-753d730497fe0e66 紧化中的 Gδ 子空间拥有完备开覆盖序列

教材《点集拓扑》第 187 章定理 187.2；固定原文及哈希见来源索引。

定理 #h-11394546a9974ded（Čech 完备空间具有完备开覆盖序列）：设 $X$ 是非空 Čech 完备空间，即存在紧 Hausdorff 空间 $K$ 与稠密嵌入 $e:X\hookrightarrow K$，使 $e(X)$ 为 $G_\delta$ 集。则 $X$ 具有完备开覆盖序列。

证明。将 $e(X)$ 写为开集列 $G_n$ 的交；正规 Hausdorff 紧空间中对每个 $x\in X$ 和 $n$ 取含 $e(x)$ 的开集 $V_{n,x}$，使其闭包包含于 $G_n$。以其原像 $e^{-1}(V_{n,x})$ 为第 $n$ 层开覆盖。设闭集族 $\mathcal A$ 具有有限交性质且符合每层完整包含条件。由其生成的非平凡滤子映到 $K$，紧致性给出聚点 $z$，于是 $z$ 属于每个 $F\in\mathcal A$ 的像之闭包。每层的完整包含条件给出 $F_n\subseteq e^{-1}(V_{n,x_n})$，因而 $z\in\overline{e(F_n)}\subseteq\overline{V_{n,x_n}}\subseteq G_n$。所以 $z\in\bigcap_nG_n=e(X)$，写成 $z=e(x)$。由于 $e$ 诱导原空间拓扑，$e^{-1}(\overline{e(F)})=\overline F^X=F$ 对每个闭成员 $F$ 成立，故 $x$ 属于每个 $F\in\mathcal A$，完备性得证。证明只使用任意给定紧化的 Gδ 见证；不需要先假定紧化的选择无关。
