# 模型论的初等扩张锚点

条目对应《模型论》第二、三章中选定的完整定理。精确来源和 Mathlib 对应见同目录的 `SOURCE_INDEX.jsonl`。

定理 #h-36527bae9ddc3a0f（Tarski–Vaught 判据）：设 $L$ 是带等号的一阶语言，$\mathcal A$ 是 $\mathcal B$ 的非空 $L$-子结构，论域分别为 $A,B$。则 $\mathcal A\preccurlyeq\mathcal B$ 当且仅当：对每个 $m\ge 0$、每个自由变量都在互异的 $x,u_1,\ldots,u_m$ 中的 $L$-公式 $\psi(x,\bar u)$，以及每组 $\bar a\in A^m$，都有
$$
\mathcal B\models\exists x\,\psi(x,\bar a)
\quad\Longrightarrow\quad
\text{存在 }b\in A\text{ 使得 }\mathcal B\models\psi(b,\bar a).
\tag{2.1}
$$

定理 #h-13719fa6ac7e6866（向下 Löwenheim–Skolem 定理）：设 $L$ 为带等号的一阶语言，逻辑变量可数，每个非逻辑符号的元数有限。设 $\mathcal B$ 是论域为 $B\ne\varnothing$ 的 $L$-结构，$C\subseteq B$。在经典集合论中，有初等子结构 $\mathcal A\preccurlyeq\mathcal B$，其论域 $A$ 满足
$$
C\subseteq A,\qquad
\lvert A\rvert\le\max\{\aleph_0,\lvert L\rvert,\lvert C\rvert\}.
$$
这里 $\lvert L\rvert$ 计非逻辑符号的个数。若 $\kappa$ 是无限基数且 $\lvert L\rvert\le\kappa\le\lvert B\rvert$、$\lvert C\rvert\le\kappa$，则 $A$ 可以取恰好大小 $\kappa$。

定理 #h-c2283f334557cbfb（一阶紧致性定理）：对任意一阶语言 $L$ 和任意一组 $L$-句子 $\Sigma$，若 $\Sigma$ 有限可满足，则 $\Sigma$ 可满足。

定理 #h-c1acc31013713293（指定大小且有同比新点的初等扩张）：设 $M$ 是无限的 $L$-结构，论域为 $U$，且 $\lambda$ 是满足 $\lambda\ge\max\{\lvert U\rvert,\lvert L\rvert,\aleph_0\}$ 的基数。则有初等扩张 $M\preccurlyeq N$，其论域基数为 $\lambda$，且它在 $U$ 之外还有 $\lambda$ 个元素。

推论 #h-3df6294e81493315（有无限模型时可以选基数）：若一组 $L$-句子有一个无限模型，则对于每个 $\lambda\ge\max\{\aleph_0,|L|\}$ 都有大小恰为 $\lambda$ 的模型。
