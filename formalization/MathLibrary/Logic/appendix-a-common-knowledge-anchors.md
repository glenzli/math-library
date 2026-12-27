# 公共知识的形式化锚点

这些带稳定标识的条目对应已发布教材《认识逻辑与公共知识》第二章。教材的 Git 修订、精确行区间、原题和题解及文件哈希见同目录的 `SOURCE_INDEX.jsonl`。

定理 #h-6c7dd694afb4fece（路径与迭代等价）：$E_G^m\varphi$ 在 $w$ 为真，当且仅当从 $w$ 出发的每条恰长 $m$ 的 $G$-路径的终点都满足 $\varphi$。因此
$$
M,w\models C_G\varphi
\quad\Longleftrightarrow\quad
\text{对每个整数 }m\ge0\text{，都有 }M,w\models E_G^m\varphi.
\tag{2.1}
$$

定理 #h-16b63757f4c3a5f0（最大不动点）：令 $Y=\llbracket C_G\varphi\rrbracket_M$，则 $F_A(Y)=Y$，且对任何满足 $X\subseteq F_A(X)$ 的集合 $X$ 都有 $X\subseteq Y$。特别地，$Y$ 是按包含关系的最大不动点。

命题 #h-7c31f19f68c01901（有限距离界）：若 $|W|=N<\infty$，从 $w$ 可达的每个世界都可经至多 $N-1$ 步到达。故在已知世界数至多为 $N$ 的认识模型上，$C_G\varphi$ 与 $E_G^{N-1}\varphi$ 等价。

习题 #h-1863b5ea19ba4dc1（单主体公共知识）：证明单主体群 $G=\{a\}$ 的 $C_G\varphi$ 与 $K_a\varphi$ 在任一认识模型中等价。

解答 #h-8e41da388dfe0260（对应 @h-1863b5ea19ba4dc1）：对 $G=\{a\}$，群边就是 $R_a$。零步终点 $w$ 属于 $R_a[w]$，因为 $R_a$ 自反。任何非零长度的 $a$-路径由传递性可缩为一条 $a$ 边，故每个有限路径终点也在 $R_a[w]$ 内。反过来，每个 $R_a[w]$ 的点都是一步终点。所以 $R_G^*[w]=R_a[w]$，两个算子检查的是同一批世界。
