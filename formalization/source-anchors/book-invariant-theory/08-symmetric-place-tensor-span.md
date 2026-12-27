# #h-6d53d52ce9420256 张量幂换基的交换子

教材来源为 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 的 `books/invariant-theory/11_tensor_commutants_and_gl_pairing_invariants.md` 第 17–25 行。置换约定取自同章第 7 行。

定理 #h-54fdd17b93e47f42（张量幂换基的交换子）：设 $V$ 为有限维复向量空间，$d$ 为非负整数，$T=V^{\otimes d}$。对 $\sigma\in S_d$，定义 $P_\sigma(v_1\otimes\cdots\otimes v_d)=v_{\sigma^{-1}(1)}\otimes\cdots\otimes v_{\sigma^{-1}(d)}$。在 $\operatorname{End}_{\mathbb C}(T)$ 中，与所有 $g^{\otimes d}$（$g\in GL(V)$）逐一交换的算子组成的集合正是 $\operatorname{span}_{\mathbb C}\{P_\sigma:\sigma\in S_d\}$。教材的设定取 $d\ge 1$，这个等式也含 $d=0$。

证明：令 $B=\operatorname{span}_{\mathbb C}\{P_\sigma:\sigma\in S_d\}$，并用撇号表示逐一交换子的集合。取 $V$ 的一组基。每一族矩阵单位的张量在张量积基上仍是一个矩阵单位，其行与列分别由该族矩阵单位的行指标与列指标组成。因而张量化给出 $\operatorname{End}(V)^{\otimes d}\to\operatorname{End}(T)$ 的线性双射。在纯张量上，以 $P_\sigma$ 作共轭正对应对算子张量按 $\sigma$ 重编号；多线性把这条等式延伸到整个张量空间。于是 $B'$ 对应于所有置换的共同不动子空间。

有限群平均在共同不动子空间上为恒等，所以所有纯张量的置换和张成该空间。对任意 $X_1,\ldots,X_d\in\operatorname{End}(V)$，极化给出
$$
\sum_{J\subseteq\{1,\ldots,d\}}(-1)^{d-|J|}
   \left(\sum_{j\in J}X_j\right)^{\otimes d}
 =\sum_{\sigma\in S_d} X_{\sigma(1)}\otimes\cdots\otimes X_{\sigma(d)}.
$$
展开左侧后，一个词的系数是对所有包含其下标像集的 $J$ 求交替和。像集缺失任何下标时，对缺失下标成对取舍使系数为零；像集为全集时系数为一，且每个下标恰用一次。每个对角纯张量本身都固定，因此 $B'$ 恰由全体对角张量算子 $X^{\otimes d}$ 张成。由可逆张量幂的插值等式，该空间也由 $g\in GL(V)$ 的 $g^{\otimes d}$ 张成。

在张量积基中取标准复内积，$P_\sigma$ 置换正交归一的基向量，从而其伴随为 $P_{\sigma^{-1}}$。这些置换的张成含单位且对乘法、伴随封闭，有限维双交换子引理给出 $B''=B$。与所有可逆张量幂逐一交换等价于与其整个线性张成逐一交换，所求集合便是 $B''$。
