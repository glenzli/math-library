# #h-e6fbef6a99a719f5 实区间与去有理点后的维数

命题 #h-bb9e734a013d5485（区间和可数集的维数）：任一含有两个不同点的实区间 $I$ 都满足 $\dim_{\mathrm H}I=1$。具体地，$0\le s<1$ 时 $\mathcal H^s(I)=+\infty$，$s>1$ 时 $\mathcal H^s(I)=0$，而 $\mathcal H^1(I)=\ell(I)$。对任意正整数 $n$，至多可数的 $E\subset\mathbb R^n$ 都满足 $\dim_{\mathrm H}E=0$，特别是空区间和单点区间的维数都是 $0$。

**证明。** 由命题 1.7，$\mathcal H^1(I)>0$。若某个 $0\le s<1$ 满足 $\mathcal H^s(I)<+\infty$，命题 1.8 会推出 $\mathcal H^1(I)=0$，矛盾。对于 $s>1$，若 $I$ 有界，则 $\mathcal H^1(I)<+\infty$，直接由命题 1.8 得 $\mathcal H^s(I)=0$。若 $I$ 无界，把它写成有界区间 $I\cap[-k,k]$（$k=1,2,\ldots$）的并。每一项的一维外测度都有限，包括可能为空或单点的项；所以每一项的 $s$ 维外测度都为零，再用命题 1.3 的可列次可加性得到 $\mathcal H^s(I)=0$。由定义 1.9，区间的维数为 $1$。

至多可数集在每个 $s>0$ 时的外测度都为零（例题 1.4），故维数为 $0$。临界幂次却未必给出零值：例如单点在 $s=0$ 时必须用至少一块盖片，而一块就够，所以 $\mathcal H^0(\{x\})=1$。同样，$[0,1]$ 的维数是 $1$，但它的一维外测度不是零。

习题 #h-7c8978bfe5b262b5（可列并及单位区间的无理点）：　设 $n$ 为正整数，$E_j\subset\mathbb R^n$（$j=1,2,\ldots$）。证明
$$
\dim_{\mathrm H}\left(\bigcup_{j=1}^{\infty}E_j\right)
=\sup_{j\ge1}\dim_{\mathrm H}E_j.
$$
再不预设可测性，求 $[0,1]\setminus\mathbb Q$ 的一维外测度和 Hausdorff 维数。

解答 #h-cb3ac0268ac23ece（对应 @h-7c8978bfe5b262b5）：记 $E=\bigcup_jE_j$ 和 $d_*=\sup_j\dim_{\mathrm H}E_j$。由命题 1.3 的单调性，若 $\mathcal H^s(E)=0$，则每个 $\mathcal H^s(E_j)$ 都为零。因此按定义 1.9，$\dim_{\mathrm H}E\ge\dim_{\mathrm H}E_j$ 对所有 $j$ 成立，故 $\dim_{\mathrm H}E\ge d_*$。当 $d_*=+\infty$ 时，这已证明等式。

设 $d_*<+\infty$，任取 $s>d_*$。对每个 $j$，因为 $\dim_{\mathrm H}E_j<s$，由下确界的定义，存在 $0\le t_j<s$ 使 $\mathcal H^{t_j}(E_j)=0$。命题 1.8 给出 $\mathcal H^s(E_j)=0$，再用命题 1.3 的可列次可加性得到 $\mathcal H^s(E)=0$。所以 $\dim_{\mathrm H}E\le s$。令 $s\downarrow d_*$，得到反向不等式。

记 $A=[0,1]\setminus\mathbb Q$，$D=[0,1]\cap\mathbb Q$。由命题 1.7 和单调性，$\mathcal H^1(A)\le1$。例题 1.4 给出 $\mathcal H^1(D)=0$，所以次可加性给出
$$
1=\mathcal H^1([0,1])\le\mathcal H^1(A)+\mathcal H^1(D)=\mathcal H^1(A).
$$
因此 $\mathcal H^1(A)=1$。再由刚证明的并集公式和命题 1.10，
$$
1=\dim_{\mathrm H}[0,1]
=\max\{\dim_{\mathrm H}A,\dim_{\mathrm H}D\}
=\max\{\dim_{\mathrm H}A,0\},
$$
故 $\dim_{\mathrm H}A=1$。这里没有使用可测集上的可加性。
