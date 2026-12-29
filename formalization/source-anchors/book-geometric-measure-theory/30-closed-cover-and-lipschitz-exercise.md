# #h-5e73b5e53b827bbc 闭覆盖反例与欧氏 Lipschitz 练习

反例 #h-a027311d2f258c4c（闭覆盖未必能缩成有限覆盖）：闭集 $\{0\}$ 与 $[1/m,1]$（$m=1,2,\ldots$）合在一起覆盖 $[0,1]$，因为对每个 $x\in(0,1]$，总可取 $m$ 使 $1/m\le x$。若只选有限个 $[1/m,1]$，其中最小的左端点仍为正，于是比它更小的正数都没有被盖住；只选 $\{0\}$ 更不够。因此这个覆盖没有有限子覆盖。

习题 #h-1f8c7aef45d9ff5c（欧氏集合上的 Lipschitz 映射与线段）：　设 $n,m$ 为正整数，$E\subset\mathbb R^n$，映射 $f:E\to\mathbb R^m$ 满足：存在 $C>0$，使任意 $x,y\in E$ 都有 $|f(x)-f(y)|\le C|x-y|$。证明对每个 $s>0$，
$$
\mathcal H^s(f(E))\le C^s\mathcal H^s(E).
$$
再求 $\mathbb R^n$ 中以不同两点 $p,q$ 为端点的闭线段的一维外测度和 Hausdorff 维数。

解答 #h-8e2997bbcb83dd0f（对应 @h-1f8c7aef45d9ff5c）：固定 $\delta>0$，取 $E$ 的任一个 $\delta$ 覆盖 $(U_i)$。由于 $f$ 只定义在 $E$ 上，先将每块盖片截为 $U_i\cap E$，并丢掉空集。余下各块的像盖住 $f(E)$，且
$$
\operatorname{diam}f(U_i\cap E)
\le C\operatorname{diam}(U_i\cap E)
\le C\operatorname{diam}U_i\le C\delta.
$$
按定义 1.1，这给出 $f(E)$ 的一个 $C\delta$ 覆盖，总费用不超过原覆盖费用的 $C^s$ 倍。对 $E$ 的覆盖取下确界，得到
$$
\mathcal H_{C\delta}^s(f(E))\le C^s\mathcal H_\delta^s(E).
$$
因为 $C>0$，令 $\delta\downarrow0$ 时 $C\delta$ 也趋于零，定义 1.2 给出所需不等式。

记 $L=|q-p|>0$，$v=(q-p)/L$，闭线段为 $S=\{p+tv:0\le t\le L\}$。映射 $g(t)=p+tv$ 从 $[0,L]$ 到 $S$ 是双射，且 $|g(t)-g(u)|=|t-u|$。因而 $g$ 和它的逆都满足题设条件，常数均为 $1$。在两个方向使用已证不等式，得到对每个 $s>0$，$\mathcal H^s(S)=\mathcal H^s([0,L])$。由命题 1.7，一维外测度是 $L$。由命题 1.10，大于 $1$ 的幂次给出零值，介于 $0$ 和 $1$ 之间的幂次给出无穷值；$s=0$ 也不可能给出零值，否则命题 1.8 会推出 $\mathcal H^1(S)=0$。由定义 1.9，线段的维数是 $1$。
