# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 按定义 1.1，$s=0$ 时总费用就是所用盖片的块数。有限集 $E$ 有 $m$ 个点时，用各个单点覆盖，对每个 $\delta>0$ 都给出上界 $m$。

若 $m\ge2$，设 $r$ 为 $E$ 中不同两点之间的最小距离。这个最小值取自有限个正数，因而 $r>0$。当 $0<\delta<r$ 时，一块盖片至多含有 $E$ 中的一个点，所以至少要 $m$ 块。于是小尺度下 $\mathcal H_\delta^0(E)=m$，由定义 1.2 得 $\mathcal H^0(E)=m$。若 $m=1$，每个覆盖至少一块，且一块就够；若 $m=0$，使用空覆盖即可。

若 $E$ 无限，对每个正整数 $k$ 都可从中取出一个恰有 $k$ 个点的子集。由有限集的计算和命题 1.3 的单调性，$\mathcal H^0(E)\ge k$，所以 $\mathcal H^0(E)=+\infty$。

对 $F=\{0,1\}$，若 $0<\delta<1$，一块不能盖住两点，故费用为 $2$。若 $\delta\ge1$，$F$ 自身可作一块盖片，且非空集不能用零块盖住，故费用为 $1$。等号 $\delta=1$ 属于后一种情形。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 对同一集合 $[0,L]$，在命题 1.8 中比较 $s$ 与 $1$，再用命题 1.7，得到
$$
L=\mathcal H_\delta^1([0,L])
\le\delta^{1-s}\mathcal H_\delta^s([0,L]).
$$
为得上界，取 $m=\lceil L/\delta\rceil$，把 $[0,L]$ 等分为 $m$ 个闭段。每段的直径 $L/m$ 不超过 $\delta$，故由定义 1.1，
$$
\mathcal H_\delta^s([0,L])\le m(L/m)^s\le m\delta^s.
$$
乘以 $\delta^{1-s}$，得到上界 $m\delta\le L+\delta$。两端在 $\delta\downarrow0$ 时都趋于 $L$，所求极限就是 $L$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 取 $0<\delta<d$。一块直径不超过 $\delta$ 的盖片不可能同时遇到 $E$ 和 $F$，否则它含有相距至少 $d$ 的两点。任取 $E\cup F$ 的一个 $\delta$ 覆盖，删掉与两者都不相交的盖片，余下两组分别覆盖 $E$ 和 $F$。这两组没有共用盖片，所以按定义 1.1，原覆盖的总费用至少为 $\mathcal H_\delta^s(E)+\mathcal H_\delta^s(F)$。取下确界得到同样的下界。反向不等式由命题 1.3 在尺度 $\delta$ 下的次可加性给出，故
$$
\mathcal H_\delta^s(E\cup F)=\mathcal H_\delta^s(E)+\mathcal H_\delta^s(F)
\qquad (0<\delta<d).
$$
令 $\delta\downarrow0$，按定义 1.2 得所需等式。若右边有一项趋于 $+\infty$，非负性保证和也趋于 $+\infty$；两项都有限时用通常的极限加法。

$[0,1]$ 与 $[2,4]$ 的距离为 $1$。应用刚证明的等式和命题 1.7，所求一维外测度为 $1+2=3$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 固定 $\delta>0$，取 $E$ 的任一个 $\delta$ 覆盖 $(U_i)$。由于 $f$ 只定义在 $E$ 上，先将每块盖片截为 $U_i\cap E$，并丢掉空集。余下各块的像盖住 $f(E)$，且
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

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 记 $E=\bigcup_jE_j$ 和 $d_*=\sup_j\dim_{\mathrm H}E_j$。由命题 1.3 的单调性，若 $\mathcal H^s(E)=0$，则每个 $\mathcal H^s(E_j)$ 都为零。因此按定义 1.9，$\dim_{\mathrm H}E\ge\dim_{\mathrm H}E_j$ 对所有 $j$ 成立，故 $\dim_{\mathrm H}E\ge d_*$。当 $d_*=+\infty$ 时，这已证明等式。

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

</div>
