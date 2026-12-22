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

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 由命题 2.2，每个柱区间的端点都在 $C$ 中。给定 $x\in C$ 和 $\varepsilon>0$，取 $n$ 使 $\ell_n<\varepsilon$。因 $x\in C_n$，有一个第 $n$ 层柱区间含 $x$。它的任一端点都属于 $D$，与 $x$ 的距离不超过 $\ell_n<\varepsilon$。这就证明了稠密性。

每层只有有限个端点，因此 $D$ 可数。把端点列为 $d_1,d_2,\ldots$，允许重复。给定 $t>0$、$\delta>0$ 和 $\eta>0$，以 $d_i$ 为中心取长度为
$$
h_i=\min\{\delta,(\eta 2^{-i})^{1/t}\}
$$
的闭区间。它们都具有正长度，盖住 $D$，且直径不超过 $\delta$。总费用至多 $\sum_{i\ge 1}\eta 2^{-i}=\eta$。在固定 $\delta$ 时，$\eta$ 可以任意小。由第 2.1 节回顾的覆盖定义，$\mathcal H^t_\delta(D)=0$，取极限得 $\mathcal H^t(D)=0$。这对每个 $t>0$ 都成立，故 $\dim_H D=0$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 令 $T_w(x)=a_w+3^{-m}x$。若 $v$ 长为 $n$，用 $wv$ 表示把 $v$ 接在 $w$ 后得到的字。由定义 2.1，
$$
a_{wv}=a_w+3^{-m}a_v,\qquad I_{wv}=T_w(I_v).
$$
一个第 $m+n$ 层的柱区间若不以 $w$ 为前缀，就包含在另一个第 $m$ 层柱区间中。由命题 2.2，它与 $I_w$ 不交。因此 $C_{m+n}\cap I_w=T_w(C_n)$。早于第 $m$ 层的各层都包含 $I_w$，所以对 $n\ge 0$ 取交集，由 $T_w$ 的一一对应性得到 $C_w=T_w(C)$。

对任意 $\delta>0$，$T_w$ 将 $C$ 的直径不超过 $3^m\delta$ 的覆盖变为 $C_w$ 的直径不超过 $\delta$ 的覆盖。费用乘以 $3^{-mt}$，因为每个覆盖集的直径都乘以 $3^{-m}$。反过来，$T_w^{-1}$ 能把每个这样的 $C_w$ 的覆盖变回 $C$ 的覆盖。两边取下确界，便有
$$
\mathcal H^t_\delta(C_w)=3^{-mt}\mathcal H^t_{3^m\delta}(C).
$$
令 $\delta\downarrow0$，得到所求等式。特别地，当 $t=s$ 时，缩放因子为 $2^{-m}$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 把参数区间 $[0,1)$ 作递归划分。从整段开始，每遇到半开格 $[a,b)$，就在 $a+p(b-a)$ 处切开，分成两个半开格。左格添一位 $0$，右格添一位 $1$。由于 $0<p<1$，各格长度为正，且每个参数在每层恰好落入一格。用 $b_j(u)$ 表示其第 $j$ 位，令
$$
F_p(u)=\sum_{j=1}^\infty 2b_j(u)3^{-j}.
$$
各部分和在有限个半开格上分段常值，故是 Borel 函数；其极限也是 Borel 函数。与命题 2.4 的尾和估计相同，若参数的前 $n$ 位为 $w$，则 $F_p(u)\in I_w$，故 $F_p(u)\in C$。由命题 2.2 的同层互不相交性，$I_w$ 的原像恰好是标号为 $w$ 的格。用 $F_p$ 的原像定义 $\mu_p(B)=\lambda(F_p^{-1}(B))$，得到集中在 $C$ 上的 Borel 概率测度。如果 $w$ 有 $z$ 个零和 $n-z$ 个一，那么
$$
\mu_p(C_w)=\mu_p(I_w)=p^z(1-p)^{n-z}.
$$
这正是所要求的分配规则。

令 $q=\max\{p,1-p\}$，$\alpha=\log(1/q)/\log 3$。因为 $q<1$，有 $\alpha>0$，并且 $q=3^{-\alpha}$。每个第 $n$ 层柱区间的质量至多为 $q^n$。对 $C$ 内的点，用每层含它的柱区间估计单点质量，再令 $n$ 趋于无穷，得到单点质量为零；$C$ 外的点也没有质量。若 $0<r<1$，取 $3^{-(n+1)}\le r<3^{-n}$。由命题 2.2，长为 $r$ 的区间 $J$ 至多碰到一个第 $n$ 层柱区间，故
$$
\mu_p(J)\le q^n=q^{-1}\bigl(3^{-(n+1)}\bigr)^\alpha\le q^{-1}r^\alpha.
$$
连同单点情形，这给出 $t=\alpha$ 的估计，例如可取 $A=q^{-1}$、$r_0=1/2$。

反过来，每次都选分得比例 $q$ 的那一支，所得第 $n$ 层柱区间 $J_n$ 的质量恰为 $q^n$。若 $t>\alpha$，则
$$
\frac{\mu_p(J_n)}{|J_n|^t}=3^{n(t-\alpha)}\longrightarrow+\infty.
$$
这些区间的长度趋于零，所以无论把 $r_0>0$ 取得多小，都不存在有限的统一常数 $A$。最大指数因此是 $\alpha$，且 $\alpha=s$ 当且仅当 $q=1/2$，也就是 $p=1/2$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 记 $s_a=\log 2/\log(1/a)>0$，于是 $a^{s_a}=1/2$。第 $n$ 层有 $2^n$ 个区间，各长 $a^n$。字 $w\in\{0,1\}^n$ 对应的区间左端点为
$$
(1-a)\sum_{j=1}^n w_j a^{j-1},
$$
因为第 $j$ 步选右段会让左端点增加 $(1-a)a^{j-1}$。若两个字首次在第 $k$ 位不同，两段之间至少隔着第 $k$ 步删去的空隙，长度为 $(1-2a)a^{k-1}$。因此，对 $n\ge 1$，不同的第 $n$ 层区间之间的距离至少为
$$
g_n=(1-2a)a^{n-1}>0.
$$

取命题 2.4 中的二进制位 $b_j(u)$，改用映射
$$
F_a(u)=(1-a)\sum_{j=1}^\infty b_j(u)a^{j-1}.
$$
这是 Borel 函数，因为它是 Borel 部分和的点态极限。前 $n$ 项后的尾和在 $0$ 与 $a^n$ 之间，所以 $F_a(u)$ 属于前 $n$ 位指定的第 $n$ 层区间，对所有 $n$ 都成立，故 $F_a(u)\in C(a)$。不同的同层区间不交，每段的原像正是命题 2.4 中同一字指定的二进半开格，长度为 $2^{-n}$。令 $\nu_a(B)=\lambda(F_a^{-1}(B))$，就得到所求概率测度。它集中在闭集 $C(a)$ 上，每个第 $n$ 层区间的质量为 $2^{-n}$，从而每个单点的质量为零。

给定 $0<r<g_1$，取 $n\ge 1$ 使 $g_{n+1}\le r<g_n$。长度为 $r$ 的闭区间 $J$ 至多碰到一个第 $n$ 层区间，因此
$$
\nu_a(J)\le 2^{-n}=(a^n)^{s_a}
=\left(\frac{g_{n+1}}{1-2a}\right)^{s_a}
\le (1-2a)^{-s_a}r^{s_a}.
$$
单点也满足此界。命题 2.8 可取 $r_0=g_1/2$、$A=(1-2a)^{-s_a}$，得到 $\dim_H C(a)\ge s_a$。另一方面，第 $n$ 层区间给出费用为 $(2a^t)^n$ 的覆盖。当 $t>s_a$ 时，费用随 $n$ 趋于零，而直径 $a^n$ 也趋于零，所以在每个给定覆盖尺度上，费用的下确界都是零。由覆盖定义，$\mathcal H^t(C(a))=0$，从而 $\dim_H C(a)\le s_a$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 先证明提示中的估计。任取第 $n$ 层一个非空柱区间族，设其中有 $N$ 段，容纳它们的最短闭区间长为 $L$。由命题 2.2 和命题 2.4，总质量为 $M=N2^{-n}$。我们对 $n$ 归纳证明 $M\le L^s$。

第 $0$ 层只有 $[0,1]$，此时 $M=L=1$。设 $n\ge 1$，按首位将所取区间分成左右两组。对任一非空组，记其总质量为 $M_i$，最短包围区间的长度为 $L_i$。将这一支放大为 $[0,1]$，也就是用 $x\mapsto 3x$ 或 $x\mapsto 3x-2$，这一组就变为第 $n-1$ 层的若干柱区间。这可由定义 2.1 的左端点公式核对：去掉首位后，后续各位的贡献都乘以 $3$。新的一组长度为 $3L_i$，总质量为 $2M_i$，因为区间数不变，每段的质量从 $2^{-n}$ 变为 $2^{-(n-1)}$。归纳假设给出 $2M_i\le (3L_i)^s=2L_i^s$，所以 $M_i\le L_i^s$。

若只有一组，这已经给出 $M\le L^s$。若两组都非空，则 $L_0+L_1\le 2/3$，并且 $L\ge L_0+L_1+1/3$，因为两组之间隔着第一层的空隙。由 $0<s<1$，函数 $x\mapsto x^s$ 在非负实数上是凹的。于是
$$
\begin{aligned}
M&\le L_0^s+L_1^s
 \le 2\left(\frac{L_0+L_1}{2}\right)^s\\
 &=\left(\frac32(L_0+L_1)\right)^s
 \le (L_0+L_1+1/3)^s
 \le L^s.
\end{aligned}
$$
等式用到 $3^s=2$，紧接着的不等式用到 $L_0+L_1\le 2/3$。归纳完成。

现在取 $J=[a,b]$。在第 $n$ 层，选出所有与 $J$ 相交的柱区间。它们盖住 $J\cap C$。若没有选出任何区间，则 $\mu(J)=0$；否则，因为每段长 $\ell_n$ 且与 $J$ 有交，它们全在 $[a-\ell_n,b+\ell_n]$ 内。由刚证明的估计，
$$
\mu(J)\le (b-a+2\ell_n)^s.
$$
这个界对每个 $n$ 都成立，令 $n\to\infty$，即得 $\mu(J)\le |J|^s$，也包括 $a=b$ 的情形。

命题 2.4 给出 $\mu(C)=1$，而 $C$ 由命题 2.2 是 Borel 集。现在命题 2.8 可取 $t=s$、$A=1$、$r_0=1$，得到 $\mathcal H^s(C)\ge 1$。结合命题 2.3 的上界，在本章的计费约定下恰有 $\mathcal H^s(C)=1$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 记 $E=\gamma([a,b])$。曲线不恒定，所以存在 $u<v$ 使 $D=d_X(\gamma(u),\gamma(v))>0$。到 $\gamma(u)$ 的距离函数 $F$ 由三角不等式是 $1$-Lipschitz 的。$F\circ\gamma$ 在 $[u,v]$ 上连续，端值为 $0$ 与 $D$，故 $F(E)$ 包含 $[0,D]$。若 $0<s<1$，由命题 1.10 得 $\mathcal H^s([0,D])=+\infty$，再由单调性和命题 3.2 得 $\mathcal H^s(E)=+\infty$。

若 $\ell(\gamma)<\infty$ 且 $s>1$，每个直径为 $d_i\le\delta$ 的盖片满足 $d_i^s\le\delta^{s-1}d_i$。如命题 1.8 的证明，比较同一组盖片，再对所有尺度 $\delta$ 的覆盖取下确界，得
$$
\mathcal H_\delta^s(E)\le\delta^{s-1}\mathcal H_\delta^1(E)
\le\delta^{s-1}\ell(\gamma).
$$
最后一个不等式用到命题 3.9。令 $\delta\downarrow0$，得到 $\mathcal H^s(E)=0$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 右侧距离条件使 $f$ 成为 $L$-Lipschitz 映射，命题 3.2 立即给出测度上界。左侧条件和 $m>0$ 保证 $f$ 单射，且逆映射 $f^{-1}:f(X)\to X$ 满足
$$
d_X(f^{-1}(y),f^{-1}(y'))\le m^{-1}d_Y(y,y')\qquad(y,y'\in f(X)).
$$
在 $f(X)$ 上用诱导度量，对逆映射及集合 $f(E)$ 应用命题 3.2，得到
$$
\mathcal H^s(E)\le m^{-s}\mathcal H^s(f(E)).
$$
诱导度量下的覆盖费用与在 $Y$ 中相同，所以这正是所求下界。

当 $s=1$ 时，取 $X=Y=\mathbb R$、$E=[0,1]$。用 $f(t)=mt$ 得到左端等号，用 $f(t)=Lt$ 得到右端等号，因为命题 3.3 分别给出像区间的长度 $m,L$。

只有上侧距离条件时，没有统一的正下界因子。例如欧氏平面上的投影 $(x,y)\mapsto x$ 的最小 Lipschitz 常数为 $1$：它不放大距离，且在水平点对上保持距离。但它把长度为 $1$ 的竖直线段压成一点。由命题 3.7，原线段的 $\mathcal H^1$ 为 $1$，像的 $\mathcal H^1$ 为零。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 对 $0<t\le1$，
$$
\frac{|g(t)-g(0)|}{|t-0|}=\frac1{\sqrt t},
$$
当 $t\downarrow0$ 时无上界，因此 $g$ 不满足定义 3.1。

不过，以纵坐标 $u$ 作参数，图就是 $\{(u^2,u):0\le u\le1\}$。交换两个坐标的映射 $T(x,y)=(y,x)$ 是欧氏平面的等距映射，且 $T^{-1}=T$。由命题 3.2 对两个方向分别取 $L=1$，交换坐标不改变 $\mathcal H^1$。所以这张图的测度与例 3.6 中的抛物线段相同，为
$$
\frac{\sqrt5}{2}+\frac14\log(2+\sqrt5).
$$

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 把五个点依次记作 $A,B,C,D,O$。前三段分别在直线 $y=x$、$y=1$、$y=-x$ 上：$[A,B]$ 与 $[B,C]$ 在 $B$ 相交，$[B,C]$ 与 $[C,D]$ 在 $C$ 相交，$[A,B]$ 与 $[C,D]$ 在内部点 $O$ 相交。每对至多共有一个点，故可用命题 3.7。最后一段 $[D,O]$ 已包含在 $[C,D]$ 内，不增加轨迹的测度。因此
$$
\mathcal H^1(\gamma([0,4]))=\|A-B\|+\|B-C\|+\|C-D\|
=2\sqrt2+2+2\sqrt2=4\sqrt2+2.
$$
按命题 3.10，走过的四段都要计入。由于 $\|D-O\|=\sqrt2$，所以 $\ell(\gamma)=5\sqrt2+2$。内部交叉不需扣掉任何一段；造成这两个数不同的是最后一次折返。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 命题 3.9 已给出 $\mathcal H^1(\gamma([a,b]))\le\ell(\gamma)$。为证明反向不等式，先取任意 $[u,v]\subset[a,b]$。距离函数 $x\mapsto d_X(x,\gamma(u))$ 由三角不等式是 $1$-Lipschitz 的。它与 $\gamma$ 复合后是连续实函数，在 $u,v$ 分别取值 $0$ 和 $d_X(\gamma(v),\gamma(u))$。由介值定理，小段轨迹在该距离函数下的像包含这两个值之间的整个区间。于是由命题 3.2、命题 3.3 和单调性，
$$
\mathcal H^1(\gamma([u,v]))\ge d_X(\gamma(u),\gamma(v)).
$$

现在固定任意划分 $a=t_0<\cdots<t_n=b$。取 $0<2\eta<\min_j(t_j-t_{j-1})$，令 $A_j=\gamma([t_{j-1}+\eta,t_j-\eta])$。参数区间不交，因 $\gamma$ 单射，各 $A_j$ 也不交。它们是紧集，任意两块间的距离由某一对点取到，故为正。引理 3.5 的等号和上面的小段下界给出
$$
\mathcal H^1(\gamma([a,b]))
\ge\sum_{j=1}^n\mathcal H^1(A_j)
\ge\sum_{j=1}^n d_X(\gamma(t_{j-1}+\eta),\gamma(t_j-\eta)).
$$
令 $\eta\downarrow0$，由连续性，右边趋于原划分的距离和。再取所有有限划分的上确界，得到 $\mathcal H^1(\gamma([a,b]))\ge\ell(\gamma)$。若上确界无穷，同一论证也说明轨迹测度无穷。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答。** 固定 $x_0\in E$。每个 $f(x)$ 到 $f(x_0)$ 的距离都不超过 $L\operatorname{diam}E$，故 $f(E)$ 非空有界。若 $L=0$，像集是单点，两种不等式都成立。以下设 $L>0$。

对 $r>0$，取 $E$ 的一个最少尺度 $r/L$ 覆盖。先把覆盖块与 $E$ 相交，丢掉空块，再取各块在 $f$ 下的像。每个像的直径至多为 $L(r/L)=r$，且这些像盖住 $f(E)$。所以
$$
N_r(f(E))\le N_{r/L}(E).
$$
当 $0<r<\min\{1,L\}$ 时，
$$
\frac{\log N_r(f(E))}{\log(1/r)}
\le
\frac{\log N_{r/L}(E)}{\log(L/r)}
\frac{\log(L/r)}{\log(1/r)}.
$$
右边第一个因子由第 4.1 节的覆盖数上界知是有界的，第二个因子趋于 $1$。又因为 $r/L$ 随 $r$ 遍历任意小的正尺度，右边的上下极限分别是 $E$ 的上下盒维数。对不等式两边分别取下极限和上极限，就得到所需的两个不等式。

若还有题设的下界，则 $f$ 是单射，且逆映射 $f^{-1}:f(E)\to E$ 满足
$$
|f^{-1}(u)-f^{-1}(v)|\le\lambda^{-1}|u-v|
\qquad (u,v\in f(E)).
$$
把已证结论用到这个逆映射，便得到反向的维数不等式，所以两种维数分别相等。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答。** 由定义 4.2，$\mathbb R^{d+m}$ 中的边长 $r$ 的网格立方体恰是 $\mathbb R^d$ 和 $\mathbb R^m$ 中相同边长的网格立方体的乘积。这样的乘积碰到 $A\times B$，当且仅当两个因子分别碰到 $A$ 和 $B$。所有占用格子因此一一对应于两个占用格号集合的笛卡尔积，故 $M_r(A\times B)=M_r(A)M_r(B)$。

取对数，再除以 $\log(1/r)$，乘积的比值就成为两个因子的比值之和。若 $\dim_{\mathrm B}B=b$，由命题 4.3，$B$ 的网格比值趋于 $b$。给定 $\eta>0$，在充分小的尺度上，乘积的比值介于 $A$ 的比值加 $b-\eta$ 和加 $b+\eta$ 之间。分别取上下极限，再令 $\eta\downarrow0$，由命题 4.3 得
$$
\underline{\dim}_{\mathrm B}(A\times B)=\underline{\dim}_{\mathrm B}A+b,
\qquad
\overline{\dim}_{\mathrm B}(A\times B)=\overline{\dim}_{\mathrm B}A+b.
$$

例 4.5 的单坐标计数给出 $M_r([0,1])=\lfloor1/r\rfloor+1$，在 $0<r\le1$ 时介于 $r^{-1}$ 和 $2r^{-1}$ 之间。命题 4.4 因而给出 $\dim_{\mathrm B}[0,1]=1$。再用例 4.6，得到
$$
\dim_{\mathrm B}(C\times[0,1])=1+\frac{\log2}{\log3}.
$$

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解答。** 记 $p=1/(1+\alpha)$。先取 $0<r<1$，令 $m=\lceil r^{-p}\rceil$。用 $m$ 个单点盖住前 $m$ 项，其余点连同 $0$ 都在 $[0,m^{-\alpha}]$ 中。这个区间可以等分成 $\lceil m^{-\alpha}/r\rceil$ 个长度不超过 $r$ 的闭区间。因为
$$
\frac{m^{-\alpha}}{r}\le r^{\alpha p-1}=r^{-p},
$$
所以 $N_r(A_\alpha)\le 2r^{-p}+2\le 4r^{-p}$。

为得到下界，令 $X=(\alpha/(2r))^p$，并取 $m'=\lfloor X\rfloor$。当 $r$ 充分小时，$X\ge2$，从而 $m'\ge X/2$。函数 $x^{-\alpha}$ 在每个 $[n,n+1]$ 上连续、在内部可导。由微分中值定理，对 $1\le n<m'$ 有
$$
n^{-\alpha}-(n+1)^{-\alpha}
\ge\alpha(n+1)^{-\alpha-1}
\ge\alpha(m')^{-\alpha-1}
\ge 2r.
$$
因此前 $m'$ 项两两至少相距 $2r$，一块直径不超过 $r$ 的集合至多盖住其中一点。故
$$
N_r(A_\alpha)\ge m'\ge \tfrac12(\alpha/2)^p r^{-p}.
$$
上下界都已得到。在 $r_n=2^{-n}$ 上应用命题 4.4 的幂次判据，得 $\dim_{\mathrm B}A_\alpha=1/(1+\alpha)$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解答。** 固定 $s>\underline{\dim}_{\mathrm B}E$，再选一个数 $t$，使 $\underline{\dim}_{\mathrm B}E<t<s$。由命题 4.4，在 $r_n=2^{-n}$ 中有无穷多个尺度满足
$$
\frac{\log N_{r_n}(E)}{\log(1/r_n)}<t,
\qquad\text{因而}\qquad
N_{r_n}(E)\le r_n^{-t}.
$$
在这些尺度中的任意一个，取由 $N_{r_n}(E)$ 块组成的覆盖。每块的直径至多为 $r_n$，故直径的 $s$ 次幂之和至多为
$$
N_{r_n}(E)r_n^s\le r_n^{s-t}.
$$
给定任意 $\delta,\varepsilon>0$，可在上述无穷多个尺度中取一个满足 $r_n<\delta$ 和 $r_n^{s-t}<\varepsilon$ 的尺度。于是按第一章《覆盖尺度与 Hausdorff 测度》的定义，和例 4.8 一样，任意尺度限制下的覆盖总和都能任意小，故 $\mathcal H^s(E)=0$。这对每个 $s>\underline{\dim}_{\mathrm B}E$ 都成立，因此 $\dim_{\mathrm H}E\le\underline{\dim}_{\mathrm B}E$。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答。** $F$ 包含 $0$，且所有允许的和都在 $[0,1]$ 中。记前 $n$ 个位置中允许选 $0$ 或 $2$ 的位置数为 $h_n$，令 $r_n=3^{-n}$。有 $2^{h_n}$ 种合规的前 $n$ 位选法。若两种选法第一次在位置 $j$ 不同，则相应的前缀和之差的绝对值至少为
$$
2\cdot3^{-j}-\sum_{\ell=j+1}^n2\cdot3^{-\ell}
=3^{-j}+3^{-n}\ge2r_n.
$$
所以这 $2^{h_n}$ 个前缀和彼此不同。每个前缀和都在 $F$ 中，因为后面的位全取 $0$ 总是合规的。直径不超过 $r_n$ 的覆盖块至多盖住一个这样的点。

另一方面，任何前缀和 $v$ 之后的尾部介于 $0$ 和 $\sum_{\ell>n}2\cdot3^{-\ell}=r_n$ 之间。因此，以所有前缀和 $v$ 为左端点的区间 $[v,v+r_n]$ 足以覆盖 $F$。两边合起来，得到 $N_{r_n}(F)=2^{h_n}$，所以
$$
\frac{\log N_{r_n}(F)}{\log(1/r_n)}
=\frac{h_n}{n}\frac{\log2}{\log3}.
$$

当 $k$ 是奇数时，最后一整段都可自由选位，故 $h_{b_k}\ge b_k-b_{k-1}$；当 $k$ 是偶数时，最后一整段都固定为零，故 $h_{b_k}\le b_{k-1}$。由于 $b_{k-1}/b_k\to0$，比值 $h_{b_k}/b_k$ 沿奇数 $k$ 趋于 $1$，沿偶数 $k$ 趋于 $0$。所有 $h_n/n$ 又都在 $[0,1]$ 中。因此由命题 4.4，
$$
\underline{\dim}_{\mathrm B}F=0,
\qquad
\overline{\dim}_{\mathrm B}F=\frac{\log2}{\log3}.
$$
只看 $3^{-b_{2k}}$，归一化后的对数计数趋于 $0$，会漏掉达到上盒维数的那些尺度。这串取样的相邻尺度并非固定倍数，不能替代命题 4.4 中逐级取遍的等比尺度。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 边长为 $1$ 时，$-2/5$ 在格 $[-1,0)$ 中，$2/5$ 在格 $[0,1)$ 中。因此 $M_1(A)=M_1(B)=2$，由回顾 5.2，$M_1(A\times B)=4$。

每个因子里的两点相距 $4/5$，用一个直径不超过 $1$ 的集合就可覆盖，所以 $C(A)=C(B)=1$。积集的两个对角点 $(-2/5,-2/5)$ 和 $(2/5,2/5)$ 相距 $4\sqrt{2}/5>1$，不可能被同一个允许的集合覆盖。但把积集分为横向的两行，每行两点相距 $4/5$，两行各用一个集合便足够。故 $C(A\times B)=2\ne C(A)C(B)$，不能直接替换。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 记 $P=A\times B$。若有题设的共同尺度列，由回顾 5.2，
$$
h_P(\delta_j)=h_A(\delta_j)+h_B(\delta_j)\longrightarrow\ell_A+\ell_B.
$$
全部尺度上的下极限不大于这列尺度上的极限，因此 $\ell_P\le\ell_A+\ell_B$。命题 5.4 给出反向不等式，故有等号。

反过来，若 $\ell_P=\ell_A+\ell_B$，由下极限的定义可取 $\delta_j\downarrow0$，使 $h_P(\delta_j)\to\ell_P$。具体地，每一步都能在任意小的尺度中找到 $h_P(\delta_j)<\ell_P+1/j$ 的尺度；再把尺度取得足够小，就有 $h_P(\delta_j)>\ell_P-1/j$，也可要求 $\delta_j<\delta_{j-1}/2$。对任意 $\varepsilon>0$，当 $j$ 足够大时，
$$
\ell_A-\varepsilon
\le h_A(\delta_j)
=h_P(\delta_j)-h_B(\delta_j)
\le h_P(\delta_j)-\ell_B+\varepsilon.
$$
右端趋于 $\ell_A+\varepsilon$，而 $\varepsilon$ 任意，故 $h_A(\delta_j)\to\ell_A$。交换两项的角色，得到 $h_B(\delta_j)\to\ell_B$，用的是同一列尺度。

上盒维数的判据是：$u_P=u_A+u_B$ 当且仅当存在 $\delta_j\downarrow0$，使 $h_A(\delta_j)\to u_A$、$h_B(\delta_j)\to u_B$。若有这样的尺度列，则 $h_P$ 沿它趋于 $u_A+u_B$，结合命题 5.4 的上界即得等号。反过来，若有等号，取 $h_P(\delta_j)\to u_P$ 的尺度列。对任意 $\varepsilon>0$，最终有
$$
h_P(\delta_j)-u_B-\varepsilon
\le h_A(\delta_j)\le u_A+\varepsilon.
$$
左端趋于 $u_A-\varepsilon$，故 $h_A(\delta_j)\to u_A$；用 $h_A$ 的最终上界估计 $h_B$，同样得到 $h_B(\delta_j)\to u_B$。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 固定 $\delta>0$，简记 $a=M_\delta(A)$、$b=M_\delta(B)$、$m=M_\delta(I)$。由回顾 5.2，两个部分占用的指标集分别是 $\Gamma_\delta(A)\times\Gamma_\delta(I)$ 和 $\Gamma_\delta(I)\times\Gamma_\delta(B)$。因为 $A,B\subset I$，这两个指标集的交正是 $\Gamma_\delta(A)\times\Gamma_\delta(B)$。对指标集的并计数，得到
$$
M_\delta(X)=m(a+b)-ab.
$$
特别地，$m\max\{a,b\}\le M_\delta(X)\le 2m\max\{a,b\}$：下界来自较大的那一部分，上界来自两部分格数之和。

在尺度 $2^{-k}$，$I$ 恰占 $2^k$ 格。由引理 5.7 及例题 5.8 的位置分配，$a=2^{p(k)}$、$b=2^{k-p(k)}$。令 $q(k)=p(k)/k$，则
$$
1+\max\{q(k),1-q(k)\}
\le h_X(2^{-k})
\le 1+\max\{q(k),1-q(k)\}+\frac1k.
$$
中间的最大值项不超过 $1$，且在奇数块末趋于 $1$，故 $u_X=2$。它也不少于 $1/2$，因而 $\ell_X\ge3/2$。

还需找到最大值项接近 $1/2$ 的尺度。因为 $p(k+1)-p(k)$ 只能是 $0$ 或 $1$，
$$
q(k+1)-q(k)=\frac{p(k+1)-p(k)-q(k)}{k+1},
\qquad
|q(k+1)-q(k)|\le\frac1{k+1}.
$$
充分大的奇数块末有 $q>1/2$，紧接着的偶数块末有 $q<1/2$。在两者之间，取第一个满足 $q(k)\le1/2$ 的 $k$。由前一步仍有 $q(k-1)>1/2$，可知 $0\le1/2-q(k)\le1/k$。这些 $k$ 趋于无穷，沿它们最大值项趋于 $1/2$。按 5.2 节的二进尺度公式，$\ell_X=3/2$。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。**

（1）记 $d_{ij}=\dim_{\mathrm B}(E_i\times E_j)$，其中 $i<j$。回顾 5.2 在每个共同尺度 $0<\delta<1$ 上给出
$$
2h_{E_1}(\delta)
=h_{E_1\times E_2}(\delta)+h_{E_1\times E_3}(\delta)
-h_{E_2\times E_3}(\delta).
$$
右侧三项都有极限，故 $\dim_{\mathrm B}E_1=(d_{12}+d_{13}-d_{23})/2$。同样，把含 $E_2$ 的两项相加再减去不含 $E_2$ 的一项，得到 $\dim_{\mathrm B}E_2=(d_{12}+d_{23}-d_{13})/2$；对 $E_3$ 得到 $(d_{13}+d_{23}-d_{12})/2$。再用回顾 5.2，三重积的尺度指数是三个因子的尺度指数之和，取极限得
$$
\dim_{\mathrm B}(E_1\times E_2\times E_3)=\frac{d_{12}+d_{13}+d_{23}}2.
$$

（2）沿用例题 5.8 的块 $J_j$，将它们循环分给三组：块 $J_j$ 分给指标 $i\in\{1,2,3\}$ 满足 $j\equiv i\pmod 3$ 的那一组。令 $S_i$ 为第 $i$ 组所有块的并，$E_i=D(S_i)$。每个 $S_i$ 的补集都无限，故引理 5.7 保证 $E_i$ 是非空紧集。

给定非空的指标集 $L\subset\{1,2,3\}$，按指标升序取积。由引理 5.7 和回顾 5.2，这个积在尺度 $2^{-k}$ 上的指数为
$$
\frac{\#\bigl((\bigcup_{i\in L}S_i)\cap\{1,\ldots,k\}\bigr)}{k},
$$
因为各组位置互不重叠。若 $L$ 有一个或两个指标，无穷多个块被计入，也有无穷多个块没有被计入。沿被计入的块末 $M_j$，比值至少为 $1-M_{j-1}/M_j$，趋于 $1$；沿未计入的块末，比值至多为 $M_{j-1}/M_j$，趋于 $0$。比值始终在 $[0,1]$ 中，因此这些因子和两两积的上下盒维数分别为 $0,1$。若 $L=\{1,2,3\}$，每个位置都恰好被计入一次，比值恒为 $1$。由二进尺度公式，三重积的盒维数为 $1$。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 每个二进格 $Q$ 都是直径 $\sqrt d\,\ell(Q)$ 的盖片。对任意二进覆盖用 $\mathcal H_\infty^s(E)$ 的定义得到左边不等式。为证明右边，固定任意有限总费用的覆盖 $E\subset\bigcup_iU_i$，先用 $U_i\cap E$ 替代原盖片，删去空集。各新盖片位于根格内，直径不超过原值。

对直径为 $t\in(0,L]$ 的盖片，选二进层使 $t\le\ell<2t$。任一坐标的跨度不超过 $t$，所以至多遇到三个该层格子的坐标区间；这给出至多 $3^d$ 个二进格，总费用不超过 $3^d2^s t^s$。若 $t>L$，直接用根格，费用 $L^s\le t^s$。若 $t=0$，盖片只是一个点；它在根格里，所以可用含该点的任意深层子格。给所有这类盖片依次分配上界 $\varepsilon 2^{-i}$，取格子足够小使其费用低于对应上界。这样对整个覆盖得到总费用不超过 $3^d2^s\sum_i(\operatorname{diam}U_i)^s+\varepsilon$ 的二进盖法。先取原覆盖费用下确界再令 $\varepsilon\downarrow0$，即得右边。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 边长为 $1/4$ 的非空叶子容量为 $(1/4)^{1/2}=1/2$，所以从左到右的容量为 $(1/2,1/2,0,1/2)$。左半格容量是 $\min(1/\sqrt2,1)=1/\sqrt2$，右半格容量是 $\min(1/\sqrt2,1/2)=1/2$，故根容量为 $\min(1,1/\sqrt2+1/2)=1$。例如选叶子质量 $(1/3,1/3,0,1/3)$，其左右半格质量分别为 $2/3,1/3$，各不超过相应容量，叶子也都不超容量，且总质量为 $1$。这给出了达到根容量的一张表。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 对任意 $\mathbb R^k$ 中的闭球 $\overline B(y,r)$，若 $E\cap T^{-1}(\overline B(y,r))$ 为空，其推前质量为零。否则取其中一点 $x_0$。对同一原像内任一点 $x$，有 $|T(x)-T(x_0)|\le 2r$，从而 $|x-x_0|\le2Lr$。因此
$$
T_*\mu(\overline B(y,r))\le\mu(\overline B(x_0,2Lr))
\le A(2L)^s r^s.
$$
连续性使原像可测，且 $T(E)$ 紧，推前测度集中在这个像集上。若只要求普通的 Lipschitz 上界，常值映射就给出反例：将非零总质量全部压到单点，任意小球的质量不会随半径趋零，故不可能满足任何正指数的球增长界。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 对每个整数 $m\ge1$，令 $A_m$ 由 $E$ 中所有满足下列条件的点构成：对每个有理数 $q\in(0,1/m)$，有 $\mu(\overline B(x,q))\le m q^s$。对固定 $q$，球质量是联合 Borel 指标函数 $\mathbf1_{\{|x-y|\le q\}}$ 对 $y$ 的积分，故关于 $x$ 可测。$A_m$ 是可数多个 Borel 条件的交。几乎所有 $x\in E$ 都属于至少一个这样的 $A_m$：只需把 $m$ 取到 $m\ge A_x$ 且 $1/m\le r_x$。所以有某个 $m$ 使 $\mu(A_m)>0$。对每个 $x\in A_m$ 与实数 $0<r<1/m$，取有理数 $q_j\downarrow r$ 且 $q_j<1/m$；闭球递减到闭球 $\overline B(x,r)$，由有限性和测度的上连续性得到 $\mu(\overline B(x,r))\le mr^s$。

令 $\nu=\mu|_{A_m}$。若 $\overline B(y,r)$ 与 $A_m$ 相交且 $r<1/(2m)$，取其中一个 $x\in A_m$，则 $\overline B(y,r)\subseteq\overline B(x,2r)$，故 $\nu(\overline B(y,r))\le m(2r)^s$；若不交就是零。对更大的 $r$，用 $\nu(\overline B(y,r))\le\nu(\mathbb R^d)\le\nu(\mathbb R^d)(2m)^s r^s$。于是命题 6.2 可用于这个非零限制测度，给出 $\dim_HE\ge s$。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 若两边维数都正，任取 $0<a<\dim_HE$、$0<b<\dim_HF$。由定理 6.5 分别构造集中于 $E,F$ 的概率测度 $\mu,\nu$，对闭球的质量上界分别为 $C_1r^a,C_2r^b$。在 $\mathbb R^{d+k}$ 的欧氏距离下，半径 $r$ 的闭球包含在两个坐标空间上半径均为 $r$ 的闭球之积中。因此 $\mu\otimes\nu$ 对它的质量不超过 $C_1C_2r^{a+b}$。由命题 6.2，$\dim_H(E\times F)\ge a+b$。让两个指数分别从下方逼近，得到所求。

若例如 $\dim_H F=0$，取 $y\in F$，则 $E\times\{y\}\subseteq E\times F$，且前者与 $E$ 等距。等距嵌入不会改变 Hausdorff 维数：向前送直径不增，反向用坐标投影也不增，故上下两个维数界一致。因此积集至少有 $\dim_HE$；若 $E$ 的维数是零、$F$ 的维数正则交换因子即可，若二者都是零则所求下界也为零。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 由对称性和 Tonelli，把二维积分写在 $0\le y<x\le1$ 上的积分的两倍；对角线的二维 Lebesgue 测度为零。对 $0<t<1$，
$$
I_t(\mu)=2\int_0^1\int_0^x(x-y)^{-t}\,dy\,dx
=\frac{2}{1-t}\int_0^1x^{1-t}\,dx
=\frac{2}{(1-t)(2-t)}.
$$
若 $t\ge1$，内积分对任意 $x>0$ 都在 $y\uparrow x$ 时发散，故 $I_t(\mu)=+\infty$。发散来自任意接近对角线的一带点对，而不是只来自对角线本身。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** $I>0$，因为核在每个点对上都严格正，总乘积质量为 $M^2>0$（核可为无穷，但不能为零）。由 Markov 不等式，$A=\{x\in E:U_t^\mu(x)\le2I/M\}$ 的质量至少为 $M/2$。对 $x\in A$，有 $\mu(\overline B(x,r))\le(2I/M)r^t$。将 $\mu$ 限制为 $\nu=\mu|_A$；对任意球，若其与 $A$ 相交，取交中的点重新作中心并把半径加倍，得到 $\nu(\overline B(x,r))\le (2I/M)2^t r^t$，不交情形为零。由命题 6.2，
$$
\mathcal H_\infty^t(E)\ge\frac{\nu(E)}{(2I/M)2^t}
\ge \frac{M^2}{2^{t+2}I}.
$$
这里使用的是不限制覆盖尺度的内容界，而非先取测度极限再倒推的结论。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 由命题 2.6，$\mu$ 对长度不超过 $1$ 的闭区间满足 $s$ 次方质量估计。对半径 $r\le1/2$ 的球，将它看成长 $2r$ 的区间；对 $1/2<r\le1$，用总质量 $1$ 放大常数。因此可用引理 7.2 得 $I_t(\mu)<\infty$ 对 $0<t<s$ 成立。

反过来，两次独立抽样同落入某个第 $n+1$ 层柱集的概率为 $2^{n+1}(2^{-n-1})^2=2^{-n-1}$，且相应距离至多 $3^{-n-1}$。若 $3^{-n-1}\le r<3^{-n}$，则
$$
(\mu\otimes\mu)\{|x-y|\le r\}\ge2^{-n-1}\ge r^s/2.
$$
这些区间覆盖 $0<r<1$。由式（7.2），$I_t(\mu)\ge(t/2)\int_0^1r^{s-t-1}\,dr$，当 $t\ge s$ 时发散。特别地，在临界指数上有球增长界，却不一定有有限能量。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** 对任意 $w\ne0$，方向积分是 $|w|^{-t}\int_0^\pi|\cos\theta|^{-t}\,d\theta$。在 $\pi/2$ 附近，$\sin u\le u$ 对 $u\ge0$ 成立，故角度因子至少为 $|\theta-\pi/2|^{-t}$，当 $t\ge1$ 时积分无限。无原子性给出 $(\mu\otimes\mu)\{x=y\}=\int\mu(\{x\})\,d\mu(x)=0$，于是非对角线的乘积质量为 $M^2>0$。按引理 7.5 的推前公式并用 Tonelli，此正质量部分上的方向积分各为无穷，故整个平均无限。

对单位圆盘的归一化面积测度，任意闭球质量至多为其面积除以 $\pi$，即不超过 $r^2$。由引理 7.2 以 $s=2,t=1$ 得 $I_1(\mu)<\infty$。这份测度没有原子，所以刚证的一次投影能量方向平均仍然无限：原空间和投影方向的两个积分条件不能混用。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 因为 $C\subseteq[0,1]$，和集显然包含于 $[0,2]$。反过来，对 $z_0\in[0,2]$，三个区间
$$
[0,2/3],\quad[2/3,4/3],\quad[4/3,2]
$$
覆盖整个区间。选 $d_1\in\{0,2,4\}$ 使 $z_0$ 落在 $[d_1/3,(d_1+2)/3]$，则 $z_1=3z_0-d_1\in[0,2]$。反复进行，得到 $z_n\in[0,2]$ 和 $d_n\in\{0,2,4\}$，且
$$
z_0=\sum_{j=1}^n \frac{d_j}{3^j}+\frac{z_n}{3^n}.
$$
末项趋零。每个 $d_j$ 都可写成两个属于 $\{0,2\}$ 的数字之和；将这两列数字分别作三进展开，所得的 $x,y$ 依定义 2.1 都属于 $C$，并满足 $x+y=z_0$。因此 $C+C=[0,2]$。又 $P_{\pi/4}(x,y)=(x+y)/\sqrt2$，所以投影恰为 $[0,\sqrt2]$。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 导数两列为 $(1,2,1)^{\mathsf T}$、$(2,-1,1)^{\mathsf T}$，两列平方长度均为 $6$，内积为 $1$。因此
$$
DF^{\mathsf T}DF=\begin{pmatrix}6&1\\1&6\end{pmatrix},
\qquad J_2DF=\sqrt{35}.
$$
行列式非零说明这两列独立。参数矩形面积为 $6$，由（8.2）可得归一化的平面面积 $6\sqrt{35}$。直接相乘两列长度只给出 $6$；还须乘两列夹角的正弦。Gram 行列式将这个修正写成平方长度乘积减去内积平方。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 标量图函数 $u=x^2-y^2$ 有 $\nabla u=(2x,-2y)$，因此（8.5）给出图面积项 $\sqrt{1+4(x^2+y^2)}$。用平面极坐标，
$$
\mathscr H^2
=2\pi\int_0^R r\sqrt{1+4r^2}\,dr
=\frac{\pi}{6}\bigl((1+4R^2)^{3/2}-1\bigr).
$$
圆盘投影面积为 $\pi R^2$。除圆心外，图面积项严格大于 $1$，且圆盘有正面积，因此曲面面积严格大于投影面积。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 导数及其 Gram 矩阵为
$$
Du=\begin{pmatrix}1&1\\2&-1\end{pmatrix},
\qquad
Du^{\mathsf T}Du=\begin{pmatrix}5&-1\\-1&2\end{pmatrix}.
$$
图参数的 Gram 矩阵还需加单位阵，所得 $\begin{pmatrix}6&-1\\-1&3\end{pmatrix}$ 的行列式为 $17$，故单位正方形上的图面积为 $\sqrt{17}$。只取 $1+\operatorname{tr}(Du^{\mathsf T}Du)$ 会得到 $\sqrt 8$；漏掉的是 $\det(Du^{\mathsf T}Du)=9$，因为二阶矩阵满足 $\det(I+M)=1+\operatorname{tr}M+\det M$。标量图时 $Du^{\mathsf T}Du$ 秩至多一，正好没有这一项；这里有两个独立斜率方向，不能照搬。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 两个导数列为 $(-R\sin\theta,R\cos\theta,0)$ 和 $(0,0,1)$，正交且长度为 $R$ 和 $1$，所以 $J_2DF=R$。在全部参数域积分得 $4\pi RH$。而把 $\theta$ 限在 $(0,2\pi)$，得到一个单射参数片，像是整片圆柱侧面去掉 $(R,0,z)$ 这条接缝。由（8.3），这一片面积为 $2\pi RH$。接缝可用 $N$ 个长度不超过 $H/N$ 的小区间覆盖，按二维费用其和为 $O(N^{-1})$，故 $\mathscr H^2$ 测度为零，原图像面积仍为 $2\pi RH$。参数域中的大部分圆柱点被走过两遍，导数满秩并不能阻止这种重复。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 设 $A=DF(G(y))$、$B=DG(y)$。由链式法则与行列式乘法，
$$
\det((AB)^{\mathsf T}AB)
=\det(B^{\mathsf T}(A^{\mathsf T}A)B)
=(\det B)^2\det(A^{\mathsf T}A).
$$
两边开非负平方根，给出 $J_m D(F\circ G)(y)=J_m DF(G(y))|\det DG(y)|$。这样换坐标时，图的倍率与参数域的体积倍率正好相乘。

在开圆盘 $r=\sqrt{x^2+y^2}<R$ 上，上半球是 $u(x,y)=\sqrt{R^2-r^2}$ 的图。其梯度范数平方为 $r^2/(R^2-r^2)$，所以面积项为 $R/\sqrt{R^2-r^2}$。在平面极坐标中积分：
$$
2\pi R\int_0^R\frac{r}{\sqrt{R^2-r^2}}\,dr=2\pi R^2 .
$$
极坐标可在开圆盘中先移去半径接缝和原点，余下由 $(0,R)\times(0,2\pi)$ 单射参数化；原像里删去的半径和点是平面零测集，应用（8.3）也知它们的图像没有二维面积。闭上半球还多了赤道，它是有界区间的 Lipschitz 圆周像，分成 $N$ 小段的二维覆盖费用为 $O(N^{-1})$，故不改变面积。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** 水平线为 $y=t-2x$。它在正方形内的横坐标范围是
$$
\max(0,(t-1)/2)\le x\le \min(1,t/2),
$$
若下界超过上界就无交。沿该线每走 $dx$ 的弧长为 $\sqrt5\,dx$。因此截线长度是 $\sqrt5$ 乘以
$$
b(t)=
\begin{cases}
t/2,&0\le t\le1,\\
1/2,&1\le t\le2,\\
(3-t)/2,&2\le t\le3,\\
0,&\text{其他}.
\end{cases}
$$
梯度长度恒为 $\sqrt5$，同（9.6）相除，故推前密度就是 $b(t)$。三个区段上的质量依次是 $1/4,1/2,1/4$，总和 $1$ 与原正方形面积一致。水平长的积分为 $\sqrt5\int b(t)\,dt=\sqrt5$，与 $\int_E|\nabla f|\,d\mathcal L^2=\sqrt5$ 相同。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 若 $0<t<2$，水平曲线 $y=t/x$ 在给定矩形中的横坐标范围是 $[\max(1,t),2]$。沿这条曲线，
$$
d\mathscr H^1=\sqrt{1+t^2/x^4}\,dx,\qquad
|\nabla f|=\sqrt{x^2+(t/x)^2}=x\sqrt{1+t^2/x^4}.
$$
因此（9.6）给出的密度是 $\int_{\max(1,t)}^2 dx/x$，即
$$
\rho(t)=
\begin{cases}
\log2,&0<t<1,\\
\log(2/t),&1\le t<2,\\
0,&\text{其他}
\end{cases}
$$
（端点值不影响密度）。积分为
$\log 2+[t\log(2/t)+t]_{1}^{2}=1$，和原矩形面积吻合。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** 一维函数 $f(x,y)$ 在 $x=1$ 两侧函数值都趋于零，一阶 $x$ 导数从左的 $0$ 与右的 $2(x-1)$ 连续相接，对 $y$ 的导数恒为零，所以 $f$ 为 $C^1$。$x\le1$ 的部分面积为 $1$，全部压到高度零，给出点质量 $\delta_0$。对 $0<t<4$，水平线为 $x=1+\sqrt t$，其长度为 $1$，梯度长度为 $2\sqrt t$。故其余部分按（9.6）给密度 $\mathbf1_{(0,4)}(t)/(2\sqrt t)$，质量为 $2$，连同原子总质量为 $3$。

临界部分 $C_f\cap\Sigma_0$ 含任意多条两两不交、各长为 $1$ 的竖直线段，因此由 $\mathscr H^1$ 的可加性其测度为无穷。但在（9.5）中，高度上的测度是 $dt$ 而不是推前质量，零点处无穷的内积分对积分贡献仍为零。在其他高度，只有 $0<t<4$ 的水平线长为 $1$，故水平端积分为 $4$。体积端直接算 $\int_1^3 2(x-1)\,dx=4$，吻合。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** 在单位球内除去原点，$\nabla f=2x$；对 $0<t<1$，水平集是 $\sqrt t\,S^{d-1}$，其面积为 $t^{(d-1)/2}\mathscr H^{d-1}(S^{d-1})$，来自伸缩的 $(d-1)$ 次幂。因此单位球 Lebesgue 测度的推前密度是
$$
\frac{\mathscr H^{d-1}(S^{d-1})}{2}t^{d/2-1}\mathbf1_{(0,1)}(t).
$$
原点的 $d$ 维测度为零。积分该密度，得到 $\omega_d=\mathscr H^{d-1}(S^{d-1})/d$，即所求的球面面积。对半径 $R$ 的球，未归一的密度公式不变，只是范围改为 $(0,R^2)$。均匀概率还需除以球的体积 $\omega_d R^d$，故密度为
$$
\frac d{2R^d}t^{d/2-1}\mathbf1_{(0,R^2)}(t).
$$
积分为 $1$，在零点无原子。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** 写 $A_D=\mathcal L^{d-1}(D)$。对 $t>0$，负分支 $s=-\sqrt t$ 在 $0<t<a^2$ 出现，正分支 $s=\sqrt t$ 在 $0<t<b^2$ 出现。每张图的 $\mathscr H^{d-1}$ 面积是 $A_D$，而两处的梯度长度均为 $2\sqrt t$。因此密度为
$$
\frac{A_D}{2\sqrt t}\left[
(1-\lambda\sqrt t)\mathbf1_{(0,a^2)}(t)
+(1+\lambda\sqrt t)\mathbf1_{(0,b^2)}(t)\right]\quad (t>0),
$$
其他地方为零，且 $t=0$ 没有点质量（$s=0$ 的 $d$ 维体积为零）。也就是说，$0<t<a^2$ 时密度是 $A_D/\sqrt t$，两张图的 $\lambda$ 项恰好抵消；$a^2<t<b^2$ 时只剩 $A_D(1+\lambda\sqrt t)/(2\sqrt t)$。总质量可逐分支计算：
$$
A_D\left(a-\frac{\lambda a^2}{2}+b+\frac{\lambda b^2}{2}\right)
=A_D\int_{-a}^b (1+\lambda s)\,ds,
$$
与原测度的质量正好相同。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 负参数段已经把水平线段 $[0,1]\times\{0\}$ 走了一遍，其余参数只多走其中的一段，故像长为 $1$。在水平坐标 $s\in[1/4,3/4]$ 时，$-s$ 与 $s$ 都在 $A$，故重数 $2$；在其余的 $s\in[0,1]$ 上，只有 $-s$（$s=0$ 时即同一个参数 $0$），重数 $1$。像外重数为零。因此右边为 $1+1/2=3/2$。参数中除可能不可微的单点 $0$ 外，速度皆为 $1$，故左边为 $|A|=1+1/2=3/2$。两边都计入了被走两次的半单位长度。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 参数端一项为
$$
\int_{-1}^1 t^2\cdot3t^2\,dt=\frac65.
$$
每个 $y\in[-1,1]$ 有唯一原像 $t=\sqrt[3]{y}$，故像端的权密度是 $|y|^{2/3}$，积分为 $2\int_0^1 y^{2/3}\,dy=6/5$。速度为零的参数 $t=0$ 只产生像点 $0$，它已经是一个零长集合，在任何一端都没有额外的正贡献。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 对开上半圆中的角 $\theta\in(0,\pi)$，两个原像 $\theta,\theta+2\pi$ 分别带权 $2,1$，所以像密度为 $3$。在开下半圆 $\theta\in(\pi,2\pi)$，只有第一圈的参数，像密度为 $2$。端点只有有限个，赋值不影响积分；故像端得到 $3\pi+2\pi=5\pi$。参数端速度恒为 $1$，第一圈加权贡献 $2\cdot2\pi$，后半圈贡献 $1\cdot\pi$，相加同样为 $5\pi$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 令 $\Gamma=\gamma(I)$。在 $\Gamma$ 上计数 $N\ge1$，在其外为零。由定理 10.2 和推论的参数长度等式，
$$
\ell(\gamma)-\mathcal H^1(\Gamma)=\int_\Gamma(N-1)\,d\mathcal H^1.
$$
两项有限，因为 $\gamma$ 有有限 Lipschitz 常数、参数区间有界。因此等号恰在右侧的非负函数几乎处处为零时成立。例子是 $\gamma(t)=(\cos t,\sin t)$、$0\le t\le2\pi$：出发与结束参数是两个不同参数，映到同一点；除此之外恰经过每点一次。唯一重复的点的长度为零，所以有等号。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 三分 Cantor 集在第 $n$ 步的覆盖总区间长为 $(2/3)^n$，故它 Lebesgue 零测。在补集每一个开隙中，函数在每点的邻域都恒定，导数因而为零，所以 $C'=0$ 几乎处处。由连续性及两端取值，像是 $[0,1]$，其一维 Hausdorff 测度为 $1$。它并非 Lipschitz：否则绝对连续函数的微积分基本定理会给 $1=C(1)-C(0)=\int_0^1 C'(t)\,dt=0$。定理 10.2 要求曲线 Lipschitz，不能只用「导数几乎处处存在」替换。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 用横坐标 $s=t^2$ 表示两条分支，得到 $(s,s^{3/2})$ 和 $(s,-s^{3/2})$，$0\le s\le1$。两者只在原点相交。在零点半径 $r$ 的球中，每条支的参数范围为 $0\le s<s_r$，其中 $s_r\sqrt{1+s_r}=r$，所以 $s_r/r\to1$。由单射参数的面积公式，
$$
\frac{\mathcal H^1(E\cap B(0,r))}{2r}
=\frac1r\int_0^{s_r}\sqrt{1+\tfrac94 s}\,ds\longrightarrow1.
$$
两支的纵横比的绝对值都是 $\sqrt s$，在小球内一致趋零，故近似切线为横轴。对连续紧支撑的 $\varphi$，两支带权公式作 $s=ru$ 代换，得到
$$
\frac1r\int_E \varphi(y/r)\,d\mathcal H^1(y)
=\sum_{\sigma=\pm1}\int_0^{1/r}
\varphi(u,\sigma\sqrt r\,u^{3/2})\sqrt{1+\tfrac94ru}\,du .
$$
若测试函数支撑含在半径 $A_0$ 的球内，被积项只需看 $0\le u\le A_0$。有界收敛给极限 $2\int_0^\infty\varphi(u,0)\,du$。所以实际放大是**右半射线的双重长度**，不是两侧均匀长度。密度一只比较圆球内的总长度，两片挤在同一侧也可给这个总量；定理 11.3 不要求这个特殊点给典型的放大极限。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 对 $0<r<1$，两条线段与原点球分别相交于长 $2r$ 的区间，只共有零测点 $0$，故总长度 $4r$、密度 $2$。任意直线至少与两轴中的一条夹角不小于 $\pi/4$（取两条无向直线间的锐角或直角）。若锥宽取 $\alpha<1/\sqrt2$，这条轴上除原点外全在锥外，球中至少有长 $2r$ 在锥外，不能满足 (11.1)。四个最外端点的足够小邻域里只有原线段一侧，球中长度为 $r$，密度都是 $1/2$。在不同类型的有限异常点上，密度可大于或小于一。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 每条水平线段是一个 Lipschitz 区间像，可数并因而可数一维整流。取底边点 $(s,0)$、$-1<s<1$，选足够小的 $r$ 使 $[s-r/2,s+r/2]\subset[-1,1]$。对于充分大的每个 $j$，有 $1/j<r/2$，故球 $B((s,0),r)$ 包含第 $j$ 条线上对应的长 $r$ 的小段。不同 $j$ 的线段两两不交，故由可列可加性，球中总长度无穷。这说明 $E$ 虽整流，却没有局部有限长度；定理 11.3 的局部有限性未满足。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 参数 $\gamma(t)=(t,t^2)$ 在 $[0,1]$ 上 Lipschitz，而其逆是取第一坐标，因此限制在 $A$ 上仍双 Lipschitz，且 $\gamma'(t)=(1,2t)$ 在所有参数点非零。由块上的长度公式，
$$
\mathcal H^1(E)=\int_A\sqrt{1+4t^2}\,dt.
$$
对 $\mathcal H^1$ 几乎处处的 $x=\gamma(t)$，近似切线为 $x+\mathbb R(1,2t)$。虽然 $A$ 连一个开区间都不含，但每个 Lebesgue 密度点 $t\in A$ 的小区间里，$A$ 仍占趋近 $1$ 的比例。这样的点在 $A$ 中几乎处处；$\sqrt{1+4t^2}$ 连续，故 $\mathbf1_A|\gamma'|$ 在这些参数点有正确的 Lebesgue 点读数。引理 11.1 遂给像点的长度密度一，无需包含任何完整的曲线小段。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** $B=E\cap F$ 仍是 Borel、可数一维整流且局部有限（继承 $E$ 的像覆盖和长度上界）。由定理 11.3，$B$ 的几乎每个点处密度为一并有唯一近似切线。$E,F$ 的各自异常集都是 $\mathcal H^1$ 零测，其在 $B$ 的交也零测，所以可同时要求两个集合各自的切线存在。若 $E$ 的候选直线为 $x+L_E$，由于 $B\subset E$，$B$ 落在其任何锥外的长度不超过 $E$ 的对应长度，仍为 $o(r)$。又因 $B$ 的密度为一，$x+L_E$ 就是 $B$ 的一条近似切线。对 $F$ 同理。$B$ 内近似切线唯一，故二者相同。异常点只组成零测集，所以不同方向的共同点不贡献共同长度。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 令 $t_1=f_1,t_2=f_2$。逆变换是 $(x,y,z)=(t_1-2z,(t_2+z)/2,z)$，其体积倍率为 $1/2$，而 $(t_1,t_2,z)$ 的范围是单位开盒，故 $|E|=1/2$。$J_2 f=\sqrt{21}$，体积侧给 $\sqrt{21}/2$。对每个 $t\in(0,1)^2$，纤维截到 $0<z<1$，线段参数速度为 $\sqrt{(-2)^2+(1/2)^2+1}=\sqrt{21}/2$；其他 $t$ 的交集为空。在面积为一的输出方形上积这条线段的长度，同样给 $\sqrt{21}/2$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 写 $r=\sqrt{x^2+y^2}$。两个梯度为 $(2x,2y,0)$、$(0,0,1)$，正交且长度分别为 $2r,1$，故 $J_2f=2r$。临界集为轴线 $r=0$。对输出 $(t,s)\in(0,1)\times(0,H)$，纤维为平面 $z=s$ 内半径 $\sqrt t$ 的圆，长度 $2\pi\sqrt t$。轴线的像 $t=0$ 只给一个点的纤维，不改变积分。于是纤维侧为 $H\int_0^1 2\pi\sqrt t\,dt=4\pi H/3$。体积侧用圆柱坐标是 $2\pi H\int_0^1 2r^2\,dr=4\pi H/3$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** $Df$ 的两个行分别是 $(1,0,0)$ 与 $(0,\psi'(y),0)$；$\psi'(y)>0$ 当 $y>0$，而在 $y\le0$ 为零。因此临界点是 $y\le0$，临界值是 $\{(a,0):-1<a<1\}$，在 $\mathbb R^2$ 中零测。对其中任意 $(a,0)$，纤维包含 $\{a\}\times(-1,0)\times(-1,1)$，其中有任意多条不同 $y$ 值上的不交长度为 $2$ 的竖线段。由可列可加性，它的 $\mathscr H^1$ 测度为无穷。在输出的零测集上取无穷不影响非负 Lebesgue 积分；体积侧临界部分的 $J_2 f=0$，两侧一致。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 写 $B=D\Phi(f(x))$。链式法则给 $D(\Phi\circ f)=B\,Df$，所以 Gram 矩阵变为 $B(Df\,Df^{\mathsf T})B^{\mathsf T}$，有
$$
J_k(\Phi\circ f)(x)=|\det D\Phi(f(x))|\,J_k f(x).
$$
若 $\tilde t=\Phi(t)$，由于 $\Phi$ 单射，复合映射在 $\tilde t$ 上的纤维等于 $f^{-1}(t)$，纤维里的 Hausdorff 测度没变，而 $d\mathcal L^k(\tilde t)=|\det D\Phi(t)|\,d\mathcal L^k(t)$。因此复合的余面积公式经此换元，正好成为对 $f$ 使用权函数 $x\mapsto g(x)|\det D\Phi(f(x))|$ 的公式。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 导数是复乘法 $2z$，其绝对实行列式为 $4|z|^2$。若 $0<|t|<1$，平方方程有两个不同的根且都在单位开盘；$t=0$ 只有一个根；$|t|\ge1$ 没有开盘内原像。输出积分为 $2\pi$，因为一点的不同计数不影响积分。输入侧用极坐标计算
$$
\int_{|z|<1}4|z|^2\,d\mathcal L^2(z)
=2\pi\int_0^1 4r^3\,dr=2\pi.
$$

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 对水平线段，投影区间的长度是 $2|\cos\theta|$；只要不坍缩成一点，每个内部 $t$ 的截线恰交一个点，故计数积分等于这个长度。竖线段同理给 $2|\sin\theta|$。公共原点只影响 $t=0$ 的去重；若一整条线段落入某截线，也只影响这个 $t$，不贡献积分。因此
$$
\int_{\mathbb R}N_E(\theta,t)\,dt=2|\cos\theta|+2|\sin\theta|,
\qquad
\mathscr H^1(E)=\tfrac12(4+4)=4.
$$

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 椭圆边界写作 $(a\cos s,b\sin s)$，投影为 $a\cos\theta\cos s+b\sin\theta\sin s$。这是振幅 $\sqrt{a^2\cos^2\theta+b^2\sin^2\theta}$ 的单个正弦波，最大、最小为振幅的正负，故宽度为两倍振幅。推论 13.3 给
$$
P=2\int_0^\pi\sqrt{a^2\cos^2\theta+b^2\sin^2\theta}\,d\theta.
$$
常规速度积分为 $\int_0^{2\pi}\sqrt{a^2\sin^2 s+b^2\cos^2 s}\,ds$。被积函数以 $\pi$ 为周期，平移 $s$ 一个 $\pi/2$ 交换两个平方三角函数，正化成以上表达式。圆的情形 $a=b$ 则立即得到 $2\pi a$。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 图形是单位水平线段。若 $\cos\theta\ne0$，其内部每个投影值对应一个图形点，故按图形计的内积分为 $|\cos\theta|$；同一个图形内点除折返点外有两个参数原像，故按参数计为 $2|\cos\theta|$。各自再对 $\theta$ 积分并乘 $1/2$，得到 $1$ 和 $2$，正是图形长度及往返路径长度。若 $\theta=\pi/2$，整段都投到 $t=0$，这条截线可见无穷多个参数点；但对固定该方向，只有一个 $t$ 受影响，内积分仍为零。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 若 $g=\mathbf 1_B$，其中 $B\subset E$ 是 Borel 集，则 $B$ 仍局部有限且可数一维整流，交点加权就是 $N_B$，所以结论是定理 13.2。非负简单函数用有限可加性得到；一般 $g$ 取递增简单函数 $g_j\uparrow g$。对每条线，逐点权之和也递增到 $g$ 的权和：先在任意有限交点子集上取极限，再取所有这类有限子集的上确界，就得到所声称的极限。由这种表示可知加权计数可测；两侧用单调收敛得结论。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 圆有旋转对称性，结果不依赖角度。当 $|t|<r$，截线各交两个圆两点，共四点；当 $r<|t|<R$，只交外圆两点；$|t|>R$ 时为空。$|t|=r$ 给三点，$|t|=R$ 给一个点，四个例外截线对内积分无贡献。因此内积分为 $4(2r)+2(2R-2r)=4(R+r)$。再对角度积分并乘 $1/2$ 得 $2\pi(R+r)$。若只量投影集，永远看到外圆给的区间 $[-R,R]$，而看不到重叠范围内是四个点而不是两个点，因此会漏掉内圆贡献 $2\pi r$。

</div>
