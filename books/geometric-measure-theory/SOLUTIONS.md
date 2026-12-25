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

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**1.** 对允许的标量测试函数 $\phi$，积分为 $\int_a^b\phi'(x)\,dx=\phi(b)-\phi(a)\le2$。取两个支撑不交的光滑小鼓包，在 $b$ 处为 $1$、在 $a$ 处为 $-1$，相加后绝对值仍不超过一，且达到差值二。给区间加入端点不改变指示函数的几乎处处值，所以周长仍为二。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**2.** 测试积分是
$$
2(\phi(1)-\phi(0))+\phi(3)-\phi(1)
=-2\phi(0)+\phi(1)+\phi(3).
$$
绝对值至多四，并可用三个支撑不交的鼓包取 $\phi(0)=-1,\phi(1)=\phi(3)=1$ 达到。故变差为四；分别相加则为 $2\cdot2+1\cdot2=6$。共享端点 $1$ 不是两次独立跳跃：左右从二变为一，只跳了一个单位。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**3.** 原方形内删去的有理点集与保留集都处处稠密，所以 $E$ 的内部为空，而闭包是闭单位方形，拓扑边界就是整个闭方形。按几乎处处等价类，它与开方形相同，因此周长为四。这个拓扑边界不是 $C^2$ 超曲面，甚至含有开方形，故不满足命题 14.2 的假设；不能把其 $\mathcal H^1$ 当成周长。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**4.** 在 $\Omega$ 中紧支撑的测试场在 $x=0$ 附近为零，左边不能贡献。右边长一，上下两边各长二，所以 $P(E;\Omega)\le5$。在这三边各取略去端点的闭子段，子段都位于 $\Omega$ 内；在互不相交的小管中取模长不超过一、在各子段等于外法向的光滑场，相加即可逼近五。全空间下左边也可用相同构造，故 $P(E)=6$。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**5.** 两区间的重叠长度是 $\max(L-|h|,0)$，所以对称差长度、也就是平移差的 $L^1$ 范数，是 $2\min(|h|,L)$。特别地，$|h|\le L$ 时定理 14.3 的界恰取等。磨光后
$$
u_\epsilon'(x)=\rho_\epsilon(x)-\rho_\epsilon(x-L).
$$
两项支撑半径至多 $\epsilon$，当 $2\epsilon<L$ 时不相交；每项积分均为一且非负，所以绝对值的积分为二。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**1.** $0<t<1$ 时超水平集是半径 $1-t$ 的开圆盘，周长 $2\pi(1-t)$；$t\ge1$ 时为空。积分得 $\operatorname{Var}(u)=\int_0^12\pi(1-t)\,dt=\pi$。在单位圆盘去掉圆心后，梯度模长为一，盘外为零；圆心和圆周都为零测集，所以这个梯度模长的积分也是 $\pi$。计算变差本身用的是定理 15.1，不需要把 $u$ 假装成 $C^2$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**2.** 在小盘内取值三，小盘外到大盘之间取值一，盘外为零。$0<t<1$ 时为 $B_R$，$1\le t<3$ 时为 $B_r$，$t\ge3$ 时为空。故变差 $2\pi R+4\pi r$。小盘边界只承受从三到一的两级跳跃，而不是从三直接降到零。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**3.** 阈值在 $(0,1)$ 时得到三个格组成的 L 形，周长 $4\cdot3-2\cdot2=8$；在 $(1,2)$ 时是共边的两个格，周长 $6$；在 $(2,3)$ 时是单格，周长 $4$。因此周长积分为 $18$。直接分边时，内部四条边贡献 $|3-1|+|2-0|+|3-2|+|1-0|=6$，外边贡献 $2(3+1+2+0)=12$，同得 $18$。两种算法一致是因为相邻值 $a,b$ 只有在阈值落在二者之间才使该边成为一侧取入、一侧未取入的边界，阈值区间长度恰为 $|a-b|$；单独的格点不计边长。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**4.** 对任意该区间内的阈值，对称差不超过 $0.02/(1/4)=0.08$；区间长 $1/2$，可在其中选一个阈值使周长不超过 $2\operatorname{Var}(u)$。仅有 $L^1$ 误差小不给周长界。例如在实线上取目标 $E=\varnothing$，令 $u$ 是 $N$ 条互相分离、总长 $0.02$ 的区间的指示函数。任意这些阈值都得到同一批区间，周长是 $2N$，能任意大。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**5.** 四个端点的半径 $\epsilon$ 邻域两两不交，邻域外磨光值仍与原指示函数相同。每个端点邻域只看到一个阶跃：从零到一时是磨光核的单调累积分布，从一到零时是其补。函数即使在阈值处有平台，严格超水平集也只在平台一端产生一次跳变；在另一端未发生从入集到出集的变化。因而新集合仍由两段区间组成，周长为四，且每个新端点距原端点至多 $\epsilon$，所以对称差长度至多 $4\epsilon$。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 只有 $[0,\ell)$ 与非零部分正测度相交。积分为 $\ell/4$，除以格长后 $A_\ell u$ 在该格上恒为 $1/4$，其余处为零。因此
$$
\|u-A_\ell u\|_1
=\tfrac34\cdot\tfrac{\ell}{4}
+\tfrac14\cdot\tfrac{3\ell}{4}=\tfrac{3\ell}{8}.
$$
两个端点各产生大小为一的跳跃，故 $\operatorname{Var}(u)=2$，(16.1) 给出的上界是 $4\ell$。虽然这里常数不紧，误差确实正比于 $\ell$；当指示函数也随 $\ell$ 选取时，不能指望对整个变差有界函数族得到统一的 $o(\ell)$ 估计。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 两段区间的长度各为一，且四个端点总是互相分离。因此 $|E_j|=2$，四个单位跳跃给 $P(E_j)=4$。任意固定紧集最终碰不到 $(3j,3j+1)$，在该紧集上只剩 $(0,1)$ 的指示函数，故局部收敛到它，但极限体积是一。确切地说，对 $j\ne k$，移动的两段区间不交，共有的一段抵消，故
$$
\|\mathbf1_{E_j}-\mathbf1_{E_k}\|_1=|(3j,3j+1)|+|(3k,3k+1)|=2.
$$
于是全局不但不收敛，也不存在 Cauchy 子列。只知道每个固定区域的积分收敛，不能控制各个区域外的质量。如果用这种方式处理定体积极小序列，极限会因少了体积而失去可行性。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 第 $j$ 层恰有 $2^{j-1}$ 段分离的取一小区间，各有一上跳、一下跳，故 $\operatorname{Var}(u_j)=2^j$。若 $k>j$，每个第 $j$ 层小区间由 $2^{k-j}$ 个第 $k$ 层小区间组成；这是偶数，细层正好一半为零，一半为一。粗层在整个小区间上恒为零或一，所以不论粗层取什么值，粗细两层都恰在该区间一半长度上不同。对 $[0,1)$ 求和即得 $L^1$ 距离 $1/2$。范数恒为 $1/2$，支撑固定于 $[0,1]$，尾部一致小；缺少的是变差的共同上界。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 记第 $j$ 个分支为 $I_j$。在 $\Omega$ 上测试时，任意 $\phi\in C_c^1(\Omega)$ 限制在 $I_j$，靠近其两端均为零，故 $\int_\Omega u_j\phi'=|I_j|^{-1}\int_{I_j}\phi'=0$，由定义 $\operatorname{Var}_\Omega(u_j)=0$。每个紧子集 $C\subset\Omega$ 都在距 $0$ 正距离处；而 $I_j$ 向 $0\notin\Omega$ 聚集，所以 $u_j$ 最终在 $C$ 上恒为零。这是局部 $L^1$ 收敛到零，正合推论 16.4。但范数等于一，且任意两项支撑不交，距离等于二，因此没有全局收敛子列。若把每项向全实线延拓为零，分支两端会产生两个大小为 $|I_j|^{-1}$ 的跳跃，得到的全空间变差不再有共同上界。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 候选 $(0,m)$ 在 $K$ 中，体积为 $m$，周长为二。反过来，对任一体积 $m$ 的有限周长候选 $E$ 磨光 $u_\epsilon=\rho_\epsilon*\mathbf1_E$。它紧支撑、介于零和一之间，且在 $L^1$ 中趋于 $\mathbf1_E$。若沿某列磨光尺度有 $\max u_\epsilon\le1-\delta$，则在 $E$ 上的 $L^1$ 误差至少为 $\delta m$，矛盾。因此 $\max u_\epsilon\to1$。在一个最大点两侧各选一个支撑外的点，由微积分基本定理，从零升到最大值再回零的总变差至少是两倍最大值。故
$$
P(E)\ge\int_{\mathbb R}|u_\epsilon'|\,dx\ge2\max u_\epsilon\longrightarrow2.
$$
无限周长者也不可能改进这个值，所以最小值为二。$m=L$ 时同样允许取整个 $K$；这是全空间周长，仍计两个容器端点。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 两种情形下 $E,F$ 均各有一上跳、一下跳，即 $P(E)+P(F)=4$，交集均为空。相邻时，去掉一个单点不改变 $L^1$ 指示函数，故 $E\cup F$ 等同于 $(0,2)$。在 $1$ 的两侧均为一，分开计算时在此产生的一降一升相互抵消；只剩 $0,2$ 的两个跳跃，并的周长是二，(17.2) 严格。相离时，两个成分之间留了正长度的零区间，$0,1,2,3$ 仍各是一个单位跳跃，所以并的周长为四，(17.2) 取等。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 记两个容器为 $K_1,K_2$，令 $E_i=E\cap K_i$。任意测试场积分可拆成两份，故 $P(E)\le P(E_1)+P(E_2)$。反向取分别等于一于 $\overline{K_i}$ 邻域的 $C_c^1$ 截断 $\zeta_i$，要求 $0\le\zeta_i\le1$ 且支撑互不相交，这是由两个闭区间之间的正距离保证的。任给两份测试场 $\phi_i$（模长至多一），$\zeta_1\phi_1+\zeta_2\phi_2$ 仍是全空间允许的测试场。它在 $E_i$ 上的导数与 $\phi_i'$ 相同，故其在 $E$ 上的积分等于两份测试积分之和。各自取上确界，得到反向不等式；若某个分量周长无穷，这也证明整体周长无穷。体积同样相加，两侧可以独立最小化。

短区间长一，阈值是二；长区间长二，阈值是一。按例 17.5，$\lambda<1$ 时仅空集；$\lambda=1$ 时空集或只取 $K_2$；$1<\lambda<2$ 时只取 $K_2$；$\lambda=2$ 时必取 $K_2$，$K_1$ 可取可不取；$\lambda>2$ 时须取整个 $K$。这些都是模零测意义下的完整列表。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 用 $E\cup F$ 作为 $f$ 问题的候选、$E\cap F$ 作为 $g$ 问题的候选。二者可行，所以近似极小性给
$$
\mathcal E_f(E\cup F)+\mathcal E_g(E\cap F)
\ge \mathcal E_f(E)+\mathcal E_g(F)-\eta_f-\eta_g.
$$
另一方面，次模性让同一左端不超过 $\mathcal E_f(E)+\mathcal E_g(F)-\int_{F\setminus E}(g-f)$。把两个不等式合在一起，利用成本差至少为 $\delta$，得到
$$
|F\setminus E|\le\frac{\eta_f+\eta_g}{\delta}.
$$
这个定量结论衡量的是高成本集合跑到低成本集合外的部分，不是整个对称差。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 两个基准候选的能量是 $\mathcal E_t(K)=2+3t$ 和 $\mathcal E_t(A)=4+2t$。为排除别的候选，只考虑有限周长的 $E$，若 $G=(1,2)\setminus E$ 有正测度，磨光 $u_\epsilon=\rho_\epsilon*\mathbf1_E$。当 $\epsilon<1/2$，在 $1/2$ 与 $5/2$ 处值均是一，在 $-1$ 与 $4$ 处值均为零。因为 $u_\epsilon\to\mathbf1_E$ 在 $L^1$ 中，$\int_G u_\epsilon\to0$；可在 $G$ 内取 $p_\epsilon$，使 $u_\epsilon(p_\epsilon)\le 2|G|^{-1}\int_G u_\epsilon\to0$（平均为零时取一个零值点）。按实线顺序经过这五点，光滑函数的总变差至少为 $4-2u_\epsilon(p_\epsilon)$，而磨光不增变差，所以 $P(E)\ge4$。

因此没填满的候选能量至少 $4+2t$；当 $t>0$，要等于这个下界，体积必为二，因覆盖 $A$，只能是 $A$。填满的候选等于 $K$（模零测），成本 $2+3t$。比较两值可知：$0\le t<2$ 时仅 $K$，$t=2$ 时 $A,K$ 恰好并列，$t>2$ 时仅 $A$。$t=0$ 时未填满者的体积不必等于二，但其周长仍严格高于 $K$，不造成新解。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 取 $E=(0,1)$、$F=(2,3)$。两者体积一、周长二，由练习 16.5 均为极小集合。然而并的体积是二，交的体积是零，两个交换候选都不满足体积一。命题 17.3 需要在可行族内作比较，不能仅凭 (17.2) 把结论移过来。包含全部极小集合的候选必须至少包含这两个区间的并，其体积至少二；被全部极小集合包含的候选必须包含于两者的交，其体积是零。因此这两个意义上的最大、最小极小者都不存在。若只说某个极小者不能被另一个真包含，那是较弱的性质：同体积集合相包含时，在模零测意义下本来就相等。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** 令 $\gamma(t)=a+t(b-a)$。对任意光滑紧支集零形式 $\eta$，
$$
(\partial T)(\eta)=\int_0^1 d\eta_{\gamma(t)}(\dot\gamma(t))\,dt
=\eta(b)-\eta(a),
$$
所以 $\partial T=[b]-[a]$。单位余质量的一形式在 $\dot\gamma$ 上的绝对值至多 $|b-a|$，故 $\mathbf M(T)\le|b-a|$。令 $\xi$ 是沿 $(b-a)/|b-a|$ 的常单位余向量，并乘一个介于零和一、在线段附近为一的紧支集截断。该测试形式的读数为 $|b-a|$，实现上界。反向参数化将 $T$ 换成 $-T$，边界变号，质量因取绝对值不变。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** $DF_\lambda=\lambda\,\mathrm{id}$，质量推前估计先给 $\mathbf M(F_{\lambda\#}T)\le\lambda^k\mathbf M(T)$。在 $F_{\lambda\#}T$ 上再用逆映射 $F_{1/\lambda}$，得 $\mathbf M(T)\le\lambda^{-k}\mathbf M(F_{\lambda\#}T)$，拼起来就是等号。当 $\lambda=0$，拉回所有正次数形式都为零，所以 $k\ge1$ 时推前为零。若 $k=0$，拉回测试函数变成常值 $\eta(0)$，故 $F_{0\#}T=T(1)[0]$；质量只在这一点集中，系数是原流的总读数。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 令圆周参数为 $\theta$ 增大，锥扫掠写成 $H(t,\theta)=(tR\cos\theta,tR\sin\theta)$。按 $(t,\theta)$ 的次序，Jacobian 为 $tR^2\ge0$。因此对 $\omega=f(x,y)\,dx\wedge dy$，
$$
C_0(T)(\omega)=\int_0^1\int_0^{2\pi}
f(tR\cos\theta,tR\sin\theta)tR^2\,d\theta\,dt
=\int_{B(0,R)}\omega.
$$
在 $t=0$ 的退化对积分没有贡献。余质量不超过一时，被积系数绝对值至多一，给质量上界 $\pi R^2$；测试 $dx\wedge dy$ 乘在圆盘邻域等于一的紧支集截断，给同样的下界。原圆周质量是 $2\pi R$（可沿圆截取单位切向余形式，使其测试值等于弧长），所以 $\frac R2\mathbf M(T)=\pi R^2$。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 对每个 $p_j$，扫描把它沿直线从 $p$ 运到 $p_j$；故 $C_p(T)=\sum_jc_j[p,p_j]$，其中端点重合时该段流为零。由线段边界计算，
$$
\partial C_p(T)=\sum_jc_j([p_j]-[p])=T-\left(\sum_jc_j\right)[p].
$$
若系数和为零，此锥就是紧支集填充。反过来若 $\partial S=T$ 且 $S$ 紧支，取一个在 $\operatorname{supp}S$ 邻域等于一的紧支集函数 $\chi$，则 $T(1)=T(\chi)=S(d\chi)=0$，因为 $d\chi$ 在支集附近为零。因此点质量总和为零是充要条件。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 用 $x(s)=a+s(b-a)$ 参数化线段，扫描映射是 $p+t(a-p)+ts(b-a)$。按时间 $t$ 在前的取向，面积向量为 $t(a-p)\wedge(b-a)=t(a-p)\wedge(b-p)$，所以锥是有向三角形 $[p,a,b]$。其质量是 $\frac12|(a-p)\wedge(b-p)|$：测试余质量给面积上界，而与这个平面正向一致的常单位二形式乘紧支截断给等号。边界为
$$
[a,b]-[p,b]+[p,a].
$$
的确，$H_{0\#}T=0$，而 $P_H(\partial T)=P_H([b]-[a])=[p,b]-[p,a]$，由（18.1）须将这一项从 $[a,b]$ 中减掉。它记录了两个端点也跟着走动，正是三角形另外两条边的来源。

</div>

<div data-mb-solution="ch18-ex06-answer" data-mb-for="ch18-ex06">

**解。** 记 $a_j=2^{-j}$、$b_j=a_j+2^{-j-2}$。各区间互不相交，均取正向，故 $T$ 是对应并集上的整数重数一的整流流，且
$$
\mathbf M(T)=\sum_{j\ge1}(b_j-a_j)=\sum_{j\ge1}2^{-j-2}=\tfrac14.
$$
对光滑测试函数 $\eta$，$\partial T(\eta)=\sum_j(\eta(b_j)-\eta(a_j))$。这级数绝对收敛，因为每项绝对值至多 $\|\eta'\|_\infty(b_j-a_j)$。固定 $N$，为前 $N$ 对端点分别取互不相交的小邻域，并避开其余端点。用这些小邻域中的光滑鼓包构造 $\eta_N$，使 $\eta_N(b_j)=1$、$\eta_N(a_j)=-1$ 对 $j\le N$ 成立，且 $|\eta_N|\le1$。其余端点上的测试值为零，所以 $\partial T(\eta_N)=2N$。由质量的上确界定义，$\mathbf M(\partial T)=+\infty$。这个 $T$ 的重数为整数，但 $T$ 不是整数流。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** 用 $R=[x],S=0$ 得上界 $1$。取一个在 $x$ 附近等于一、介于零与一的光滑紧支集函数，再把它的过渡区域按大尺度放宽，就可令梯度上确界不超过一。代入（19.2）得下界 $1$。齐次性与（19.3）给
$$
\mathcal F(c([x]-[y]))=|c|\min(|x-y|,2).
$$
另一方面，对于 $x\ne y$，取两个不同小邻域的测试函数分别给 $x,y$ 值 $1,-1$，且整体绝对值不超过一；这样质量为 $2|c|$，同样由两个点质量的和给上界。故固定 $c\ne0$ 而不同的 $y$ 趋近 $x$ 时，平坦范数趋零，质量仍保持 $2|c|$。允许把相近的两个点之间用一条短线段填掉，是二者的根本不同。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 任意分解 $T=R+\partial S$ 都有 $\partial T=\partial R$。所以对低一次数的流 $\partial T$，可以选残项为零、填充物为 $R$，得到 $\mathcal F(\partial T)\le\mathbf M(R)\le\mathbf M(R)+\mathbf M(S)$。取所有分解的下确界即得结论，零维边界为零则直接成立。若次数为环境维数 $d$，环境中没有非零的 $(d+1)$-流，故（19.1）中 $S$ 只能为零、$R$ 只能为 $T$，因此两个范数相等。这个等式取决于环境，不只取决于原流住在哪条曲线上。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** 将任一分解推前，得到 $F_\#T=F_\#R+\partial(F_\#S)$。两个推前的质量由第十八章分别估计为 $L^k\mathbf M(R)$ 与 $L^{k+1}\mathbf M(S)$，所以成本至多为右侧两权的最大值乘原来的分解成本。取下确界得式。
填充物可以跑到 $T$ 的支集之外。具体地，在直线上取 $T=[1/2]-[0]$，则 $\mathcal F(T)=1/2$。找一个光滑函数 $F$，在 $0$ 附近恒为 $0$、在 $1/2$ 附近恒为 $2$，只在中间过渡。它在两个支点上的导数都为零，却把推前的平坦距离变为 $2$。因此不能仅用两支点附近的微分上界；连接或填充这两个点的区域才决定推前填充物的成本。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** 在 $\mathbb R$ 中，一维是顶次数，故 $\mathcal F=\mathbf M$。$\tau_{a\#}T-T$ 的系数是 $\mathbf 1_{[a,a+\ell]}-\mathbf 1_{[0,\ell]}$，共有的区间因方向相同、相减而消失。剩余两块各有长度 $\min\{|a|,\ell\}$，符号相反，故总质量为 $2\min\{|a|,\ell\}$。要由测试形式实现质量的下界，可在这两块除去任意短的端点邻域，分别令测试一形式的系数为正一和负一，并平滑截断，取极限即可。在平面中，环境仍容许二维的填充流；即便原来的线都在一条直线上，也不能只凭顶次数论证判定平坦范数等于质量。对本题的两段若仍共线，可以用到该直线的正交投影以及反向的直线嵌入；二者都为 $1$-Lipschitz，习题 19.3 给两方向的不等式，最终数值依旧相等，但理由已经不同。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** $T_h=0+\partial R_h$ 是一个可用分解，故 $\mathcal F(T_h)\le\mathbf M(R_h)=h$，后一个等号由平面面积上界与测试 $dx\wedge dy$ 的紧支截断得到。另一方面，$T_h$ 由两条长 $1$ 的水平边和两条长 $h$ 的竖边组成，故质量至多 $2+2h$。避开四个角，对每条边的主体取互不相交的细邻域，填入沿该边取向的单位一形式乘紧支截断；各项支集不交，合成形式的余质量仍不超过一。令被避开的角邻段长度趋零，测试读数可趋于 $2+2h$，所以质量恰为 $2+2h\to2$。式（19.2）只控制固定测试形式的读数，或同时约束测试形式及其外微分的上界；追踪越来越近的反向边所用来测质量的形式，其导数不能维持这种统一约束。

</div>

<div data-mb-solution="ch19-ex06-answer" data-mb-for="ch19-ex06">

**解。** $T_j$ 由 $j$ 个长 $h=1/(2j)$ 的正向小区间组成，故质量为 $jh=\tfrac12$。共有 $2j$ 个互不重合的端点，各自在边界中带系数 $+1$ 或 $-1$，故 $\mathbf M(\partial T_j)=2j$。

用 $f\,dx$ 测试。在第 $i$ 个小格 $[a_i,a_i+2h]$ 中，$T_j-\tfrac12[0,1]$ 的读数为
$$
\frac12\int_{a_i}^{a_i+h}\bigl(f(x)-f(x+h)\bigr)\,dx .
$$
若 $\omega_f(h)$ 是 $f$ 在 $[0,1]$ 的一致连续模，把 $j$ 项相加，绝对值至多 $\tfrac14\omega_f(h)\to0$。所以极限是 $\tfrac12[0,1]$。在实线上，方向只有两个符号，流的一维系数就是对应的带符号测度。此极限在 $[0,1]$ 上的密度为 $\tfrac12$，由测度表示唯一性，它不能表示为整数重数整流流。因为一维是环境顶次数，$\mathcal F=\mathbf M$。差流的密度在各半格分别为 $\tfrac12$ 和 $-\tfrac12$，故 $\mathcal F(T_j-\tfrac12[0,1])=\tfrac12$。本例缺少统一的边界质量界。

</div>

<div data-mb-solution="ch19-ex07-answer" data-mb-for="ch19-ex07">

**解。** 每个 $T_j$ 的质量为 $1$，边界质量为 $0$。任意固定的紧支集测试函数在足够大的 $j$ 上取值为零，所以 $T_j$ 弱收敛到零。但对不同的整数 $j,\ell$，由（19.3），
$$
\mathcal F(T_j-T_\ell)=\min\{|j-\ell|,2\}\ge1 .
$$
所以没有平坦 Cauchy 子列，也没有平坦收敛子列。虽然每一项分别具有紧支集，这些支集无法包含在一个固定紧集中。

</div>

<div data-mb-solution="ch19-ex08-answer" data-mb-for="ch19-ex08">

**解。** 设 $e=(b-a)/|b-a|$，取 $f(x)=\langle e,x-a\rangle$。对任一竞争者 $T$，选 $0\le\chi\le1$ 的光滑紧支集函数，在 $\operatorname{supp}T\cup\{a,b\}$ 的邻域等于一。由边界定义，
$$
T(df)=T(d(\chi f))=(\partial T)(\chi f)=f(b)-f(a)=|b-a|.
$$
第一等号是因为两个形式在 $T$ 的支集邻域相同。用 $\chi\,df$ 测 $T$ 时得到同一读数，其余质量全局至多一，故 $\mathbf M(T)\ge |b-a|$。从 $a$ 指向 $b$ 的有向线段是整数流，边界为 $[b]-[a]$，质量正是 $|b-a|$，达到下界。

</div>

<div data-mb-solution="ch19-ex09-answer" data-mb-for="ch19-ex09">

**解。** 令 $D$ 为正向圆盘积分流，$\partial D=B$，$\mathbf M(D)=\pi R^2$。对任一竞争者 $T$，选 $0\le\chi\le1$ 的紧支光滑截断，在 $T$ 和 $D$ 的支集邻域等于一。由 $\partial(T-D)=0$，
$$
T(dx\wedge dy)-D(dx\wedge dy)=(T-D)\bigl(d(\chi x\,dy)\bigr)=0.
$$
常形式 $dx\wedge dy$ 在任一单位正交二标架上的绝对值至多一，那正是投影到 $xy$ 平面的面积系数。乘 $\chi$ 后仍是可用的测试形式，故 $\mathbf M(T)\ge T(dx\wedge dy)=D(dx\wedge dy)=\pi R^2$。圆盘达到这一最小值，质量下界对空间内的竞争者同样成立。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解。** 两者总质量都为 $2$；在各自的支撑内标准化后，累计质量分别为 $x$ 和 $(y-2)/2$。因此 $x(u)=u$、$y(u)=2+2u$，而 $z(u)=2t+(1+t)u$ 的像是 $(2t,1+3t)$。正密度的一切点对也恰好给出这个区间，且右边的值恒为 $2^{1-t}$，故最小 $h$ 是该区间的指示函数乘 $2^{1-t}$。它的积分是 $2^{1-t}(1+t)$。由 $(1-t)\cdot1+t\cdot2\ge 1^{1-t}2^t$，积分至少为 $2$，且对于所给非端点权重严格大于 $2$。这个严格性只来自速度不同，无须存在漏掉的像区间。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解。** 一半质量在每个 $f$ 的正区间内，所以 $0<u<1/2$ 时 $x=2u$，$1/2<u<1$ 时 $x=2u+1$。对 $g$，全程 $y=2u$。中点的像分别是 $(0,1)$、$(3/2,5/2)$，长度合计 $2$。全部点对的中点却是 $(0,3/2)\cup(1,5/2)=(0,5/2)$。因此在两支已配对的像之间还多出长 $1/2$ 的区域，除端点细节外就是 $(1,3/2)$；它来自没有按同一个累计质量配对的点。配对像上的导数计算取等，而在积分中忽略了这段正密度，所以最终不等式是严格的。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解。** 两块分别得到 $(0,2)\times(0,2)$、$(3,5)\times(0,2)$。两块面积各为 $4$，横向投影仍隔着长 $1$ 的开缝，故总面积为 $8$。右端平方等于 $(\sqrt 2+1)^2=3+2\sqrt2<8$，所以（20.3）严格。原来的横向投影之间相距 $2$，加上 $B$ 的投影只让每个右端向右多走 $1$；「相加会把缝都填上」并不是严格性的必要条件。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解。** 加权和还是一个轴向开矩形，边长分别为 $(1-t)2+t=2-t$、$(1-t)+2t=1+t$，故面积为 $(2-t)(1+t)=2+t(1-t)$。原来两矩形面积都为 $2$，所以（20.4）对面积给出的下界只是 $2$，而 $0<t<1$ 时严格大于该值。等体积消掉了归一化时的缩放差异，但不能消掉两个坐标方向各自的长宽差异。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解。** 由凸性，$a x+b y=(a+b)(\frac{a}{a+b}x+\frac{b}{a+b}y)\in(a+b)K$；反向包含只需令 $x=y$。于是 $A+B=p+q+(a+b)K$，由体积的齐次性，左端是 $(a+b)|K|^{1/d}$，正等于右端。若 $K=(0,1)\cup(4,5)$，则 $K+K=(0,2)\cup(4,6)\cup(8,10)$，三个区间互不交，总长度 $6$，而右端为 $2+2=4$。中间区间来自跨分支的相加，不能落在 $2K=(0,2)\cup(8,10)$ 内；正是凸性曾确保的那一步变了。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** 除了原矩形，四边各向外长一个宽为 $\rho$ 的条带，四个角还各加一个半径 $\rho$ 的四分之一圆。这些部分除边界外无重叠，所以
$$
|E+B_\rho|=ab+2(a+b)\rho+\pi\rho^2.
$$
由第十四章的盒子计算，$P(E)=2(a+b)$，与外壳一阶系数相同。固定 $A=ab$ 时，$a+b\ge2\sqrt A$，于是矩形中最小周长为 $4\sqrt A$，正方形达到。圆盘周长为 $2\sqrt{\pi A}$，二者之比为 $2/\sqrt\pi>1$。边角弧线只贡献二阶项，不能把角再算一次周长。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 闭包正分离，使并集的光滑边界是各球面的不交并，因此周长为 $C_d\sum_j V_j^\alpha$，其中 $\alpha=(d-1)/d$。同体积的球周长为 $C_d(\sum_j V_j)^\alpha$。写 $\theta_j=V_j/\sum_k V_k$。若 $N>1$，每个 $\theta_j$ 介于零与一，且 $\theta_j^\alpha>\theta_j$，因此并集严格较长。各球等大时，周长比为 $N^{1-\alpha}=N^{1/d}$；$N=1$ 时比为一。这也表明把同一个球分成许多远隔的小球并不能减少表面积。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 当 $0<t<1$，超水平集为 $B_{R(1-t)}$；其余正阈值给空集。故余面积公式给 $\operatorname{Var}(u)=\int_0^1 2\pi R(1-t)\,dt=\pi R$。用极坐标求
$$
\|u\|_2^2=2\pi\int_0^R (1-s/R)^2s\,ds
=2\pi R^2(1/2-2/3+1/4)=\pi R^2/6 .
$$
题中（21.3）的右边是 $\pi R/(2\sqrt\pi)=R\sqrt\pi/2$，大于左边 $R\sqrt{\pi/6}$。每一非空层都是圆盘，故各层等周都等号，（21.4）也是等号；严格差距在把所有不同半径的层合成 $L^2$ 范数的一步。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** $u$ 在内圆盘上等于 $2$，在环带上等于 $1$，故 $\|u\|_2^2=4\pi r^2+\pi(R^2-r^2)=\pi(R^2+3r^2)$。$0<t<1$ 时超水平集是 $B_R$，$1<t<2$ 时是 $B_r$，$t>2$ 时为空；单独两个高度不影响积分。因此 $\operatorname{Var}(u)=2\pi(R+r)$，而层面积平方根的积分为 $\sqrt\pi(R+r)$。这一积分正等于变差除以 $C_2$，但其平方比 $\|u\|_2^2$ 大 $2\pi r(R-r)>0$。等周等号可以同时在两层成立；不同支撑上的指示函数并不成比例，合并后不会保持范数等号。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 对 $0<t<1$，超水平集半径为 $R+\epsilon(1-t)$，故
$$
\operatorname{Var}(u_\epsilon)
=\int_0^1 d\,\omega_d(R+\epsilon(1-t))^{d-1}\,dt
=\omega_d\,\frac{(R+\epsilon)^d-R^d}{\epsilon}
\ \longrightarrow\ d\omega_d R^{d-1}.
$$
同时 $u_\epsilon$ 与 $\mathbf1_{B_R}$ 的差在 $L^p$ 下的 $p$ 次方至多为薄壳体积 $\omega_d((R+\epsilon)^d-R^d)$，故 $L^p$ 范数趋于 $\omega_d^{1/p}R^{d-1}$。相除便是 $C_d^{-1}$。直接分区时，跨半径 $R$ 与 $R+\epsilon$ 的内外迹相等，分区积分的相反法向边界项抵消；无跳跃项，梯度只在开环带上非零且模长为 $1/\epsilon$。其积分也正是薄壳体积除以 $\epsilon$。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**练习 22.1 解答。** 半径变为 $R+t$，体积 $\frac{4\pi}{3}(R+t)^3$ 的导数为 $4\pi R^2$，面积 $4\pi(R+t)^2$ 的导数为 $8\pi R$。在 (22.1) 中 $f=1$，所以体积导数确为面积；$B(v)=v/R$ 对切平面的两个方向各给 $1/R$，故 $H=2/R$，面积导数为 $(2/R)4\pi R^2=8\pi R$。外推时面积增大，说明本书的 $H$ 不是取负号的，也不是只取两条曲率的平均。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**练习 22.2 解答。** 记 $\omega_d$ 为单位球体积。小 $|t|$ 时两半径仍正且两球仍分离，总体积为 $\omega_d(R_1^d-t+R_2^d+t)$，恰为常数。设 $\alpha=(d-1)/d$，周长等于
$$
d\omega_d\big((R_1^d-t)^\alpha+(R_2^d+t)^\alpha\big).
$$
在零点求导得 $(d-1)\omega_d(-R_1^{-1}+R_2^{-1})<0$。用第一变分也可核对：第一球的体积导数为 $-\omega_d$、第二球的为 $+\omega_d$，曲率分别为 $(d-1)/R_i$，相乘相加仍得同式。因此给曲率较大的小球移走体积会降低周长。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**练习 22.3 解答。** $\nabla\log\rho=-2cx$。球心为 $a$ 时，在边界点 $x=a+R\nu$ 有
$$
H+\partial_\nu\log\rho=(d-1)/R-2cR-2c\,a\cdot\nu .
$$
若 $a=0$，读数为同一常数，由带权驻点判据可知确为驻点。若 $a\ne0$，法向遍历单位球面，$a\cdot\nu$ 取到 $|a|$ 与 $-|a|$，因 $c>0$ 而不是常数，故不驻定。不能只看欧氏平均曲率；它对所有同半径球确实相同，但权函数中心打破了平移不变性。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**练习 22.4 解答。** 由于 $\overline E$ 紧，可在邻域选截断等于一，取 $X$ 为截断乘坐标场。小时间的流在 $E$ 上是 $x\mapsto e^t x$，体积和面积分别乘 $e^{dt}$ 与 $e^{(d-1)t}$，其导数为 $dV(E),(d-1)P(E)$。代入 (22.1) 得到两条积分式。若 $H$ 是同一常数 $H_0$，第二式左端用第一式改写为 $H_0dV(E)$，所以 $H_0=(d-1)P(E)/(dV(E))$。在球上使用 $P(E)=dV(E)/R$ 则回到 $(d-1)/R$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**练习 22.5 解答。** 设共同半径为 $R$，固定两个分离的中心，取半径 $(R^d+t)^{1/d}$、$(R^d-t)^{1/d}$。小 $|t|$ 时仍分离，总体积恒为 $2\omega_dR^d$。周长为
$$
d\omega_d\big((R^d+t)^\alpha+(R^d-t)^\alpha\big),\qquad
\alpha=(d-1)/d.
$$
它是偶函数，所以零点的一阶导数为零；$s\mapsto s^\alpha$ 在正轴严格凹，故 $t\ne0$ 时括号严格小于 $2(R^d)^\alpha$，周长下降。定理 22.1 判定的是一阶驻点；两球都有同一个 $H=(d-1)/R$，正符合判据，下降来自二阶效应。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**练习 23.1 解答。** 记 $\sigma_{d-1}=d\omega_d$。显式公式给
$$
P''(0)=\sigma_{d-1}(d-1)(d-2)R^{d-3}f^2,\qquad
V''(0)=d\omega_d(d-1)R^{d-2}f^2.
$$
在 (23.3) 中 $g=0$、$\nabla_\Sigma f=0$，且 $H=(d-1)/R$、$|B|^2=(d-1)/R^2$，于是 $H^2-|B|^2=(d-1)(d-2)/R^2$。乘球面积正得第一式，体积也是同样核对。若 $f\ne0$，则 $V'(0)=fP(E)\ne0$，不满足 (23.4) 的均值条件；用其约束二次型代替此处实际的面积二阶导数没有依据。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**练习 23.2 解答。** 写 $p=R\nu$，则图点 $(R+h_t)\nu$ 满足 $|(R+h_t)\nu-ta|=R$。取接近 $R$ 的正根，
$$
R+h_t=t(a\cdot\nu)+\sqrt{R^2-t^2\big(|a|^2-(a\cdot\nu)^2\big)}.
$$
故 $f=a\cdot\nu$、$g=(f^2-|a|^2)/R$。对球均匀面积，$\int_\Sigma f^2\,dA=|a|^2P(E)/d$，因为不同坐标的混合矩由反射为零、各坐标平方均值相同且和为一。代入得到
$$
V''(0)=\frac{1}{R}\int_\Sigma (d f^2-|a|^2)\,dA=0 .
$$
$f$ 属一次球谐，所以 (23.6) 的相应系数为零，$Q_\Sigma(f)=0$。也可直接用 $\nabla_\Sigma f=(a-f\nu)/R$ 作同一个积分核对。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**练习 23.3 解答。** 多项式 $p_1^2-p_2^2$ 的 Laplace 值为 $2-2=0$，次数二，因此球面限制只有二次模式，确在 (23.7) 取等。令 $\nu=p/R$，记 $A$ 为 $\nu_1^4$ 的归一化面积均值、$B$ 为 $\nu_1^2\nu_2^2$ 的均值。将第一坐标沿两坐标平面旋转为 $(\nu_1+\nu_2)/\sqrt 2$，奇交项由于反射消失，得 $A=(2A+6B)/4$，即 $A=3B$。又由 $(\sum_i\nu_i^2)^2=1$ 得 $dA+d(d-1)B=1$，故 $B=1/(d(d+2))$。$f^2$ 的平均为 $2A-2B=4B$，所以
$$
Q_\Sigma(f)=\frac{4(d+1)}{d(d+2)R^2}\,P(E).
$$

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**练习 23.4 解答。** 沿高度 $tf+c(t)$ 的一阶速度为 $f+c'(0)$。体积一阶导数为零，而 $\int f=0$，故 $c'(0)=0$。二阶高度为 $g=c''(0)$，由 (23.3) 的第二式得
$$
c''(0)=-\frac{H}{P(E)}\int_\Sigma f^2\,dA,\qquad H=(d-1)/R .
$$
未修正的路径有 $g=0$，体积误差的一阶系数零，二阶导数为 $H\int f^2>0$，故误差以 $\tfrac12 Ht^2\int f^2+o(t^2)$ 开始。保持体积需要一个负的二阶常量修正；一阶合格并不会自动完成它。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**练习 23.5 解答。** 圆上 $dA=R\,d\theta$，切向梯度平方是 $(f'(\theta))^2/R^2$，故
$$
Q_\Sigma(f)=R^{-1}\int_0^{2\pi}\big((f')^2-f^2\big)\,d\theta .
$$
三种 Fourier 方向彼此正交，导数也不在彼此间产生交叉积分。$\cos\theta,\sin\theta$ 的导数平方积分等于原平方积分，两个平移系数不贡献。第三频 $\int(\partial_\theta(c\cos3\theta))^2=9\pi c^2$，原平方积分为 $\pi c^2$，故结果为 $8\pi c^2/R$。没有零次常量项；否则它不满足所需的均值条件。

</div>

## 第二十四章

<div data-mb-solution="ch24-sol01" data-mb-for="ch24-ex01">

**解。** 对 $v\in T_\theta S$，切导数是 $r v+(dr)(v)\theta$。两项垂直，故在球面的正交标架中 Gram 矩阵为 $r^2 I+\nabla_Sr\otimes\nabla_Sr$。它在梯度方向上的特征值为 $r^2+|\nabla_Sr|^2$，在其正交补上的特征值为 $r^2$，所以面积倍率为 $r^{d-1}\sqrt{1+|\nabla_Sr|^2/r^2}$。若梯度为零，各方向都给 $r^2$，公式仍成立。体积是沿每条射线把 $t^{d-1}$ 从零积到 $r(\theta)$，质心分子则积分 $t^d\theta$；这两项是在射线内积分，不比较相邻两个边界点，所以不需要高度梯度。

</div>

<div data-mb-solution="ch24-sol02" data-mb-for="ch24-ex02">

**解。** 定义 $F(t,c)=|S|^{-1}\int_S(1+tf+c)^d\,d\sigma-1$，则 $F(0,0)=0$，且 $\partial_c F(0,0)=d>0$。隐函数定理给出唯一的小解 $c(t)$，并保持径向半径为正。第一次求导于零点得到 $0=d\bigl(|S|^{-1}\int_S f+c'(0)\bigr)$，所以 $c'(0)=0$；再求一次，
$$
0=d c''(0)+d(d-1)|S|^{-1}\int_S f^2\,d\sigma .
$$
因此 $c''(0)=-(d-1)|S|^{-1}\int_S f^2\,d\sigma<0$。常数补偿从二阶才出现，这正是径向高度的均值不能一律设零的原因。

</div>

<div data-mb-solution="ch24-sol03" data-mb-for="ch24-ex03">

**解。** 一次模式由 $\theta_1,\ldots,\theta_d$ 张成。坐标反射使不同指标的横积积分为零，坐标置换及 $\sum_i\theta_i^2=1$ 给 $\|\theta_i\|_2^2=|S|/d$。所以
$$
u_1(\theta)=\frac d{|S|}\left(\int_S u(\eta)\eta\,d\sigma(\eta)\right)\cdot\theta .
$$
零质心给向量括号的模至多 $C_dL$，从而 $\|u_1\|_2\le C_dL$。一次球谐的特征值为 $d-1$，由分部积分有 $\|\nabla_S u_1\|_2^2=(d-1)\|u_1\|_2^2$，故 $\|u_1\|_{H^1}=\sqrt d\,\|u_1\|_2\le C_d' L$。这个界比仅用原函数的 $L^2$ 范数多了一个小量。

</div>

<div data-mb-solution="ch24-sol04" data-mb-for="ch24-ex04">

**解。** 在归一化球面概率测度下，正的半径函数 $r=1+u$ 的均值等于一。$d\ge2$ 时函数 $s\mapsto s^d$ 在正半轴严格凸；因 $u$ 连续且非常值，严格 Jensen 不等式给 $|S|^{-1}\int_S r^d\,d\sigma>1$。故 $|E_u|=d^{-1}\int_S r^d\,d\sigma>|S|/d=|B|$。同体积禁止的是 $r^d$ 的平均量变化，而不是只禁止 $r$ 的平均量变化。

</div>

<div data-mb-solution="ch24-sol05" data-mb-for="ch24-ex05">

**解。** 由面积公式，$(1/2)\int_0^{2\pi} r_t^2\,d\theta=\pi a_t^2(1+t^2/2)$，故 $a_t=(1+t^2/2)^{-1/2}$。于是 $u_t=t\cos2\theta-t^2/4+O(t^3)$，余项在 $C^1$ 下成立。利用 $\int\cos^22\theta=\int\sin^22\theta=\pi$，得到 $L=\pi t^2+O(|t|^3)$、$G=4\pi t^2+O(|t|^3)$。命题 24.1 因此给 $P(E_{u_t})-2\pi=(3\pi/2)t^2+O(|t|^3)$。对称差是 $\frac12\int |r_t^2-1|\,d\theta$，而 $r_t^2-1=2t\cos2\theta+O(t^2)$ 一致成立，故其首项为 $|t|\int_0^{2\pi}|\cos 2\theta|\,d\theta=4|t|$，余项 $O(t^2)$。半径在 $\theta\mapsto\theta+\pi$ 下不变，区域中心对称，质心为零。

</div>

## 第二十五章

<div data-mb-solution="ch25-sol01" data-mb-for="ch25-ex01">

**解。** 从原点沿 $\theta$ 的正射线与球边界相交时，有 $|r\theta-te|^2=1$，即 $r^2-2t(e\cdot\theta)r+t^2-1=0$。因为 $|t|<1$，两个根异号，正根为
$$
r(\theta)=t(e\cdot\theta)+\sqrt{1-t^2+t^2(e\cdot\theta)^2}.
$$
当 $t\to0$ 时，$r=1+t(e\cdot\theta)+O(t^2)$，首项是一次球谐，正是平移模式。球的质心为 $te$，将坐标中心移到该点后，所有径向半径重新等于一，所以这个图没有真实的形变亏量。

</div>

<div data-mb-solution="ch25-sol02" data-mb-for="ch25-ex02">

**解。** 令 $s=|a|>0$，把横向坐标取在 $a^\perp$。在同一横向位置 $y$（$|y|<1$）两球给出等长区间，长度皆为 $\ell(y)=2\sqrt{1-|y|^2}$，二者中心相距 $s$。差集长度之和为 $2\min(s,\ell(y))$，故所求商等于在横向单位球上积分 $2\min(1,\ell(y)/s)$。被积函数至多二，且在横向球内部逐点趋于二，支配收敛给 $2|B_1^{d-1}|$。虽然平移前后体积严格相同，流出的部分和流入的部分在对称差中都按正数计，不会互相抵消。

</div>

<div data-mb-solution="ch25-sol03" data-mb-for="ch25-ex03">

**解。** 该区域中心对称，因此 $\frac13|E\triangle B|\le\inf_a|E\triangle B_1(a)|\le|E\triangle B|$。由上一章的计算，$|E\triangle B|=4|t|+O(t^2)$ 且 $|E|=\pi$，所以
$$
\frac{4}{3\pi}\le
\liminf_{t\to0}\frac{\mathcal A(E)}{|t|}
\le
\limsup_{t\to0}\frac{\mathcal A(E)}{|t|}
\le\frac4\pi .
$$
另一方面 $\delta(E)=(P(E)-2\pi)/(2\pi)=\frac34t^2+O(|t|^3)$。若希望亏量统一下界为正的常数乘 $\mathcal A^\gamma$、$0<\gamma<2$，沿本族 $\delta/\mathcal A^\gamma=O(|t|^{2-\gamma})\to0$，故不可能。

</div>

<div data-mb-solution="ch25-sol04" data-mb-for="ch25-ex04">

**解。** 若 $m=0$ 无需讨论。否则取 $|u(\theta_0)|=m$，置 $s_0=\min(1,m/(2K))$。在球面距离 $s_0$ 内，$|u(\theta)-u(\theta_0)|\le K s_0\le m/2$，故 $|u|\ge m/2$。该球面帽面积至少为 $c_d's_0^{d-1}$，因为极坐标径向密度 $\sin^{d-2}s$ 在 $0\le s\le1$ 上与 $s^{d-2}$ 相差维数常数。积分平方得到 $\|u\|_2^2\ge c_d''m^2s_0^{d-1}$。而 $s_0^{d-1}\ge 2^{-(d-1)}\min\{1,(m/K)^{d-1}\}$，给所需界。若 $K=0$，球面连通使 $u$ 常值；同体积又给 $(1+u)^d=1$，半径正，故 $u=0$。

</div>

<div data-mb-solution="ch25-sol05" data-mb-for="ch25-ex05">

**解。** 记 $R_r=(1-r^d)^{1/d}$，两球相距远、闭包不交。体积加和为 $|B|(R_r^d+r^d)=|B|$，则周长亏量为
$$
\delta(E_{r,L})=R_r^{d-1}+r^{d-1}-1\longrightarrow 0 .
$$
和原点为中心的单位球比较，第一片少了体积 $|B|r^d$，第二片完全在单位球之外，添了同一体积，所以 $\mathcal A(E_{r,L})\le2r^d$。但闭集的直径至少为 $L+R_r+r$，因为两片中分别可取 $-R_r e_1$ 与 $(L+r)e_1$。若某单位球的闭包与它的 Hausdorff 距离为 $h$，上述两点可各移至该球，误差不超过 $h$，故 $L+R_r+r\le2+2h$。因此任何中心都给 $h\ge(L+R_r+r-2)/2$，对大 $L$ 可任意大。这样体积差和周长亏量都小，并不阻止最远处有明显偏离。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**习题 26.1 解。** 微分作用后的切向基为 $e_i+t DX\,e_i$，故 Gram 矩阵的 $ij$ 元为
$$
 \delta_{ij}+t\big(\langle DX\,e_i,e_j\rangle+
                    \langle e_i,DX\,e_j\rangle\big)+O(t^2).
$$
对 $\sqrt{\det}$ 在单位矩阵处微分，相当于取增量迹的一半，面积因子导数就是 $\sum_i\langle DX\,e_i,e_i\rangle$。这等于 $\operatorname{tr}(\pi_{T_xM}DX\pi_{T_xM})$，换任何正交基都不变；积分即得到位置测度的第一变分公式。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**习题 26.2 解。** 每个仿射平面上，切向散度对紧支撑场的积分为零。第一变分对测度线性，故两份相加后仍为零。每张过原点的平面在半径 $s$ 球内可贡献 $\omega_k s^k$ 乘自己的重数，因此总密度为 $m_1+m_2$。改变夹角而保留重数不影响这个公式，所以密度不能恢复夹角；角度只能从保留下来的平面方向或非径向位置测试中读出。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**习题 26.3 解。** 取 $X(x)=\eta(|x|)x$，其中 $\eta$ 在单位圆附近恒为一，在其余位置向外光滑截断并可令它在原点附近也恒为一。于是单位圆上 $DX=I$，对每条切线 $\operatorname{div}_S X=1$，故 $\delta V(X)=2\pi>0$。有限重量只是说明测试积分有意义，不强制这个切向散度积分为零，正如这条圆的径向伸缩能改变长度。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**习题 26.4 解。** 对任意测试场，三条射线的总第一变分为 $-X(0)\cdot[u_1+u_2+w_3u_3]$。由于 $u_1+u_2=(1,1)$，使括号为零须取 $w_3=\sqrt2$。半径 $s$ 球内的重量是 $(2+\sqrt2)s$，归一化的一维球长度是 $2s$，故原点密度为 $(2+\sqrt2)/2$。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**习题 26.5 解。** $B_s(0)$ 在平面中截出半径 $\sqrt{s^2-d_0^2}$ 的 $k$ 维球。因而对 $s>d_0$，
$$
 \frac{d}{ds}\big[s^{-k}\mu(B_s)\big]
 =\frac{d}{ds}\big[\omega_k(1-d_0^2/s^2)^{k/2}\big]
 =k\omega_k d_0^2 s^{-3}(1-d_0^2/s^2)^{k/2-1}.
$$
以平面内距最近点的距离 $q$ 作极径，则 $r^2=q^2+d_0^2$，且法向投影的平方为 $d_0^2$。右侧积分化为
$$
 k\omega_k\int_{\sqrt{a^2-d_0^2}}^{\sqrt{b^2-d_0^2}}
       d_0^2 q^{k-1}(q^2+d_0^2)^{-(k+2)/2}\,dq .
$$
令 $s=\sqrt{q^2+d_0^2}$ 代回，得到对上一导数从 $a$ 到 $b$ 的积分，恰为 (26.1) 左端。若平面经过球心，法向投影处处为零，对应比例常数。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**习题 27.1 解。** 平移后取 $x_0=0$，令原图是 $(y,f(y))$，其中 $f(0)=0,Df(0)=0$。缩放以后在固定紧参数域上的图函数为 $f_r(z)=r^{-1}f(rz)$，有 $f_r\to0$、$D f_r(z)=Df(rz)\to0$ 一致成立。因而切平面方向趋于底平面，面积 Jacobian 趋一。任一紧支撑位置与方向测试中，参数 $z$ 只在一个固定有界集内出现；乘原重数后用支配收敛，便得到底平面 varifold 的积分。这个过程对所有 $r\downarrow0$ 都成立，不需要选取子列。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**习题 27.2 解。** 在 $\mathbb R^2$ 内，第一组取水平、垂直两轴；第二组取水平轴与斜线 $\operatorname{span}(1,1)$。每个配置都对所有放缩不变，因此其切 varifold 就是它自身。两组原点密度都是 $2$，但可用一个非负位置测试，支撑在垂直轴上远离原点的某一点的小邻域，且避开水平轴和斜线。第一组有正读数，第二组为零。故球内归一化重量没有记录整个切几何。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**习题 27.3 解。** 任一固定半径 $R$ 的球中，每张平面贡献最多 $\omega_kR^k$，而权重和为一，所以级数在紧集局部有限，切向散度积分也绝对可加，且每项都为零。任意小球都包含一个权重为正的截面，故原点在重量支撑。另一方面，只有 $2^{-j}<r$ 的平面才在 $B_r(0)$ 有贡献，故
$$
 0\le\frac{\mu(B_r(0))}{\omega_k r^k}
 \le\sum_{2^{-j}<r}2^{-j}\le 2r\qquad(0<r<1).
$$
密度于是为零，所有切 varifold 也由 (27.1) 具有零重量。支撑中的每一点都被附近的重量探测到，但这不保证按 $r^k$ 归一化以后还看得见。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**习题 27.4 解。** 记 $\sigma(A)=\nu\{0<|x|\le1,\ x/|x|\in A\}$。该集合放大到半径 $b$ 不改变方向，故重量成为 $b^k\sigma(A)$。减去半径 $a$ 内的相同集合，得到 $(b^k-a^k)\sigma(A)$。局部有限性及 $k>0$ 还迫使 $\nu(\{0\})=0$：将原点本身代入任意不等于一的放大比例即可。不必有角向均匀性，例如在平面上的一条整直线按长度计重，角向重量只落在两个相反方向上。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**习题 27.5 解。** 对 $r>0$，$\nabla(r^{-1})=-r^{-2}e_r$、$\operatorname{div}e_r=2/r$，且径向行走不改变 $e_r$，所以 $D e_r\,e_r=0$。乘积法则给
$$
 \operatorname{div}(r^{-1}e_r\otimes e_r)
 =-r^{-2}e_r+r^{-1}(2/r)e_r+r^{-1}D e_r\,e_r=r^{-2}e_r .
$$
因此 $\operatorname{div}M=0$ 离开原点，内球面通量的 $O(\epsilon)$ 界使这一抵消继续成立于分布意义。沿 $r_j=e^{-(2j+1)}$ 放大时，原半径 $r_j|x|$ 的对数比新半径对数少奇整数，正好把 A、B 在每个环带互换；重量不变，故这列自始就是同一个换类后的 varifold。新旧确实不同：在避开固定轴的一小块 A 区域里，以紧支撑位置截断乘 $\langle \pi_S u(x),u(x)\rangle^2$ 作连续测试，A 类的方向平均是 $(1+0)/2=1/2$，B 类平均却为 $1/4$。因此两条放大尺度列给同一重量、不同方向分布。

</div>


## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解 28.1。** 由（28.1），合向量为 $(w_1-3,w_2-4,0)$，因此只有 $w_1=3,w_2=4$ 时驻定。以书脊上的点为球心，三个带权半圆盘在半径 $r$ 的球内总面积为 $(3+4+5)\pi r^2/2$，除以 $\pi r^2$ 得密度 $6$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解 28.2。** 权重满足严格三角不等式，平衡构形存在。式（28.2）依次给
$$
u_1\cdot u_2=\frac{16-4-9}{12}=\frac14,\quad
u_1\cdot u_3=\frac{9-4-16}{16}=-\frac{11}{16},\quad
u_2\cdot u_3=\frac{4-9-16}{24}=-\frac78 .
$$
其中仅第一项为正，故第一对之间为锐角；另两对为钝角。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解 28.3。** 在 $L^\perp$ 取正交坐标，把 $(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)$ 各除以 $\sqrt3$。每个坐标恰有两个正号、两个负号，所以向量和为零，等权时驻定。任两向量有一个同号坐标、两个异号坐标，内积为 $(1-1-1)/3=-1/3$，没有反向对。若单位等权为 $w$，每个球中每页占半个带权球，所以书脊密度是 $2w$；重数为一时是 $2$。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解 28.4。** 最大的权重 $5$ 恰等于另外两者之和。若 $2u_1+3u_2=-5u_3$，两边取长度后在三角不等式中必等号，而 $2,3>0$ 意味着 $u_1=u_2$，不允许三方向互异。给前两页取正向边界、第三页取负向边界，即 $2+3-5=0$，可使 $\partial T=0$。例如用 $u_1=(1,0),u_2=(0,1),u_3=(-1,0)$，三者互异，合向量为 $(-3,3)$。取 $X$ 为这个向量乘在书脊上积分为正的非负光滑函数，则（28.1）严格为负；该有向边界为零的例子不驻定。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解 28.5。** 对非零长度的一条边 $[a,b]$，令 $u=(b-a)/|b-a|$。切向散度沿弧长恰为 $\frac{d}{dt}(X(a+tu)\cdot u)$。积分后得到 $X(b)\cdot u-X(a)\cdot u$，也就是两个端点各贡献 $-X$ 与该端指向边内方向的点积。乘权并逐边合并，第一变分是
$$
-\sum_{v\in U}X(v)\cdot\sum_{e\ni v}w_e u_{v,e}.
$$
这里 $u_{v,e}$ 指向边的另一端，$U$ 外的点不贡献，因为测试场紧支撑于 $U$ 并可用零延拓。若每个合向量为零，所有变分都为零。反过来，若某个顶点合向量非零，取小球仅支撑在这个顶点附近，不包含其他顶点，使 $X$ 在该点等于合向量，就得到严格负的变分值。零长度边若作为抽象记号使用，重量为零且不定义单位方向，应在这个检验中删去。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解 29.1。** 设圆心为 $o$。取 $f_i=(p_i-o)/R$，三个等距单位向量彼此相隔 $120^\circ$，其和为零，每一个子集和长度至多为一（两项和是剩下一项的负号）。于是引理 29.2 的下界为
$$
\sum_i f_i\cdot p_i=\sum_i f_i\cdot(p_i-o)=3R .
$$
从 $o$ 到三个顶点各画一条半径便给出长 $3R$ 的网络，达到下界。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解 29.2。** $p_1$ 处两条边长均为一，夹角恰好 $120^\circ$。由定理 29.3，最短网络取 $q_*=p_1$，两条非零边长合计为 $2$。取 $f_2=p_2,\ f_3=p_3,\ f_1=-(p_2+p_3)$。$|p_2+p_3|^2=1+1+2(-1/2)=1$，所以各 $f_i$ 都是单位向量，且和为零；所有切边约束满足。由于 $p_1=0$，端点下界为 $0+|p_2|^2+|p_3|^2=2$。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解 29.3。** 若公共结点为 $q$，由三角不等式两对反向端点分别给
$$
|q-p_1|+|q-p_3|\ge2,\qquad |q-p_2|+|q-p_4|\ge2 .
$$
等号各要求 $q$ 落在对应的闭对角线段上。两个线段仅交于中心，所以长度至少 $4$，且仅中心达到。不限定分组的最优用两个不同结点和中间的一条边，超出了这个四边一结点的可行类。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解 29.4。** 记 $d=(1,1)/\sqrt2$、$b=(1,-1)/\sqrt2$，则 $q=t_*d$ 且另一结点在 $-t_*d$。向该结点的方向为 $-d$。向 $p_1,p_2$ 的位移分别是 $d/\sqrt6+b/\sqrt2$ 与 $d/\sqrt6-b/\sqrt2$，长度均为 $\sqrt{2/3}$。所以三个单位方向为
$$
-d,\quad \tfrac12d+\tfrac{\sqrt3}{2}b,\quad \tfrac12d-\tfrac{\sqrt3}{2}b.
$$
$|d|=|b|=1$ 且 $d\cdot b=0$，任两者内积为 $-1/2$，即相夹 $120^\circ$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解 29.5。** 任取保持端点集合的正交变换 $Q$，令置换 $\pi$ 由 $Qp_i=p_{\pi(i)}$ 给出。新分配 $g_i=Q f_{\pi^{-1}(i)}$ 仍可行，因为子集和对应旧的某一子集和经 $Q$ 作用；且
$$
\sum_i g_i\cdot p_i=\sum_i Qf_{\pi^{-1}(i)}\cdot Qp_{\pi^{-1}(i)}
=\sum_j f_j\cdot p_j .
$$
对八个正方形对称操作平均，借范数的凸性保留各子集约束，并保持下界值。平均后的向量组关于所有对称操作等变。固定 $p_1$ 的轴反射要求首个向量平行于 $p_1$；利用四分之一转动，整组必形如 $g_i=c p_i$，其中 $c\in\mathbb R$。相邻两点的约束给 $\sqrt2|c|\le1$，故下界 $4c\le2\sqrt2$。反过来取 $c=1/\sqrt2$：单点与三点子集的和长度是 $1/\sqrt2$，相反两点和为零，相邻两点和长度为一，空集和全集都是零。故为可行分配且达到 $2\sqrt2$。这个通用下界小于实际最短长度，说明要得到精确值还需要利用树的分组信息，而非只对所有可能切边施加一个共同证书。

</div>

## 第三十章

[返回第三十章](30_wirtinger_calibrations_and_complex_currents.md#习题)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解。** $Je_{x_1}=e_{y_1}$，与第二基向量配对为 $\cos t$。故正取等是 $t\equiv0\pmod{2\pi}$，反取等是 $t\equiv\pi\pmod{2\pi}$，为零是 $t\equiv\pi/2\pmod\pi$。后两种情况分别改变了复定向、或完全拿掉了第二方向的 $Je_{x_1}$ 分量。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解。** 两对使用互不相交的复坐标组，故所有交叉的 $\omega$ 配对都为零。每对内部读数分别为 $\cos\alpha,\cos\beta$，楔积平方中两项互换的系数恰抵消除数二，所以读数为 $\cos\alpha\cos\beta$。绝对值取一要求两余弦各为 $\pm1$；正取等时符号相同，反取等时符号相反。这正对应两个复方向都保留后，整体定向是否为复定向。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解。** 图的面积密度为 $1+|a|^2m^2|z|^{2m-2}$，积分给
$$
\operatorname{Area}=\pi R^2+\pi m |a|^2 R^{2m}.
$$
图取复定向，$\omega$ 在每个切面读出该面积。若紧支竞争流有相同的有向边界，以 $\omega=d\alpha$ 做 (30.1) 的公共测试，竞争流的质量至少是上述数值，即使竞争流既不光滑也不是一张图。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解。** 非零点由两坐标相除读回 $z$，所以推前在每个非零点保持单重。参数面积密度为 $m^2|z|^{2m-2}+(m+1)^2|z|^{2m}$，质量为 $\pi m R^{2m}+\pi(m+1)R^{2m+2}$。环境小球边界对应参数半径 $\rho$，满足 $r^2=\rho^{2m}+\rho^{2m+2}$，故
$$
\frac{\mathbf M(F_\#[D_R]\llcorner B_r)}{\pi r^2}
=\frac{m+(m+1)\rho^2}{1+\rho^2}\longrightarrow m .
$$
这里 $r$ 足够小，参数圆未碰到 $R$ 的外边界。非零处的复定向又给逐点校准，因此即使原点的密度大于一也不妨碍质量最小。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解。** 设 $T$ 为整个环面的积分流，$\mathbf M(T)=T(\omega)=1$，且 $\partial T=0=\partial0$。不过 $\omega$ 不是恰当形式，否则它在无边界环面上的积分应为零。等价地，$T$ 与零流不代表同一个同调类：若 $T=\partial R$，则 $T(\omega)=R(d\omega)=0$，矛盾。故缺的是两者求值相等的依据，不能从闭性加同边界直接跳到恰当校准的结论。

</div>

## 第三十一章

[返回第三十一章](31_special_lagrangian_phase_and_gradient_graphs.md#习题)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解。** 第一个 Hessian 的复行列式为 $(1+\mathrm i)(1-\mathrm i)=2$，所以面积密度二、相位零，校准形式为 $\operatorname{Re}\Omega$。第二个为 $(1+\mathrm i)^2=2\mathrm i$，面积密度还是二，但相位为 $\pi/2$，校准形式是 $\operatorname{Re}(-\mathrm i\Omega)=\operatorname{Im}\Omega$。只量面积无法区分这两种相位。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解。** 计算
$$
(1+2\mathrm i)^2(1+4\mathrm i/3)=(-3+4\mathrm i)(1+4\mathrm i/3)=-25/3.
$$
虚部确实为零，实部却为负。三项 $\arctan$ 都正且和小于 $3\pi/2$，所以这个实角和为 $\pi$，不是零。按梯度图既定的 $x$ 定向，校准形式是 $\phi_\pi=-\operatorname{Re}\Omega$，它给正读数 $25/3$。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解。** 此函数调和，Hessian 的条目为 $(m-1)\operatorname{Re}z^{m-2}$、$-(m-1)\operatorname{Im}z^{m-2}$ 和相反的对角值，故两特征值是 $\pm(m-1)|z|^{m-2}$。由梯度图第一基本形式 $I+(D^2u)^2$ 得面积密度为 $1+(m-1)^2|z|^{2m-4}$，所以总面积
$$
\pi R^2+\pi(m-1)R^{2m-2}.
$$
调和性使相位为零，通过 $\operatorname{Re}\Omega$ 的校准得到同有向边界最小性。这份积分是通过梯度图度量算出的，并未假定它是复图。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解。** 此时 $(I+A^2)^{-1}=\operatorname{diag}(1/2,1/5)$，故沿给定 $H$ 的变化为 $1/2-2/5=1/10$；非对角项处于一阶迹的非对角位置，虽不改变这一阶结果，却不表示可在整个过程中忽略。对任意半正定 $B$，系数界给
$$
\frac15\operatorname{tr}B\le D\Theta(A)[B]\le\frac12\operatorname{tr}B .
$$
在此例的两个对角方向取秩一 $B$ 可分别达到两个界。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解。** 两种做法的列都是彼此复正交的单位向量，所以给拉格朗日平面。第一种的复行列式是 $(e^{\mathrm i\theta/n})^n=e^{\mathrm i\theta}$，第二种是 $e^{\mathrm i\theta}\cdot 1^{n-1}$，按自然列定向，两者都被 $\phi_\theta$ 校准。它们若不同，也只说明取等的平面通常不唯一；要证明同边界填充不唯一，还需要两份不同的紧支积分流具有完全相同的有向边界，两个不同平面本身并没有提供这一点。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**32.1** 取两条带的单位法向量 $n,n'$，以 $n\cdot x$、$n'\cdot x$ 作线性坐标。夹角的正弦绝对值是 $1/2$，而像中的两个区间各长 $\delta$，所以交面积为
$$
 \frac{\delta^2}{1/2}=2\delta^2.
$$
移动两条带只改变两个区间的起点，不改变其乘积矩形的面积，线性坐标的行列式也保持。截成有限管则又加了沿管长的限制，交的平行四边形可能被切掉一部分，甚至两有限管相距很远而没有交，所以 $2\delta^2$ 只是上界。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**32.2** 对每条固定方向，第 $k$ 个最近的其他方向至少相距 $kK\delta/2$。由 (32.1)，该管与其他管的交面积和不超过 $C(\delta/K)\sum_{k=1}^{N-1}1/k$。加上单管面积 $\delta$，再对 $N$ 条求和，可得
$$
 \int m^2\le C N\delta\left(1+\frac{1+\log N}{K}\right),
 \qquad m=\sum_i\boldsymbol 1_{T_i}.
$$
$\int m=N\delta$ 不变，因此 $(\int m)^2\le|\bigcup T_i|\int m^2$ 给所求。增大方向间距只降低非对角的交叠项，不能去掉对角的单管面积项。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**32.3** 对所有保留部分 $S_i$ 求和，至少有 $N/2$ 项不小于 $\delta/4$，故 $\sum_i|S_i|\ge N\delta/8$。直接在 (32.3) 取 $a=1/8$，得到
$$
 \left|\bigcup_i S_i\right|
 \ge \frac{c\,N\delta}{64(1+\log N)} .
$$
没有使用哪一条管保留了多少，只使用总一次积分；原来整管的平方积分仍可同时作为所有这些部分的上界。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**32.4** 从 $D$ 逐次选出一组极大的 $\delta$ 分离方向，数目为 $N$。极大性给用 $N$ 个角半径 $\delta$ 的弧盖住 $D$，故由外测度定义 $m\le 2N\delta$。同时整个圆周长 $\pi$，分离性给 $N\le C/\delta$。对所选各方向做整管并集估计，
$$
 |E_\delta|\ge \frac{c m}{1+\log(1/\delta)} .
$$
将半径 $\delta$ 的覆盖球放大一倍后盖住 $E_\delta$，于是仍有 $N_\delta(E)\ge c' m/[\delta^2(1+\log(1/\delta))]$。结合平面格网给的上界，盒维数的上下极限皆为 $2$；整个过程只用了 $m$ 作为外测度，没有要求可测性。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**32.5** 有理点集在单位方形稠密，故其任意正半径邻域都包含单位方形。把它的一组半径 $\delta$ 覆盖球加倍即盖住该邻域，所以至少需要 $1/(4\pi\delta^2)$ 个球；常规格网又给 $C\delta^{-2}$ 个球的上界，盒维数为 $2$。但它可数，枚举成 $p_1,p_2,\ldots$。任给 $s>0$、$\rho,\epsilon>0$，用以 $p_j$ 为心、半径至多 $\min\{\rho,(\epsilon 2^{-j})^{1/s}\}$ 的球盖住它，便有 $\sum_j r_j^s\le\epsilon$，故 $s$-Hausdorff 测度为零。单尺度覆盖成本会把稠密点与其闭包近似看成同一物；允许半径按点缩小后就看见它们不同。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**33.1** 用引理 33.1，$m\le C a^{-2}n_\delta\delta^2\log(2/\delta)$，移项得
$$
 n_\delta\ge c\,\frac{m a^2}{\delta^2\log(2/\delta)} .
$$
若整条单位线段被覆盖，交的长度为一，可直接取 $a=1$；反之若只知道一小段被覆盖，不能把 $a$ 取成一。有限方向族的外测度为零时，这一项不产生正下界。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**33.2** 由于 $p>1$，可令 $c_p$ 使 $\sum_{k\ge1}a_k<1$，于是每条单位线段仍在某一层超过该层阈值。引理 33.1 的 $a_k^{-2}$ 现在给 $(k+1)^{2p}$，角分离的对数再给 $k+1$；(33.2) 的多项式指数于是由 $5$ 改为 $2p+1$。对任一 $s<2$，$(k+1)^{2p+1}2^{-k(2-s)}$ 仍趋于零，对应尾部上确界也趋于零，故 $s$-代价仍必发散，结论不变。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**33.3** 令 $b_k=(k+1)^5 2^{-k(2-s)}$，则
$$
 \frac{b_{k+1}}{b_k}
   =\left(1+\frac1{k+1}\right)^5 2^{-(2-s)}
   \le \exp\left(\frac5{k+1}-(2-s)\log 2\right).
$$
因此只要 $k_0+1\ge 5/[(2-s)\log 2]$，从 $k_0$ 起 $b_k$ 不增，上确界就是 $b_{k_0}$。由 (33.3) 并对覆盖求下确界，得到最大半径 $2^{-k_0}$ 的 $s$-代价至少
$$
 c_s\,m\,\frac{2^{k_0(2-s)}}{(k_0+1)^5}.
$$
指数项压过分母的幂，因此该定量界同样证明代价趋于无穷。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**33.4** 在每个方向的原线段中截取长度恰为 $\ell_0$ 的一段。整个平面按 $1/\ell_0$ 缩放后，方向不变，各段长度成为 $1$，而方向外测度也没变，故缩放像由定理 33.2 具有 Hausdorff 维数 $2$。球半径在这一相似变换下只乘同一常数，每个 $s$-代价亦只乘常数 $\ell_0^{-s}$，因此原集有相同维数。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**33.5** 将有限方向表中的每个单位线段都从原点出发，取有限条的并 $E$（方向表假设非空）。对每个 $s>1$，一条长为一的线段可由 $O(\delta^{-1})$ 个半径 $\delta$ 的球盖住，有限并的 $s$-代价至多 $C\delta^{s-1}\to0$，故维数不超过一。反过来任选其中一条线段，把任意球覆盖投影到它的直线上：投影区间总长度至少为 $1$，所以 $\sum_j r_j\ge1/2$。当 $s<1$ 且 $r_j\le\rho$ 时，$\sum_j r_j^s\ge\rho^{s-1}/2\to\infty$，故维数至少一。有限方向表的圆弧外测度为零，缺少定理 33.2 的方向量假设。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

配对量为 $z\in[0,2]$，总代价 $5+(\lambda-2)z$。当 $\lambda<2$，唯一最优配对量为 $2$，范数是 $1+2\lambda$；当 $\lambda>2$，唯一最优是 $z=0$，范数为 $5$。当 $\lambda=2$，整个区间 $[0,2]$ 内的配对量都同价，范数为 $5$。阈值以下仍有一个未配的正质量，解释了第一段的常数项 $1$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

四对距离依次为 $1,10,3,6$，只有 $0$ 和 $1$ 的距离严格小于二，所以最优方案在这一对用满一单位，其余不搬。得到代价 $1+2=3$。可令 $\varphi(0)=1,\ \varphi(1)=0,\ \varphi(4)=1,\ \varphi(10)=-1$，在四点间线性插值，两端常值延拓。各段斜率绝对值都不超过一，范围在 $[-1,1]$，且 $T(\varphi)=1+1-0-(-1)=3$。配对的上界与这个测试下界一致。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

最近的一对是 $3/5$ 至 $2/5$，距离 $1/5$；选掉它就只剩 $0$ 至 $9/10$，总代价 $1/5+9/10=11/10$。另一配对是 $0$ 至 $2/5$、$3/5$ 至 $9/10$，总代价为 $2/5+3/10=7/10$。给四个依次排列的点 $0,2/5,3/5,9/10$ 指定 $\varphi$ 值 $1,3/5,3/5,3/10$，线性插值并作常值延拓。斜率依次为 $-1,0,-1$，且值域合格，于是 $T(\varphi)=1+3/5-3/5-3/10=7/10$。故第二个配对最优，贪心配对非最优。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

对 $2/5$ 和 $3/5$ 的配对量记为 $z_1,z_2$，约束是非负且 $z_1+z_2\le1$。单位节省依次为 $2-2/5=8/5$ 和 $2-3/5=7/5$，都正，但前者严格较大。因此节省的最大值为 $8/5$，且只能在 $z_1=1,z_2=0$ 达到。总成本为 $3-8/5=7/5$；第二对虽有潜在节省，仍输给竞争同一份正质量的另一对。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

每个固定配对的代价关于 $\lambda$ 为仿射，斜率 $\sum |x_i-y_j|z_{ij}\ge0$。故所有这些函数的下确界仍非减且凹。又对每个 $\lambda$ 都在同一紧的多面体上取线性目标最优，可选在它的一个极点上达到；多面体极点有限，因而这个下确界是有限个仿射函数的最小值，分段仿射。$x\mapsto tx$ 保留质量与行列容量，只把每个距离乘 $t$，所以所有配对成本刚好把 $\lambda$ 换成 $\lambda t$。由最小值公式得 $\mathcal F_\lambda((D_t)_\#T)=\mathcal F_{\lambda t}(T)$。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

总质量为零，支集在长度一的区间内，符合累计公式条件。对 $0<t<1$，$F(t)=t-1$，因此 $\mathcal F_1(T)=\int_0^1(1-t)\,dt=1/2$。对每个 $x\in[0,1]$，取从 $0$ 指向 $x$ 的有向线段流，用 $dx$ 平均。所得 $S$ 的边界为 $\int_0^1([x]-[0])\,dx=T$，质量至多 $\int_0^1x\,dx=1/2$。取 $R=0$ 即达到下界，故质量恰为这个值；方向反过来会给 $-T$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

任一源点和目标点的距离都至少为 $a-1>2/\lambda$。若部分耦合质量为 $z$，成本至少
$$
3-2z+\lambda(a-1)z=3+(\lambda(a-1)-2)z .
$$
括号严格正，故任何 $z>0$ 都比零计划成本 $3$ 大。只有质量零的正测度是零测度，所以最优部分耦合唯一，且平坦范数是 $3$。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

$F$ 在 $(0,9),(9,19/2),(19/2,20)$ 上依次为 $1,2,1$，在区间外为零，故 $\int |F|=9+2(1/2)+(20-19/2)=41/2$。然而唯一距离小于二的正负对是 $9$ 与 $19/2$，距离 $1/2$；把两点用满一单位，剩 $0$ 与 $20$ 各一单位不搬，所以真实值为 $1/2+2=5/2$。按位置排序的配对距离是 $19/2$ 和 $11$，即使分别截断为二，也只给成本 $4$。真正的最优方案优先利用另一对短距离，故在长区间内不能把未截断的排序公式直接截断使用。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

假定某个子列的平坦范数始终大于等于 $\eta>0$，由 (35.2) 选各自满足 $|\varphi_j|\le1,\operatorname{Lip}(\varphi_j)\le\lambda$ 的最优函数。限制到紧集 $K$ 后，这些函数一致有界且等度连续；由 Arzelà–Ascoli 再取子列，使 $\varphi_j\to\varphi$ 一致。极限保持原有的两个约束，可延拓到整个空间作为连续测试函数，必要时乘一个在 $K$ 上恒一的紧支截断。于是
$$
|(T_j-T)(\varphi_j)|
\le |(T_j-T)(\varphi)|+
(\mathbf M(T_j)+\mathbf M(T))\|\varphi_j-\varphi\|_{\infty,K}\longrightarrow0.
$$
第一项由弱收敛，第二项由质量界及一致收敛，这与其始终大于等于 $\eta$ 矛盾。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

令 $T=T^+-T^-$ 为 Jordan 分解，总质量分别为 $A,B$，共同支集直径至多 $D$。每个部分耦合至多搬 $m=\min(A,B)$，故其剩余费用至少 $|A-B|$；若两份质量都非零，用缩放的乘积测度 $(m/(AB))T^+\otimes T^-$ 作计划，便运满 $m$，运输费至多 $\lambda Dm$。若某一边质量为零，本来就只能不搬。所以 $\lambda\downarrow0$ 时范数夹在 $|A-B|$ 与 $|A-B|+\lambda Dm$ 之间，得到首个极限。

另一端总有 $\mathcal F_\lambda(T)\le\mathbf M(T)$。对任意 $\eta>0$，在正负测度互不相交的承载集中用内正则性各取紧子集 $K_+,K_-$，正负未取质量各少于 $\eta$。两集合若非空，距离 $\delta>0$，可取
$$
\varphi(x)=\max\bigl(-1,\ 1-2\,\operatorname{dist}(x,K_+)/\delta\bigr).
$$
它在 $K_+$ 上为一、在 $K_-$ 上为负一，且当 $\lambda\ge2/\delta$ 时合法，因此给下界 $A+B-4\eta$，其中每份遗漏质量导致的最坏损失是其两倍。若某集合为空，用另一方的常符号函数即可得到同样的下界。让 $\eta\downarrow0$ 得第二个极限。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** 平面曲线的伸缩率为 $1+t\kappa$，故双侧积分保留常数项，两侧面积为 $2\varepsilon L$。正侧面积为 $\varepsilon L+(\varepsilon^2/2)\int_M\kappa\,ds$，负侧为 $\varepsilon L-(\varepsilon^2/2)\int_M\kappa\,ds$。两者之差就是 $\varepsilon^2\int_M\kappa\,ds$，交换法向时差取反。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** 对 $\varepsilon<R$，体积差为
$$
\frac{4\pi}{3}\big((R+\varepsilon)^3-(R-\varepsilon)^3\big)
=8\pi R^2\varepsilon+\frac{8\pi}{3}\varepsilon^3.
$$
另一方面球面积为 $4\pi R^2$，两个主曲率各为 $1/R$，故 $\int_M\kappa_1\kappa_2\,dA=4\pi$。代入 (36.1) 对称积分得到完全相同的一次与三次系数。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** 写 $H=\kappa_1+\kappa_2$、$K=\kappa_1\kappa_2$，则
$$
V_+=A\varepsilon+\frac{\varepsilon^2}{2}\int_M H\,dA+\frac{\varepsilon^3}{3}\int_M K\,dA,\qquad
V_-=A\varepsilon-\frac{\varepsilon^2}{2}\int_M H\,dA+\frac{\varepsilon^3}{3}\int_M K\,dA.
$$
换法向使两主曲率同时变号，$H$ 变号但 $K$ 不变；所以二次系数换号，一次和三次保持。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** 以 $\Phi_t$ 表示映射 $x\mapsto x+t\nu(x)$。按 (36.2)，$K_t\circ\Phi_t=K/((1+t\kappa_1)(1+t\kappa_2))$。与此同时，法向映射的切向 Jacobian 给 $\Phi_t^*(dA_t)=(1+t\kappa_1)(1+t\kappa_2)\,dA$，短管范围内每个因子均为正。乘积严格抵消，故 $\Phi_t^*(K_t\,dA_t)=K\,dA$。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** 面积元乘以 $s^m$，各主曲率除以 $s$，故 $j$ 次基本对称曲率积分乘以 $s^{m-j}$。同一项在 $s^{m+1}|U_{\varepsilon/s}(M)|$ 中则乘以 $s^{m+1}(\varepsilon/s)^{j+1}/\varepsilon^{j+1}=s^{m-j}$，恰与直接计算一致。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** 面积总和为 $4\pi(R_1^2+R_2^2)$，两个球面各有 Euler 示性数二，总和为四。由 (37.1) 得
$$
8\pi(R_1^2+R_2^2)\varepsilon+\frac{16\pi}{3}\varepsilon^3.
$$
短管互不相交时，也可将两个球面的外球减内球所得体积再相加，三次系数恰为每个分支的 $8\pi/3$ 相加。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** 亏格二有 $\chi=2-4=-2$，差为 $-(8\pi/3)\varepsilon^3$。这是相对于 $2A\varepsilon$ 的三次亏量，不是整个体积；足够小的 $\varepsilon$ 下正一次项占主导。另一方面距离条件给 $U_{\varepsilon_1}\subseteq U_{\varepsilon_2}$（$\varepsilon_1\le\varepsilon_2$），体积必不减；在法坐标有效时还可从积分的正 Jacobian 直接读出这一点，不能把多项式随意延到很大厚度。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** 在柱坐标的一个半平面截面，曲面由中心 $(R,0)$、半径 $r$ 的圆给出。因 $r+\varepsilon<R$，取到最近曲面点时可选相同方位角，距离变成截面内到该圆的平面距离。于是薄管截面为内外半径 $r-\varepsilon,r+\varepsilon$ 的环带。面积是 $4\pi r\varepsilon$，其相对 $\rho=R$ 的一阶矩由中心对称为零。积分 $2\pi\rho$ 即体积 $2\pi R\cdot4\pi r\varepsilon=8\pi^2Rr\varepsilon$。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** 写 $V(\varepsilon)=2A\varepsilon+B\varepsilon^3$、$B=(4\pi/3)\chi(M)$。则 $V(2\varepsilon)-2V(\varepsilon)=6B\varepsilon^3$，而 $8V(\varepsilon)-V(2\varepsilon)=12A\varepsilon$。因此
$$
\chi(M)=\frac{V(2\varepsilon)-2V(\varepsilon)}{8\pi\varepsilon^3},
\qquad A=\frac{8V(\varepsilon)-V(2\varepsilon)}{12\varepsilon}.
$$

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 取 $\varepsilon=3R/4$。对每个单球面，$\varepsilon<R$，其短管是半径 $R\pm\varepsilon$ 两球之间的壳，公式仍适用。两个中心的中点距每个中心都是 $3R/2$，因而距两个球面均为 $R/2<\varepsilon$，以它为中心的足够小开球也在两管交内。交集有正体积，故把单管体积相加会重复计算它，不能得到并集体积。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** 上界来自每层 $4^n$ 个直径 $\sqrt2\,4^{-n}$ 的方格，代价恰为 $\sqrt2$。对任意直径 $d<1$ 的覆叠集，取其中一点为心，放进半径任意略大于 $d$ 的球，由球增长上界得它的 $\mu$ 外测度至多 $100d$。单点的质量由令球半径趋零得零，故 $d=0$ 也成立。将任意覆盖的各项相加，$1=\mu(K)\le100\sum d$，取下确界和极限即可。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** 第 $n$ 层区间覆盖的 $s$ 次方代价为 $2^n4^{-ns}$，当 $s>1/2$ 趋零。反向取每个第 $n$ 层区间质量 $2^{-n}$ 的等权概率。给定长 $r$ 区间，选 $4^{-n}\le r<4^{1-n}$，它只碰到至多六个长 $4^{-n}$ 的同层网格区间，质量至多 $6\cdot2^{-n}\le6 r^{1/2}$。任何小直径覆盖的 $1/2$ 次方代价故至少 $1/6$，维数等于 $1/2$ 且相应测度为正。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** 对 Lipschitz 曲线 $\gamma$，令 $E=\gamma^{-1}(A\times B)$，逐坐标在 $E$ 上用面积公式，两个积分都为零。若 $A,B$ 未指定 Borel 性，可先用包含它们的 Borel 零测集代替，让参数原像可测。于是可测原像上的两个坐标导数都几乎处处为零，再用向量值面积公式得到交集的长度为零。用到的只是两个投影长度都为零，并没有使用自相似。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** 单位法向 $n=(n_1,n_2)$ 下的正方形宽度为 $\ell(|n_1|+|n_2|)\ge\ell$，故某角离过 $z$ 的直线至少 $\ell/2$。角上的两层后代边长为 $\ell/16$，每点离该角至多 $\sqrt2\ell/16<\ell/4$，故都离 $L$ 大于 $\ell/4$，且均在以 $z$ 为心、半径 $2\ell$ 的球内。双锥里允许的线距最多为 $2\ell/8=\ell/4$，所以后代全部在锥外。其长度至少为 $(\ell/16)/100$；除半径 $2\ell$ 即得常数 $1/3200$。两层足够，因为所需直径小于 $\ell/4$，而 $\sqrt2/16<1/4$。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** $C$ 是实线零测集，任何连通子集若含不同两点，就必须包含两点之间的正长度区间，矛盾。因此到 $K$ 的连续路径，其两个坐标各给 $C$ 的连通子集，只能恒定。反过来，在实线上删去一个总长度小于一的稠密开集，剩下的闭集可无非恒定路径，却仍有正长度并包含在一条直线中；作为平面子集，它并非纯不可整流。路径的存在和与曲线交集的测度是不同条件。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** 因为 $C+2C=[0,3]$，交换两项再除二得 $C+C/2=[0,3/2]$。投影方向的单位向量为 $(1,1/2)/\sqrt{1+1/4}$，所以实际长度为 $(3/2)/(\sqrt5/2)=3/\sqrt5$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** 按第一位分组，段值分别为 $\{0,1,5,6\}$、$\{4,5,9,10\}$、$\{20,21,25,26\}$、$\{24,25,29,30\}$。只有 $5$ 与 $25$ 各重复一次，所以不同值只有十四个。以两位为一块，得到维数上界 $\log14/\log16<1$；这只是上界，不需假设更深层没有碰撞。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** 将 $C$ 的前 $k$ 个数字拆出，
$$
4^kC=P_k+C,\qquad
P_k=\left\{3\sum_{j=1}^k \varepsilon_j4^{k-j}:\varepsilon_j\in\{0,1\}\right\}.
$$
所以 $C+4^kC$ 是 $C+C$ 的有限个平移的并。后者的数字只为 $0,3,6$，归一后每位只有三种选择，故长度为零。有限并不改变零测性，单位向量归一也不改变这个结论。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** 取 $p=5,q=6$，数字集是 $\{0,5,6,11\}$，模四分别为 $0,1,2,3$。命题 39.1 给 $T_D$ 的长度至少一，而 (39.1) 加上单位方向的归一化，给投影长度至少 $3/\sqrt{61}$。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** 可取 $q_m=2\cdot3^m$，并在 $\lambda q_m$ 附近选 $p_m\equiv1$ 或 $5\pmod6$ 的正整数。相邻允许整数的差至多四，所以在 $m$ 足够大时可选 $|p_m-\lambda q_m|\le3$。于是 $p_m/q_m\to\lambda$，且 $q_m\equiv2\pmod4$、$p_m$ 奇、二者互素。每个这样的斜率给正长度投影，但这一构造只产生可数个有理方向。可数集的角度测度为零，密度说明每个区间有点，并不估计这个区间里点集占的测度。

</div>


## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**解 40.1。** 对 $h>0$，两个长度 $L$ 的区间之差的总长度为 $2\min(h,L)$。正负 $h$ 的积分一样，故
$$
[\mathbf1_E]_{s,1}=4\left(\int_0^L h^{-s}\,dh+L\int_L^\infty h^{-1-s}\,dh\right)
=\frac{4L^{1-s}}{s(1-s)}.
$$
分数周长为一半。于是 $(1-s)P_s(E)\to2$，而一维的 $\omega_0=1$、区间 $P(E)=2$，恰与 (40.4) 一致。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**解 40.2。** 两条竖边的法向为 $\pm e_1$、各长 $b$，两条横边的法向为 $\pm e_2$、各长 $a$。所以方向变差是 $2b|\theta_1|+2a|\theta_2|$。两坐标绝对值各在整圆上的积分为四，故方向积分为 $8(a+b)=4P(E)=\kappa_2 P(E)$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**解 40.3。** 使用 $2\|u\|_1$ 的平移差上界，得到尾项至多
$$
2|S^{d-1}|\|u\|_1(1-s)\int_R^\infty r^{-1-s}\,dr
=2|S^{d-1}|\|u\|_1(1-s)R^{-s}/s.
$$
固定 $R>0$ 时它趋零；小尺度测度的总质量 $(1-s)\int_0^R r^{-s}dr=R^{1-s}$ 趋于一，并依然集中到零，因此不改变极限。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**解 40.4。** 尾项把 $|S^{d-1}|$ 换为 $\|w\|_1$ 仍趋于零，短尺度差商由 $|Du|(\mathbb R^d)$ 控制，故可用 $w\,d\theta$ 作支配积分。极限为
$$
\int_{\mathbb R^d}\left(\int_{S^{d-1}}w(\theta)|\theta\cdot\nu(x)|\,d\theta\right)d|Du|(x).
$$
内层一般依赖方向 $\nu(x)$，不再是对所有法向相同的常数。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**解 40.5。** 对 $W^{1,1}$，沿线的微积分公式在 $L^1$ 中给出 $\Delta_{r\theta}u/r=\int_0^1\partial_\theta u(\cdot+tr\theta)\,dt$（也可先对平滑近似用公式再取 $W^{1,1}$ 极限）。$L^1$ 平移连续性使右侧趋于 $\partial_\theta u$。对 $\mathbf1_{(0,1)}$，差商两段集中在端点附近，几乎处处趋于零，但 $L^1$ 范数恒为二（当 $r<1$）；所以不可能强收敛到任何 $L^1$ 函数。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**解 41.1。** 在 $r<1$，用 $\|\Delta_{r\theta}w\|_1\le r|D_\theta w|$，径向归一化积分等于一。再对 $\theta$ 积分给 $\kappa_d|Dw|$。在 $r\ge1$ 用差范数不超过 $2\|w\|_1$，径向归一化积分给 $(1-s)/s$，故产生 (41.3) 的次项。$s\ge1/2$ 时 $(1-s)/s\le1$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**解 41.2。** 卷积后的差记为 $z_j$。由 (41.2)，$\|z_j\|_1\to0$ 且 $\|\nabla z_j\|_1\to0$，因为固定 $\rho_\delta$ 的导数有有限 $L^1$ 范数。此时 $z_j$ 已在 $W^{1,1}$，可应用 (41.3)，两个上界都趋零。因此无须假设 $u_j$ 或 $u$ 本来就在 $BV$。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**解 41.3。** 由 (41.4) 对指示函数的应用，
$$
\liminf_j (1-s_j)P_{s_j}(E_j)\ge\omega_{d-1}P(E).
$$
因为 $G_s(\mathbf1_E)=2(1-s)P_s(E)$，从函数下界换到集合下界时两侧都要除以二，故 $\kappa_d$ 变为 $\omega_{d-1}$。若 $E$ 有限周长，取 $E_j=E$，由 (40.4) 正好恢复这一值。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**解 41.4。** 平移不改变核中的点差或体积。按练习 40.1，长度一的区间有 $(1-s_j)P_{s_j}(E_j)=2/s_j\to2$。不同 $j$ 的区间互不相交（端点可忽略），故两个指示函数的 $L^1$ 距离恒为二，任何子列都不是 Cauchy 列。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**解 41.5。** 各区间长度为 $2^{-k}/4$ 且彼此分开，总测度有限。对前 $N$ 个区间的两端，可在互不相交的小邻域选总幅度不超过一的光滑测试函数，分别取分布导数符号，其他端点均不在支撑内。每个端点贡献一，故周长至少 $2N$，随 $N$ 任意增大而无穷。若归一化能量存在有限下极限，§41.1 会推出该指示函数属于 $BV$，矛盾。所以极限为 $+\infty$。

</div>
