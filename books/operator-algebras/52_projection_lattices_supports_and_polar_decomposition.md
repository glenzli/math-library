# 第五十二章　弱闭代数为什么能取任意投影上确界

对一个正算子，可以先问它在哪些向量方向上完全为零；在其余方向的闭包上就得到支撑投影。这个投影不一定能用原算子的连续函数在范数下取到，但可以用有界连续函数强逼近。弱闭代数恰好保留这种极限，因此投影可以任意取上、下确界，一般元素的极分解也仍在代数内部。

## 52.1　投影的序就是子空间的包含关系

设 $M\subseteq\mathcal B(H)$ 是作用在非零 Hilbert 空间上的 von Neumann 代数，即含幺弱算子闭星子代数。由[第八章](08_operator_topologies_and_the_bicommutant.md)的双交换子定理，$M=M''$。称 $p=p^*=p^2\in M$ 为投影，它的像 $pH$ 已闭。投影之间仍使用正序 $p\le q$，即 $q-p$ 是正算子。

**命题 52.1（投影格）。** 对投影 $p,q$，$p\le q$ 当且仅当 $pH\subseteq qH$，也当且仅当 $qp=pq=p$。任意一族投影 $(p_i)_{i\in I}$ 在 $M$ 中有上确界与下确界：
$$
\bigvee_i p_i=P_{\overline{\operatorname{span}(\bigcup_i p_iH)}},
\qquad
\bigwedge_i p_i=P_{\bigcap_i p_iH},
\tag{52.1}
$$
$P_L$ 表示到闭子空间 $L$ 的正交投影。空族的上确界是 $0$，下确界是 $I_H$。对于按投影序递增的网，强算子极限是其上确界。

**证明。** 若 $p\le q$，对 $\xi=p\xi$ 有 $0\le\langle\xi,(I_H-q)\xi\rangle\le0$，从而 $(I_H-q)\xi=0$，所以 $pH\subseteq qH$。反过来，包含给 $qp=p$，取伴随给 $pq=p$，所以 $q-p$ 是一个投影，尤其为正。

因为每个 $p_i$ 与 $M'$ 中的算子交换，每个 $p_iH$ 在 $M'$ 及其伴随下不变。它们的闭线性张成与交也具有这个性质，所以到这些子空间的投影与 $M'$ 中的每个算子交换，属于 $M''=M$。子空间包含关系的顺序判据就给 (52.1)。对于递增网 $(p_\alpha)$，其像空间的并是线性子空间，因为任意两个指标有共同后继；因此在此并的任一向量上，$p_\alpha$ 最终恒等。在上确界的正交补上，每个 $p_\alpha$ 都为零。利用 $\|p_\alpha\|\le1$ 将相应的点态向量收敛推广到这两个空间的正交和，就得到强极限。

两个因子都是投影，不保证乘积也是投影：如果乘积是投影，其自伴性必给 $pq=qp$。反过来，若 $pq=qp$，$pq$ 才由乘法直接给出到 $pH\cap qH$ 的投影，而 $(I-p)(I-q)$ 投到两者之和的正交补，所以 $p\vee q=p+q-pq$。一般 $(p\vee q,p\wedge q)$ 应回到 (52.1) 的子空间定义。

## 52.2　正元的支撑与局部截断

**命题 52.2（支撑投影）。** 对 $a\in M_+$，令 $s(a)=P_{\overline{aH}}$。则 $s(a)\in M$，$\ker a=(I_H-s(a))H$。它是满足 $pa=a$ 的最小投影，自动也满足 $ap=a$。而且
$$
a(a+\varepsilon I_H)^{-1}\xrightarrow[\varepsilon\downarrow0]{\mathrm{strong}}s(a).
\tag{52.2}
$$
若 $a,b\ge0$，则 $s(a+b)=s(a)\vee s(b)$。

**证明。** 因为 $a=a^*$，$(aH)^\perp=\ker a$。记 $r_\varepsilon=a(a+\varepsilon I_H)^{-1}$。连续函数演算使它是 $M$ 中的正收缩，在 $\ker a$ 上为零。对 $a\xi$，同类函数演算给
$$
\|r_\varepsilon a\xi-a\xi\|
\le \max_{t\in\sigma(a)}\frac{\varepsilon t}{t+\varepsilon}\,\|\xi\|
\le\varepsilon\|\xi\|.
$$
所以在 $aH$ 上趋于恒等，由统一范数界在闭包上仍如此，得到 (52.2)。强闭性使极限属于 $M$。显然 $s(a)a=a$；取伴随也有 $as(a)=a$。若 $pa=a$，则 $aH\subseteq pH$，进而 $s(a)\le p$，给出最小性。

若 $(a+b)\xi=0$，则 $\langle\xi,a\xi\rangle+\langle\xi,b\xi\rangle=0$。两项都非负，所以 $a^{1/2}\xi=b^{1/2}\xi=0$，从而 $a\xi=b\xi=0$；反向直接成立。因此 $\ker(a+b)=\ker a\cap\ker b$，对其正交补用命题 52.1 即得最后一式。

## 52.3　极分解在代数内取得

**定理 52.3（von Neumann 代数中的极分解）。** 对 $x\in M$，令 $|x|=(x^*x)^{1/2}$，存在唯一 $v\in M$ 满足
$$
x=v|x|,\qquad v^*v=s(x^*x),\qquad vv^*=s(xx^*).
\tag{52.3}
$$
这里 $v$ 称为部分等距算子：它在初始空间 $(\ker v)^\perp$ 上等距，并在正交补上为零，终止空间是其像。它可由 $x(|x|+\varepsilon I_H)^{-1}$ 的强极限得到。

**证明。** 先在 $|x|H$ 上规定 $v(|x|\xi)=x\xi$。由 $\||x|\xi\|^2=\langle\xi,x^*x\xi\rangle=\|x\xi\|^2$，规定不依赖 $\xi$ 的选择，而且等距。将其延到 $\overline{|x|H}$，并在正交补取零，得到部分等距算子；它的像为 $\overline{xH}$。$|x|$ 和 $x^*x$ 的核一致，因为 $\||x|\xi\|^2=\langle\xi,x^*x\xi\rangle$ 给正元零读数的刻画。又 $\ker(xx^*)=\ker(x^*)$，而 $(xH)^\perp=\ker x^*$，故初、末空间的投影如 (52.3)。如果另一个算子也满足第一式和初始投影条件，它在 $|x|H$ 上由第一式确定，在正交补为零，所以相等。

由 (52.2) 应用于 $|x|$，
$$
x(|x|+\varepsilon I_H)^{-1}
=v\,|x|(|x|+\varepsilon I_H)^{-1}
\xrightarrow{\mathrm{strong}}v\,s(|x|)=v.
$$
左侧每项属于 $M$，故 $v\in M$。若 $x=0$，初始投影为零，构造给 $v=0$。

这个结果不只依赖 $C^*$ 恒等式。比如在 $C([-1,1])$ 中，函数 $x(t)=t$ 的正模是 $|t|$。若 $x=v|x|$ 且 $v$ 也连续，则非零的每个 $t$ 都迫使 $v(t)$ 为其符号，无法在 $0$ 连续。这个例子说明，有限矩阵中自动存在的部分等距因子，到了范数闭代数中不一定还属于原代数。

## 习题

[查看本章题解](SOLUTIONS.md#第五十二章)

<div data-mb-exercise="ch52-ex01">

**练习 52.1（不交换的两条直线）。** 在 $\mathbb C^2$ 取 $p$ 为投到 $\mathbb C e_1$ 的投影，$q$ 为投到 $\mathbb C(e_1+e_2)$ 的投影。计算 $pq$、$qp$、$p\vee q$ 和 $p\wedge q$，并说明 $pq$ 不是交投影。

</div>

<div data-mb-exercise="ch52-ex02">

**练习 52.2（投影格不满足分配律）。** 在 $\mathbb C^2$ 中，令 $p,q,r$ 分别投影到 $\mathbb C e_1$、$\mathbb C e_2$、$\mathbb C(e_1+e_2)$。计算 $p\wedge(q\vee r)$ 和 $(p\wedge q)\vee(p\wedge r)$，用结果检验分配律。

</div>

<div data-mb-exercise="ch52-ex03">

**练习 52.3（支撑的强极限不一定是范数极限）。** 设 $h\in\mathcal B(\ell^2(\mathbb N))$，$he_j=2^{-j}e_j$。求 $s(h)$，并对固定 $\varepsilon>0$ 精确计算 $\|s(h)-h(h+\varepsilon I)^{-1}\|$。若改在 $\mathcal K(\ell^2(\mathbb N))$ 中寻找满足 $ph=h$ 的投影，是否存在？

</div>

<div data-mb-exercise="ch52-ex04">

**练习 52.4（非正规矩阵的两个支撑）。** 在 $M_3(\mathbb C)$ 中取 $x=2E_{12}+3E_{23}$。计算 $|x|$、$v$、$v^*v$ 及 $vv^*$，说明哪两个坐标分别给两个支撑的正交补。

</div>

<div data-mb-exercise="ch52-ex05">

**练习 52.5（唯一性用了初始空间）。** 在 $M_2(\mathbb C)$ 中令 $x=E_{12}$。求定理 52.3 中规范的 $v$；再构造一个不同的部分等距 $w$ 满足 $x=w|x|$。说明为何只写分解等式不足以确定部分等距因子。

</div>
