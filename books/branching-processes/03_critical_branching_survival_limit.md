# 第三章　临界家系还能坚持多少代

平均一个人留下一位子代，代代如此，似乎每一代都应维持一人的规模。若子代数真恒为一，这个判断没错。可是换成各有一半概率生零个或两个，家系最终就会灭绝，同时第 $n$ 代的人数期望仍是 $1$。平均数掩盖了两个相反的变化：到得了这一代的家系越来越少，而那些还在延续的家系，人数反而越来越多。

## 3.1 存活概率离零有多远

仍用[第一章](01_introduction_to_branching_processes.md)的单祖先过程。设子代数 $X$ 的均值为 $1$，且 $0<\sigma^2=\operatorname{Var}(X)<\infty$。记 $f(s)=\mathbb E[s^X]$、$u_n=\mathbb P(Z_n>0)$，并在 $0\le u\le1$ 上写
$$
g(u)=1-f(1-u),\qquad a=\frac{\sigma^2}{2}.
$$
第一章命题 1.5 给出 $u_0=1,\ u_{n+1}=g(u_n)$。同章命题 1.9 说明 $u_n\downarrow0$，因为有限正方差排除了恰有一个子代的确定性情形。每个有限 $n$ 上 $u_n>0$：沿第一位子代的编号一直往下走，前 $n$ 位个体各自至少有一个子代的概率为 $\mathbb P(X\ge1)^n>0$。

**引理 3.1（接近零时的一步衰减）。** 在上述条件下，
$$
g(u)=u-au^2+o(u^2)\qquad(u\downarrow0),
$$
并且对每个 $u\in(0,1]$ 都有 $0<g(u)\le u$。

**证明。** 对 $0<u<1$ 和整数 $k\ge2$，应用二阶积分余项，
$$
\frac{(1-u)^k-1+ku}{u^2}
=\int_0^1(1-t)k(k-1)(1-tu)^{k-2}\,dt .
$$
该值非负且不超过 $k(k-1)/2$，当 $u\downarrow0$ 时趋于 $k(k-1)/2$。$k=0,1$ 时左边恒零，按零处理即可。因 $X$ 有二阶矩，对 $k$ 以 $\mathbb P(X=k)$ 加权后可用支配收敛。利用 $\mathbb E X=1$ 和 $\mathbb E[X(X-1)]=\sigma^2$，得到 $\{f(1-u)-1+u\}/u^2\to a$。余项非负还说明 $0<u<1$ 时 $g(u)\le u$；在 $u=1$ 时，这个上界由 $g(1)=1-f(0)\le1$ 得到。严格正性来自 $\mathbb P(X\ge1)>0$，在 $X\ge1$ 上有 $1-(1-u)^X\ge u>0$。

直接从 $u_n-u_{n+1}$ 很难读出经过许多代的衰减。这个差和 $u_n^2$ 同阶，改看倒数，平方就会被分母抵消。

**定理 3.2（临界存活概率）。** 在引理 3.1 的模型下，
$$
n\,\mathbb P(Z_n>0)\longrightarrow \frac2{\sigma^2}.
\tag{3.1}
$$

**证明。** 由引理 3.1 和 $u_n\to0$，有 $u_{n+1}/u_n\to1$。于是
$$
\frac1{u_{n+1}}-\frac1{u_n}
 = \frac{u_n-u_{n+1}}{u_n^2}\frac{u_n}{u_{n+1}}\longrightarrow a.
$$
对 $n$ 项增量取平均，仍趋于 $a$：固定有限的前缀除以 $n$ 后趋零，后续每项都可同 $a$ 任意接近。这些增量加起来正好是 $u_n^{-1}-1$，故 $1/(nu_n)\to a>0$。取倒数得到式（3.1）。

**例题 3.3（零个或两个，分别一半）。** 此时 $f(s)=(1+s^2)/2$、$\sigma^2=1$，递推恰为 $u_{n+1}=u_n-u_n^2/2$。最初三个非初始存活概率为 $1/2,3/8,39/128$。虽然后几步看似在按某个固定比例缩小，但后期真正的规律是 $u_n\sim2/n$。与平均子代数小于一的例子不同，此处连续两代的存活概率之比趋于一。

## 3.2 只看存活家系，人数为什么是线性尺度

沿用[第二章](02_supercritical_branching_growth.md)命题 2.1 的逐代条件矩计算；那个计算只需要子代数有二阶矩，不需要均值大于一。此处直接得到 $\mathbb E[Z_{n+1}\mid\mathcal F_n]=Z_n$ 以及 $\operatorname{Var}(Z_{n+1}\mid\mathcal F_n)=\sigma^2 Z_n$。从 $Z_0=1$ 归纳，$\mathbb E Z_n=1$；再用
$\mathbb E Z_{n+1}^2=\mathbb E Z_n^2+\sigma^2\mathbb E Z_n$，得 $\mathbb E Z_n^2=1+n\sigma^2$。条件于存活，
$$
\mathbb E[Z_n\mid Z_n>0]=1/u_n,\qquad
\mathbb E[Z_n^2\mid Z_n>0]=(1+n\sigma^2)/u_n.
$$
由式（3.1），第一式除以 $n$ 趋于 $a$，第二式除以 $n^2$ 趋于 $2a^2$。因此条件方差除以 $n^2$ 趋于 $a^2$：存活群体的规模涨到线性尺度，彼此之间的波动也仍在同一个尺度。

## 3.3 从生成函数读出条件分布

矩的计算给出量级，却不能单靠前两个矩认出分布。第一章只在 $s=0$ 上迭代生成函数以寻找灭绝概率。要看到规模，改用靠近 $1$、会随 $n$ 移动的试探点 $s=e^{-t/n}$。

**定理 3.4（临界存活者的规模极限）。** 在引理 3.1 的模型下，给定 $Z_n>0$，$Z_n/n$ 的分布在 $n\to\infty$ 时趋于均值为 $a=\sigma^2/2$ 的指数分布。即对每个 $x\ge0$，
$$
\mathbb P(Z_n/n\le x\mid Z_n>0)\longrightarrow 1-e^{-x/a}.
\tag{3.2}
$$

**证明。** 记 $F_j(s)=\mathbb E[s^{Z_j}]$，约定 $0^0=1$。按祖先的子代数分组，各子树独立，所以 $F_{j+1}(s)=f(F_j(s))$、$F_0(s)=s$。由 $g(u)=1-f(1-u)$，得 $1-F_n(s)=g^{\circ n}(1-s)$。

对固定 $t>0$，令 $u_{j,n}=g^{\circ j}(1-e^{-t/n})$，其中 $0\le j\le n$、$n\ge1$。引理 3.1 保证 $0<u_{j,n}\le u_{0,n}\to0$。由同一引理，
$$
d(u)=\frac1{g(u)}-\frac1u
     =\frac{u-g(u)}{u^2}\frac u{g(u)}
     \longrightarrow a\qquad(u\downarrow0).
$$
因为一整列迭代都不超过 $u_{0,n}$，所以 $\max_{j<n}|d(u_{j,n})-a|\to0$。累加这些倒数差，
$$
\frac1{n u_{n,n}}=\frac1{n(1-e^{-t/n})}+\frac1n\sum_{j=0}^{n-1}d(u_{j,n})
\longrightarrow t^{-1}+a.
$$
再按条件取期望，并用 $F_n(0)=1-u_n$，得到
$$
\mathbb E[e^{-t Z_n/n}\mid Z_n>0]
 =\frac{F_n(e^{-t/n})-F_n(0)}{u_n}
 =1-\frac{u_{n,n}}{u_n}
 \longrightarrow \frac1{1+at}.
\tag{3.3}
$$
在 $t=0$ 时两个端点都等于一。而对密度 $a^{-1}e^{-x/a}$（$x>0$）的指数变量 $E$，直接积分也有 $\mathbb E[e^{-t E}]=(1+at)^{-1}$。

为从式（3.3）得到式（3.2），在各自的条件概率律下令 $Y_n=e^{-Z_n/n}\in[0,1]$，并记 $Y=e^{-E}$。已知 $\mathbb E Y_n^k\to\mathbb E Y^k$ 对每个非负整数 $k$ 成立，所以积分任意多项式都收敛。这里可用一个直接的多项式逼近：对连续 $\varphi:[0,1]\to\mathbb R$，取 $B_j$ 服从 $\operatorname{Bin}(j,y)$（参数为 $y\in[0,1]$）。函数 $p_j(y)=\mathbb E\varphi(B_j/j)$ 是 $y$ 的多项式。给定 $\eta>0$，在 $|B_j/j-y|<\eta$ 时，$\varphi$ 值差至多为其一致连续模 $\omega(\eta)$；其余事件的概率由方差和 Chebyshev 不等式至多为 $1/(4j\eta^2)$。因此
$$
\sup_y|p_j(y)-\varphi(y)|\le \omega(\eta)+2\|\varphi\|_\infty/(4j\eta^2).
$$
先令 $j\to\infty$，再令 $\eta\downarrow0$，得到一致逼近。故 $\mathbb E\varphi(Y_n)\to\mathbb E\varphi(Y)$。对任意 $x>0$，用过渡区间宽度趋零的分段线性连续函数，从上、下夹住 $\mathbf1_{[e^{-x},1]}$；$Y$ 在 $e^{-x}$ 处没有原子，夹逼即给出 $\mathbb P(Y_n\ge e^{-x})\to\mathbb P(Y\ge e^{-x})$。这是式（3.2）。在 $x=0$，两边都为零。

这里的图景与第二章的超临界增长不同：临界过程最终灭绝，条件样本每次都换成「这一代还存活」的家系；这里没有在一个固定的正概率永存事件上取路径极限。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1**　若 $p_k=2^{-k-1}$（$k\ge0$），求 $f,g$，以及每个 $n\ge0$ 的存活概率和给定存活的代人数分布。用确切概率检验定理 3.2 的常数。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2**　若 $p_0=2/3,\ p_3=1/3$，其余概率为零，求 $a$、$n\,\mathbb P(Z_n>0)$ 的极限，以及给定第 $n$ 代存活，第 $n$ 代人数大于 $2n$ 的概率极限。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3**　在定理 3.2 的条件下，改用固定正整数 $k$ 位独立祖先，记第 $n$ 代总人数为 $Z_n^{[k]}$。求 $n\mathbb P(Z_n^{[k]}>0)$ 的极限，并证明给定存活时，总人数除以 $n$ 仍有式（3.2）的极限分布。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4**　在定理 3.2 的条件下，令 $T$ 为第一个空代的代数。证明 $\mathbb E T=+\infty$，虽然 $T<\infty$ 几乎必然。是否每一个正分数矩也都发散？判断 $\mathbb E T^r$ 对 $r>0$ 的有限性。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5**　若子代数恒等于 $1$，求 $u_n$ 与给定存活的 $Z_n/n$ 的分布极限。指出引理 3.1 在此仍能给出什么，定理 3.2 的证明在哪里不再适用。

</div>
