# 第二十章　无穷平均等待下，观测时刻落在长区间的哪里

上一章数的是截止某时刻已经发生了多少次更新。这里改问：随便走到一个很晚的指定时刻，上一轮已经持续多久，下一轮还要等多久？在有限均值模型里，通常把这些量交给平稳巡检公式；现在平均等待无穷，年龄和余寿本身都可与观测时刻一样大，需要先用该时刻的长度作归一化。

## 20.1 找到包住观测时刻的唯一一个间隔

沿用第十九章的独立 Pareto 间隔 $X_i$，$\Pr(X_i>x)=x^{-\alpha}$ 对 $x\ge1$ 成立，$0<\alpha<1$。置 $S_0=0,\ S_n=X_1+\cdots+X_n$，$N(t)=\max\{n:S_n\le t\}$，记年龄和余寿分别为
$$
A_t=t-S_{N(t)},\qquad R_t=S_{N(t)+1}-t .
$$
令 $U(B)=\sum_{n\ge0}\Pr(S_n\in B)$ 为更新测度，含零点的单位质量。设 $\overline F$ 为单间隔的尾函数。对 Borel 子集 $I\subseteq[0,t]$ 与 $r\ge0$，
$$
\Pr(S_{N(t)}\in I,\ R_t>r)
=\int_I\overline F(t+r-v)\,U(dv).
\tag{20.1}
$$
给定一次更新在 $v\in I$，只要它后面的等待时间超过 $t+r-v$，这次更新就是 $t$ 前的最后一次，且下一次离 $t$ 超过 $r$。对更新编号求和，所数事件互斥；独立间隔给右边，连第一次等待尚未结束的情况也由 $v=0$ 纳入。

## 20.2 更新测度在整段时间上的缩放

记 $C_\alpha=\Gamma(1-\alpha)$，以及 $\phi(s)=\mathbb E e^{-sX_1}$。前一章已得 $1-\phi(s)\sim C_\alpha s^\alpha$ 当 $s\downarrow0$。定义测度 $\nu_t(B)=C_\alpha t^{-\alpha}U(tB)$。利用几何级数，
$$
\int_{[0,\infty)}e^{-sv}\,\nu_t(dv)
=\frac{C_\alpha t^{-\alpha}}{1-\phi(s/t)}
\longrightarrow s^{-\alpha}\qquad(s>0).
$$
因此对紧支撑连续测试函数，$\nu_t$ 趋于密度 $v^{\alpha-1}/\Gamma(\alpha)$ 所给的测度。可直接用概率量的 Laplace 连续性定理核对：先将 $\nu_t$ 乘 $e^{-v}$ 再除以其质量，所得概率的 Laplace 变换趋于 $(1+s)^{-\alpha}$，就是单位速率 Gamma 律。再对紧支撑函数乘回有界的 $e^v$、恢复质量，得到上述极限。这个极限测度没有原子，所以也可对区间上截断的连续函数取极限，不需先求某个特定时刻的更新密度。

## 20.3 年龄与余寿的联合极限

令 $c_\alpha=1/[\Gamma(\alpha)\Gamma(1-\alpha)]$。

**定理 20.1（无穷均值的巡检极限）。** $(A_t/t,R_t/t)$ 弱收敛到 $(A,R)$，其联合密度为
$$
f_{A,R}(a,b)=\alpha c_\alpha(1-a)^{\alpha-1}(a+b)^{-\alpha-1},
\qquad 0<a<1,\ b>0.
\tag{20.2}
$$
特别地，
$$
f_A(a)=c_\alpha a^{-\alpha}(1-a)^{\alpha-1},
\qquad
f_R(b)=c_\alpha\frac{b^{-\alpha}}{1+b}.
\tag{20.3}
$$

**证明。** 对 $0<u<1,\ b\ge0$，在（20.1）取 $I=[0,t(1-u)]$、$r=bt$。此时尾函数的自变量统一至少为 $tu$，足够大 $t$ 时可直接使用 Pareto 尾。令 $v$ 换成 $tv$，再利用上一节的测度极限，得到
$$
\Pr(A_t/t\ge u,\ R_t/t>b)
\ \longrightarrow\ c_\alpha\int_u^1 (1-a)^{\alpha-1}(a+b)^{-\alpha}\,da .
\tag{20.4}
$$
对 $b>0$，同样的计算也适用于 $u=0$，因为待积函数仍在 $v\in[0,1]$ 上有界。式（20.4）是（20.2）的联合尾；它在 $u,b$ 都趋零时给 $c_\alpha\int_0^1(1-a)^{\alpha-1}a^{-\alpha}da=1$，在 $b\to\infty$ 时趋零，所以没有概率遗漏在端点或无穷远。这些尾概率（含边际）确定联合弱极限。

对（20.2）关于 $b$ 积分，得到 $f_A$，即参数为 $1-\alpha,\alpha$ 的 Beta 密度。若对 $a$ 积分，令 $v=1-a$、$z=v/(1+b-v)$，有
$$
\int_0^1 (1-a)^{\alpha-1}(a+b)^{-\alpha-1}\,da
=\frac1{1+b}\int_0^{1/b}z^{\alpha-1}\,dz
=\frac{b^{-\alpha}}{\alpha(1+b)} ,
$$
从而得到余寿密度。两者不是两个独立的年龄尺：由（20.2），给定极限年龄 $a$ 后，余寿的尾概率为 $(a/(a+b))^\alpha$，会随当前区间已过去的时间而变化。

## 习题

<div data-mb-exercise="ch20-ex01">

**习题 20.1。** 解释式（20.1）中 $U$ 在零点的原子描述何种观测。求 $t\ge1$ 时 $\Pr(A_t/t=1)$，并说明这个点质量怎样随 $t$ 变动。

</div>

<div data-mb-exercise="ch20-ex02">

**习题 20.2。** 求 $\alpha=1/2$ 时极限年龄的累积分布函数。对任意 $0<\alpha<1$，用（20.3）求 $\lim \mathbb E(A_t/t)$。

</div>

<div data-mb-exercise="ch20-ex03">

**习题 20.3。** 从余寿密度直接算极限变量 $R$ 的 $q$ 阶矩（$q\ge0$），写明何时有限、何时发散。

</div>

<div data-mb-exercise="ch20-ex04">

**习题 20.4。** 证明极限比值 $R/A$ 与 $A$ 独立，并求该比值的尾概率。说明为什么这不等于说 $R$ 与 $A$ 独立。

</div>

<div data-mb-exercise="ch20-ex05">

**习题 20.5。** 对 $0<q<\alpha$，证明 $\mathbb E(R_t/t)^q\to\mathbb ER^q$，给出统一尾界。若 $q\ge\alpha$，对固定 $t>0$，$\mathbb E(R_t/t)^q$ 是否有限？

</div>

[本章习题解答](SOLUTIONS.md#第二十章)
