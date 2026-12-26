# 第一章　矩阵 Volterra 核怎样记录传递顺序

一个分量先接收另一个分量的输入，随后又把自己的读数送回去。把这种相互传递写成积分方程时，迭代一次只沿一条边走，迭代两次才读到回路。若观察时刻为 $t$，两次传递只能使用 $s\le r\le t$ 的时刻。这个时间次序同时决定矩阵乘积的先后和随迭代层数缩小的积分区间。

## 1.1 在三角区域上连起两次传递

设 $T>0$，$d\ge1$ 为整数，$X=C([0,T];\mathbb C^d)$。对向量用最大模范数，对矩阵用相应的最大绝对行和范数，从而 $\|Av\|\le\|A\|\|v\|$ 和 $\|AB\|\le\|A\|\|B\|$。对 $X$ 用 $\|u\|_\infty=\max_{0\le t\le T}\|u(t)\|$。逐分量的一致极限给出 $X$ 的完备性。记

$$
\mathcal T_T=\{(t,s):0\le s\le t\le T\}.
$$

对连续矩阵核 $K:\mathcal T_T\to\mathbb C^{d\times d}$，定义

$$
(V_Ku)(t)=\int_0^t K(t,s)u(s)\,ds.
$$

比较 $t$ 与 $t'$ 的积分时，可先在两个区间的公共部分用 $K$ 的一致连续性控制差，再用积分长度的差控制多出的一段。因此 $V_Ku$ 连续。若 $M=\max_{\mathcal T_T}\|K(t,s)\|$，则 $\|V_K\|\le MT$。

对于两个这样的核 $K,L$，定义

$$
(K\diamond L)(t,s)=\int_s^t K(t,r)L(r,s)\,dr.
$$

这个核连续，例如令 $r=s+(t-s)y$，便把积分写成在 $0\le y\le1$ 上对连续函数取积。因被积矩阵与向量连续且有界，将有限三角积分换序，得到

$$
\begin{aligned}
(V_KV_Lu)(t)
&=\int_0^t K(t,r)\int_0^r L(r,s)u(s)\,ds\,dr\\
&=\int_0^t\left(\int_s^t K(t,r)L(r,s)\,dr\right)u(s)\,ds
=(V_{K\diamond L}u)(t).
\end{aligned}
$$

较早一段上的 $L(r,s)$ 先作用，较晚一段上的 $K(t,r)$ 乘在左边。对三个核同样换序，将两个括号次序都写为 $s\le r_1\le r_2\le t$ 上按固定次序相乘的积分，所以 $\diamond$ 结合。这里全程保留矩阵因子的次序。

## 1.2 预解核的存在与误差

令 $K_1=K$，$K_{n+1}=K\diamond K_n$。由结合律也有 $K_{n+1}=K_n\diamond K$。交换积分顺序的公式归纳给出 $V_{K_n}=V_K^n$。

**定理 1.1（矩阵 Volterra 预解核）。** 对任意 $f\in X$，方程 $u=f+V_Ku$ 有唯一解。级数 $R=\sum_{n=1}^{\infty}K_n$ 在三角域上一致收敛，且 $u=f+V_R f$。对任意整数 $N\ge0$，令 $u_N=\sum_{n=0}^N V_K^n f$，则

$$
\|u-u_N\|_\infty\le
\|f\|_\infty e^{MT}\frac{(MT)^{N+1}}{(N+1)!}.
$$

**证明。** 首项满足 $\|K_1(t,s)\|\le M$。若已知

$$
\|K_n(t,s)\|\le M^n\frac{(t-s)^{n-1}}{(n-1)!},
$$

则在递推式中用 $\|K(t,r)\|\le M$，把 $M^{n+1}(r-s)^{n-1}/(n-1)!$ 从 $s$ 积到 $t$，得到下一项的估计。于是 $\sum_{n\ge1}K_n$ 一致绝对收敛，且 $\|V_K^n\|\le(MT)^n/n!$，后一界由积分 $\int_0^t(t-s)^{n-1}\,ds=t^n/n$ 得到。

由一致收敛，$R$ 连续，且 $V_Rf=\sum_{n\ge1}V_K^n f$。对有限和有 $(I-V_K)u_N=f-V_K^{N+1}f$，右端趋于 $f$。同时 $V_K$ 有界，故极限 $u=f+V_Rf$ 是解。若 $w=V_K w$，则 $w=V_K^n w$ 对每个 $n\ge1$ 成立，由范数界令 $n\to\infty$，得 $w=0$，从而解唯一。

写剩余项的指标为 $n=N+1+j$，并用 $(N+1+j)!\ge(N+1)!j!$，得 $\sum_{n>N}(MT)^n/n!\le e^{MT}(MT)^{N+1}/(N+1)!$，于是有所述误差。$\square$

同一估计也允许对 $K\diamond R$ 逐项积分，因为左乘 $K$ 后的积分范数至多 $MT$ 乘以被积核的统一误差。右乘同理，所以

$$
R=K+K\diamond R=K+R\diamond K.
$$

这个等式处理的是同一个 $K$ 的各次迭代，任意两个矩阵核的 $\diamond$ 乘积仍依赖顺序。

## 1.3 先改变哪个分量会改变终点

**例 1.2（恒定耦合）。** 取常值核 $K(t,s)=A$，其中

$$
A=\begin{pmatrix}0&2\\-1&0\end{pmatrix},\qquad f(t)=\binom10.
$$

直接迭代得 $V_K^n f(t)=t^n A^n f(0)/n!$。因为 $A^2=-2I$，把偶数项与奇数项分别求和，得到

$$
u(t)=\binom{\cos(\sqrt2\,t)}{-\sin(\sqrt2\,t)/\sqrt2}.
$$

即使 $2T\ge1$，定理的阶乘估计仍保证级数收敛。

**例 1.3（交换两个脉冲）。** 令 $E_{ij}$ 为仅在第 $i$ 行第 $j$ 列取一的矩阵单位。设 $\alpha(t)=6t(1-t)$ 在 $[0,1]$ 上取此值，其余处为零，设 $\beta(t)=\alpha(t-1)$，在 $[1,2]$ 上非零。两个脉冲都连续且积分为一。在 $[0,2]$ 上取 $K(t,s)=\alpha(s)E_{12}+\beta(s)E_{21}$，令 $f(t)=x$ 为常向量。方程可微分为 $u'(t)=K(t,t)u(t)$、$u(0)=x$，反过来积分也得到原方程。

在第一段，第二分量常值，故 $u(1)=(I+E_{12})x$。在第二段，第一分量常值，故 $u(2)=(I+E_{21})(I+E_{12})x$。若把两种耦合交换时间，终点则为 $(I+E_{12})(I+E_{21})x$。例如 $x=(1,0)^{\mathsf T}$ 时，两个终点分别为 $(1,1)^{\mathsf T}$ 和 $(2,1)^{\mathsf T}$。两种情况的各矩阵系数总积分相同，分量接收输入的时间却不同。

## 习题

<div data-mb-exercise="integral-systems-01-01">

**1.1** 令 $T=1$、$K(t,s)=3E_{12}$、$f(t)=(0,1)^{\mathsf T}$。计算 $\|V_K\|$、$V_K^2$ 和方程的精确解。

</div>

<div data-mb-exercise="integral-systems-01-02">

**1.2** 对常矩阵 $A$ 及任意连续 $f$，求常值核 $K(t,s)=A$ 的预解核。写出 $A^2=0$ 时的简化表达式并核验方程。

</div>

<div data-mb-exercise="integral-systems-01-03">

**1.3** 给同一核 $K$ 配置两个右端 $f,g$。证明其解满足 $\|u_f(t)-u_g(t)\|\le e^{Mt}\max_{0\le s\le t}\|f(s)-g(s)\|$。当 $d=1$ 且 $K=M>0$ 时给出达到上界的右端。

</div>

<div data-mb-exercise="integral-systems-01-04">

**1.4** 在 $[0,1]$ 上取常值核 $K=E_{12}$、$L=E_{21}$。分别求 $K\diamond L$ 与 $L\diamond K$，并计算两个复合算子在常向量 $e_1=(1,0)^{\mathsf T}$ 上的作用。

</div>

<div data-mb-exercise="integral-systems-01-05">

**1.5** 在例 1.3 中，将第一个脉冲的积分改成任意实数 $a$，第二个脉冲的积分改成任意实数 $b$。分别求两个次序的终点矩阵，并给出对所有初值终点相等的充要条件。

</div>
