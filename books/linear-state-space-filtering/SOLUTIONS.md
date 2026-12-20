# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 由命题 1.5，第一次读数前的预测均值是 $\bar m_1=-1$，预测方差是 $\bar P_1=P_0+q=3$，所以预测分布为 $\mathcal N(-1,3)$。读到 $y_1=1$ 后，有
$$
K_1=\frac{3}{3+2}=\frac35,\qquad
m_1=-1+\frac35\bigl(1-(-1)\bigr)=\frac15,\qquad
P_1=\left(1-\frac35\right)3=\frac65.
$$
滤波分布为 $\mathcal N(1/5,6/5)$。新读数的权重是 $3/5$，大于预测均值的权重 $2/5$。这里应当把读数方差 $2$ 与预测方差 $3$ 比较，而不是与过程噪声方差 $1$ 比较。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 命题 1.5 给出 $0<K_1,K_2<1$，并且这两个权重不随读数值改变。展开两步均值更新：
$$
m_2=(1-K_2)(1-K_1)m_0+(1-K_2)K_1y_1+K_2y_2.
$$
因此 $a=(1-K_2)(1-K_1)$，$b=(1-K_2)K_1$，$c=K_2$，特别地 $b>0$。又由第一步的方差公式，
$$
P_1=(1-K_1)\bar P_1
=\frac{r\bar P_1}{\bar P_1+r}=rK_1.
$$
第二步有 $\bar P_2=P_1+q$，所以
$$
\frac{K_2}{1-K_2}=\frac{\bar P_2}{r}
=K_1+\frac qr,\qquad
c-b=(1-K_2)\frac qr>0.
$$
原次序减去交换次序所得的均值之差为
$$
(by_1+cy_2)-(by_2+cy_1)
=(1-K_2)\frac qr(y_2-y_1).
$$
因此读数不等时，交换次序必改变均值。其他量固定时，差的绝对值不超过 $(q/r)|y_2-y_1|$，所以在 $q\downarrow 0$ 时趋于零。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 不能。由定义 1.1，
$$
X_2-m_0=(X_0-m_0)+W_1+W_2,\qquad E=V_1-W_2.
$$
$X_0-m_0,W_1,W_2,V_1$ 相互独立且各自均值为零。展开乘积取期望时，两个不同量相乘的各项期望都是零；唯一留下的是 $-W_2^2$ 那一项。因此
$$
\mathbb E[(X_2-m_0)E]=-\mathbb E[W_2^2]=-q\ne 0.
$$
若 $E$ 与 $X_2$ 独立，该期望必等于两个均值的乘积，即零。这条旧读数的误差中含有 $-W_2$，而第二时刻的真值中含有 $W_2$。即使误差的均值和方差都算对了，也不能把它当作命题 1.4 所要求的独立噪声。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 命题 1.5 给出 $\bar P_t=P+q$ 和 $P_t=r(P+q)/(P+q+r)$，于是
$$
P_t-P
=\frac{r(P+q)-P(P+q+r)}{P+q+r}
=\frac{rq-P^2-qP}{P+q+r}.
$$
分母为正。令分子为零，解 $P^2+qP-rq=0$。由于 $q,r>0$，$\sqrt{q^2+4rq}>q$，所以两个根中恰有一个为正：
$$
P_*=\frac{\sqrt{q^2+4rq}-q}{2}.
$$
又因为 $rq=P_*^2+qP_*$，分子可以写成 $(P_*-P)(P_*+P+q)$。第二个因子为正，所以 $0<P<P_*$ 时 $P_t>P$，$P=P_*$ 时持平，$P>P_*$ 时 $P_t<P$。反例 1.7 中持平的参数 $q=1,r=2$ 对应的阈值正是 $1$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 记 $D=P_s+q+r>0$。要回看 $X_s$，将下一条读数写成 $Y_{s+1}=X_s+(W_{s+1}+V_{s+1})$。依定义 1.1，括号中的和独立于 $(X_s,Y_{1:s})$，并由命题 1.3 服从 $\mathcal N(0,q+r)$。所以在给定前 $s$ 条读数后，仍可用命题 1.4 对 $X_s$ 更新。它在全部 $s+1$ 条读数下的条件分布是
$$
\mathcal N\left(
m_s+\frac{P_s}{D}(y_{s+1}-m_s),\
\frac{P_s(q+r)}{D}
\right).
$$
要估计的若是 $X_{s+1}$，则由命题 1.5，先把预测方差加到 $P_s+q$，再用误差方差为 $r$ 的读数更新。$X_{s+1}$ 在同一组读数下的条件分布是
$$
\mathcal N\left(
m_s+\frac{P_s+q}{D}(y_{s+1}-m_s),\
\frac{(P_s+q)r}{D}
\right).
$$
记第一个分布的方差为 $P_{s\mid s+1}$。因为 $D>q+r$，所以 $P_{s\mid s+1}<P_s$。比较两个时刻在相同读数下的方差，有
$$
P_{s+1}-P_{s\mid s+1}
=\frac{(P_s+q)r-P_s(q+r)}{D}
=\frac{q(r-P_s)}{D}.
$$
这里 $s\ge 1$，所以 $P_s$ 是至少用过一条读数后的方差。由命题 1.5，$P_s=r\bar P_s/(\bar P_s+r)<r$。上式因此为正，得到 $P_{s\mid s+1}<P_{s+1}$。这项比较用的是同一组读数，却比较了两个不同的温差随机变量。

</div>
