# 第十六章　临界家系的存活率，怎样读出慢变尾部

第八章的纯幂例子里，只要知道生成函数在一附近的幂次，就能推算家系留到第几代的机会。但两种家系的幂次即使相同，也可能一个比另一个多带一个对数因子；把该因子当常数，会把存活率的数量级写错。本章不再要求每步的损耗恰好是一个幂，而是把靠近灭绝时的每步损失转成一只积分时钟。这个做法还能区分同为二次阶的有限方差与对数发散方差。

## 16.1　把递推中失去的概率单独记下来

从一个祖先出发，令 $Z_n$ 为临界 Galton–Watson 过程，子代生成函数 $f(s)=\mathbb E s^\xi$，$\mathbb E\xi=1$，且 $\Pr(\xi=1)<1$。定义
$$
g(u)=1-f(1-u)=u-r(u),\qquad r(u)=f(1-u)-1+u
\qquad(0\le u\le1).
$$
临界性给出 $r(u)/u\to0$；由 $f'$ 单调且 $f'(1-)=1$，有 $r'(u)=1-f'(1-u)\ge0$。非退化的临界律必有某个 $\xi\ge2$ 的取值具有正概率，因此 $f'(1-u)<1$ 对 $0<u<1$ 成立，$r(u)>0$。另一方面 $\Pr(\xi>0)>0$ 给 $f(1-u)<1$，故 $g(u)>0$（$0<u\le1$）。

记 $q_n=\Pr(Z_n>0)$。生成函数复合给 $q_0=1$ 与 $q_{n+1}=q_n-r(q_n)$；上面的严格不等式保证它递减，而连续性迫使极限是 $r$ 的零点 $0$。这也说明最终灭绝几乎必然。若 $\xi\equiv1$，则 $r$ 恒为零，$q_n$ 恒为一，不能用接下来的时钟。

假设对某个 $0<\alpha\le1$，$r(u)$ 在零处是指数 $1+\alpha$ 的正则变化函数，即对任意 $a>0$，
$$
\frac{r(au)}{r(u)}\longrightarrow a^{1+\alpha}\quad(u\downarrow0).
$$
写 $r(u)=u^{1+\alpha}L(1/u)$；这等价于 $L(tx)/L(x)\to1$ 对每个固定 $t>0$ 成立，称为慢变。慢变并不表示 $L$ 必须趋于正常数：$(\log x)^\beta$ 对任意固定的实数 $\beta$ 都是例子。

## 16.2　换一只钟，让每代差不多走一个刻度

取一个充分小的常数 $u_*>0$，对 $0<u\le u_*$ 定义
$$
\Phi(u)=\int_u^{u_*}\frac{dv}{r(v)} .
$$
积分从当前概率算到固定上端，所以 $u$ 越小，钟上读数越大。只要 $u\le u_*$，一代的刻度变化满足
$$
1\le \Phi(u-r(u))-\Phi(u)
=\int_{u-r(u)}^u\frac{dv}{r(v)}
\le \frac{r(u)}{r(u-r(u))}.
$$
这里用的只是 $r$ 单调和区间长度为 $r(u)$。由于 $(u-r(u))/u\to1$，对任意固定 $a<1$ 且 $a>0$，充分小的 $u$ 有 $au\le u-r(u)\le u$。正则变化和单调性把 $r(u-r(u))/r(u)$ 夹在极限下界 $a^{1+\alpha}$ 与上界一之间。令 $a\uparrow1$，得到钟每步增加量趋于一。故从 $q_n$ 已落入 $u_*$ 的有限时刻起累加，得到 $\Phi(q_n)/n\to1$。

**积分的常数。** 换元 $v=uz$，
$$
\frac{r(u)}u\Phi(u)=\int_1^{u_*/u}\frac{r(u)}{r(uz)}\,dz
\longrightarrow \int_1^\infty z^{-(1+\alpha)}\,dz=\frac1\alpha.
$$
为核对这个无穷积分的极限，选 $1<p<1+\alpha$，再缩小 $u_*$ 使 $r(2v)/r(v)\ge2^p$ 对 $0<v\le u_*$ 成立。若 $2^k\le z<2^{k+1}$ 且 $uz\le u_*$，单调性和逐次加倍给 $r(uz)\ge r(u2^k)\ge 2^{kp}r(u)$。所以被积函数在积分区间上不超过 $2^p z^{-p}$，区间之外补零；这是可积的上界，允许支配收敛。由此有
$$
\Phi(u)\sim\frac{u}{\alpha r(u)},\qquad
n q_n^\alpha L(1/q_n)\longrightarrow \frac1\alpha .
\tag{16.1}
$$

固定 $a>0$ 时，$\Phi(au)/\Phi(u)\to a^{-\alpha}$。还可反过来用：若 $U_n,V_n\to0$ 且 $\Phi(U_n)/\Phi(V_n)\to b>0$，则 $U_n/V_n\to b^{-1/\alpha}$。取两个固定倍数分居 $b^{-1/\alpha}$ 两侧，利用 $\Phi$ 严格递减，就能把比值夹住。因此对固定 $t>0$，
$q_{\lfloor tn\rfloor}/q_n\to t^{-1/\alpha}$；同一证明也适用于任意整数序列 $m_n/n\to t>0$。

## 16.3　同样是二次阶，为什么还能多出一个对数

有限方差 $\sigma^2$ 时，临界性给 $\mathbb E[\xi(\xi-1)]=\sigma^2$，于是 $r(u)\sim\sigma^2u^2/2$；(16.1) 重得 $q_n\sim2/(\sigma^2n)$。二次阶也可以来自不同的子代律：对 $k\ge2$ 取 $\Pr(\xi=k)=C/k^3$，例如用 $C=1/2$，令
$$
\Pr(\xi=1)=1-C\sum_{k\ge2}k^{-2},\qquad
\Pr(\xi=0)=C\sum_{k\ge2}(k^{-2}-k^{-3}).
$$
这些数非负，总和与期望都为一，但二阶矩发散。对 $0<t<1$，
$$
f''(1-t)=\frac{C}{(1-t)^2}\sum_{k\ge2}(k^{-1}-k^{-2})(1-t)^k
=C\log(1/t)+O(1)\quad(t\downarrow0).
$$
最后一步使用 $\sum_{k\ge1}z^k/k=-\log(1-z)$，减掉的平方倒数和有界，且 $((1-t)^{-2}-1)\log(1/t)$ 也有界。由 $f'(1-)=1$，积分两次得
$r(u)=\int_0^u (u-t) f''(1-t)\,dt=(C/2)u^2\log(1/u)+O(u^2)$。
因此 $\alpha=1$ 但 $L$ 逐渐增大。把它代入 (16.1)，先取对数得 $\log(1/q_n)/\log n\to1$，再回代便有 $q_n\sim2/(Cn\log n)$。这比有限方差时少一个 $\log n$。

本章把[第八章](08_critical_branching_infinite_variance.md)的纯幂迭代推广到带慢变因子的情形；相关的存活与条件极限定理由 [R. S. Slack](https://doi.org/10.1007/BF01851004)（1968）给出。

## 习题

<div data-mb-exercise="ch16-ex01">

**16.1** 若 $\Pr(\xi=0)=\Pr(\xi=2)=1/2$，令 $y_n=1/q_n$。从精确递推证明 $y_n=n/2+\tfrac12\log n+O(1)$，不仅是 $y_n\sim n/2$。

</div>

<div data-mb-exercise="ch16-ex02">

**16.2** 对纯幂模型 $r(u)=c u^{1+\alpha}$，直接积分求 $\Phi$。将单步读数差写成显式公式，并用一阶泰勒公式验证其极限为一。

</div>

<div data-mb-exercise="ch16-ex03">

**16.3** 设 $r(u)\sim 2u^{3/2}/\log(1/u)$。用 (16.1) 找到 $q_n$ 的渐近式，包括常数。先确认 $\log(1/q_n)$ 是 $\log n$ 的几倍。

</div>

<div data-mb-exercise="ch16-ex04">

**16.4** 在第 16.3 节的子代例中取 $C=1/3$，确认零、一和更高子代的系数定义了临界律，且子代方差无穷。存活率等价于什么？

</div>

<div data-mb-exercise="ch16-ex05">

**16.5** 两个满足本章假设的临界律有 $r_1(u)/r_2(u)\to\kappa>0$，共同的正则变化指数为 $1+\alpha$。分别从单祖先开始，证明它们的第 $n$ 代存活率之比趋于 $\kappa^{-1/\alpha}$。

</div>
