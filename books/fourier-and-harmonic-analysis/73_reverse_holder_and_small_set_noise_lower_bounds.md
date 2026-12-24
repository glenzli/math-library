# 第七十三章　反向 Hölder 与小集合噪声联合概率下界

第71章用通常超收缩得到了小集合间联合概率的上界，而上界无法说明给定相关噪声是否仍能以某个可量化的概率到达另一个不同小集合。本章运用上一章的反向超收缩和一个负指数形式的 Hölder 不等式建立下界。它只依赖两个集合的质量而不依赖集合的形状或立方体维数，还允许针对明显不相等的两份质量优化参数。

## 73.1 负指数的反向 Hölder

设 $f\ge0$、$g>0$ 为有限概率空间的实函数，取 $0<p<1$，令 $p'=p/(p-1)<0$。虽然 $p,p'$ 不组成通常的 Banach 范数指数对，但仍有

$$
\boxed{\mathbb E(fg)\ge M_p(f)M_{p'}(g).}
$$

证明：对 $0<p<1$，$1/p$ 和 $1/(1-p)$ 均大于一，是通常的 Hölder 共轭指数。写成乘积

$$
\mathbb E f^p=\mathbb E[(fg)^p g^{-p}]
\le(\mathbb E fg)^p(\mathbb E g^{-p/(1-p)})^{1-p}.
$$

其中负指数 $-p/(1-p)$ 恰为 $p'$。取 $1/p$ 次幂并整理，

$$
M_p(f)\le\mathbb E(fg)(\mathbb E g^{p'})^{(1-p)/p}
=\frac{\mathbb E(fg)}{M_{p'}(g)}.
$$

因 $g>0$ 在有限空间，相关平均有限且严格正，可以乘回去得到反向不等式。若 $f\equiv0$ 则显然成立；其他非负 $f$ 中允许有零值。

## 73.2 两个小集合的双参数下界

令 $X$ 在 $\Omega_n$ 均匀，$Y$ 条件于 $X$ 进行逐坐标相关噪声，参数为 $0<\rho<1$。给定非空集合 $A,B$，令 $\alpha=\mathbb P(A)>0,\beta=\mathbb P(B)>0$。有

$$
\mathbb P(X\in A,Y\in B)=\mathbb E[\mathbf1_A(X)T_\rho\mathbf1_B(X)].
$$

由于 $B$ 非空且 $\rho<1$，$T_\rho\mathbf1_B$ 严格正，因此可用反向 Hölder。取 $p_1,p_2\in(0,1)$，令 $p_1'=p_1/(p_1-1)<0$，则

$$
\mathbb P(X\in A,Y\in B)
\ge M_{p_1}(\mathbf1_A)M_{p_1'}(T_\rho\mathbf1_B).
$$

若参数满足

$$
\rho^2\le(1-p_1)(1-p_2),
$$

则 $\rho\le\sqrt{(1-p_2)/(1-p_1')}$，因为 $1-p_1'=1/(1-p_1)$。由第72章的反向超收缩（已推广到非负输入），

$$
M_{p_1'}(T_\rho\mathbf1_B)\ge M_{p_2}(\mathbf1_B).
$$

所以

$$
\boxed{\mathbb P(X\in A,Y\in B)\ge\alpha^{1/p_1}\beta^{1/p_2}.}
$$

一个对称选择为 $p_1=p_2=1-\rho$，使条件恰好取等，因此

$$
\mathbb P(X\in A,Y\in B)\ge(\alpha\beta)^{1/(1-\rho)}.
$$

在 $\rho=0$，输出独立，概率严格等于 $\alpha\beta$，与此式按 $\rho=0$ 直接代入一致。若集合为空，则联合概率为零，非空假设只是保证反向 Hölder 中的严格正输出。$\rho=1$ 时可能有不交的两个非空集合，联合概率为零，故不能要求一个普遍严格正的质量下界。

## 73.3 不对称质量时的最优指数选择

若 $0<\alpha,\beta<1$，记 $A_0=\log(1/\alpha)>0$、$B_0=\log(1/\beta)>0$。要使上述下界尽可能大，只需最小化

$$
\frac{A_0}{p_1}+\frac{B_0}{p_2},
\qquad 0<p_1,p_2<1,\quad (1-p_1)(1-p_2)\ge\rho^2.
$$

因目标关于每个正指数递减，最优可限制在约束等号上（若严格不等，就可稍增某个指数从而降低目标）。令 $u=1-p_1$，$1-p_2=\rho^2/u$，则 $\rho^2<u<1$，目标化为

$$
h(u)=\frac{A_0}{1-u}+\frac{B_0u}{u-\rho^2}.
$$

在两端它趋于无穷，导数及二阶导数为

$$
h'(u)=\frac{A_0}{(1-u)^2}-\frac{B_0\rho^2}{(u-\rho^2)^2},
\qquad
h''(u)=\frac{2A_0}{(1-u)^3}+\frac{2B_0\rho^2}{(u-\rho^2)^3}>0.
$$

唯一零点满足 $\sqrt{A_0}(u-\rho^2)=\rho\sqrt{B_0}(1-u)$，求得

$$
u_*=\frac{\rho^2\sqrt{A_0}+\rho\sqrt{B_0}}{\sqrt{A_0}+\rho\sqrt{B_0}},
$$

它确实位于 $(\rho^2,1)$ 内。相应指数为

$$
p_1=\frac{(1-\rho^2)\sqrt{A_0}}{\sqrt{A_0}+\rho\sqrt{B_0}},
\qquad
p_2=\frac{(1-\rho^2)\sqrt{B_0}}{\sqrt{B_0}+\rho\sqrt{A_0}}.
$$

所以最优双参数下界为

$$
\boxed{\mathbb P(X\in A,Y\in B)\ge
\exp\left[-\frac{A_0+B_0+2\rho\sqrt{A_0B_0}}{1-\rho^2}\right].}
$$

若 $A_0=B_0$，它就是对称选择的界；两者差异越大，不对称参数越可能改善结果。这里的“最优”指的是在已证明的双参数族中选择最强的下界，不意味着对给定 $\alpha,\beta$ 所有集合的真实最小联合概率一定达到这个数值。若任一集合为全空间，联合概率恰为另一集合的质量，直接使用该等式即可。

## 73.4 和超收缩上界配合

对 $\rho\in[0,1)$，第71章和本章的对称参数选择合在一起给出

$$
(\alpha\beta)^{1/(1-\rho)}
\le\mathbb P(X\in A,Y\in B)
\le(\alpha\beta)^{1/(1+\rho)}.
$$

对 $B=A$ 且 $\alpha>0$，除以 $\alpha$ 后有

$$
\alpha^{(1+\rho)/(1-\rho)}
\le\mathbb P(Y\in A\mid X\in A)
\le\alpha^{(1-\rho)/(1+\rho)}.
$$

以相反固定符号的两个子立方体为例：在同样的 $r$ 个坐标上，$A$ 要求符号为正，$B$ 要求符号为负，其他坐标自由。两者质量均为 $2^{-r}$，从 $A$ 噪声转移到 $B$ 恰要求固定坐标全部翻转，故精确联合概率为

$$
2^{-r}\left(\frac{1-\rho}{2}\right)^r.
$$

例如 $r=4,\rho=1/2$ 时，精确值为 $2^{-4}(1/4)^4=2^{-12}$，下界为 $(2^{-8})^2=2^{-16}$，上界为 $(2^{-8})^{2/3}=2^{-16/3}$。这说明维数自由的界为不同形状提供普遍保障，而特定事件的精确概率需由其坐标结构计算。

## 73.5 习题

<div data-mb-exercise="ch73-ex01">

从通常 Hölder 不等式证明反向形式 $\mathbb E(fg)\ge M_p(f)M_{p'}(g)$，解释非负 $f$ 允许有零值而 $g$ 需要严格正。

</div>

<div data-mb-exercise="ch73-ex02">

使用第72章的反向超收缩证明双参数联合概率下界，对称选择还原 $(\alpha\beta)^{1/(1-\rho)}$。

</div>

<div data-mb-exercise="ch73-ex03">

对于不同大小的两非平凡集合，优化双参数下界，证明 73.3 的最优指数与指数表达式。

</div>

<div data-mb-exercise="ch73-ex04">

若 $\rho=1/2,\alpha=2^{-9},\beta=2^{-1}$，计算对称下界与不对称优化下界，并比较强弱。

</div>

<div data-mb-exercise="ch73-ex05">

计算相反固定符号的 $r$ 维约束子立方体间的联合概率，特别验证 $r=4,\rho=1/2$ 时的上下界。说明 $\rho=0,1$ 两个端点为何不同。

</div>

[本章习题解答](SOLUTIONS.md#第七十三章)
