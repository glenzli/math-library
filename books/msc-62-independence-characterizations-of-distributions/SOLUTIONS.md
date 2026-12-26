# 习题解答

## 第一章　和与差同时独立时，原变量是什么分布

<div data-mb-solution="independence-01-covariance-answer" data-mb-for="independence-01-covariance">

**练习 1.1 解。** $S$ 的均值为 $1+(-2)=-1$，$D$ 的均值为 $1-(-2)=3$。由于原变量独立，两个方差都是 $4+1=5$，而协方差为 $4-1=3$，因此相关系数为 $3/5$。把 $Y$ 的方差改为 $4$ 后，两个均值保持原值，两个方差都变为 $8$，协方差和相关系数均为零。由于 $(S,D)$ 是联合正态，第二种情形下二者独立。

</div>

<div data-mb-solution="independence-01-rademacher-answer" data-mb-for="independence-01-rademacher">

**练习 1.2 解。** 原来的四个符号组合等概率，分别给出 $(S,D)=(2,0),(0,2),(0,-2),(-2,0)$，各自的概率都是 $1/4$。两个均值为零，且四种结果都满足 $SD=0$，所以协方差为零。然而 $\mathbb P(S=0,D=0)=0$，而 $\mathbb P(S=0)\mathbb P(D=0)=(1/2)(1/2)=1/4$。所以不相关而不独立。

</div>

<div data-mb-solution="independence-01-nonzero-answer" data-mb-for="independence-01-nonzero">

**练习 1.3 解。** 若 $f$ 或 $g$ 在某点 $u$ 取零，令 $r=u/2$。由（1.4）对应的一式，$f(r)$ 或 $g(r)$ 至少有一个为零。重复应用这个推论，就得到对每个正整数 $j$，至少一个函数在 $u/2^j$ 取零。由于两个函数在零点连续且函数值都等于一，存在零点的一个共同邻域，其中两个函数均非零。$u/2^j$ 最终进入这个邻域，产生矛盾。倍增式只用了独立性与特征函数，所以这里无需二阶矩。

</div>

<div data-mb-solution="independence-01-scaled-answer" data-mb-for="independence-01-scaled">

**练习 1.4 解。** 令 $X'=aX,Y'=bY$，它们保持独立且仍有有限二阶矩。由定理 1.1，所问的独立性恰等价于 $X',Y'$ 正态且方差相同。因 $a,b$ 非零，原变量的正态性与相应缩放后的正态性等价，包括方差为零的情形。因此充要条件是 $X,Y$ 各为正态且 $a^2\operatorname{Var}(X)=b^2\operatorname{Var}(Y)$。在给定数值下，$4\cdot9=9\operatorname{Var}(Y)$，故 $\operatorname{Var}(Y)=4$。

</div>

<div data-mb-solution="independence-01-input-answer" data-mb-for="independence-01-input">

**练习 1.5 解。** $X+Y=U$、$X-Y=V$，所以和与差独立。$X,Y$ 的联合取值为 $(1,0),(0,1),(0,-1),(-1,0)$，各有概率 $1/4$。于是原变量的均值都为零，且积恒为零，故不相关。另一方面，$\mathbb P(X=Y=0)=0$，两者各自为零的概率都是 $1/2$，所以原变量不独立。它们都是非退化离散变量，均不服从正态分布。该例说明和与差独立仍需和原变量独立一起使用，才能应用刻画。

</div>

## 第二章　总和与份额独立时，原密度是什么形状

<div data-mb-solution="independence-02-gamma-beta-answer" data-mb-for="independence-02-gamma-beta">

**练习 2.1 解。** 共同速率下，$S\sim\operatorname{Gamma}(5,4)$、$U\sim\operatorname{Beta}(2,3)$，且相互独立。因 $B(2,3)=\int_0^1u(1-u)^2\,\mathrm du=1/12$，$U$ 的密度为 $12u(1-u)^2$（$0<u<1$）。于是
$$
\mathbb P(U\le1/2)
=12\left[\frac{u^2}{2}-\frac{2u^3}{3}+\frac{u^4}{4}\right]_{0}^{1/2}
=\frac{11}{16}.
$$

</div>

<div data-mb-solution="independence-02-unequal-rate-answer" data-mb-for="independence-02-unequal-rate">

**练习 2.2 解。** 两条指数密度代入（2.1）得到 $H(s,u)=3s e^{-s}e^{-2su}$，其中 $s>0,0<u<1$。对固定的 $s$ 除以在 $u\in(0,1)$ 上的积分，得到条件密度
$$
\frac{2s e^{-2su}}{1-e^{-2s}}.
$$
积分到 $1/2$ 给出 $(1-e^{-s})/(1-e^{-2s})=1/(1+e^{-s})$。这个概率随 $s$ 严格变化，而 $S$ 的边际密度在 $s>0$ 上为正，所以 $U$ 与 $S$ 不独立。

</div>

<div data-mb-solution="independence-02-support-answer" data-mb-for="independence-02-support">

**练习 2.3 解。** 给定 $s>0$，两个原读数都必须在 $(0,1)$，即 $0<su<1$ 且 $0<s(1-u)<1$。当 $0<s<1$ 时，所有 $0<u<1$ 都满足条件。若 $1<s<2$，条件变为 $1-1/s<u<1/s$。联合密度在满足这些条件的点等于 $s$，故给定任何这样的 $s$，比例在相应区间上均匀。$s=1/2$ 时，比例低于 $1/4$ 的条件概率为 $1/4$。$s=3/2$ 时，区间是 $(1/3,2/3)$，该条件概率为零。

</div>

<div data-mb-solution="independence-02-scaling-answer" data-mb-for="independence-02-scaling">

**练习 2.4 解。** 做正比例换元，$aX$ 的形状和 $X$ 相同，速率变为 $\lambda_X/a$，$bY$ 的速率变为 $\lambda_Y/b$。由于缩放保持独立，两种新密度仍满足定理 2.1 的正性与光滑性。故新总和与新比例独立的充要条件为 $\lambda_X/a=\lambda_Y/b$。在给定的数值下，$4/2=6/b$，解得 $b=3$。

</div>

<div data-mb-solution="independence-02-odds-answer" data-mb-for="independence-02-odds">

**练习 2.5 解。** $V=U/(1-U)$ 且 $U=V/(1+V)$，这两个变换互为可测逆。因此知道任一比例变量的值就知道另一个的值，独立于 $S$ 的条件等价。由定理 2.1，此时 $U\sim\operatorname{Beta}(\alpha,\beta)$。用 $u=v/(1+v)$、$\mathrm du/\mathrm dv=(1+v)^{-2}$ 换元得到
$$
f_V(v)=\frac{v^{\alpha-1}}{B(\alpha,\beta)(1+v)^{\alpha+\beta}},
\qquad v>0.
$$
这就是参数为 $\alpha,\beta$ 的 Beta prime 密度。

</div>
