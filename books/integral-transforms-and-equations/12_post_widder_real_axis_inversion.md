# 第十二章　不离开实轴，怎样从 Laplace 变换还原一个时刻

第一章计算过如何把原函数积成一族带权积分。反过来若要取回 $t$ 时刻的读数，可以尽量把积分权重集中到 $t$ 附近。对变换参数求一次导数，积分里便多出一次时间因子；求许多次，再把原来的指数衰减调快，两个作用会共同把权重压成一个很窄的峰。这是只用实参数的 Post–Widder 反演。

## 12.1 高阶导数产生归一化的窄峰

设 $f:[0,\infty)\to\mathbb C$ 可测，并有 $|f(u)|\le M e^{au}$，可不失一般性取 $a\ge0$。记 $F(s)=\int_0^\infty e^{-su} f(u)\,du$，$s>a$。与第一章对原函数求导不同，这次是对参数 $s$ 求导。对每个非负整数 $n$，
$$
(-1)^n F^{(n)}(s)=\int_0^\infty e^{-su}u^n f(u)\,du .
$$
因为在给定 $s>a$ 的充分小邻域内，各阶被积导数可用 $M u^n e^{-(s-a)u/2}$ 这一类可积函数控制，从而允许在积分下求导。这里的 $F^{(n)}$ 是精确的实变量导数。

固定想恢复的时刻 $t>0$，取 $\lambda_n=n/t$（$n\ge1$），当 $\lambda_n>a$ 时定义
$$
\mathcal P_n[F](t)
=\frac{(-1)^n\lambda_n^{n+1}}{n!}F^{(n)}(\lambda_n)
=\int_0^\infty K_{n,t}(u)f(u)\,du,\qquad
K_{n,t}(u)=\frac{\lambda_n^{n+1}}{n!}u^n e^{-\lambda_n u}.
\tag{12.1}
$$
用分部积分反复计算 $\int_0^\infty u^j e^{-\lambda u}du=j!/\lambda^{j+1}$。可见 $K_{n,t}$ 积分为一，是形状参数 $n+1$、速率 $\lambda_n$ 的 Gamma 密度。如果记有该密度的变量为 $U_n$，同一积分公式给
$$
\mathbb E U_n=t(1+1/n),\qquad
\operatorname{Var}(U_n)=\frac{t^2(n+1)}{n^2},\qquad
\mathbb E(U_n-t)^2=\frac{t^2(n+2)}{n^2}.
\tag{12.2}
$$
对密度取导找到峰的位置恰是 $u=t$；均值却略偏右。无论看峰还是看方差，都不能只把 $s$ 固定让 $n$ 增大：为了把峰留在同一时刻，必须同时把 $s$ 取得越来越大。

## 12.2 原函数有指数增长时，浓缩仍能传到点值

**定理 12.1（实轴反演）。** 若 $f$ 的增长满足上述估计，且在 $t>0$ 连续，则 $\lim_{n\to\infty}\mathcal P_n[F](t)=f(t)$。若 $f$ 在整个半轴的 Lipschitz 常数为 $B$，还得到有限阶误差界
$$
|\mathcal P_n[F](t)-f(t)|\le Bt\frac{\sqrt{n+2}}{n}.
\tag{12.3}
$$

**证明。** 在 $|u-t|<\delta$ 上，连续性可以让 $|f(u)-f(t)|$ 任意小；其贡献由密度归一化给出。在远处，不能只知道概率趋零，因为 $f$ 可能无界。用 $a\ge0$ 得 $|f(u)-f(t)|\le(M+|f(t)|)e^{au}$。将 $e^{au}$ 吸收到 $K_{n,t}$ 里，速率从 $\lambda_n$ 换为 $\lambda_n-a$，并留下倍数
$$
\left(\frac{\lambda_n}{\lambda_n-a}\right)^{n+1}.
$$
该倍数趋于 $e^{at}$，所以有界；新的 Gamma 密度的均值 $(n+1)/(\lambda_n-a)\to t$，方差 $(n+1)/(\lambda_n-a)^2\to0$。因此 Chebyshev 不等式给新密度在 $|u-t|\ge\delta$ 上的质量趋零，原远处误差也趋零。这证明了点值反演。若有全局 Lipschitz 条件，则直接用 $B\mathbb E|U_n-t|$ 控制误差，再用 Cauchy–Schwarz 和（12.2），得到（12.3）。

因此两个连续指数阶函数若在某条共同的右半实轴上有相同的 Laplace 变换，便在所有 $t>0$ 相等：在那里取相同的任意阶导数并套用定理。两者在零点也由右连续性相等。这个推论要求整条实轴尾段上的精确数据；对只知道有限个采样值的问题不作同样承诺。

## 12.3 反演公式不是噪声放大率的保证

**例题 12.2（一个可检查的非零偏差）。** 取 $f(u)=e^{bu}$，$F(s)=1/(s-b)$。代入（12.1）得到
$$
\mathcal P_n[F](t)=\left(1-\frac{bt}{n}\right)^{-(n+1)}\longrightarrow e^{bt}.
$$
有限阶输出并不恰等于原函数，即使 $F$ 只含一个极简单的分母。

另一方面，对 $f_\omega(t)=\sin(\omega t)$、$\omega>0$，第一章给 $F_\omega(s)=\omega/(s^2+\omega^2)$，在 $s>0$ 的上确界只有 $1/\omega$，但 $f_\omega$ 的上确界始终为一。这说明仅按变换值的最大误差衡量时，不能有一个统一的小误差保证来控制原函数的最大误差。定理用高阶精确导数证明能反演；即使变换值的噪声很小，也不能把它当成这些导数的误差已经很小。实轴高阶导数反演的历史出处可参阅 [Post 的原文](https://doi.org/10.2307/1989348)。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**12.1** 对 $f(u)=1,u,u^2$ 分别算 $\mathcal P_n[F](t)$，并与 Gamma 核的前两个矩对照。

</div>

<div data-mb-exercise="ch12-ex02">

**12.2** 对例题 12.2 的指数函数，展开 $\mathcal P_n[F](t)/e^{bt}$ 到 $1/n$ 阶。确定有限阶相对偏差的首项。

</div>

<div data-mb-exercise="ch12-ex03">

**12.3** 若把（12.1）里的 $\lambda_n$ 改为一个固定的 $\lambda>0$，用该归一化核去平均连续紧支撑函数。证明输出趋零，即使该函数在原本想恢复的某个 $t$ 处并不为零。

</div>

<div data-mb-exercise="ch12-ex04">

**12.4** 假定 $|f|\le M$，但只知 $|f(u)-f(t)|\le B|u-t|$ 在 $|u-t|<\delta$ 成立。给局部误差与尾部误差分别估计，证明仍能得到 $O(n^{-1/2})$ 的界。

</div>

<div data-mb-exercise="ch12-ex05">

**12.5** 设 $f$ 连续且为指数阶，已知 $F(N+j)=0$ 对每个整数 $j\ge0$ 成立，其中整数 $N$ 大于增长指数。令 $v=e^{-u}$ 把这些等式变成 $[0,1]$ 上的多项式矩条件，利用 Weierstrass 逼近证明 $f\equiv0$。

</div>
