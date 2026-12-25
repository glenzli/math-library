# 第五十三章　把钟停在一个随机时刻，能否真的捉到零点

上一章说明粘性布朗运动可以累计正的零点占用时间。若掷一只独立的指数钟，响时观测位置，落在零点的概率是多少？指数钟让问题变成带折扣的停留时间，可以从两侧的指数解和零点接口直接算出。再用这条解，可以区分每个固定时刻的点质量与附近的连续密度。两者在绘图时或许都像中央隆起的尖峰，但只有前者给出位置恰好为零的严格正概率。这个区别也会决定生成元应该如何在零点记录时间。

## 53.1 用零点接口求折扣占用时间

沿用[第五十二章](52_sticky_brownian_local_time_clock_and_interface.md)的参数 $\theta>0$ 与生成元公式。对 $\lambda>0$，定义 resolvent（折扣占用算子）
$$
(R_\lambda f)(x)=\mathbb E_x\int_0^\infty e^{-\lambda t}f(X_t)\,dt,\qquad
\kappa=\sqrt{2\lambda}.
$$
如果一个有界连续、零两侧分段 $C^2$ 的函数 $u$ 有有界的一阶导数，并满足 $\lambda u-Gu=f$，那么 $u=R_\lambda f$。对 $e^{-\lambda t}u(X_t)$ 用上章的折扣鞅公式，在有限时间取期望，再让时间趋于无穷；末端项因有界和折扣消失。

**命题 53.1（零点的折扣质量）。** 对 $f=\mathbf1_{\{0\}}$，
$$
(R_\lambda \mathbf1_{\{0\}})(x)=\frac{\theta}{\kappa+\theta\lambda}e^{-\kappa|x|}.
$$

**证明。** 零点之外的有界齐次解形如 $u(x)=c e^{-\kappa|x|}$。零点左右斜率差为 $-2\kappa c$，所以 $Gu(0)=-\kappa c/\theta$。使零点方程 $\lambda c-Gu(0)=1$ 成立的 $c$ 正是 $\theta/(\kappa+\theta\lambda)$。该解有界，适用上面的鞅验证。$\square$

如果 $E_\lambda$ 是独立的指数时刻，密度为 $\lambda e^{-\lambda t}$，那么
$$
\Pr_x(X_{E_\lambda}=0)=\lambda\frac{\theta}{\kappa+\theta\lambda}e^{-\kappa|x|}.
$$
普通布朗运动于任一正的独立观测时刻都有连续位置分布；这里的公式却严格为正。从零出发加快指数钟（$\lambda\to\infty$），在零点的概率趋于一。这不意味着路径中含有一个开停顿区间，只说明小时间尺度里很大一部分位置观测落在零点集合上。

## 53.2 整个 resolvent 相对于带原子的测度对称

给定连续紧支撑的 $f$，先用普通布朗 resolvent
$$
g(x)=R_\lambda^{\,B}f(x)=\frac1\kappa\int_\mathbb R e^{-\kappa|x-y|}f(y)\,dy
$$
解 $\lambda g-g''/2=f$。可分别对 $y<x$、$y>x$ 的两段积分微分核对。零两侧改成粘性过程时，仍用 $u(x)=g(x)+c e^{-\kappa|x|}$。因为 $g'$ 在零处连续，接口只看附加项的斜率跳跃，故零点要满足 $\lambda g(0)+(\lambda+\kappa/\theta)c=f(0)$。由上一节的鞅验证，
$$
R_\lambda f(x)=g(x)+\frac{\theta\,e^{-\kappa|x|}}{\kappa+\theta\lambda}
                 \bigl(f(0)-\lambda g(0)\bigr).
$$
合并得到相对于 $\mu(dy)=dy+\theta\delta_0(dy)$ 的核：
$$
R_\lambda f(x)=\int r_\lambda(x,y)f(y)\,\mu(dy),\qquad
r_\lambda(x,y)=\frac1\kappa\left[e^{-\kappa|x-y|}
-\frac{\theta\lambda}{\kappa+\theta\lambda}e^{-\kappa(|x|+|y|)}\right].
$$
特别地，$r_\lambda(x,0)=e^{-\kappa|x|}/(\kappa+\theta\lambda)$，乘以原子质量 $\theta$ 正好回到命题 53.1。核非负（用三角不等式）且对称。对每个 $x$ 两边都是有限正测度，连续紧支撑函数决定测度，故公式也适用于所有有界可测的 $f$。$\mu$ 不是整个实线上的概率分布；它把连续位置与点质量列进同一张测度账本。

## 53.3 固定时间的零点概率也可以求出

令 $p_0(t)=\Pr_0(X_t=0)$。命题 53.1 在 $x=0$ 给其 Laplace 变换
$$
\int_0^\infty e^{-\lambda t}p_0(t)\,dt
=\frac1{\sqrt\lambda(\sqrt\lambda+b)},\qquad b=\frac{\sqrt2}{\theta}.
$$
为从变换推出每个 $t$ 的值，先说明 $p_0$ 连续。写半群 $P_t f(x)=\mathbb E_x[f(X_t)]$。对两个连续紧支撑函数，$\langle f,P_tg\rangle_\mu$ 与 $\langle P_tf,g\rangle_\mu$ 对 $t$ 连续（用路径连续性及有界支配）。对称 resolvent 使两者的所有正 Laplace 变换相同，所以两者处处相等。递增取连续紧支撑的 $g\uparrow1$，对非负紧支撑的连续 $f$ 得 $\int P_t f\,d\mu=\int f\,d\mu$，由测度唯一性扩展到非负可测 $f$。因此半群由 Jensen 不等式在 $L^2(\mu)$ 中为压缩。对连续紧支撑 $f$，
$$
\|P_t f-f\|_{L^2(\mu)}^2\le 2\|f\|_{L^2(\mu)}^2-2\langle f,P_tf\rangle_\mu\longrightarrow0
\quad(t\downarrow0).
$$
由稠密性与半群性质得到 $L^2(\mu)$ 中的时间连续性。现在 $\mathbf1_{\{0\}}\in L^2(\mu)$，且 $p_0(t)=\theta^{-1}\langle \mathbf1_{\{0\}},P_t\mathbf1_{\{0\}}\rangle_\mu$，故所需连续性成立。

**定理 53.2（从零出发的固定时刻原子）。** 对每个 $t>0$，
$$
p_0(t)= e^{b^2t}\operatorname{erfc}(b\sqrt t),\qquad
\operatorname{erfc}(z)=\frac2{\sqrt\pi}\int_z^\infty e^{-u^2}\,du.
$$

**证明。** 记右端为 $v(t)$，有 $v(0)=1$，微分得 $v'(t)=b^2v(t)-b/\sqrt{\pi t}$。换元 $u=b\sqrt t+s$ 得
$$
v(t)=\frac2{\sqrt\pi}\int_0^\infty e^{-s^2-2b\sqrt t\,s}\,ds\le1,
$$
所以可以对微分式作 Laplace 变换。所得 $(\lambda-b^2)\widehat v(\lambda)=1-b/\sqrt\lambda$，在 $\lambda\ne b^2$ 化简为先前的变换，在 $\lambda=b^2$ 由连续性补上。变换唯一性和两个函数的连续性给出结果。$\square$

当 $t$ 很小时，原子从一以 $\sqrt t$ 阶减少；当 $t$ 很大时，令 $s=v/\sqrt t$ 用支配收敛，得到 $p_0(t)\sim \theta/\sqrt{2\pi t}$。因此粘性在任一固定正时刻都留下点质量，却不会让过程永久被吸在零点。

## 53.4 习题

<div data-mb-exercise="ch53-ex01">

**练习 53.1。** 取 $\theta=1,\lambda=2$。从 $x=0$ 和 $x=1$ 出发，在独立指数时刻观测到零点的概率分别是多少？

</div>

<div data-mb-exercise="ch53-ex02">

**练习 53.2。** 直接用带原子的对称核核对 $R_\lambda1=1/\lambda$。若只积分其关于 Lebesgue 测度的部分，会缺掉什么？

</div>

<div data-mb-exercise="ch53-ex03">

**练习 53.3。** 若 $f$ 连续紧支撑、非负、$f(0)=0$，且并非恒零，把粘性过程的折扣占用分数 $R_\lambda f(x)$ 与同起点普通布朗运动的 $R_\lambda^{\,B}f(x)$ 比较。为什么等待只在零点，却会影响所有起点的折扣分数？

</div>

<div data-mb-exercise="ch53-ex04">

**练习 53.4。** 用定理 53.2 给出 $t\downarrow0$ 时 $1-p_0(t)$ 的首项，再用积分换元恢复 $t\to\infty$ 的等价式。

</div>

<div data-mb-exercise="ch53-ex05">

**练习 53.5。** 对两个连续紧支撑、分段光滑的测试函数 $f,g$，直接分两侧积分分部，证明
$$
\int g(-Gf)\,d\mu=\tfrac12\int_{\mathbb R}f'(x)g'(x)\,dx.
$$
指出零点原子对应的哪一项抵消了两侧的边界贡献。

</div>

[查看本章题解](SOLUTIONS.md#第五十三章)
