# 第二十一章　幂律跳跃怎样变成分数阶的热方程

一团染料若只由许多小而连续的扰动推动，极短时间的平均变化可以用起点附近的曲率解释。换成跳幅服从幂律的模型，一部分染料可以一步出现在很远的邻域，哪怕起点附近的颜色完全平坦也会有立刻的变化。本章先在空间里把两边跳跃合成一个对称差，再到 Fourier 域读出各个频率的衰减。这样可以从同一条概率路径得到分数阶热方程，并看出非局部算子、稳定密度以及缩放律其实描述的是同一个过程。普通热方程用的是频率的平方；这里频率的幂取决于小跳与大跳共享的幂律指数。

## 对称差为何不需要保留线性补偿

取 $0<\alpha<2$，$c>0$，对称跳测度为 $\nu(dz)=c|z|^{-1-\alpha}dz$，无布朗项、漂移为零。沿用 [上一章的 Lévy 生成元](20_levy_ito_formula_and_compensated_generator.md)。把正、负相同幅度的跳成对合并，补偿的一阶项互相抵消，得到
$$
Lf(x)=c\int_0^\infty
\frac{f(x+z)+f(x-z)-2f(x)}{z^{1+\alpha}}\,dz .
\tag{21.1}
$$
这里是先把各侧小跳的补偿核写成绝对收敛积分，再按对称性合并，不能把两边未必分别收敛的裸一阶积分直接相减。对于有界 $C^2$ 函数且二阶导有界，分子在零附近为 $O(z^2)$（两次 Taylor 公式），远端则有常数上界；两端正好分别使用 $\alpha<2$ 和 $\alpha>0$。

**定理 21.1（分数 Laplace 符号）。** 用 $\widehat f(\xi)=\int_{\mathbb R}e^{-i\xi x}f(x)\,dx$。对 Schwartz 函数（各阶导数快速衰减的光滑函数）有
$$
\widehat{Lf}(\xi)=-K_\alpha|\xi|^\alpha\widehat f(\xi),
\qquad
K_\alpha=2c\int_0^\infty\frac{1-\cos u}{u^{1+\alpha}}\,du>0 .
\tag{21.2}
$$
因而在这些函数上 $L=-K_\alpha(-\Delta)^{\alpha/2}$，其中 $(-\Delta)^{\alpha/2}$ 由乘子 $|\xi|^\alpha$ 定义。

**证明。** 对称差的 $L^1$ 范数在小 $z$ 时至多 $z^2\|f''\|_1$，可把二阶导沿两边同长区间积分，再用平移的 $L^1$ 不变性；大 $z$ 时至多 $4\|f\|_1$。二者使 (21.1) 的双积分绝对可积。逐项 Fourier 变换，由平移乘以 $e^{\pm i\xi z}$，得到乘子 $-2c\int_0^\infty(1-\cos(\xi z))z^{-1-\alpha}dz$。当 $\xi\ne0$ 换元 $u=|\xi|z$，零频率直接为零。常数的积分在零附近用 $1-\cos u\le u^2/2$，在无穷远用 $1-\cos u\le2$，且被积函数不恒零，故有限而严格为正。

## 密度平滑，却不意味着生成元是局部的

**定理 21.2（分数热半群的一类解和唯一性）。** 写 $X_t$ 为从零起步的上述对称稳定过程，$p_t$ 为 $X_t$ 的密度（$t>0$）。有
$$
p_t(y)=\frac1{2\pi}\int_{\mathbb R}e^{-i\xi y}e^{-tK_\alpha|\xi|^\alpha}\,d\xi,
\qquad
p_t(y)=t^{-1/\alpha}p_1(t^{-1/\alpha}y).
\tag{21.3}
$$
若 $f$ 是 Schwartz 函数，$u(t,x)=\mathbb E[f(x+X_t)]$ 是
$$
\partial_tu=-K_\alpha(-\Delta)^{\alpha/2}u,\qquad u(0,\cdot)=f
\tag{21.4}
$$
的解，在连续到初值的 $L^1$ 类中，若对每个 $t>0$ 有 $u(t,\cdot)\in W^{2,1}(\mathbb R)$ 且对 $t$ 在 $L^1$ 中可导，则这样的解唯一。这里 $W^{2,1}$ 表示函数与一、二阶弱导数均可积。

**证明。** 对 $e^{i\xi x}$ 用前一章的生成元公式，可直接读出特征函数为 $e^{-tK_\alpha|\xi|^\alpha}$，也是 [第十九章的缩放律](19_symmetric_stable_scaling_and_jump_variation.md) 的出发点。对 $t>0$ 它可积，故 Fourier 反演给连续密度；可积函数 $(i\xi)^k e^{-tK_\alpha|\xi|^\alpha}$ 给每阶空间导数，所以密度光滑。换元 $t^{1/\alpha}\xi$ 得缩放；因它是概率律的反演，归一与非负性并非另作假定。

写 $P_t$ 为卷积转移。对 $g\in L^1$，有 $\|P_tg-g\|_1\to0$：平移在 $L^1$ 连续，增量在小时间依概率趋零，且平移差可由 $2\|g\|_1$ 控制。定理 21.1 的估计给 $Lf\in L^1$，上一章 (20.3) 的积分等式因而也在 $L^1$ 中成立；从中可导出 $\partial_tP_tf=P_tLf$。卷积下空间导数至二阶仍可积，且与 (21.1) 的积分可交换，故 $P_tLf=LP_tf$。这给存在性与初值。对于所述类中的任意另解，定理 21.1 的同一 $L^1$ 平移估计可用于弱导数，因而 Fourier 变换将 (21.4) 化为每个频率的标量方程 $\partial_t\widehat u=-K_\alpha|\xi|^\alpha\widehat u$。给定初值后解唯一，再由 Fourier 变换的单射性得结论。

当 $\alpha=1$，(21.3) 直接积分得到 $p_t(y)=K_1t/[\pi((K_1t)^2+y^2)]$。即使此时的密度在 $t>0$ 有任意阶导数，$(21.1)$ 仍依赖任意远的函数值：取 $f\ge0$ 且只支持在远离零的区间，若它在那里并非处处零，则 $f$ 在零邻域上所有导数皆零而 $Lf(0)>0$。局部平滑性与生成元是否只看邻近点是两个不同性质。

## 习题

<div data-mb-exercise="ch21-ex01">

对频率 $u\ne0$，直接用 (21.1) 求 $L\cos(ux)$。若改用布朗扩散并让它在某个非零频率上衰减相同，能否在所有频率同时做到？指出原因。

</div>

<div data-mb-exercise="ch21-ex02">

在 $\alpha=1$ 时，用 (21.3) 求 $P(|X_t|>R)$ 及 $R\to\infty$ 的一阶量级，并判断终点绝对一阶矩是否有限。

</div>

<div data-mb-exercise="ch21-ex03">

取 $f\ge0$，为支撑在 $[1,2]$ 内且不恒为零的光滑函数。写出 $Lf(0)$ 的积分及符号，并证明从零出发的期望 $\mathbb E_0f(X_t)$ 在 $t=0$ 的右导数为正。和布朗生成元对同一读数的结果比较。

</div>

<div data-mb-exercise="ch21-ex04">

由密度缩放证明：若 $u(t,x)=P_t f(x)$，则改用初值 $f(\lambda x)$（$\lambda>0$）时解为 $u(\lambda^\alpha t,\lambda x)$。这个缩放如何在频率表达中重现？

</div>

<div data-mb-exercise="ch21-ex05">

证明对 $f\in W^{2,1}$ 有 $\int_{\mathbb R} Lf(x)\,dx=0$。再证明对于任意固定 $t>0$，$L^1$ 中满足 $P_t f=f$ 的函数只能是零；为什么两个结论不矛盾？

</div>

## 延伸阅读

[Mateusz Kwaśnicki, *Ten equivalent definitions of the fractional Laplace operator*](https://arxiv.org/abs/1507.07356) 比较 Fourier 乘子、奇异积分与稳定半群等定义，并处理它们在各函数空间里的定义域。
