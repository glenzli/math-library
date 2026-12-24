# 第四十一章　Gaussian 半群与谐振子热核

把相关系数写成时间的指数，就能把一次 Gaussian 过渡接到下一次，得到一个连续时间半群。它有两套互相补充的读法：从 Hermite 系数看，平均值保持不变，波动按谱隙衰减；换到普通 Lebesgue 测度后，同一个核还给出谐振子的热方程解。本章先算出生成元和 Gaussian 方差界，再比较振子热核在短时间和长时间的样子，说明它为何短时像普通扩散，而长时只看得到基态。

## 41.1 把相关系数当作时钟

令 $P_t=T_{e^{-t}}$（$t>0$），并令 $P_0=I$。从 Gaussian 过渡合成，$P_tP_s=P_{t+s}$；从 [Mehler 展开](40_hermite_expansion_and_mehler_kernel.md)，对 $f=\sum_n c_n e_n$，

$$
P_t f=\sum_{n\ge0}e^{-nt}c_n e_n .
$$

这同时给出在 $L^2(\gamma)$ 中的强连续性。若 $\sum_n n^2|c_n|^2<\infty$，由 $|1-e^{-nt}|/t\le n$，可将 $(P_t f-f)/t$ 的极限逐系数传过去，生成元系数为 $-nc_n$。反过来，若强导数存在，其坐标只能是 $-nc_n$；这些坐标可平方相加，便得出同一个定义域。在多项式上，这个生成元是

$$
\mathcal L f=f''-x f'.
$$

可对 $\exp(tx-t^2/2)$ 使用微分表达式，它等于对同一生成函数施加 $-t\partial_t$；再比较系数即可。这里的 $\mathcal L$ 称为 Ornstein–Uhlenbeck 生成元。

## 41.2 谱隙给出方差不等式

在 $e_n$ 基上，平均值是 $c_0$，均值为零的部分最慢也以 $e^{-t}$ 衰减。另一方面，从生成函数得到 $e_n'=\sqrt n\,e_{n-1}$ 和 $x e_{n-1}-e_{n-1}'=\sqrt n\,e_n$。所以对多项式有

$$
\int |f-\gamma(f)|^2\,d\gamma=\sum_{n\ge1}|c_n|^2
\le\sum_{n\ge1}n|c_n|^2=\int |f'|^2\,d\gamma.
$$

若 $f$ 为 $C^1$ 且 $f,f'\in L^2(\gamma)$，同样可对 $f'$ 与 $e_{n-1}$ 分部积分：先给多项式测试函数乘一个紧支撑截断，再把截断移向无穷远，截断导数项用 Cauchy–Schwarz 和 Gaussian 尾部控制。于是 $\langle f',e_{n-1}\rangle=\sqrt n\,c_n$，Parseval 给出完全相同的等式与不等式。这是 Gaussian Poincaré 不等式，常数一不能更小，且等号恰对应 $c_n=0$（$n\ge2$），即仿射函数。

## 41.3 换到普通空间里的谐振子

定义酉算子 $U:L^2(\gamma)\to L^2(dx)$，

$$
(Uf)(x)=\pi^{-1/4}e^{-x^2/2}\,f(\sqrt2x).
$$

由缩放和 Gaussian 权重可直接核对等距性，而 $Ue_n=h_n$，其中 $h_n$ 是 [第十七章](17_hermite_functions_and_the_fourier_transform.md) 的归一化 Hermite 函数。谐振子 $\mathcal A=-\partial_x^2+x^2$ 的本征值是 $2n+1$，因此在对角定义的自伴算子上

$$
e^{-t\mathcal A}=e^{-t}\,U P_{2t} U^{-1}.
$$

把 $r=e^{-2t}$ 的 Mehler 核置入该式，换回 $dy$ 得到谐振子热核

$$
M_t(x,y)=\frac{\exp\!\left(-\dfrac{(x^2+y^2)\cosh(2t)-2xy}{2\sinh(2t)}\right)}
                  {\sqrt{2\pi\sinh(2t)}} .
$$

当 $t\downarrow0$，在固定有界的 $x,y$ 范围内，$M_t(x,y)$ 与普通热核 $(4\pi t)^{-1/2}e^{-(x-y)^2/(4t)}$ 的比趋于一。这不是说两种半群在所有空间尺度上都有同一个核。长时间时反而有 $e^t M_t(x,y)\to h_0(x)h_0(y)$，固定的 $x,y$ 只留下最低能级。和这两个极限相容的是谱迹

$$
\operatorname{tr}e^{-t\mathcal A}
=\sum_{n\ge0}e^{-(2n+1)t}
=\frac1{2\sinh t}.
$$

注意 $e^{-t\mathcal A}$ 虽有正核，却不表示保持 Lebesgue 质量的 Markov 过渡：它与 Gaussian 半群之间还有外侧因子 $e^{-t}$ 以及改变权重的共轭算子。

## 41.4 习题

<div data-mb-exercise="ch41-ex01">

**1. 二次波动如何消去。** 求 $P_t(x^2)$，分别计算 $x^2$ 的 Gaussian 方差和导数平方积分，说明这里为何不取 Poincaré 等号。

</div>

<div data-mb-exercise="ch41-ex02">

**2. 振子核的一行并不积成一。** 在 $y$ 中完成平方，求 $\int M_t(x,y)\,dy$，据此说明核的正性为何没有推出 Markov 行归一化。

</div>

<div data-mb-exercise="ch41-ex03">

**3. 对角积分核对热迹。** 直接积分 $M_t(x,x)$，证明得到的值恰为上面的谱迹。

</div>

<div data-mb-exercise="ch41-ex04">

**4. 缺掉更多低阶模式后衰减多快？** 若 $f$ 和 $e_0,\ldots,e_{m-1}$ 都正交，$m\ge1$，证明 $\|P_t f\|_2\le e^{-mt}\|f\|_2$，并判断固定 $t>0$ 的等号情形。

</div>

<div data-mb-exercise="ch41-ex05">

**5. 普通热核的首个相对修正。** 记 $G_t(x,y)=(4\pi t)^{-1/2}e^{-(x-y)^2/(4t)}$。对 $t\downarrow0$ 在固定有界的 $x,y$ 区域内展开 $M_t/G_t$，求其 $t$ 的一次项。

</div>

[本章习题解答](SOLUTIONS.md#第四十一章)
