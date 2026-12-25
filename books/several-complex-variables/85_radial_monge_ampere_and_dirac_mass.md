# 第八十五章　径向 Monge–Ampère：对数极点怎样聚集单位质量

多复 Green 函数在极点附近呈对数形态：离开极点，它是沿径向线变化而沿某个复方向的二阶弯曲为零的势。上一章的算子在这样一个方向退化时会消失。另一方面，将极点用光滑函数替代后，原本消失的方向恢复了一点正曲率。接下来算出径向函数的复 Hessian 和整球质量，观察当正则化尺度趋于零时，全部质量怎样集中到一个点，并明确归一化常数的来源。

## 85.1　径向函数的两个特征值

设 $u(z)=f(t)$，其中 $t=\|z\|^2$，实函数 $f$ 在含 $[0,R_0^2)$ 的区间上为 $C^2$。链式法则给出
$$
 (H_u)_{jk}=f'(t)\delta_{jk}+f''(t)\bar z_j z_k.
$$
第二项为秩至多一的矩阵：当 $z\ne0$ 时，在 $\bar z$ 的方向特征值为 $t f''(t)$，在其 Hermitian 正交补为零。所以径向特征值为 $f'(t)+tf''(t)$，其余 $n-1$ 个为 $f'(t)$。在原点全部特征值为 $f'(0)$。

当 $n\ge2$ 时，多重次调和性正是这两个特征值均非负（含原点）；$n=1$ 时只有径向条件。由 (84.2) 得
$$
 \mathrm{MA}(u)=\frac{n!}{\pi^n}(f'(t))^{n-1}
                     (f'(t)+tf''(t))\,dV .
\tag{85.1}
$$
在 $n=1$ 时约定零次幂为 $1$。即使 $f'$ 很大，若 $(tf')'=0$，复 Monge–Ampère 密度仍为零。

## 85.2　球内总质量只看边界导数

在 $\mathbb R^{2n}$ 中，单位球体积为 $\pi^n/n!$。极坐标下单位球面面积是该体积的 $2n$ 倍，径向积分中 $r^{2n-1}\,dr=\frac12 t^{n-1}\,dt$。若 $R<R_0$，则 (85.1) 给出
$$
 \begin{aligned}
 \int_{B(0,R)}\mathrm{MA}(u)
  &=n\int_0^{R^2}t^{n-1}(f'(t))^{n-1}(f'(t)+tf''(t))\,dt\\
  &=\left[(tf'(t))^n\right]_{t=0}^{t=R^2}
    =(R^2f'(R^2))^n .
 \end{aligned}
\tag{85.2}
$$
第二行是普通微积分的乘积求导；在下端，正则性保证 $tf'(t)\to0$。若 $f$ 只在穿孔区间光滑，这个下端未必消失，不能直接使用最后的等式。

以 $f(t)=t$ 为例，$\mathcal D u$ 在全部方向为正，密度恒为 $n!/\pi^n$，整球质量为 $R^{2n}$，与 (85.2) 一致。若 $u$ 多重次调和，则 $tf'(t)$ 非减，从原点的极限零开始，因而总质量公式的右侧随 $R$ 非减。

## 85.3　对数极点的光滑正则化

定义 $\epsilon>0$ 时
$$
 u_\epsilon(z)=\log(t+\epsilon).
$$
它的切向特征值是 $(t+\epsilon)^{-1}$，径向特征值是 $\epsilon(t+\epsilon)^{-2}$，均为正。记 $\mu_\epsilon=\mathrm{MA}(u_\epsilon)$，由 (85.1)–(85.2) 得
$$
 \mu_\epsilon=\frac{n!}{\pi^n}
                   \frac{\epsilon}{(t+\epsilon)^{n+1}}\,dV,
\tag{85.3}
$$
$$
          \mu_\epsilon(B(0,R))
                      =\left(\frac{R^2}{R^2+\epsilon}\right)^n .
\tag{85.4}
$$
令 $R\to\infty$，由测度的从下连续性，$\mu_\epsilon(\mathbb C^n)=1$。对任意固定 $R>0$，右侧当 $\epsilon\downarrow0$ 趋于 $1$，因此远离原点的质量趋于零。

更精确地，$\mu_\epsilon$ 弱收敛到原点单位 Dirac 测度 $\delta_0$。确实，对测试函数 $\varphi\in C_c(\mathbb C^n)$，任给 $a>0$，连续性保证存在 $r>0$ 使 $\|z\|<r$ 时 $|\varphi(z)-\varphi(0)|<a$。拆分球内外部分，由总质量为 $1$，
$$
 \left|\int\varphi\,d\mu_\epsilon-\varphi(0)\right|
 \le a+(\|\varphi\|_\infty+|\varphi(0)|)
                    (1-\mu_\epsilon(B(0,r))).
$$
先令 $\epsilon\downarrow0$、再令 $a\downarrow0$ 即得弱收敛。

相比之下，极限势 $\log\|z\|^2$ 在原点外光滑，其径向特征值为零，故光滑 Monge–Ampère 密度在原点外处处为零。选定的光滑逼近仍保留单位质量，集中成 Dirac 测度。这是针对该明确逼近的极限结论；尚没有用它定义一般不光滑多重次调和函数的复 Monge–Ampère 算子，也没有证明任意逼近都给出同一个结果。特别地，若原势改为 $\log\|z\|$，相同正则化乘上 $1/2$ 后，外积是 $n$ 次齐性的，极限质量为 $2^{-n}\delta_0$。因而本书 (84.1) 的归一化与第八十二章的 Green 函数的对数归一化必须区分。

## 习题

<div data-mb-exercise="ch85-ex01">

**练习 85.1。** 取 $f(t)=\log(1+t)$，求 $\mathrm{MA}(u)$ 的密度及在球 $B(0,R)$ 上的质量，并计算 $\mathbb C^n$ 上的总质量。

</div>

<div data-mb-exercise="ch85-ex02">

**练习 85.2。** 对 (85.3) 的 $\mu_\epsilon$，当 $R=s\sqrt\epsilon$、$s>0$ 时，球内质量是多少？尤其 $s=1$ 时是多少？

</div>

<div data-mb-exercise="ch85-ex03">

**练习 85.3。** 在单位球内取 $v_\epsilon=\frac12\log[(t+\epsilon)/(1+\epsilon)]$。验证其边界值、多重次调和性和逐点极限，并求其 Monge–Ampère 测度的弱极限（使用单位球内的紧支撑连续测试函数）。

</div>

<div data-mb-exercise="ch85-ex04">

**练习 85.4。** 对正整数 $m$ 取 $u=t^m$，求径向和切向特征值、原点的复 Hessian 秩、Monge–Ampère 密度以及半径 $R$ 球的质量。

</div>

<div data-mb-exercise="ch85-ex05">

**练习 85.5。** 设 $u=f(t)$ 在球 $B(0,R_0)$ 中光滑且多重次调和，$f$ 满足本章的径向正则性假设。若所有 $0<R<R_0$ 的球内质量均为 $aR^{2n}$（固定 $a>0$），证明 $f(t)=a^{1/n}t+C$。

</div>

[本章习题解答](SOLUTIONS.md#第八十五章)
