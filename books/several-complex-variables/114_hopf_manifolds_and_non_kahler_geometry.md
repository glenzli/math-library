# 第一百一十四章　Hopf 流形：紧复流形不必是 Kähler 流形

前面许多紧复几何结论使用了 Kähler 形式的闭性，例如 Hodge 理论中的恒等式和 Monge–Ampère 方程的总体积约束。但复结构本身并不保证存在这样的度量。Hopf 流形是一个显式而基本的反例：将穿孔复空间按一个固定的伸缩取商，可以得到紧致复流形，其拓扑恰好使任何全局闭正二次形式不可能存在。然而，它仍有自然的正 Hermitian 形式，而且局部乘一个函数后可恢复普通 Kähler 形式。通过这个例子可以区分复结构、Hermitian 度量与 Kähler 几何三个层次。

## 114.1　伸缩作用与紧复流形

固定 $n\ge2$ 和实数 $q>1$，令
$$
       X_q=(\mathbb C^n\setminus\{0\})/\langle z\mapsto qz\rangle.
\tag{114.1}
$$
这个群作用自由：若 $q^k z=z$ 且 $z\ne0$，则 $q^k=1$、$k=0$。它还是适当不连续作用，因为对任意紧集 $K$，其中向量的模长被两个有限正数夹住，只有有限个整数 $k$ 使 $q^kK$ 与 $K$ 相交。因此商具有局部由原坐标域给出的复流形结构，覆盖投影是局部双全纯。

写 $z=r\xi$，$r=\|z\|>0$、$\xi\in S^{2n-1}$。令 $s=\log r/\log q$，则伸缩 $q$ 使 $s$ 增加 $1$，而 $\xi$ 不变。这给出显式微分同胚
$$
                         X_q\simeq S^{2n-1}\times(\mathbb R/\mathbb Z).
\tag{114.2}
$$
所以 $X_q$ 紧致、连通。由球面、圆周的 de Rham 上同调及 Künneth 公式（或使用乘积的标准胞腔分解），
$$
                   H^k_{\rm dR}(X_q,\mathbb R)
                 \cong\begin{cases}
                        \mathbb R, & k=0,1,2n-1,2n,\\
                        0,&\text{其他 }k .
                       \end{cases}
\tag{114.3}
$$
尤其 $H^2=0$，因为 $n\ge2$；同时 $H^1=\mathbb R$，第一 Betti 数为奇数。

## 114.2　拓扑为何阻止 Kähler 形式

**命题 114.1。** 当 $n\ge2$，复流形 $X_q$ 不存在 Kähler 形式。

**证明。** 若 $\omega$ 是 Kähler 形式，则它是闭实二次形式。由 $H^2_{\rm dR}(X_q)=0$，存在全局一形式 $\eta$ 使 $\omega=d\eta$。故
$$
                  \omega^n=d(\eta\wedge\omega^{n-1})
$$
（因为 $d\omega=0$）。紧无边界流形上的 Stokes 给 $\int_{X_q}\omega^n=0$。但 $\omega>0$ 意味着 $\omega^n$ 是处处为正的光滑体积形式，$X_q$ 紧且非空，积分严格大于零，矛盾。证毕。

这条证明不需要知道任何复坐标中的具体度量。另一个不相容性来自 Kähler Hodge 理论：紧 Kähler 流形的第一 Betti 数为 $h^{1,0}+h^{0,1}=2h^{1,0}$，必为偶数，而 (114.3) 给 $X_q$ 的第一 Betti 数为 $1$。两个论证都说明并非只要复流形紧致就能应用第六十六至六十九章的 Kähler 结论。

## 114.3　显式 Hermitian 形式和它的 Lee 一形式

令 $t=\|z\|^2$、$\beta=\mathcal D t$ 为穿孔复空间上的标准正 $(1,1)$ 形式。定义
$$
                              \omega_H=\frac{\beta}{t}.
\tag{114.4}
$$
伸缩 $z\mapsto qz$ 将 $\beta$ 与 $t$ 同时乘 $q^2$，故 $\omega_H$ 不变，可降到 $X_q$。它是严格正的 Hermitian 形式，却有
$$
                       d\omega_H=-d\log t\wedge\omega_H.
\tag{114.5}
$$
对 $n\ge2$，右侧不为零。例如在线性酉坐标下取非零点 $z=(r,0,\ldots,0)$，$dt$ 与第一实坐标方向平行，而 $\beta$ 中包含第二复方向的面积形式，两者的外积非零。

尽管 $\log t$ 不能降到商空间，其微分在伸缩下不变，因为 $\log(q^2 t)=\log t+2\log q$。因此闭一形式
$$
                           \vartheta=-d\log t
\tag{114.6}
$$
能够降到 $X_q$，且 $d\omega_H=\vartheta\wedge\omega_H$。称 $\vartheta$ 为此度量的 Lee 一形式。局部总可找到实函数 $f$ 使 $\vartheta=df$，于是 $d(e^{-f}\omega_H)=0$。在覆盖空间上直接有 $f=-\log t$，局部恢复标准 Kähler 形式 $e^{-f}\omega_H=\beta$，故它是局部共形 Kähler 度量。

然而这个共形因子不能在商空间全局选取。取覆盖空间中的路径 $c(s)=q^s z_0$（$0\le s\le1$，$z_0\ne0$），其投影在商空间中为一个闭回路，计算
$$
               \int_c\vartheta=-\int_c d\log t=-2\log q\ne0 .
$$
所以 $\vartheta$ 不是恰当一形式，不能写成全局实函数的微分。这里局部可消除的非闭性与全局拓扑障碍明确地体现在一个可计算的周期上。

## 习题

<div data-mb-exercise="ch114-ex01">

**练习 114.1。** 直接证明 $\{1\le\|z\|\le q\}$ 在商映射下覆盖 $X_q$，并利用这一事实证明它紧致。解释为什么这不意味着覆盖空间也紧致。

</div>

<div data-mb-exercise="ch114-ex02">

**练习 114.2。** 对 $n=2$ 的 Hopf 流形，写出所有实 de Rham Betti 数及 Euler 特征，验证第一、第二 Betti 数给出的 Kähler 障碍。

</div>

<div data-mb-exercise="ch114-ex03">

**练习 114.3。** 对 $n\ge2$，在 $z=(r,0,\ldots,0)$ 处具体计算 (114.5) 关于 $dx_1\wedge dx_2\wedge dy_2$ 的系数，证明它非零（记 $z_j=x_j+iy_j$）。

</div>

<div data-mb-exercise="ch114-ex04">

**练习 114.4。** 设 $f$ 为 $X_q$ 上的光滑实函数。若 $e^{-f}\omega_H$ 闭，证明 $\vartheta=df$，并由周期矛盾说明这种全局共形 Kähler 化不可能。可用正二次形式与 $(n-2)$ 次外积得到一形式乘 $\omega_H^{n-1}$ 的单射性。

</div>

<div data-mb-exercise="ch114-ex05">

**练习 114.5。** 若改取 $n=1$ 的同一伸缩商，证明 $H^2_{\rm dR}$ 不再为零，并说明 $\omega_H$ 此时为什么已经 Kähler。与 $n\ge2$ 的情况比较。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十四章)
