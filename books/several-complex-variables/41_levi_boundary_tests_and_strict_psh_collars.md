# 第四十一章　边界向复方向弯错了，圆盘就会碰出去

在第七章，平滑边界处的 Levi 型只取复切方向。一条切线即使碰到边界，也还不能说明该域能不能容纳移动的全纯圆盘：二阶 Taylor 式中有调和项，某些切向圆盘可以通过弯一点法向坐标把它消去。本章把这一步做成显式圆盘，并在相反的严格正情形，用边界附近的函数造出整个有界域的 psh 穷竭。

## 41.1　消去圆盘边缘上变号的项

**命题 41.1。** 设域 $D\subset\mathbb C^n$ 在边界点 $p$ 附近有实值 $C^2$ 定义函数 $\rho$，负侧为 $D$，且 $d\rho(p)\ne0$。若 $D$ 满足解析圆盘连续性原理，则 $\rho$ 的 Levi 型在 $p$ 的复切空间上半正定。

**证明。** 平移令 $p=0$。反设存在复切向量 $v$ 使 $\lambda=\mathcal L_\rho(0;v)<0$。因 $d\rho(0)\ne0$ 且 $\rho$ 为实值，可取复向量 $\nu$ 使 $\partial\rho_0(\nu)=1$。写二次全纯部分为 $Q(z)=\frac12\sum_{j,k}\rho_{z_j z_k}(0) z_j z_k$，则二阶 Taylor 式为
$$
 \rho(z)=2\Re\bigl(\partial\rho_0(z)+Q(z)\bigr)
             +\mathcal L_\rho(0;z)+o(\|z\|_2^2).
$$
其中 $\partial\rho_0$ 视为复线性泛函。取全纯圆盘
$$
 \gamma(\zeta)=\zeta v-\zeta^2 Q(v)\nu .
\tag{41.1}
$$
代入，因 $\partial\rho_0(v)=0$，$\partial\rho_0(\gamma(\zeta))=-\zeta^2Q(v)$，正好抵消 $Q(\gamma(\zeta))$ 的二次项。故 $\rho(\gamma(\zeta))=\lambda|\zeta|^2+o(|\zeta|^2)$。选小 $r>0$，使 $0<|\zeta|\le r$ 上 $\rho(\gamma(\zeta))\le(\lambda/2)|\zeta|^2<0$，而 $\gamma(0)=0$ 在边界。

对实数 $s\ge0$，令 $\gamma_s(\zeta)=\gamma(\zeta)-s\nu$。函数 $\rho$ 沿方向 $-\nu$ 的实导数在原点为 $-2\Re\partial\rho_0(\nu)=-2$，所以在小邻域上小于 $-1$。进一步缩小 $r$，再取 $s_0>0$ 小，使这些移动都在该邻域内。由沿实线段积分，
$$
 \rho(\gamma_s(\zeta))\le \rho(\gamma(\zeta))-s
            \qquad (|\zeta|\le r,\ 0\le s\le s_0).
$$
当 $s>0$ 时整个闭圆盘在 $D$ 内；当 $s=0$，边缘仍在 $D$，中心却在边界。把参数圆盘缩放为单位盘，以 $s=s_0(1-t)$ 组成第三十八章的圆盘族，就违反连续性原理。$\square$

所以一个有负 Levi 切向读数的点，已经阻止域存在连续 psh 穷竭；由第三十七至三十九章，也阻止域是全纯域。这个结论不需要域有界或整个边界都光滑，只用了出现负方向处的一张边界坐标图。

## 41.2　严格正的切向读数怎样向法向扩充

**定理 41.2。** 设 $D$ 是有界域，有一个实值 $C^2$ 函数 $\rho$ 定义在 $\overline D$ 的开邻域，满足 $\rho<0$ 于 $D$、$\rho=0$ 且 $d\rho\ne0$ 于 $\partial D$，并在每个边界点附近以负侧给出 $D$。若每个边界点上 $\mathcal L_\rho$ 在复切空间正定，则 $D$ 有连续 psh 穷竭，因而有光滑严格 psh 穷竭。

**证明。** 按第七章定理 7.5 的法向修正，在每个边界点可用 $\rho_K=\rho+K\rho^2$ 让 Levi 型在整个复空间正定。在边界上，增加 $K$ 只添加半正定项 $2K|\partial\rho(\xi)|^2$ 中相应的增量。对每一点先取一个有效的 $K$，由连续性在邻近边界点仍有效。紧边界上可取有限个这样的邻域；把相应 $K$ 的最大值记为 $K_0>0$，则 $\widetilde\rho=\rho+K_0\rho^2$ 在全体边界点的整个复空间上严格 psh，进而在某个共同的边界邻域内严格 psh。

选小 $\delta>0$，使 $K_0\delta<1/2$ 且内侧带 $-\delta<\rho<0$ 都落在该边界邻域中。后一条件可由紧性做到：去掉该边界邻域后，$\overline D$ 剩余的紧集全在内部，$\rho$ 取得严格负的最大值（若该紧集为空则无约束）。在内侧带，$\widetilde\rho=\rho(1+K_0\rho)<0$。函数
$$
 \varphi=-\log(-\widetilde\rho)
$$
在这个内侧带上 psh，因为对 $x<0$，$-\log(-x)$ 的一阶导数 $-1/x$ 和二阶导数 $1/x^2$ 都为正，复链式法则给
$$
 \mathcal L_\varphi(\xi)
    =\frac{\mathcal L_{\widetilde\rho}(\xi)}{-\widetilde\rho}
      +\frac{|\partial\widetilde\rho(\xi)|^2}{\widetilde\rho^2}\ge0.
\tag{41.2}
$$
在 $-\delta<\rho\le-\delta/2$ 上，有 $-\widetilde\rho\ge\delta/4$，因而 $\varphi\le-\log(\delta/4)$。取 $M>-\log(\delta/4)$，在内侧带设 $\Psi=\max\{M,\varphi\}$，在 $\rho\le-\delta$ 的内部设 $\Psi=M$。两定义在拼接处附近都恒为 $M$，所以给出连续 psh 函数。这里用到 psh 的局部性：限制到直线后，次调和性可在小圆盘上检验（或用调和比较推出更大圆盘上的次平均不等式）。

当 $z\in D$ 趋于边界，$\widetilde\rho(z)\to0^-$，使 $\Psi(z)\to+\infty$。因 $D$ 有界，每个闭次水平集有界且不会逼近边界，于是是域内紧集。再用第四十章的平滑穷竭定理即得最后的结论。$\square$

这里只处理严格正的充分条件，不把「严格」省掉。在允许 Levi 型有零方向时，$\rho+K\rho^2$ 的额外项在复切方向上恰为零，不能凭这个修改就取得上述正定性。

## 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 对局部定义式 $\rho(z,w)=\Re w-|z|^2+2\Re(z^2)$，求原点的复切空间和其 Levi 型。给出用 (41.1) 消掉调和项的圆盘，直接计算圆盘的 $\rho$ 值。

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 设 $\rho<0$ 是 $C^2$ 函数。独立计算 $-\log(-\rho)$ 的 Levi 型。若 $\rho$ 仅 psh，在哪些非零方向上已经能由公式判定严格为正？

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 在 $\{|z|^2+|w|^{2m}<1\}$（整数 $m>1$）中，不引用 Hartogs 域的专门判据，直接用 (41.2) 构造连续 psh 穷竭。证明这不是一个处处强 Levi 拟凸的域。

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 对单位球令 $\rho(z)=\|z\|_2^2-1$。计算 $\rho+K\rho^2$ 的 Levi 型，验证它在所有边界点正定。若 $K>1$，说明为什么它却不是可在整个单位球上直接使用的负定义式。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 对平面环域 $r<|z|<1$（$0<r<1$），求 $\rho(z)=(|z|^2-r^2)(|z|^2-1)$ 在两圈边界处的复切空间。直接用径向 Laplace 公式证明 $\max\{-\log(|z|-r),-\log(1-|z|)\}$ 是一个连续 psh 穷竭。

</div>

[本章习题解答](SOLUTIONS.md#第四十一章)
