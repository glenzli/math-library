# 第一百一十四章　完成 Dirichlet L 函数：从带权 theta 交换得到函数方程

普通 zeta 的完成函数在前一章以前已具有 $s\leftrightarrow1-s$ 的对称方程。对于 Dirichlet 特征，上一章的 theta 尺度交换多了一个模长为一的常数，奇特征还多了一次幂权重。这两个变化会直接反映在 Mellin 积分中：Gamma 参数随奇偶性移动，而函数交换时除了 $1-s$，还要把特征换成其共轭。

## 114.1 把带权高斯和变成 L 级数

取模数 $q>1$ 的原始 Dirichlet 特征 $\chi$，仍令 $\chi(-1)=(-1)^\epsilon$（$\epsilon=0$ 或一）。在 $\operatorname{Re}s>1$ 定义
$$
 \Lambda(s,\chi)=
 \left(\frac q\pi\right)^{(s+\epsilon)/2}
 \Gamma\bigl((s+\epsilon)/2\bigr)L(s,\chi).
$$
由于 $\Theta_\chi$ 的正负项配成相同的项，上一章给
$$
 \begin{aligned}
 \tfrac12\int_0^\infty\Theta_\chi(t)t^{(s+\epsilon)/2-1}\,\mathrm dt
 &=\sum_{n\ge1}n^\epsilon\chi(n)
   \int_0^\infty e^{-\pi n^2t/q}t^{(s+\epsilon)/2-1}\,\mathrm dt\\
 &=\left(\frac q\pi\right)^{(s+\epsilon)/2}
   \Gamma\bigl((s+\epsilon)/2\bigr)L(s,\chi).
 \end{aligned}
 \tag{114.1}
$$
求值令 $u=\pi n^2t/q$，积分产生 $n^{-s-\epsilon}$，恰与外面的 $n^\epsilon$ 相消而留下 $n^{-s}$。令 $\sigma=\operatorname{Re}s>1$，绝对积分和被 $(q/\pi)^{(\sigma+\epsilon)/2}\Gamma((\sigma+\epsilon)/2)\sum_{n\ge1}n^{-\sigma}$ 控制，有限，所以重排合法。

原始性还控制整个积分的两个端点。对 $t\ge1$，由于 $|\chi(n)|\le1$，
$$
 |\Theta_\chi(t)|\le 2\sum_{n\ge1} n^\epsilon e^{-\pi n^2t/q}
 \le C_{q,\epsilon}e^{-\pi t/q},
$$
其中可用 $n^2-1\ge n-1$，将余下的和控制在 $2\sum_{n\ge1}n^\epsilon e^{-\pi(n-1)/q}$。对 $0<t\le1$，由 (113.4) 及同一大参数估计，
$$
 |\Theta_\chi(t)|\le C_{q,\epsilon}t^{-1/2-\epsilon}e^{-\pi/(qt)}.
$$
所以 (114.1) 的整个积分对任意 $s\in\mathbb C$ 均绝对收敛。对任意复紧集，其幂次在两端可用某个固定实幂控制；再乘任意有限次 $\log t$ 仍可积。特别地，差商中的 $\log t$ 与任意足够小的额外幂次保持可积，故积分对 $s$ 全纯。这是完成函数为整函数的直接证明。

## 114.2 尺度变换成为函数方程

**定理 114.1（原始特征的完成函数方程）。** 对上述原始 $\chi$，$\Lambda(s,\chi)$ 为整函数，且对所有复数 $s$，
$$
 \Lambda(s,\chi)=W_\chi\Lambda(1-s,\bar\chi),\qquad
 W_\chi=\frac{\tau_\chi}{i^\epsilon\sqrt q}.
 \tag{114.2}
$$

**证明。** 整函数性已由 (114.1) 及两端估计证明。$\bar\chi$ 与 $\chi$ 的原始模数、奇偶性相同，因为取共轭不改变群特征何时在约化核上恒一。把 (113.4) 代入 (114.1) 的全平面积分，
$$
 \Lambda(s,\chi)=\frac{W_\chi}{2}\int_0^\infty
       \Theta_{\bar\chi}(1/t)t^{(s-1-\epsilon)/2-1}\,\mathrm dt.
$$
令 $u=1/t$，这是 $W_\chi$ 乘
$$
 \frac12\int_0^\infty
 \Theta_{\bar\chi}(u)u^{(1-s+\epsilon)/2-1}\,\mathrm du
 =\Lambda(1-s,\bar\chi).
$$
两端都绝对收敛，所以换元在全复平面有效。由第 110 章，原始 $q>1$ 的 $L$ 函数是整函数；第 112 章给出 Gamma 的亚纯延拓，因此完成函数的三因子乘积与全平面积分通过亚纯恒等定理一致。证毕。

与第 112 章的普通 zeta 不同，这里不需要另行提取两个分式极点：原始且模数大于一的特征所加权的 theta 和在两个端点都具有指数衰减，所以积分本身已全纯。

## 114.3 用方程联结两个有限特殊值

取第 110 章的模四奇特征 $\chi$。由前一章，$W_\chi=1$，又 $\bar\chi=\chi$，故 $\Lambda(1,\chi)=\Lambda(0,\chi)$。由 $\Gamma(1/2)=\sqrt\pi$、$\Gamma(1)=1$，和第 110.3 节的 $L(0,\chi)=1/2$，
$$
 \Lambda(1,\chi)=\frac4\pi L(1,\chi),\qquad
 \Lambda(0,\chi)=\sqrt{4/\pi}\sqrt\pi\,(1/2)=1.
$$
于是获得 $L(1,\chi)=\pi/4$。这也可与实轴上的交错奇数倒数和互相核对：在 $[0,1]$ 上有限几何展开给
$$
 \frac1{1+x^2}=\sum_{j=0}^{M-1}(-1)^j x^{2j}
 +\frac{(-1)^M x^{2M}}{1+x^2}.
$$
积分后末项绝对值不超过 $1/(2M+1)$，故奇数倒数的交错和恰为 $\int_0^1(1+x^2)^{-1}\,\mathrm dx=\pi/4$。这个例子中，函数方程确实把非正整数处的有限多项式计算连接成了另一处级数值。

## 习题

<div data-mb-exercise="ch114-ex01">

对模三非主实特征，利用第 110.1 题的 $L(0,\chi)$ 与第 113.1 题的常数，求 $L(1,\chi)$。再用 $\int_0^1(1+x+x^2)^{-1}\,\mathrm dx$ 核对，说明逐项积分时余项消失。

</div>

<div data-mb-exercise="ch114-ex02">

取第 110.3 题的模五偶实特征。证明其 $W_\chi=1$，然后用 (114.2) 与 $L(0,\chi)=0$ 推出 $L'(0,\chi)$ 与 $L(1,\chi)$ 的精确倍数关系。

</div>

<div data-mb-exercise="ch114-ex03">

对原始模数 $q>1$ 的特征 $\chi$，证明 $s=-\epsilon-2j$（$j\ge0$）处 $L(s,\chi)$ 至少有一阶零点。可由 Gamma 递推先确认这些点的 Gamma 因子确有一阶极点，再利用完成函数全纯。

</div>

<div data-mb-exercise="ch114-ex04">

证明 $\Lambda(s,\bar\chi)=\overline{\Lambda(\bar s,\chi)}$。若 $W_\chi=e^{i\theta}$，再证明 $e^{-i\theta/2}\Lambda(1/2,\chi)$ 是实数。这里不要求该实数非零。

</div>

<div data-mb-exercise="ch114-ex05">

对实原始特征 $\chi$，若 $W_\chi=1$，证明完成函数在 $s=1/2$ 的所有奇数阶导数为零；若 $W_\chi=-1$，则所有偶数阶导数（含零阶）为零。说明后一个条件比单纯模长为一给出了怎样额外的中心信息；不要求构造满足后一个条件的特征。

</div>
