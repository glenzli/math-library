# 第一百零五章　Aubin–Mabuchi 能量与 Monge–Ampère 的变分结构

如果把每个 Kähler 势看作一个点，那么 $\omega_\varphi^n$ 可以理解成这个点对小扰动所产生的一份线性泛函。自然会问，它是不是某个标量能量函数的导数？答案是肯定的，而且能量沿势的直线插值是凹的。这个结构带来统一的比较不等式，也将指定体积的 Monge–Ampère 方程转化为一个在凸势空间中寻找极大点的问题。这里的计算只用光滑严格正的 Kähler 势，完整得到变分等价性，但不会把求极大点的存在性假定为理所当然。

## 105.1　能量函数和一阶变分

沿用上章的紧连通 Kähler 流形、正势空间 $\mathcal H_\omega$ 及总体积 $V=\int_X\omega^n>0$。定义 Aubin–Mabuchi 能量
$$
   E(\varphi)=\frac1{(n+1)V}
                 \sum_{j=0}^n\int_X\varphi\,
                                  \omega_\varphi^j\wedge\omega^{n-j}.
\tag{105.1}
$$
由此 $E(0)=0$。任意常数 $c$ 满足 $E(\varphi+c)=E(\varphi)+c$，因为各 $\omega_{\varphi+c}$ 不变，且每个混合积分由 (104.2) 都等于 $V$。

对任意光滑势路径 $\varphi_t\in\mathcal H_\omega$，记 $\dot\varphi_t$ 为时间导数，$\omega_t=\omega_{\varphi_t}$。有 $\dot\omega_t=\mathcal D\dot\varphi_t$。对 (105.1) 求导，可以在紧流形上逐项微分积分：
$$
 \begin{aligned}
 (n+1)V\frac d{dt}E(\varphi_t)
 &=\sum_{j=0}^n\int_X\dot\varphi_t\,\omega_t^j\wedge\omega^{n-j}\\
 &\quad+\sum_{j=1}^n j\int_X\varphi_t\,\mathcal D\dot\varphi_t
                             \wedge\omega_t^{j-1}\wedge\omega^{n-j}.
 \end{aligned}
$$
各混合形式闭；因此对第二行的每一项作第八十六章的两次积分分部（在紧无边界流形上不再需要截断），可将 $\mathcal D$ 从 $\dot\varphi_t$ 移到 $\varphi_t$。代入 $\mathcal D\varphi_t=\omega_t-\omega$，记
$$
                 I_j=\int_X\dot\varphi_t\,\omega_t^j\wedge\omega^{n-j},
$$
则右侧等于 $\sum_{j=0}^n I_j+\sum_{j=1}^n j(I_j-I_{j-1})$。这个望远镜和中，$I_j$ 的系数对 $0\le j<n$ 为 $1+j-(j+1)=0$，$I_n$ 的系数为 $n+1$。所以
$$
                         \frac d{dt}E(\varphi_t)
                         =\frac1V\int_X\dot\varphi_t\,\omega_t^n .
\tag{105.2}
$$
因此归一化体积形式 $\omega_\varphi^n/V$ 正是 $E$ 的一阶变分，而能量的定义已经包含了使所有重复积分项相消的系数。

## 105.2　直线凹性和两端体积的比较

固定 $\varphi,\psi\in\mathcal H_\omega$，令 $h=\psi-\varphi$，$\varphi_t=\varphi+th$，$0\le t\le1$。由凸性，$\omega_t=(1-t)\omega_\varphi+t\omega_\psi>0$。再对 (105.2) 求导，有
$$
 \begin{aligned}
   \frac{d^2}{dt^2}E(\varphi_t)
      &=\frac nV\int_X h\,\mathcal D h\wedge\omega_t^{n-1}\\
      &=-\frac{ni}{2\pi V}\int_X
                    \partial h\wedge\bar\partial h\wedge\omega_t^{n-1}
           \le0.
 \end{aligned}
\tag{105.3}
$$
最后一步由 (104.3) 的分部积分以及正性。若 $h$ 不是常数，则 $dh$ 在某点非零，严格正的 $\omega_t$ 使相应顶次密度在该点及其邻域严格正，故 (105.3) 对每个 $t$ 都严格负。因此 $E$ 在模去常数的意义下具有严格凹性。

对一元凹函数，左右端导数夹住整段的平均斜率。应用 (105.2) 得精确的夹逼
$$
 \frac1V\int_X(\psi-\varphi)\omega_\psi^n
        \le E(\psi)-E(\varphi)
        \le\frac1V\int_X(\psi-\varphi)\omega_\varphi^n.
\tag{105.4}
$$
整个论证不要求 $\psi-\varphi$ 的符号固定。若 $\psi\ge\varphi$，左侧非负，故能量不减；若两者不同，则在某个开集严格大于零，而 $\omega_\psi^n$ 为正光滑体积形式，所以左侧严格正。还可由 (105.4) 得
$$
             \inf_X(\psi-\varphi)\le E(\psi)-E(\varphi)
                                \le\sup_X(\psi-\varphi),
\tag{105.5}
$$
因为 $\omega_\psi^n/V,\omega_\varphi^n/V$ 都是概率体积测度。这说明光滑势的能量值随一致范数扰动是 Lipschitz 的；但该估计本身并不能证明一般奇异势的有限能量理论。

## 105.3　指定体积方程的变分表述

给定正的光滑体积形式 $\Omega$ 且 $\int_X\Omega=V$，定义
$$
                  \mathcal F_\Omega(\varphi)
                           =E(\varphi)-\frac1V\int_X\varphi\,\Omega.
\tag{105.6}
$$
它加入常数后不改变，且沿直线仍为凹函数。对任意光滑实 $h$，因 $\omega_\varphi>0$ 和 $X$ 紧致，$\varphi+th\in\mathcal H_\omega$ 对充分小的正负 $t$ 成立。由 (105.2)，得到
$$
          \left.\frac d{dt}\mathcal F_\Omega(\varphi+th)\right|_{t=0}
               =\frac1V\int_X h\,(\omega_\varphi^n-\Omega).
\tag{105.7}
$$
所以 $\varphi$ 是 $\mathcal F_\Omega$ 的临界点，当且仅当它满足 $\omega_\varphi^n=\Omega$。确实，若所有方向的导数为零，将差密度相对于固定正光滑体积 $\omega^n$ 写为实光滑函数 $h_0$，在 (105.7) 中取 $h=h_0$，得到 $\int_X h_0^2\,\omega^n=0$，故 $h_0=0$。

进一步，任何这样的临界点都是全局极大点：由 (105.4) 右侧，
$$
           E(\psi)-E(\varphi)
                        \le \frac1V\int_X(\psi-\varphi)\omega_\varphi^n
                         = \frac1V\int_X(\psi-\varphi)\Omega ,
$$
即 $\mathcal F_\Omega(\psi)\le\mathcal F_\Omega(\varphi)$。若 $\psi-\varphi$ 非常数，(105.3) 给严格凹性，使该不等式严格；相差常数的势有相同泛函值。反之任何 $\mathcal H_\omega$ 内的全局极大点也是临界点，因为所有光滑方向都允许充分小的双向变化。于是光滑严格正类别中的方程、临界点以及全局极大点三个概念等价，并且唯一到加常数。

这为后续更一般的能量空间中的变分求解提供了原型。要从这里真正构造解，还需要保证极大值可以在适当类别中达到、排除向无界奇性逃逸，并恢复解的正则性；这些问题没有被 (105.7) 自动解决。

## 习题

<div data-mb-exercise="ch105-ex01">

**练习 105.1。** 当 $n=1$ 时，将 $E(\varphi)$ 写成 $\frac1V\int_X\varphi\,\omega$ 减去一项非负梯度能量的形式。

</div>

<div data-mb-exercise="ch105-ex02">

**练习 105.2。** 固定 $\varphi\in\mathcal H_\omega$ 与实光滑函数 $h$，利用 (105.2)–(105.3) 写出 $E(\varphi+th)$ 在 $t=0$ 处的二阶 Taylor 展开。

</div>

<div data-mb-exercise="ch105-ex03">

**练习 105.3。** 利用 (105.4) 证明 $\mathcal H_\omega$ 上的 $E$ 对一致范数为 $1$-Lipschitz，即 $|E(\psi)-E(\varphi)|\le\|\psi-\varphi\|_\infty$。说明常数 $1$ 无法改小。

</div>

<div data-mb-exercise="ch105-ex04">

**练习 105.4。** 在 $\Omega=\omega^n$ 的情形，证明 $\mathcal F_\Omega$ 的最大值为 $0$，且所有极大点恰为常数势。

</div>

<div data-mb-exercise="ch105-ex05">

**练习 105.5。** 设 $\int_X\Omega\ne V$，仍形式上定义 (105.6)。说明加入任意常数后泛函如何变化，并由此证明这时不可能有全局极大点。

</div>

[本章习题解答](SOLUTIONS.md#第一百零五章)
