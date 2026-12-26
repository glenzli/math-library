# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

写 $u^v=u+v$，新相关为
$$
R^v(r)=R(r)+\langle u(x)+u(x+r)\rangle\cdot v+|v|^2
=R(r)+2m\cdot v+|v|^2 .
$$
后两项与 $r$ 无关，在 $2(R^v(0)-R^v(r))$ 中相消。也可直接用 $\delta_r u^v=\delta_r u$ 得到相同的结果。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

若 $r=\pi n$，相位差是 $\pi$，所以 $D=4(1-\cos\pi)=8$。速度差沿 $e$，而纵向方向是 $n$，故 $D_L=0$。若 $r=\pi e$，有 $n\cdot r=0$，两个探针相位相同，速度差为零，$D=D_L=0$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

令 $\vartheta$ 为 $n$ 与 $r$ 之间的极角，则
$$
\langle\cos(k n\cdot r)\rangle
=\frac12\int_0^\pi\cos(k|r|\cos\vartheta)\sin\vartheta\,\mathrm d\vartheta
=\frac12\int_{-1}^1\cos(k|r|s)\,\mathrm ds
=\operatorname{sinc}(k|r|).
$$
这包括 $r=0$ 的连续值。由 $\operatorname{sinc}z=1-z^2/6+O(z^4)$ 得 $D(\ell e_0)/\ell^2\to A^2k^2/6$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

$u(x-r)-u(x)$ 等于以 $x-r$ 为底点、分离向量 $r$ 的增量取负。由均匀性，换底点不改变增量分布，所以负向分离的增量与 $-\delta_r u$ 同分布。平方长度在取负时不变，向量分量取反，从而 $B(-r)=-B(r)$。若 $B(r)=B_L(|r|)\widehat r$，$r$ 取反时 $\widehat r$ 已变号，任何径向系数都满足这个奇性，故它无须为零。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

均匀性让单点速度分布与位置无关，各向同性使这个分布在旋转下不变。三个正交单位方向上的二阶矩因而相等，和为 $R(0)$，所以各为 $R(0)/3$。在固定非零 $r$ 的两点问题中，一般只能把垂直于 $r$ 的两个方向互相旋转而保留探针位置。沿 $r$ 的方向受不同约束，故没有这样的等分结论。

可用 1.3 节的各向同性波场检验这一点。令 $s=n\cdot\widehat r$。给定 $n$ 时，$e$ 在垂直于 $n$ 的圆上均匀，所以 $\langle(e\cdot\widehat r)^2\mid n\rangle=(1-s^2)/2$。在相位平均后再对 $s$ 积分，
$$
D_L(r)=\frac{A^2}{4}\int_{-1}^{1}(1-s^2)[1-\cos(k|r|s)]\,\mathrm ds .
$$
小间距时，其二次项为 $A^2k^2|r|^2/30$，因为 $\int_{-1}^1(s^2-s^4)\,\mathrm ds=4/15$。而 $D(r)/3$ 的二次项为 $A^2k^2|r|^2/18$，两者确实不同。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

相位的 $\cos^2$ 与 $\sin^2$ 平均都是 $1/2$。所以 $E=A(t)^2/4$，$\varepsilon=\nu k^2 A(t)^2/2$。由 $A'=-\nu k^2A$ 得 $E'=AA'/2=-\nu k^2 A(t)^2/2=-\varepsilon$。这里体力为零，与单点收支式相符。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

独立坐标下 $u_y$ 与 $x$ 无关，所以 $\langle u_y\cdot\nabla_xp_x\rangle=\nabla_x\cdot\langle u_yp_x\rangle$。均匀性使该两点期望只依赖 $y-x$，因此第二式等于 $-\nabla_y\cdot\langle u_yp_x\rangle$。在这一步才用到换导。因为 $p_x$ 与 $y$ 无关，后者等于 $-\langle p_x\nabla_y\cdot u_y\rangle=0$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

$A(0)^2=4$，相位差为 $\pi$，故 $D=8$。$\Delta_r D=4\cos\pi=-4$，$\varepsilon=(1/2)\cdot4/2=1$，所以 $-4\varepsilon=-4$。由振幅衰减式 $\partial_tD=-2\nu k^2D=-8$；另一方面 $2\nu\Delta_rD-4\varepsilon=-4-4=-8$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

单点收支式给出 $\varepsilon(t)=0$。在固定时刻，对每个 $x$，非负随机变量 $|\nabla u(t,x)|^2$ 的平均为零，所以它几乎必然为零。对所有有理坐标点取这些概率一事件的可数交，得到一个同时在稠密集上梯度为零的概率一事件。样本梯度连续使其在全空间为零。$\mathbb R^3$ 连通，逐样本沿线段积分，从而速度在空间上为常向量。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

写 $\xi=x-ct$。时间导数为 $(u_t-c\cdot\nabla u)(t,\xi)$，新对流项为 $((u+c)\cdot\nabla u)(t,\xi)$，其中 $c\cdot\nabla u$ 恰好相消。压力梯度、黏性、体力与散度都是原方程各项在 $(t,\xi)$ 的取值。速度差中加入的常向量相消，力差和梯度只是整体平移，均匀性不改变它们的平均，所以 $D,B,G,\varepsilon$ 保持原值。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

直接积分得到 $\frac{2}{\ell^2}\int_0^\ell s^2 g_2s^2\,\mathrm ds=2g_2\ell^3/5$。当 $g_2\ne0$，该项按距离的三次幂变化；当 $g_2=0$，该项恒为零。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

尺度项为 $-4\varepsilon\ell/3=-8$。误差估计为
$$
2\cdot\frac14\cdot1+\frac{2\cdot2}{3}\frac3{10}
=\frac12+\frac25=\frac9{10}.
$$
因此 $B_L(\ell)$ 落在 $[-89/10,-71/10]$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

由正弦的 Taylor 展开，$D'(\ell)=A^2k^2\ell/3+O(\ell^3)$。所以 $2\nu D'(\ell)/\ell\to 2\nu A^2k^2/3=4\varepsilon/3$。又有 $G(s)=\nu k^2 D(s)=O(s^2)$，故外力项除以 $\ell$ 后为 $\tfrac{2}{\ell^3}\int_0^\ell O(s^4)\,\mathrm ds=O(\ell^2)$。这时黏性项的首项正好抵消耗散的线性项。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

由 Cauchy–Schwarz，$|G(s)|\le MLs^{h+1}$。代入积分可得外力项绝对值至多
$$
\frac{2ML}{\ell^2}\int_0^\ell s^{h+3}\,\mathrm ds
=\frac{2ML}{h+4}\ell^{h+2}.
$$
这项估计保留了速度增量和体力增量各自提供的幂次。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

即便 $B$ 不沿径向，它在球上的散度定理仍给出 $\int_{|r|\le\ell}\nabla\cdot B=4\pi\ell^2\overline B_L(\ell)$。同样 $\int_{|r|\le\ell}\Delta D=4\pi\ell^2\overline D'(\ell)$，因为法向导数就是对 $\ell$ 求导，光滑性允许求导移入固定单位球面的积分。力项按球坐标得到 $8\pi\int_0^\ell s^2\overline G(s)\,\mathrm ds$。耗散项仍是 $-4\varepsilon(4\pi\ell^3/3)$。相加并除以 $4\pi\ell^2$，就是将定理 3.1 的三种统计量换成其方向平均后的等式。

</div>
