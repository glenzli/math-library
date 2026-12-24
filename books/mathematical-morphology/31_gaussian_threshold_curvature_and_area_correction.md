# 第三十一章　Gaussian 阈值步与面积校正

同一条边界不只可以让小圆盘投票，也可以先把前景指示函数加热一小段时间，再把温度过半的地方重新涂成前景。这两个操作看似不同，却给出相同的曲率方向。热扩散还有一个方便的旋钮：把所有地方使用的阈值略调低，可以补回因曲率而丢掉的面积。本章定量找出这次调整应从哪里开始。

## 31.1　热核在边界处先读到一个一维 Gaussian 分布

设 $D$ 为平面有界区域，其边界是紧的 $C^3$ 嵌入曲线（允许多个分支）。记外单位法向为 $\nu$，外向曲率为 $\kappa$，约定圆的 $\kappa=1/R$。取热核和温度场
$$
G_t(x)=\frac1{4\pi t}e^{-|x|^2/(4t)},\qquad
u_t=G_t*\mathbf1_D,\qquad t>0 .
$$
这里热方程为 $\partial_tu=\Delta u$，所以每个坐标的 Gaussian 位移方差是 $2t$。

**定理 31.1（阈值边界的一步法向位移）。** 对固定有界的实参数 $\ell$，设
$$
D_{t,\ell}=\{x:u_t(x)>\tfrac12+\ell\sqrt t\}.
$$
当 $t$ 充分小时，其边界是原边界上的法向图 $x+s_t(x;\ell)\nu(x)$，且一致地有
$$
s_t(x;\ell)=-(\kappa(x)+2\sqrt\pi\,\ell)t+O(t^{3/2}).
\tag{31.1}
$$
特别地，半阈值 $\ell=0$ 给外向位移 $-\kappa t$ 的首项。

**证明。** 在 $x$ 取切向水平、外法向竖直的坐标，与[第三十章](30_disk_median_and_local_curvature_displacement.md)一样把区域写为图下，$h(\xi)=-\kappa(x)\xi^2/2+O(|\xi|^3)$。令 $\Phi$ 为标准正态分布函数，$Z$ 为标准正态随机变量。先对局部图作光滑有界延拓，使 $|h(\xi)|\le C\xi^2$；在固定小盒外，延拓的图域可以与真实区域不同，但从近边界点到盒外需跨越固定距离，对热核卷积的差是 $O(e^{-c/t})$。独立积分掉法向的 Gaussian 位移，得到
$$
u_t(x+s\nu)
=\mathbb E\,\Phi\left(\frac{h(\sqrt{2t}\,Z)-s}{\sqrt{2t}}\right)
+O(e^{-c/t}).
\tag{31.2}
$$
紧的光滑边界给统一的图尺寸和导数界，所以这里的常数可统一选取。

当 $|s|\le Ct$，括号内的参数绝对值至多常数乘 $\sqrt t(1+Z^2)$。用 $\Phi(v)=1/2+v/\sqrt{2\pi}+O(|v|^3)$（第三阶导数有界），并用 Gaussian 矩控制误差，得
$$
u_t(x+s\nu)=\frac12-\frac{s+\kappa(x)t}{2\sqrt{\pi t}}+O(t).
\tag{31.3}
$$
其中 $\mathbb E h(\sqrt{2t}\,Z)=-\kappa(x)t+O(t^{3/2})$。取 $C$ 大于 $\sup|\kappa|+2\sqrt\pi\sup|\ell|+1$，在 $s=-Ct,Ct$ 代入可见温度差的符号相反，故有一个局部根。

还须排除多出来的边界。取固定的大常数 $B$，当一点到 $\partial D$ 的距离至少 $B\sqrt t$，一个半径 $B\sqrt t$ 的盘完全留在原来的一侧；其外热质量可使之小于 $1/4$，所以这些点仍在阈值的同一侧。余下的点在一致的法向邻域内。在 $|s|\le B\sqrt t$ 对（31.2）求关于 $s$ 的导数，主项为
$$
-\frac1{\sqrt{2t}}\,
\mathbb E\,\Phi'\left(\frac{h(\sqrt{2t}\,Z)-s}{\sqrt{2t}}\right).
$$
这步可向热核求导；前面的盒外误差相应至多为 $O(t^{-1/2}e^{-c'/t})$，因为 Gaussian 导数只多出一个多项式与尺度因子。限制期望到 $|Z|\le1$，括号内的参数一致有界，且 $\Phi'$ 在该有界区间有正下界，故温度沿法向严格下降。每条法线在这条带内便只交阈值一次，阈值面确为所述法向图。最后令（31.3）等于 $1/2+\ell\sqrt t$ 并乘 $2\sqrt{\pi t}$，得到（31.1）。

这就是 Merriman–Bence–Osher 扩散阈值法的平面一步机制，见[作者原文](https://www.sciencedirect.com/science/article/pii/S0021999184711053)。此处证明的是平滑初始边界上的单步展开，未将其外推为经过奇点后的迭代收敛。

## 31.2　统一调整一个阈值即可精确匹配面积

记 $P=|\partial D|$ 为边界总长（假设 $D$ 非空），平均曲率为 $\bar\kappa=P^{-1}\int_{\partial D}\kappa\,dS$。

**定理 31.2（面积校正阈值）。** 对充分小的 $t>0$，存在一个邻近半阈值的唯一选择
$$
\ell_t=-\frac{\bar\kappa}{2\sqrt\pi}+O(\sqrt t)
$$
使 $|D_{t,\ell_t}|=|D|$。它给出的边界位移一致地满足
$$
s_t(x;\ell_t)=-(\kappa(x)-\bar\kappa)t+O(t^{3/2}).
\tag{31.4}
$$

**证明。** 平面法向坐标 $(x,s)\mapsto x+s\nu(x)$ 的面积因子为 $1+\kappa(x)s$，因为切向微分正好乘这个因子。若法向图位移为 $s_t$，原区域到新区域的有符号面积差就是沿各条短法线从零积到 $s_t$，故
$$
|D_{t,\ell}|-|D|=\int_{\partial D}s_t(x;\ell)\,dS+O(t^2)
=-t\left(\int_{\partial D}\kappa\,dS+2\sqrt\pi\,\ell P\right)+O(t^{3/2}).
$$
这里误差对有界的 $\ell$ 一致。写 $\ell_0=-\bar\kappa/(2\sqrt\pi)$，选足够大的固定 $A$ 后，$\ell=\ell_0-A\sqrt t$ 和 $\ell=\ell_0+A\sqrt t$ 处面积差符号相反。阈值增加时，每条法向图都因局部严格下降的温度而连续且严格地向内移动，故面积连续、严格减小，在此区间必有且只有一个精确面积根。把 $\ell_t=\ell_0+O(\sqrt t)$ 代回（31.1）便得（31.4）。

只用首项 $\ell_0$ 能让面积在一阶不变；补上 $O(\sqrt t)$ 量级的阈值参数修正，才得有限步中真正的面积相等。关于此类区域体积校正策略可参阅 [Ruuth–Wetton](https://steveruuth.org/publications-pdes-on-surfaces/)。

## 习题

<div data-mb-exercise="ch31-ex01">

以半平面 $y\le0$ 为初始区域。写出直线法向上的热温度和阈值 $\tfrac12+\ell\sqrt t$ 的精确边界位置，再展开到首项位移。

</div>

<div data-mb-exercise="ch31-ex02">

以单个半径 $R$ 的圆盘为初始区域。求半阈值一步的面积变化首项。若采用精确面积校正，解释为什么这一步的边界不是“只在一阶不动”，而是确实不动。

</div>

<div data-mb-exercise="ch31-ex03">

两个半径满足 $R_1<R_2$ 的圆盘，其闭包互不相交。精确面积校正只保持二者面积之和。求相应平均曲率，并判断小圆与大圆各自边界的初始移动方向。

</div>

<div data-mb-exercise="ch31-ex04">

椭圆 $x^2/a^2+y^2/b^2\le1$ 在最高点附近，比较半径 $r$ 的圆盘多数步与热时间 $t$ 的半阈值步的一阶法向位移。选择怎样的 $t$ 能匹配两者？

</div>

<div data-mb-exercise="ch31-ex05">

若局部图是 $C^4$，证明（31.3）的误差可以由 $O(t)$ 提升为 $O(t^{3/2})$，从而局部阈值位移（31.1）的误差可改为 $O(t^2)$。要指出哪个奇次项因为 Gaussian 对称而消失。

</div>
