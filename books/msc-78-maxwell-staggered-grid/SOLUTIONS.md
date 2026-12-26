# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

按周期顺次取差得 $DE=(1,-2,-1,2)$ 和 $D^*H=(2,-1,2,-3)$。因为 $h=1$，
$$
\langle DE,H\rangle=0-2+1+4=3,\qquad
\langle E,D^*H\rangle=2-2+0+3=3 .
$$
两式中的首尾项都使用周期回绕。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

对所有 $j$ 求和，$\sum_j (E_{j+1}-E_j)=0$，同样 $\sum_j(H_{j-1/2}-H_{j+1/2})=0$。所以磁场更新中磁场总和不变，电场更新中电场总和不变。若两场起初都是空间常量，两个差分处处为零，后续各场始终等于各自的初始常量。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

已知 $H^{3/2}=(1,-1)$ 和 $E^1=(0,0)$。因此 $E^2=(0,0)+\tfrac12(-2,2)=(-1,1)$。有 $DE^2=(2,-2)$，故 $H^{5/2}=(1,-1)-\tfrac12(2,-2)=(0,0)$。所以
$$
\mathcal H^2=\tfrac12\|(-1,1)\|^2+\tfrac12\langle(0,0),(1,-1)\rangle=1.
$$

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

$N$ 偶数保证棋盘数据在首尾回绕处仍相邻变号。于是 $(DE)_{j+1/2}=-2(-1)^j/h$。用相同的格距权重作平方求和，得 $\|DE\|^2=(4/h^2)\|E\|^2$，所以 $\|DE\|/\|E\|=2/h$，确实达到上界。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

先从第二个更新式移项，$E^n=E^{n+1}-\tau D^*H^{n+1/2}$。此式右侧全已知。再代入第一式得到 $H^{n-1/2}=H^{n+1/2}+\tau D E^n$。逐式代回原更新，分别恢复给定的电场和磁场，所以反演存在且唯一。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

$\sin(\xi/2)=\sin(\pi/6)=1/2$，故正频分支满足 $\sin(\Omega/2)=1/4$，即 $\Omega=2\arcsin(1/4)$。两个模态方程中两侧的正系数都为 $1/4$，因此有 $\mathsf H=\mathsf E$。由于模态非零，二者均不为零，比例为 $1$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

当 $0<\xi<\pi$，$\xi/2$ 在反正弦的主值区间，所以 $\Omega=2\arcsin(\sin(\xi/2))=\xi$。再由 $\sigma=1$ 知 $\tau=h$，从而 $\omega/k=\Omega h/(\xi\tau)=1$。这个条件只涉及 $\xi<\pi$ 的正频分支；在偶数网格的 $\xi=\pi$，两根合并，更新矩阵还有一个线性增长方向，已由定理 2.2 直接给出。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

$N_0(1,0)^\top=(-2,2)^\top$，所以
$$
(a_n,b_n)=(-1)^n(1+2n,-2n).
$$
当 $n=1$，公式给出 $(-3,2)$。从两次更新直接算，先有 $b_1=b_0+2a_0=2$，再有 $a_1=a_0-2b_1=-3$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

由第一章的交叉式，$\|E^n\|^2=Nh\,a_n^2$、$\|H^{n-1/2}\|^2=Nh\,b_n^2$，且 $\langle DE^n,H^{n-1/2}\rangle=-(2/h)Nh\,a_nb_n$。所以
$$
\mathcal H^n=\frac{Nh}{2}\left(a_n^2+b_n^2+2\sigma a_nb_n\right).
$$
当 $\sigma=1$，取 $(a_0,b_0)=(1,-1)$ 使平方 $(a_0+b_0)^2=0$。更新给 $b_1=-1+2=1$、$a_1=1-2=-1$，仍是零能量而非零的场。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

$\xi\downarrow0$ 时，群速度的分子与分母都趋于 $1$，所以 $v_g\to1$。$\xi\uparrow\pi$ 时分子趋于零，分母趋于 $\sqrt{1-\sigma^2}>0$，所以 $v_g\to0$。最高频处相位速度为 $2\arcsin(\sigma)/(\pi\sigma)>0$，因为 $\sigma>0$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

下边横向梯度是 $1-0=1$，上边是 $4-2=2$。左边竖向梯度为 $2-0=2$，右边是 $4-1=3$。故旋度为 $(3-2)-(2-1)=0$，与 $CG=0$ 一致。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

记顶点 $(i,j)$ 周围四个中心值为 $H_{\mathrm{NE}},H_{\mathrm{NW}},H_{\mathrm{SE}},H_{\mathrm{SW}}$。横边贡献在除以 $h_xh_y$ 前是 $H_{\mathrm{NE}}-H_{\mathrm{SE}}-H_{\mathrm{NW}}+H_{\mathrm{SW}}$。竖边贡献在除以同样的乘积前是 $H_{\mathrm{NW}}-H_{\mathrm{NE}}-H_{\mathrm{SW}}+H_{\mathrm{SE}}$。逐个中心值相消，所以散度为零。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

$h_x^{-2}+h_y^{-2}=100+25=125$，故严格上界是 $1/\sqrt{125}=1/(5\sqrt5)$。因为 $\sqrt{125}/10=\sqrt5/2>1$，$\tau=1/10$ 不满足；$\sqrt{125}/20=\sqrt5/4<1$，所以 $\tau=1/20$ 满足。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

第一次磁场更新仍给出零。电场只在所给横边上变为 $-\tau J_0$，其余仍为零。对左端 $(i,j)$，该边是散度差的右边项，贡献为 $-\tau J_0/h_x$；对右端 $(i+1,j)$，它是左边项，贡献为 $+\tau J_0/h_x$。电荷在这两个端点必须分别更新为这两个值，其余顶点为零。它们之和为零，且逐点符合 $-\tau\operatorname{Div}J^{1/2}$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

$CE^0=CG\phi=0$，第一次磁场保持零，因此电场也保持 $G\phi$。同样的两步可归纳延续，得到所有的 $E^n=G\phi$ 和 $H^{n-1/2}=0$。当 $\phi$ 是单位脉冲时，该顶点四个相邻顶点的 $\phi$ 都是零，两个方向的二阶差各为 $-2$，所以 $\operatorname{Div}E^0=-4$。该梯度场可以有非零散度，即使其离散旋度严格为零。

</div>
