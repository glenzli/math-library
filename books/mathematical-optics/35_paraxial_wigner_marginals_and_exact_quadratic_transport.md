# 第三十五章　光束的一条边向哪走，能不能用同一张图看到位置和方向

把一束光投在屏幕上，可以量它在哪些地方亮；把屏幕移到远场，又能量它主要往哪些方向走。但这两幅图没有直接回答「左边的光在朝里收，还是朝外散」：相同的亮度和角分布，仍可能来自一束会聚光或一束发散光。本章用横向两点的复振幅乘积构造一张相空间图。在自由传播和二次折射率模型下，这张图沿几何光线搬运是一条精确等式，并不需要先把衍射丢掉；强度要在搬运后对方向重新积分，干涉也仍然保留。为此，我们不能把图上的每个格子当成非负光子数。

## 35.1　两张单变量图来自同一个复振幅

只保留一个横向坐标 $x$；$z$ 是传播距离。设 $\varepsilon>0$ 为波数的倒数，在前两章的均匀介质中即 $\varepsilon=1/\kappa$。取无损标量近轴模型
$$
 i\varepsilon\partial_z u=-\tfrac{\varepsilon^2}{2}\partial_x^2u+V(x,z)u,
 \tag{35.1}
$$
$V$ 为实。这里的 $p$ 是以传播波数为单位的横向波矢，在近轴范围可理解为传播倾角。假设所用振幅和导数足够光滑且迅速衰减；下文不讨论硬光阑后的矩发散或传播到近轴模型以外的问题。定义
$$
 \begin{aligned}
 W_u(x,p)&=\frac{1}{2\pi\varepsilon}\int_{\mathbb R}
     e^{-ipy/\varepsilon}u(x+y/2)\overline{u(x-y/2)}\,dy,\\
 \widehat u_\varepsilon(p)&=\frac{1}{\sqrt{2\pi\varepsilon}}
        \int_{\mathbb R}e^{-ipx/\varepsilon}u(x)\,dx .
 \end{aligned}
 \tag{35.2}
$$
$W_u$ 称为 Wigner 分布。它为实，因为共轭后可令 $y\mapsto-y$。有了这一定义，哪种积分对应强度、哪种积分对应角谱，就有了统一的答案。

**命题 35.1（两个边缘与局部横向通量）。** 对每个 $x,p$，
$$
 \int_{\mathbb R}W_u(x,p)\,dp=|u(x)|^2,\qquad
 \int_{\mathbb R}W_u(x,p)\,dx=|\widehat u_\varepsilon(p)|^2,
 \tag{35.3}
$$
并且
$$
 \int_{\mathbb R}p\,W_u(x,p)\,dp
 =\varepsilon\,\operatorname{Im}(\overline{u(x)}\,u_x(x)).
 \tag{35.4}
$$

**证明。** 记 $G(x,y)=u(x+y/2)\overline{u(x-y/2)}$。按 (35.2) 的归一化逆变换，
$G(x,y)=\int e^{ipy/\varepsilon}W_u(x,p)\,dp$，取 $y=0$ 就是位置边缘。对 $y$ 微分后取零，$\partial_y G(x,0)=\tfrac12(u_x\bar u-u\bar u_x)$，乘 $-i\varepsilon$ 得 (35.4)。至于角谱边缘，将 $(x,y)$ 变为 $(a,b)=(x+y/2,x-y/2)$，Jacobian 的绝对值为一，双积分恰好分离为 $\widehat u_\varepsilon(p)$ 与其共轭的乘积。$\square$

尽管两个边缘非负，$W_u$ 本身不必非负。例如取任何归一化的奇函数 $u$，则
$$
 W_u(0,0)=-\frac{1}{2\pi\varepsilon}\int |u(y/2)|^2\,dy
          =-\frac1{\pi\varepsilon}.
$$
这个负值不是一个检测点出现了负光强，来自横向不同点的波动相干关系；对 $p$ 积分后，仪器看到的仍是 $|u(0)|^2=0$。反过来，完整 $W_u$ 的逆 Fourier 变换给全部两点乘积，对确定的相干振幅足以恢复 $u$（至多差一个常相位）。位置和角度各自只保留一个边缘，合起来也未必能取代整张相空间图。

## 35.2　二次介质中，几何搬运对波动数据是精确的

**定理 35.2（二次近轴系统的精确输运）。** 若 $V(x,z)=\frac12 a(z)x^2+b(z)x+c(z)$，则 $W=W_{u(\cdot,z)}$ 精确满足
$$
 \partial_z W+p\partial_x W-(a(z)x+b(z))\partial_p W=0 .
 \tag{35.5}
$$
若 $S_z$ 是
$$
 \frac{d}{dz}S_z=\begin{pmatrix}0&1\\-a(z)&0\end{pmatrix}S_z,\qquad S_0=I ,
$$
且 $d_z$ 是初始为零的受迫特解，则轨线为 $Z(z)=S_z Z(0)+d_z$（$Z=(x,p)^T$），分布满足 $W_z(Z)=W_0(S_z^{-1}(Z-d_z))$，且 $\det S_z=1$。

**证明。** 令 $G$ 如命题 35.1 的证明，并写入 $z$ 依赖。由 (35.1) 求导，
$$
 \partial_zG=i\varepsilon\,\partial_x\partial_y G
      -\frac{i}{\varepsilon}\,[V(x+y/2,z)-V(x-y/2,z)]G.
 \tag{35.6}
$$
第一项来自 $\partial_x\partial_yG=\tfrac12(u_{xx}(x+y/2)\bar u(x-y/2)-u(x+y/2)\bar u_{xx}(x-y/2))$。二次势的方括号精确等于 $y(a(z)x+b(z))$。按 (35.2) 对 $y$ 作 Fourier 变换，将 $\partial_y$ 变成 $ip/\varepsilon$、将 $y$ 变成 $i\varepsilon\partial_p$，就得 (35.5)。其特征线满足 $x'=p,\ p'=-(a(z)x+b(z))$，系数矩阵的迹为零，故 $\det S_z=1$。沿这些线 $W$ 不变，即得变换式。$\square$

积分 (35.5) 的 $p$ 变量，得到 $\partial_z |u|^2+\partial_x(\int pW\,dp)=0$。代 (35.4) 后正是第 33 章的一维连续性方程。自由传输取 $a=b=0$，相空间是剪切而非简单平移：$W_z(x,p)=W_0(x-zp,p)$。因此即使每个方向上的量只是照原样搬运，屏幕的强度仍可通过不同方向的相干项重叠而变化。

薄透镜（焦距 $f\neq0$）若只乘相位 $e^{-ix^2/(2\varepsilon f)}$、没有削光，则 (35.2) 里的两点相位差是 $-xy/(\varepsilon f)$，故
$$
 W_{\mathrm{out}}(x,p)=W_{\mathrm{in}}(x,p+x/f).
 \tag{35.7}
$$
光线角度的变换是 $p_{\mathrm{out}}=p_{\mathrm{in}}-x/f$。自由段和薄透镜可连续相接，用二维矩阵合成即可；波动信息没有在这个运算里被换成概率。[Bastiaans 的一阶光学论文](https://doi.org/10.1364/JOSA.69.001710)给出了相空间与光学变换的这一联系。

不能把这一精确性推广到任意折射率。若 $V$ 是关于 $x$ 的三次或四次多项式，方括号多出 $y^3 V_{xxx}(x,z)/24$；输运式的左边应写成 $\partial_z W+p\partial_x W-V_x\partial_p W$，右边是 $-\varepsilon^2 V_{xxx}\partial_p^3 W/24$。这个修正不会使位置边缘守恒失效，却说明高阶像差并不是把相空间图沿同一条几何轨迹精确搬运。

## 习题

<div data-mb-exercise="ch35-ex01">

**35.1　两点乘积怎么找回振幅。** 从 $W_u$ 写出 $u(a)\overline{u(b)}$ 的积分式。固定一个 $u(b)\neq0$ 的点，说明怎样重建振幅且剩下的自由度恰是常相位。

</div>

<div data-mb-exercise="ch35-ex02">

**35.2　倾斜波前不会改变即时亮度。** 取 $\widetilde u(x)=e^{ip_0 x/\varepsilon}u(x)$，求 $W_{\widetilde u}$ 和两个边缘的变化，并独立用 (35.4) 核对局部横向通量的变化。

</div>

<div data-mb-exercise="ch35-ex03">

**35.3　原点负值能否因归一化而消失。** 若归一化纯振幅 $u$ 是偶函数或奇函数，分别计算 $W_u(0,0)$。对奇函数说明为何它的近原点负值不与 (35.3) 冲突。

</div>

<div data-mb-exercise="ch35-ex04">

**35.4　透镜放在哪一步会改变什么。** 先过焦距 $f$ 的薄透镜，再在均匀介质中走距离 $z$，求前后相空间坐标的矩阵以及出射 $W$ 对入射 $W$ 的拉回式。若顺序倒过来，两个矩阵是否相同？

</div>

<div data-mb-exercise="ch35-ex05">

**35.5　四次势还可以精确按光线搬运吗。** 设 $V(x)=g x^4/4$，从 (35.6) 推得完整输运式及三阶方向导数项。对 $p$ 积分，验证位置强度仍满足第 33 章的通量守恒式。

</div>

[查看习题解答](SOLUTIONS.md#第三十五章)
