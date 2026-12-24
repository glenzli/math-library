# 第二十六章　同一只扬声器，为什么正面与侧面听起来不同

从声管的出口出来之后，声波不再只能沿一条轴走。同一块振膜上不同位置的声音，到观察点走的距离不一样。有些方向上，各处的振动叠加增强；另一些方向，即使振膜处处同相，路程差也会让它们抵消。本章从给定的振膜速度推出半空间的声压，接着给出远场近似的误差边界。这样既能说明近处和远处为什么不能用同一张方向图，也能算出离轴零点何时真的会出现在可观察的半空间内。

## 26.1　刚性挡板为什么带来两倍的格林函数

空气占据 $z>0$，密度 $\rho>0$，声速 $c>0$，采用前几章的时间因子 $e^{\mathrm i\omega t}$，令 $k=\omega/c>0$。挡板其余部分静止；把振膜上指向空气的法向速度记作 $g(y)$，$y=(y_1,y_2)\in\mathbb R^2$，并在振膜外延拓为零。小振幅下的压力 $p$ 服从 Helmholtz 方程和线性动量方程：
$$
(\Delta+k^2)p=0,\qquad
\boldsymbol{v}=-\frac{\nabla p}{\mathrm i\rho\omega},\qquad
\partial_zp\big|_{z=0}=-\mathrm i\rho\omega g.
$$
注意平面在声学区域的外法向朝下，给定的 $g$ 却朝上，所以 $\partial_np=+\mathrm i\rho\omega g$。以下采用无入射波的出射解。对光滑紧支撑的 $g$，点源格林函数 $G(X)=e^{-\mathrm ik|X|}/(4\pi|X|)$ 满足 $(\Delta+k^2)G=-\delta_0$。若观察点是 $X=(x,z)$，把 $X$ 和在平面下的镜像 $\widetilde X$ 两只格林源相加，在 $z=0$ 关于积分变量的外法向导数相消，函数值却相加。

**定理 26.1（半空间的 Rayleigh 积分）。** 对 $X=(x,z)$、$z>0$，声压是
$$
p(X)=\frac{\mathrm i\rho\omega}{2\pi}
\int_{\mathbb R^2}g(y)\frac{e^{-\mathrm ik|X-(y,0)|}}{|X-(y,0)|}\,dy .
\tag{26.1}
$$

**证明。** 在上半球里对解与上述 Neumann 格林函数作第二格林恒等式，其右边为 $G\partial_np-p\partial_nG$ 的边界积分。平面上第二项为零，第一项给出 (26.1) 的被积式。球冠上的贡献在半径趋无穷时消失：选出射条件使 $p=O(r^{-1})$、$\partial_rp+\mathrm ikp=o(r^{-1})$ 一致成立，而格林函数也满足同型估计，故两项中同一个 $-\mathrm ik$ 主项相消，积分是 $o(1)$。这给了表示式，因而在该出射类内也给唯一性。

反过来，积分在半空间内满足方程和出射条件。求 $\partial_z$ 后，核的主要奇性是 $-z/(|x-y|^2+z^2)^{3/2}$；它在整个平面上的积分为 $-2\pi$，且在 $z\downarrow0$ 时质量集中到 $x$。它与精确导数的差来自 $e^{-\mathrm ikR}(-1-\mathrm ikR)+1=O(R^2)$，其中 $R=|X-(y,0)|$；在 $g$ 的固定紧支撑上余项绝对值至多常数乘 $z/R$，积分趋零。因此 (26.1) 恢复指定的平面速度。证明也适用于紧支撑有界、逐片连续的 $g$：边界条件在各连续点成立，突变边缘可按几乎处处或弱迹理解。证毕。

## 26.2　远场读的是振膜速度的平面傅里叶变换

设 $g$ 支撑于半径 $a$ 的圆之内。将观测点写成 $X=r\boldsymbol{s}$，$|\boldsymbol{s}|=1$，$s_z>0$，令 $\sigma=(s_1,s_2)$ 为方向在挡板内的投影，并定义
$$
V(\eta)=\int_{\mathbb R^2}g(y)e^{\mathrm i\eta\cdot y}\,dy .
$$
这里用正指数，配合出射因子 $e^{-\mathrm ikr}$。若 $r>a$ 且 $R=|r\boldsymbol{s}-(y,0)|$，则
$$
0\le R-r+\sigma\cdot y
=\frac{|y|^2-(\sigma\cdot y)^2}{R+r-\sigma\cdot y}
\le\frac{a^2}{2(r-a)}.
\tag{26.2}
$$
同时 $|r/R-1|\le a/(r-a)$。第一条控制额外相位，第二条控制振幅因子。因此用 (26.1) 得到
$$
\begin{aligned}
p(r\boldsymbol{s})&=\frac{\mathrm i\rho\omega e^{-\mathrm ikr}}{2\pi r}
 \bigl[V(k\sigma)+E_r(\boldsymbol{s})\bigr],\\
|E_r(\boldsymbol{s})|&\le
 \|g\|_1\left[\frac a{r-a}+\frac{ka^2}{2(r-a)}\right].
\end{aligned}
\tag{26.3}
$$
第一项不是只要求观察距离大于振膜尺寸；当 $ka$ 很大，第二项可能主要。这个界是对所有方向一致的绝对误差界，不能在图样零点附近除以很小的 $V(k\sigma)$ 当成相对误差。尤其是远场方向图的零点未必是任一有限半径上的精确零点。

在均匀无耗介质中，平均声强向量是 $\operatorname{Re}(p\overline{\boldsymbol v})/2$，其散度为零：由动量式与 $\nabla\cdot\boldsymbol v=-\mathrm i\omega p/(\rho c^2)$，散度中的两项均为纯虚数。在远场可直接微分 (26.1) 的核，$R_r=(r-\sigma\cdot y)/R=1+O(r^{-2})$ 一致成立，所以径向速度为 $p/(\rho c)+O(r^{-2})$。远处半球的功率因而是
$$
{\mathcal P}=\frac{\rho c k^2}{8\pi^2}\int_{s_z>0}|V(k\sigma)|^2\,d\Omega .
\tag{26.4}
$$
对上半球内的连续场应用平均声强的守恒，再把下界面从 $z=\varepsilon$ 降到零，得 $\mathcal P=\operatorname{Re}\int p(y,0)\overline{g(y)}\,dy/2$。这里有紧支撑的平面速度，边界外没有法向通量；积分式的 $1/|x-y|$ 奇性在二维局部可积，保证平面压力有良好极限。光滑数据可直接取极限，分片光滑的振膜也可用有界光滑近似与上述可积核取极限。于是远处出射功率与整块振膜给空气做的平均功一致。

## 26.3　矩形振膜的两个方向不一定一样宽

矩形取为 $[-L_1/2,L_1/2]\times[-L_2/2,L_2/2]$，其速度处处为 $g_0$。分开积分，令 $\operatorname{sinc}t=\sin(t)/t$、$\operatorname{sinc}0=1$，有
$$
V(k\sigma)=g_0L_1L_2\,
\operatorname{sinc}\left(\frac{kL_1s_1}{2}\right)
\operatorname{sinc}\left(\frac{kL_2s_2}{2}\right).
\tag{26.5}
$$
在包含第一坐标轴和法线的平面内，$s_1=\sin\theta,s_2=0$，其中 $\theta$ 为离开正面的角。第一个零点满足 $\sin\theta=\lambda/L_1$，这里 $\lambda=2\pi/k$；若 $L_1<\lambda$，此切面内根本无可见零点，若相等则零点只在掠射极限。矩形的另一条边须用自己的长度，不能把对角线长度代进去。有限尺寸的振膜不是会自动向所有方向发出同样大声的点源，但当两条边都远小于波长时，这个模型确实接近上半空间内各方向等强。

历史核对可参阅 [Rayleigh，《The Theory of Sound》第二卷，第 302 节](https://jontalle.web.engr.illinois.edu/TEACH/BOOKS-Math/Rayleigh-VolII.pdf)，其中讨论刚性无限挡板内振动圆板；本章按本书的变量从格林恒等式推导。

## 习题

<div data-mb-exercise="ch26-ex01" data-mb-answer="ch26-ex01-answer">

**练习 26.1。** 将整个振膜速度平移为 $g_b(y)=g(y-b)$。比较两份振膜的精确声场与远场方向图，说明只知道远场幅值能否据此区分一个整体平移。

</div>

<div data-mb-exercise="ch26-ex02" data-mb-answer="ch26-ex02-answer">

**练习 26.2。** 矩形两边分别为 $4\lambda$ 和 $\lambda/2$。在两条主平面内分别求第一个离轴零点，若不存在则说明理由。

</div>

<div data-mb-exercise="ch26-ex03" data-mb-answer="ch26-ex03-answer">

**练习 26.3。** 两份相同的振膜速度分布分别移至 $(d/2,0)$ 与 $(-d/2,0)$，并取相反相位。给出远场变换，找第一主平面中阵列因子额外造成的正角度零点，并说明何时不存在这样的上半空间零点。

</div>

<div data-mb-exercise="ch26-ex04" data-mb-answer="ch26-ex04-answer">

**练习 26.4。** 已知 $ka=6$。分别在 $r=20a$ 与 $r=100a$ 计算 (26.3) 的归一化绝对误差上界，说明这能不能保证任一离轴零点处的相对误差小于百分之五。

</div>

<div data-mb-exercise="ch26-ex05" data-mb-answer="ch26-ex05-answer">

**练习 26.5。** 固定紧支撑的 $g$，且 $\int g=0$。令 $\boldsymbol m=\int yg(y)\,dy$。在 $k\downarrow0$ 时从 (26.4) 计算辐射功率的首个可能非零项，并说明 $\boldsymbol m=0$ 时还能给怎样的阶数上界。

</div>
