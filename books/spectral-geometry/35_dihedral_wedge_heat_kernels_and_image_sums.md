# 第三十五章　把热源沿两面墙照镜子，为什么有些角里只需有限张镜像

半平面有一面墙：把热源照到墙另一边，同号的镜像使通量为零，反号的镜像使温度为零。若有两面墙，一次反射之后还会撞到另一面，于是不断出现新镜像。两墙夹角是 $\pi/m$ 时，刚好绕一圈便回到起点，全部镜像组成一个有限群。

**先修。** [一维热核与热迹](02_heat_traces_for_one_dimensional_spectra.md)、平面高斯热核、Dirichlet 与 Neumann 边界。

## 35.1　为什么两次反射生成一圈有限扇区

令

$$
W_\alpha=\{(r,\theta):r>0,\ 0<\theta<\alpha\},\qquad \alpha=\pi/m,\quad m\ge2.
$$

两条壁所在直线的反射分别为 $S_0,S_\alpha$。复合 $S_\alpha S_0$ 是转过 $2\alpha$ 的旋转 $R$，阶为 $m$。二面体群

$$
\mathcal D_m=\{R^j,\ R^jS_0:0\le j<m\}
$$

有 $m$ 个旋转与 $m$ 个反射，将开放楔域搬到 $2m$ 个不同的扇区；这组扇区把平面分完，只差有限条边界射线。惯例 $G_t(x)=(4\pi t)^{-1} e^{-|x|^2/(4t)}$ 为整个平面的热核。

## 35.2　镜像和怎样自动满足两面边界

对 $\chi=\det$ 或 $\chi\equiv1$，取测试初值 $f\in C_c^\infty(W_\alpha)$，在扇区 $gW_\alpha$ 上以

$$
F_\chi(gy)=\chi(g) f(y)
$$

延拓。$f$ 的支撑在角点与两面墙之外，所以延拓是光滑紧支撑函数。由于高斯核在正交变换下不变，卷积 $G_t*F_\chi$ 也满足 $u(t,gx)=\chi(g)u(t,x)$。限制回楔域得到热方程解，初值为 $f$。反射奇对称时，边界点被自己的镜面反射固定，解值只能为零；反射偶对称时，法向导数变号，故其边界值为零。

将卷积积分分成 $gW_\alpha$ 的各块并换回 $W_\alpha$，得到

$$
\begin{aligned}
K_{\rm D}(t;x,y)&=\sum_{g\in\mathcal D_m}\det(g)\,G_t(x-gy),\\
K_{\rm N}(t;x,y)&=\sum_{g\in\mathcal D_m}G_t(x-gy).
\end{aligned} \tag{35.1}
$$

这两式给 Dirichlet 与 Neumann 半群的核，不只是形式上的边界值计算。解在平面光滑且以高斯尾部衰减；在角点用一条半径 $\epsilon$ 的小圆弧截去，积分分部的弧上边界项随 $\epsilon$ 趋零，故限制得到相应能量空间的弱解。两份解若初值相同，差的平方 $L^2$ 范数有导数 $-2\int|\nabla u|^2$（Dirichlet 值或 Neumann 通量使墙项为零）；初值为零，差恒为零。最后用内部光滑紧支撑数据在 $L^2$ 中稠密，将核公式推广到对应的 $L^2$ 热半群。

## 35.3　区分旋转镜像与反射镜像

在 $x=y=(r,\theta)$，只需观察各群元造成的位移。旋转 $R^j$ 的位移长度为 $2r|\sin(j\alpha)|$。反射 $R^jS_0$ 的镜轴角为 $j\alpha$，位移长度为 $2r|\sin(\theta-j\alpha)|$。代入得

$$
K_{\rm D/N}(t;x,x)=\frac1{4\pi t}
\left[
1+\sum_{j=1}^{m-1}e^{-r^2\sin^2(j\alpha)/t}
+\sigma_{\rm D/N}\sum_{j=0}^{m-1}e^{-r^2\sin^2(\theta-j\alpha)/t}
\right], \tag{35.2}
$$

其中 $\sigma_{\rm D}=-1,\ \sigma_{\rm N}=1$。第一项来自恒等变换下未移动的像。旋转项只会在离顶点很近处留下明显贡献，而反射项也可能沿实际墙延伸很远。下一章分别积分，会看到周长项与角点项的来源并不同。

## 习题

[查看本章题解](SOLUTIONS.md#第三十五章)

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 取直角楔域（第一象限）。证明 (35.1) 的两个核分别是两份半直线 Dirichlet 核、两份半直线 Neumann 核的乘积。

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 对夹角 $\pi/3$ 的楔域，列出群中的旋转角与镜轴角，分别给出 Dirichlet 与 Neumann 的各镜像符号。

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 不再引用初值延拓，从 (35.1) 直接用群重排验证 Dirichlet 在两边为零、Neumann 在两边法向导数为零。

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 固定内部点 $y$，用扇区分割证明 $\int_{W_\alpha} K_{\rm N}(t;x,y)\,dx=1$。为什么同一个计算不能直接给出 Dirichlet 热量守恒？

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 在第一象限的点 $x=(a,b)$（$a,b>0$），把 $K_{\rm D}(t;x,x)$ 化为一个因式乘积，并说明从 $a\downarrow0$ 可以直接读出哪条边界条件。

</div>
