# 第十七章　椭球上的边界积分怎样算，等积球为什么不能替边

把椭球换成等积球以后，每一块已经指定的区域都保面积；但从同一对端点另画一条球面最短边，区域可能就被换掉了。要计算椭球上的多边形，最好先沿真实边界求面积积分，再决定在哪张图上表示它。本章把前面算好的椭球面积带和测地线参数接起来，还用转点附近的曲率直接检验这个边界差别。

## 17.1 纬带原函数与极点

沿用第九章，赤道半轴 $a$、极半轴 $b$，偏心率 $e=\sqrt{1-b^2/a^2}$。以 $\varphi$ 表示大地纬度，$M$ 为子午曲率半径，$G=N\cos\varphi$ 为纬圈半径。定义
$$
S(u)=\int_0^u\frac{1-e^2}{(1-e^2v^2)^2}\,dv,\qquad
C(\varphi)=a^2S(\sin\varphi),\qquad C_*=a^2S(1).
$$
于是 $C'=MG$，总面积为 $4\pi C_*$。第九章等积球半径为 $R_{\mathrm A}=\sqrt{C_*}$。本章把等积纬度记作 $\beta_{\mathrm A}$，而把第十五章的约化纬度记作 $\beta_{\mathrm r}$，两者各有自己的定义。

**定理 17.1（椭球边界面积）。** 在非极点设
$$
\eta_{\mathrm N}=(C_*-C(\varphi))\,d\lambda,\qquad
\eta_{\mathrm S}=-(C_*+C(\varphi))\,d\lambda .
\tag{17.1}
$$
两式分别在不含南极、不含北极的椭球上光滑延拓，外微分都是有向面积元。对避开相应极点的闭区域，面积等于正向边界积分。对于边界不经过极点的闭曲线，两个积分相差 $4\pi C_* w$，$w$ 为经度的展开绕数。

**证明。** 在非极点，$d\eta_{\mathrm N}=d\eta_{\mathrm S}=MG\,d\lambda\wedge d\varphi$，即第九章面积式带上方向。在北极附近用水平坐标 $(X,Y)$，有 $G=\sqrt{X^2+Y^2}$、$d\lambda=(X\,dY-Y\,dX)/G^2$。由 $G_\varphi=-M\sin\varphi$，换元得到
$$
C_*-C(\varphi)=\int_\varphi^{\pi/2}MG\,d\varphi
=\int_0^{G(\varphi)}\frac{r}{\sin\varphi(r)}\,dr .
$$
这里北极一侧 $\sin\varphi(r)=\sqrt{(a^2-r^2)/(a^2-e^2r^2)}$，在 $r=0$ 附近是 $r^2$ 的光滑正函数。令 $v=r^2$ 即知积分为 $G^2$ 乘一个光滑的 $G^2$ 函数，故可取消 $d\lambda$ 的分母，于北极仍光滑。南极的情形由 $\varphi\mapsto-\varphi$ 与 $C$ 为奇函数得到。再用 Stokes 公式得面积，最后 $\eta_{\mathrm N}-\eta_{\mathrm S}=2C_*d\lambda$，沿闭曲线积分即为所述差值。

## 17.2 沿已有椭球测地线积分，转点不是障碍

用第十五章的守恒常数 $c$。在 $0<|c|<a$ 时，取 $q=c/a$、$k=\sqrt{1-q^2}$，用沿弧长递增的参数 $u$ 写
$$
\sin\beta_{\mathrm r}=k\sin u,\qquad H(u)=\sqrt{1-e^2(1-k^2\sin^2u)}.
$$
由 $\tan\varphi=(a/b)\tan\beta_{\mathrm r}$ 得 $\sin\varphi=k\sin u/H(u)$，第十五章还给 $d\lambda/du=qH(u)/(1-k^2\sin^2u)$。代入（17.1），从 $u_0$ 到 $u_1$ 的边贡献就是
$$
a^2\int_{u_0}^{u_1}
\left[S(1)-S\!\left(\frac{k\sin u}{H(u)}\right)\right]
\frac{qH(u)}{1-k^2\sin^2u}\,du .
\tag{17.2}
$$
这里分母至少为 $q^2>0$，而 $H(u)\ge\sqrt{1-e^2}>0$，故包括纬度转点在内都能按普通光滑函数积分。经线边不经过极点时 $d\lambda=0$，贡献为零；赤道边直接用 $\varphi=0$ 得 $C_*\Delta\lambda$。若使用南原函数，只需改变（17.2）中括号的常数项。此处积分所用的是第十五章确定过的一条测地支段；如果只给两端点，选取正确支路是一项独立的任务。

若边是第十四章的恒方位线，并且不为纬线，令其恒方位为 $A$、保角纬向坐标为 $\psi$，则 $d\lambda=\tan A\,d\psi$，也可直接将它代入（17.1）。因此同一顶点表若把测地边换成恒方位边，一般会改变积分。不能只写“求顶点之间面积”而不说明采用哪一类边。

## 17.3 等积球保的是已经指定的边界

等积纬度满足 $\sin\beta_{\mathrm A}=C/C_*$，所以球面北原函数沿这个映射的拉回正好是 $\eta_{\mathrm N}$：
$$
R_{\mathrm A}^2(1-\sin\beta_{\mathrm A})\,d\lambda
=(C_*-C)\,d\lambda.
\tag{17.3}
$$
因此把完整边界映上去，边界积分不变。以下给出为何不能只映顶点、再重新用球面大圆相连的具体检验。

**命题 17.2（等积纬度通常不保测地线）。** 对任意 $e\in(0,1)$，存在一个北转点任意靠近赤道的椭球测地弧，其等积球像不是球面测地弧。

**证明。** 取一个很小的北转纬度 $\varphi_*>0$，以该点的正东方位指定测地线，由第十五章它确为转点，附近可用 $\lambda$ 作参数。当时 $d\varphi/ds=0$，且 $d\lambda/ds\ne0$；将第十五章的纬度驻值方程改写到转点，得到
$$
\frac{d^2\varphi}{d\lambda^2}=\frac{GG_\varphi}{M^2}
=-\frac{G\sin\varphi_*}{M}.
$$
另一方面 $R_{\mathrm A}^2\cos\beta_{\mathrm A}\,d\beta_{\mathrm A}/d\varphi=MG$。于是像曲线在同一点的纬度二阶导数为
$$
-\frac{G^2\sin\varphi_*}{R_{\mathrm A}^2\cos\beta_{\mathrm A}}.
\tag{17.4}
$$
若它是在此处正东的大圆弧，应用同一转点式于球（$G=R_{\mathrm A}\cos\beta_{\mathrm A}$、$M=R_{\mathrm A}$），应得到 $-\cos\beta_{\mathrm A}\sin\beta_{\mathrm A}$。两者均负，然而当 $\varphi_*\downarrow0$，其绝对值之比趋向
$$
\frac{1/S(1)}{(1-e^2)/S(1)}=\frac1{1-e^2}>1.
$$
这里用到 $G(0)=a$、$S'(0)=1-e^2$、$\sin\varphi_*/\varphi_*\to1$；$\beta_{\mathrm A}$ 也趋零。故对充分小的正转点，二阶导数不同，像曲线不能是大圆弧。

这个差别不与（17.3）冲突：如果在球上画回另一条大圆边，所求积分已经换了路径。只有边界本来随着映射完整保留，等积结论才保护原区域。经线、赤道等两边都特殊的弧不能用来验证一般等价。

## 继续阅读

- Charles F. F. Karney，[Algorithms for geodesics](https://doi.org/10.1007/s00190-012-0578-z)，论述椭球测地线的数值解及多边形面积。这里的公式用于已定支段，并不代替全球范围的逆测地线算法。

## 习题

[本章习题解答](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 保持赤道半轴 $a$ 固定，求小偏心率 $e$ 时椭球上北纬 $\pi/6$ 以北的极冠面积到 $e^2$ 项。并求它在椭球总面积中所占比例到同阶。说明两个展开的分母为何不同。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 在球面极限 $e=0$ 下，取 $0<q<1$、从向北离开赤道的 $u=0$ 到首个北转点，直接用（17.2）计算这条边的贡献，再用（16.4）复算。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 对固定椭球测地支段的 $q\ne0$，将参数沿一个完整的纬度振荡从 $u=0$ 积到 $2\pi$。证明带 $C(\varphi)$ 的积分抵消，边贡献为 $C_*$ 乘总展开经差。为什么这样并不能直接把它称为围成的面积？

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 取 $e=1/2$，比较小的正转点处，等积像曲线与经过该点、同向正东的大圆边的弯曲程度。判断充分靠近该点并离开它时，哪条曲线的纬度更高。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 对一条经度单调的非极点边，在连续展开经度上令 $g(\lambda)=C_*-C(\varphi(\lambda))$，且已知 $|g'|\le L$。将经度区间分段，用每段起点的 $g$ 值乘经差近似（17.1）的积分，给出只依赖分段和 $L$ 的误差上界。说明闭合多边形的各边误差如何合并。

</div>
