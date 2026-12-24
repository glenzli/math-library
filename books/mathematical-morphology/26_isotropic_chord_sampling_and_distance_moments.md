# 第二十六章　各向同性截弦、长度偏置与点对距离

一张圆纸片上说“随机画一条穿过它的直线”，至少可以指两件事：先抽直线再要求它命中圆片，或者先在圆片上抽一个点，再从这个点画线。第二种做法更容易落在长弦上，即使两种方向在圆片中都是均匀的。本章先给直线的采样定好规范，再把弦长的高阶矩换成形状内两个独立随机点的距离矩。

## 26.1 直线的测度与命中概率

设 $K\subset\mathbb R^2$ 为紧凸体，有非空内部。记面积 $A=|K|$、周长 $P=P(K)$，周长采用[第二十二章](22_cauchy_projection_area_and_mean_projected_perimeter.md)平面凸体的约定。将无取向直线写为
$$
u_\theta=(\cos\theta,\sin\theta),\quad
n_\theta=(-\sin\theta,\cos\theta),\quad
\ell_{\theta,s}=\{s n_\theta+t u_\theta:t\in\mathbb R\},
\quad 0\le\theta<\pi,\ s\in\mathbb R.
$$
其仿射参数测度取 $d\Lambda=ds\,d\theta$。平移在固定方向给 $s$ 加一个常数，旋转平移角度，若跨过角度区间端点还可能将 $s$ 改号；两者都保持 $d\Lambda$。记 $L(\theta,s)$ 为直线在 $K$ 中截得的弦长，未命中或只相切时为零。

**命题 26.1（命中测度和一阶矩）。** 命中正长度弦的直线集合满足
$$
\Lambda\{L>0\}=P,\qquad \int L\,d\Lambda=\pi A.
\tag{26.1}
$$

**证明。** 固定 $\theta$ 时，投影到法向轴上的区间长度为 $w_K(n_\theta)$。内部投影坐标产生正长度弦，端点对 $ds$ 没有质量，所以 $\int\mathbf1_{\{L>0\}}ds=w_K(n_\theta)$。先对凸多边形验证平面投影公式：把所有边投影到法向轴，在一般投影位置，一条垂直于该轴的截线从边界入、出各一次。因此各边投影长度的和等于两倍投影区间的宽度；投影恰压平一条边的情况不影响长度和。对一条边向量 $e$，有 $\int_0^\pi|\langle e,n_\theta\rangle|\,d\theta=2|e|$。把边投影公式对方向积分，得到 $\int_0^\pi w_K(n_\theta)\,d\theta=P$。一般 $K$ 可用有内点的凸多边形在 Hausdorff 距离下逼近，宽度一致收敛，周长按第二十二章的平行体公式连续，故等式仍成立。

另一方面，固定 $\theta$ 后沿直线方向切片，$\int L(\theta,s)\,ds=A$。再对 $\theta$ 积分得（26.1）的第二式。

**定义 26.2（两种截弦律）。** 直线律是 $d\Lambda$ 限制在 $\{L>0\}$ 后除以 $P$；点律是先在 $K$ 按面积均匀取点，在 $[0,\pi)$ 独立均匀取 $\theta$，再记录过该点的直线。分别记期待值为 $\mathbb E_{\mathrm{line}}$ 与 $\mathbb E_{\mathrm{point}}$。

**命题 26.3（长度偏置）。** 对非负可测函数 $f$，
$$
\mathbb E_{\mathrm{point}}f(L)
=\frac{1}{\pi A}\int Lf(L)\,d\Lambda
=\frac{\mathbb E_{\mathrm{line}}[Lf(L)]}{\mathbb E_{\mathrm{line}}L},
\qquad
\mathbb E_{\mathrm{line}}L=\frac{\pi A}{P}.
\tag{26.2}
$$

**证明。** 均匀点取样时，固定 $\theta$ 后用 $(s,t)$ 表示点。对同一条线的所有点，$f(L)$ 相同；沿它的弦积分只多乘该弦长度 $L$。点与角度的联合密度为 $1/(\pi A)$，故得到第一式。再使用（26.1）的归一化得后两式。

由直线律抽取的 $\theta$ 一般**不是**均匀方向，其密度为 $w_K(n_\theta)/P$；若先均匀挑方向，再从这个方向的投影区间内均匀挑直线，则生成的是第三种取样法。[第二十四章](24_directional_covariograms_and_chord_distributions.md)讨论的是固定方向后的投影取样；把方向也随机化时，不能省略这一层权重。

## 26.2 把两个点按所在直线分组

**定理 26.4（弦积分与距离矩）。** 对 $p>1$，
$$
\int L^p\,d\Lambda
=\frac{p(p-1)}2\int_K\int_K |x-y|^{p-3}\,dy\,dx .
\tag{26.3}
$$
特别地，$\mathbb E_{\mathrm{line}}L^3=3A^2/P$。

**证明。** 对右边的距离积分写 $y=x+\rho u_\theta$ 或 $y=x-\rho u_\theta$，其中 $\rho>0,0\le\theta<\pi$。两个符号一起覆盖全圆方向，极坐标面积元是 $\rho\,d\rho\,d\theta$。再把 $x$ 写成 $s n_\theta+t u_\theta$，其面积元为 $ds\,dt$；分别令 $t'=t+\rho$ 和 $t'=t-\rho$。两个符号恰好合成同一条线上全部有序坐标对 $(t,t')$，不再额外加系数。于是右边不含常数的积分等于
$$
\int_0^\pi\int_{\mathbb R}\int_{I_{\theta,s}}\int_{I_{\theta,s}}
|t-t'|^{p-2}\,dt'\,dt\,ds\,d\theta,
$$
其中 $I_{\theta,s}=\{t:s n_\theta+t u_\theta\in K\}$。非负积分允许 Tonelli 换序；$p>1$ 保证一维对角奇性可积。每个非退化 $I$ 都是区间，平移到 $[0,L]$，内部积分为
$$
2\int_0^L\int_0^t(t-t')^{p-2}\,dt'\,dt
=\frac{2L^p}{p(p-1)}.
$$
空截面和单点都贡献零，故（26.3）成立。取 $p=3$ 时点对积分为 $A^2$，再用命中测度 $P$ 归一化。

当 $p$ 降到 $1$，右边的点对距离核本身不再可积。平均弦长必须从（26.1）或（26.2）直接读，不能在（26.3）中把 $p=1$ 代进去。本书下一章需要的是 $p<1$ 的弦矩，它与“一个点在内、另一个点在外”的积分相连。

## 习题

<div data-mb-exercise="ch26-ex01">

轴向矩形 $K=[0,a]\times[0,b]$ 取 $a,b>0$。求直线律下 $\theta$ 的密度，以及 $\theta\in[0,\pi/4]$ 的概率。点律的角度分布是否相同？

</div>

<div data-mb-exercise="ch26-ex02">

对半径 $R$ 的圆片，求直线律的弦长尾概率和平均值。再求点律下整条弦的平均长度，以及从均匀点沿 $+u_\theta$ 走到边界的平均长度。

</div>

<div data-mb-exercise="ch26-ex03">

令 $c_K=A^{-1}\int_K x\,dx$ 为形心，$I_K=\int_K|x-c_K|^2dx$。用（26.3）给出 $\int L^5\,d\Lambda$ 与 $I_K$ 的关系，并对半径 $R$ 的圆片计算这一积分。

</div>

<div data-mb-exercise="ch26-ex04">

只知道点律下的弦长分布。证明 $\mathbb E_{\mathrm{point}}(1/L)$ 有限，并写出由这个分布恢复直线律期望 $\mathbb E_{\mathrm{line}}f(L)$ 的公式，其中 $f$ 为有界可测函数。

</div>

<div data-mb-exercise="ch26-ex05">

不用（26.3），直接从圆片的弦长 $2\sqrt{R^2-s^2}$ 计算 $\int L^3\,d\Lambda$，再与定理的 $3A^2$ 对照。

</div>
