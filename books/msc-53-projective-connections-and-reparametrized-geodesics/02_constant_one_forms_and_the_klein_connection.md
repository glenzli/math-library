# 第二章　从欧氏参数换到 Klein 弧参数

在一张单位圆盘里画一条直弦，沿弦等速移动时，可以用端点之间的欧氏坐标作时钟。若用双曲度量测速度，越靠近边界，同样大小的欧氏步子会变得越长。要将同一条弦按单位速度重走一遍，必须换个计时方法。本章先用常一形式练习求这个时钟，再把圆盘放到双曲面坐标中，区分切向与法向的加速度，从而读出实际控制换参的一形式。

## 2.1 常一形式使仿射时钟发生指数变化

设 $D$ 是 $\mathbb R^n$ 上的平直联络，$\alpha$ 是常系数一形式。定义无挠联络 $\widehat D_XY=D_XY+\alpha(X)Y+\alpha(Y)X$。

**命题 2.1（直线的两个仿射参数）。** 设 $\gamma(t)=p+tv$ 且 $v\ne0$，令 $\lambda=\alpha(v)$。取 $s(0)=0$、$s'(0)=1$，则 $\widehat D$ 的仿射参数为
$$
s(t)=
\begin{cases}
t,&\lambda=0,\\[2pt]
\bigl(e^{2\lambda t}-1\bigr)/(2\lambda),&\lambda\ne0 .
\end{cases}
$$
在 $\lambda\ne0$ 时，反解为 $t(s)=\log(1+2\lambda s)/(2\lambda)$，定义域 $1+2\lambda s>0$。

**证明。** 由第一章，$s'(t)=\exp(2\lambda t)$，积分得到公式。若 $\lambda\ne0$，用对数反解，指数恒正给出所写定义域。这也等于原有限实参数 $t$ 的全部像。若 $\lambda>0$，则 $s$ 有有限下端点，而接近它时 $t\to-\infty$。若 $\lambda<0$，则 $s$ 有有限上端点，而接近它时 $t\to+\infty$。在这些有限端点处，$\gamma$ 的欧氏位置无有限极限，因此该仿射参数测地线不能在 $\mathbb R^n$ 中越过相应端点继续。

这里 $D$ 是平直联络。加上 $\alpha$ 之后，新的联络虽然与它共享直线轨迹，曲率仍可能改变。练习 2.2 直接算出常一形式情形的曲率。

## 2.2 把双曲面上的加速度分成两部分

记 $B^n=\{x\in\mathbb R^n:|x|<1\}$、$\rho(x)=1-|x|^2$。在 $\mathbb R^{n+1}$ 中取 Lorentz 内积
$$
\langle (y_0,y),(z_0,z)\rangle_L=-y_0z_0+y\cdot z .
$$
单位上叶双曲面为 $\mathbb H^n=\{(y_0,y):-y_0^2+|y|^2=-1,\ y_0>0\}$。映射 $F:B^n\to\mathbb H^n$ 与它的逆分别是
$$
F(x)=\frac{(1,x)}{\sqrt{\rho(x)}},\qquad (y_0,y)\longmapsto y/y_0 .
$$
由 Lorentz 内积诱导的球内度量称为 Klein 度量，记为 $g$。定义一形式
$$
\beta_x(u)=\frac{x\cdot u}{\rho(x)}=-\tfrac12\,d(\log\rho)_x(u).
$$

**命题 2.2（Klein 坐标的联络差）。** 球内度量及其 Levi-Civita 联络满足
$$
g_x(u,v)=\frac{u\cdot v}{\rho}+
          \frac{(x\cdot u)(x\cdot v)}{\rho^2},\qquad
\nabla^g_u v=D_u v+\beta(u)v+\beta(v)u .
$$
其中 $D$ 是球内欧氏坐标的平直联络。

**证明。** 设 $b=\rho^{-1/2}$，则 $D_u b=b\beta(u)$，且
$$
F_*v=b(0,v)+\beta(v)F .
$$
取两份这种表达式的 Lorentz 内积。两项交叉项各贡献 $(x\cdot u)(x\cdot v)/\rho^2$，而 $\langle F,F\rangle_L=-1$ 使最后的乘积扣去一份。首项为 $(u\cdot v)/\rho$，所以得到 $g$ 的公式，且它正定。

在双曲面上，位置向量 $F$ 为非零法向量，因为 $\langle F,F\rangle_L$ 恒为 $-1$。将环境空间的普通导数投影到切平面，得到诱导度量的 Levi-Civita 联络。事实上，求切向量的内积导数时法向分量不贡献内积，故投影联络保度量，而在坐标向量场上环境二阶导数可交换，故投影联络无挠。

先取球内常向量场 $u,v$。对 $F_*v$ 沿 $u$ 求环境导数，并用 $b(0,v)=F_*v-\beta(v)F$，得到
$$
D^{\rm amb}_u(F_*v)
=\beta(u)F_*v+\beta(v)F_*u+
\bigl(D_u[\beta(v)]-\beta(u)\beta(v)\bigr)F .
$$
最后一项沿法向，前两项切向。因此拉回切向投影后，常向量场的协变导数就是 $\beta(u)v+\beta(v)u$。对一般向量场 $v$，再添上分量求导项 $D_uv$，得到联络公式。

由定理 1.2，$D$ 与 $\nabla^g$ 射影等价。这里直接读出的 $\beta$ 还给出同一条弦上两位行人的速度如何对应。

## 2.3 由联络差得到单位速度参数

**命题 2.3（弦上的仿射参数）。** 将球内的一条直弦写成 $x(t)=p+t e$，其中 $|e|=1$、$p\cdot e=0$，令 $a=\sqrt{1-|p|^2}>0$。在 $-a<t<a$ 上，令
$$
s(t)=\operatorname{artanh}(t/a)
=\tfrac12\log\frac{a+t}{a-t}.
$$
则 $s$ 是这条弦的单位速度 Klein 测地参数，且 $s(0)=0$。

**证明。** 上式中 $\rho=a^2-t^2$，且 $\beta_{x(t)}(e)=t/(a^2-t^2)$。定理 1.2 给 $r'/r=2t/(a^2-t^2)$，其中 $r=ds/dt$，所以 $r=C/(a^2-t^2)$，$C>0$。在 $t=0$，切向 $e$ 的 Klein 范数为 $1/a$。要使新速度 $\frac{e}{r}$ 在这里有单位范数，就取 $r(0)=1/a$，即 $C=a$。由保度量性，仿射参数测地线的速度范数恒定。现在从 $0$ 积分 $r=a/(a^2-t^2)$，便得所写的 $s$。当 $t$ 接近两边端点 $-a,a$，$s$ 分别趋向负无穷和正无穷。

## 2.4 练习

<div data-mb-exercise="pcg02-constant-clock">

**2.1　同一个一形式，两种方向。** 在 $\mathbb R^2$ 取 $\alpha=2\,dx$。对经过原点、欧氏初速度分别为 $(1,1)$ 和 $(0,1)$ 的两条直线，求 $\widehat D$ 的仿射参数 $s(t)$，均规定 $s(0)=0$、$s'(0)=1$。说明第一条线反解 $t(s)$ 的定义域。

</div>

<div data-mb-exercise="pcg02-constant-curvature">

**2.2　直线轨迹与非零曲率。** 对常一形式 $\alpha$ 所给的 $\widehat D$，采用 $R(X,Y)Z=\widehat D_X\widehat D_Y Z-\widehat D_Y\widehat D_X Z-\widehat D_{[X,Y]}Z$。用常向量场计算 $R(X,Y)Z$。当 $n\ge2$ 且 $\alpha\ne0$ 时，取一组三个向量使结果非零。

</div>

<div data-mb-exercise="pcg02-klein-coefficients">

**2.3　离原点一点的联络系数。** 在二维 Klein 圆盘的点 $(b,0)$，其中 $0<|b|<1$，写出坐标基中的度量矩阵及所有非零 Christoffel 系数。约定 $\nabla^g_{\partial_i}\partial_j=\sum_k\Gamma^k{}_{ij}\partial_k$。

</div>

<div data-mb-exercise="pcg02-offcenter-klein-chord">

**2.4　离开原点的弦。** 在圆盘内取直弦 $x(t)=(t,1/2)$。写出从 $t=0$ 起算的单位速度参数 $s$，求反解 $t(s)$，并说出它能否在有限的 $s$ 到达边界。

</div>

<div data-mb-exercise="pcg02-radial-parallel-transport">

**2.5　直径上的平行移动。** 在 $\gamma(t)=t e_1$、$-1<t<1$ 上，令 $W(t)=a(t)e_1+b(t)$，其中 $b(t)\perp e_1$。用命题 2.2 的联络求满足 $\nabla^g_{\dot\gamma}W=0$ 的 $a(t),b(t)$，并直接检查所得向量的 Klein 长度恒定。

</div>
