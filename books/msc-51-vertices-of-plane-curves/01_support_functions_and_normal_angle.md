# 第一章　沿外法向的方向测量凸曲线

把一把直尺从远处向凸轮廓推过去，记下它第一次碰到轮廓时的位置。改变直尺方向，就得到一串支撑位置的读数。读数本身给出支撑点沿法向的投影，而相邻方向的读数怎样改变，还会透露这个点在直尺上的坐标。如果轮廓没有平直处，而且沿一圈始终向内弯，便可以用这些读数恢复每段边界的位移。

## 1.1 外法向何时能给整圈边界编号

在标准欧氏平面 $\mathbb R^2$ 中，设 $K$ 是内部非空的紧凸集，且边界 $\partial K$ 不含非退化线段，这里称这样的 $K$ 严格凸。设 $\partial K$ 是一条带正向的 $C^3$ 正则嵌入闭曲线，正向指沿边界行进时内部在左侧。以弧长为参数写作 $\gamma\colon \mathbb R/(L\mathbb Z)\to\partial K$，其中 $L>0$ 是周长。正则性保证弧长函数的导数处处为正，因此从原来的参数换到弧长参数时保留 $C^3$ 正则性。

记 $J(x,y)=(-y,x)$，$T=\gamma_s$，则单位内法向是 $JT$，单位外法向是 $\nu=-JT$。定义有向曲率 $\kappa(s)=\langle T_s,JT\rangle$。因为 $|T|=1$，有 $T_s=\kappa JT$。以下还要求每点均有 $\kappa>0$。

**命题 1.1（外法向是可逆的整圈参数）**。在上述条件下，外法向映射 $\nu\colon\partial K\to S^1$ 是 $C^2$ 微分同胚。若用 $n(\theta)=(\cos\theta,\sin\theta)$ 表示法向，$\theta\in\mathbb R/(2\pi\mathbb Z)$，则局部选定角度后有 $d\theta/ds=\kappa(s)$。

**证明。** 首先，每个边界点 $p$ 的切线都是支撑直线。以 $p$ 为原点，临时取沿切线的横坐标 $u$ 和沿外法向的纵坐标 $v$。在足够小的邻域内，正则光滑边界可写为 $v=f(u)$，其中 $f(0)=f'(0)=0$，凸体在边界的内侧 $v\le f(u)$。若某点 $q\in K$ 在切线的外侧，写其坐标为 $(a,b)$ 且 $b>0$。凸性给出 $(\lambda a,\lambda b)\in K$ 对所有 $0<\lambda<1$ 成立。充分小的 $\lambda$ 下，$f(\lambda a)/\lambda\to0$，与 $\lambda b\le f(\lambda a)$ 矛盾。所以整只凸体都在切线的内侧。

另一方面，给定单位方向 $n$，函数 $q\mapsto\langle q,n\rangle$ 在 $K$ 上取到最大值。最大点在边界，因为在内点可以沿 $n$ 再走一步。任意两个最大点之间的线段也由最大点组成，会落在边界上，严格凸性因此保证最大点唯一。该点的切线垂直于 $n$，因为限制在边界上的投影函数在最大点的导数为零。$n$ 指向支撑半平面的外侧，故是该点的外法向。这证明了每个 $n$ 恰对应一个边界点。

最后，沿弧长求导得 $\nu_s=-J T_s=\kappa T=\kappa J\nu$。沿 $n(\theta)$ 求导则得 $n_\theta=Jn$，于是 $d\theta/ds=\kappa>0$。外法向是局部 $C^2$ 微分同胚，又已证明它是双射，因此各局部逆拼成全局的 $C^2$ 逆。

## 1.2 支撑函数的导数记下切向位置

设 $x(\theta)$ 是对应外法向 $n(\theta)$ 的唯一边界点，令 $t(\theta)=Jn(\theta)$。支撑函数沿单位圆的限制是

$$
h(\theta)=\max_{p\in K}\langle p,n(\theta)\rangle=\langle x(\theta),n(\theta)\rangle.
$$

它是一个有符号的投影读数。原点选在凸体外时，某些支撑值可能为负。由命题 1.1，边界点的法向角参数速度与弧长的比值为 $d\theta/ds=\kappa$，因此

$$
\rho(\theta)=\frac1{\kappa(s(\theta))}>0,\qquad x'(\theta)=\rho(\theta)t(\theta).
$$

这里 $s(\theta)$ 表示对应的弧长参数，撇号表示对 $\theta$ 求导。$\rho$ 称为曲率半径，是 $C^1$ 函数。若允许 $\kappa=0$，$1/\kappa$ 在相应点无有限定义，外法向映射也不再在那里给出光滑的局部逆。

**命题 1.2（从支撑函数读出边界位置和曲率）**。上述曲线的 $h$ 为 $C^3$，并满足

$$
x=h n+h't,\qquad \rho=h+h''.
$$

**证明。** 对 $h=\langle x,n\rangle$ 求导。由于 $x'$ 与 $n$ 正交、$n'=t$，得到 $h'=\langle x,t\rangle$。右端为 $C^2$，因此 $h$ 为 $C^3$。在基 $n,t$ 下分解 $x$，得到第一式。再求导并用 $t'=-n$，得 $x'=(h+h'')t$，与 $x'=\rho t$ 比较即得第二式。

例如，圆心在 $p=(a,b)$、半径为 $R>0$ 的圆满足 $h(\theta)=R+a\cos\theta+b\sin\theta$。它的导数 $-a\sin\theta+b\cos\theta$ 正好是圆心在切向上的投影。$h+h''$ 则恰为 $R$，所以移动圆心只改变了支撑读数，曲率半径保持一致。同样的投影关系适用于任意平移 $K\mapsto K+p$。

## 1.3 闭合要求两条积分恰好为零

从法向角 $0$ 走到 $2\pi$，边界位移是 $\int_0^{2\pi}\rho t\,d\theta$。这两个直角坐标中的总位移都必须为零，给出下面的正交条件。

**命题 1.3（闭合的两个矩条件）**。对上述任一闭曲线，曲率半径满足

$$
\int_0^{2\pi}\rho(\theta)\cos\theta\,d\theta=0,\qquad
\int_0^{2\pi}\rho(\theta)\sin\theta\,d\theta=0.
$$

**证明。** 周期性给出 $0=x(2\pi)-x(0)=\int_0^{2\pi}\rho(\theta)(-\sin\theta,\cos\theta)\,d\theta$。逐坐标读出结论。也可用 $\rho=h+h''$ 在积分中做两次分部积分，余弦和正弦的二阶导数恰与其自身相反，所有边界项则因周期性消失。

这说明曲率半径的一阶 Fourier 谐波总为零。仅要求半径函数处处为正，还会留下无法闭合的选择。例如 $R(1+\varepsilon\cos\theta)$ 在 $R>0$、$0<\varepsilon<1$ 时为正，但它给出的单圈位移为 $(0,\pi R\varepsilon)$。下面只用已经给定的闭曲线所满足的必要条件。将这两个条件转移到 $\rho'$ 后，它们就能限制半径增加和减小的次序。

## 1.4 练习

<div data-mb-exercise="pv01-moving-origin">

**1.1　移动原点和坐标方向。** 在固定欧氏坐标中，将 $K$ 先逆时针旋转角 $\alpha$ 再平移向量 $p$。用原来的 $h,\rho$ 表示新凸体的 $h_*,\rho_*$。应用到原来以原点为中心、半径为 $2$ 的圆和平移 $p=(3,0)$，举出一个负的支撑值。

</div>

<div data-mb-exercise="pv01-ellipse-support-radius">

**1.2　椭圆的支撑函数。** 设 $K$ 为半轴 $a>b>0$、坐标轴与主轴重合的椭圆盘。先最大化单位方向的投影，求 $h(\theta)$，再从 $h+h''$ 推出 $\rho(\theta)=a^2 b^2/h(\theta)^3$。可以对 $q(\theta)=(a\cos\theta,b\sin\theta)$ 的范数求导。

</div>

<div data-mb-exercise="pv01-axis-radius-balance">

**1.3　半径记录有多少自由度。** 假设一条满足本章条件的曲线在法向角参数下的曲率半径是 $A+B\cos\theta+C\sin\theta+D\cos(2\theta)$，其中这些是实常数。求 $B,C$ 和周长，利用正曲率条件说明 $A,D$ 必须满足哪个严格不等式。只需对已给定曲线作必要性判断。

</div>

<div data-mb-exercise="pv01-parallel-curve">

**1.4　向外移一段相同距离。** 设 $r>0$，记 $K_r=\{p+q:p\in K,\ |q|\le r\}$。验证其支撑函数为 $h+r$，证明 $x_r(\theta)=x(\theta)+rn(\theta)$ 是落在 $\partial K_r$ 上的正则嵌入闭曲线，求它的曲率半径和周长。可用投影达到等号的条件证明参数单射。

</div>

<div data-mb-exercise="pv01-constant-width">

**1.5　定宽曲线的周长。** 对每个方向 $n(\theta)$，定义宽度为两条相对支撑线之间的距离。证明宽度为 $h(\theta)+h(\theta+\pi)$，并证明若这一宽度恒为 $w$，则边界周长为 $\pi w$。

</div>
