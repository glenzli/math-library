# 第一百一十一章　高斯函数的周期化：theta 求和怎样交换大小尺度

当正实数 $t$ 很大时，和式 $\sum_{n\in\mathbb Z}e^{-\pi t n^2}$ 几乎只剩整数零贡献；当 $t$ 很小时，却有很多项同时发挥作用。能否把小尺度的和变成大尺度的和？第 108 章已建立连续周期函数的 Fourier 系数唯一性，现在把一个高斯函数在所有整数位置周期化。它的 Fourier 系数仍是高斯形状，并把参数换成 $1/t$，恰好连接这两个尺度。

## 111.1 实轴上的高斯变换

固定 $t>0$，对实数 $\xi$ 定义
$$
 F_t(\xi)=\int_{\mathbb R}e^{-\pi t u^2}e^{-2\pi i\xi u}\,\mathrm du .
$$
积分绝对收敛。先计算 $F_t(0)=t^{-1/2}$：代换 $v=\sqrt t u$，只需证明 $\int_\mathbb R e^{-\pi v^2}\,\mathrm dv=1$。对此正积分平方，用非负积分的换序得到二维积分 $\int_{\mathbb R^2}e^{-\pi(x^2+y^2)}\,\mathrm dx\mathrm dy$；在极坐标下为 $2\pi\int_0^\infty r e^{-\pi r^2}\,\mathrm dr=1$，故原正积分为一。

再求实参数导数。指数差商被 $2\pi|u|$ 控制，乘高斯因子后可积，故
$$
 F_t'(\xi)=-2\pi i\int_{\mathbb R}u e^{-\pi t u^2}e^{-2\pi i\xi u}\,\mathrm du .
$$
若记 $g(u)=e^{-\pi t u^2}$，则 $ug(u)=-g'(u)/(2\pi t)$。在 $[-R,R]$ 上分部积分，令 $R\to\infty$，边界项由 $g(\pm R)\to0$ 消失，得到
$$
 \int_\mathbb R ug(u)e^{-2\pi i\xi u}\,\mathrm du=-\frac{i\xi}{t}F_t(\xi).
$$
于是 $F_t'(\xi)=-(2\pi\xi/t)F_t(\xi)$。乘 $e^{\pi\xi^2/t}$ 后导数为零，结合初值得
$$
 F_t(\xi)=t^{-1/2}e^{-\pi\xi^2/t}.
 \tag{111.1}
$$
这一步没有使用周期化或 theta 求和的性质，余下的只是如何将该积分值变成周期函数的系数。

## 111.2 周期化与频率展开

**定理 111.1（高斯周期恒等式）。** 对任意 $t>0,x\in\mathbb R$，
$$
 \sum_{n\in\mathbb Z}e^{-\pi t(x+n)^2}
 =t^{-1/2}\sum_{k\in\mathbb Z}e^{-\pi k^2/t}e^{2\pi ikx}.
 \tag{111.2}
$$
左侧在 $0\le x\le1$ 一致绝对收敛，右侧在全体实数上一致绝对收敛；二者均定义连续一周期函数。

**证明。** 首先在 $0\le x\le1$，左侧从 $|n|\ge2$ 开始，项被 $e^{-\pi t(|n|-1)^2}$ 控制，而该序列可求和。故级数在闭区间一致收敛；在端点一处整体换元 $n\mapsto n+1$，函数值与零处相同，于是得到连续一周期函数 $G_t$。它的第 $k$ 个 Fourier 系数可逐项积分得到
$$
 \begin{aligned}
 \int_0^1G_t(x)e^{-2\pi ikx}\,\mathrm dx
 &=\sum_{n\in\mathbb Z}\int_0^1 e^{-\pi t(x+n)^2}e^{-2\pi ikx}\,\mathrm dx\\
 &=\int_{\mathbb R}e^{-\pi t u^2}e^{-2\pi iku}\,\mathrm du
 =F_t(k).
 \end{aligned}
$$
第二步令 $u=x+n$，由 $k,n$ 是整数有 $e^{2\pi ikn}=1$；这些相邻区间覆盖实轴，积分绝对收敛。代入 (111.1) 后，系数绝对可求和，故按这些系数写出的三角级数一致收敛。它与 $G_t$ 具有相同的全体 Fourier 系数；由第 108.2 节的 Fejér 核唯一性证明，两连续周期函数处处相等，即 (111.2)。证毕。

## 111.3 整数起点和小尺度极限

定义 $\Theta(t)=\sum_{n\in\mathbb Z}e^{-\pi t n^2}$，$t>0$。在 (111.2) 取 $x=0$ 得
$$
 \Theta(t)=t^{-1/2}\Theta(1/t).
 \tag{111.3}
$$
对 $t\ge1$，利用 $n^2\ge n$（$n\ge1$），
$$
 0\le\Theta(t)-1
 =2\sum_{n\ge1}e^{-\pi t n^2}
 \le\frac{2e^{-\pi t}}{1-e^{-\pi t}}=O(e^{-\pi t}).
$$
因此 $t\downarrow0$ 时，(111.3) 给
$$
 \Theta(t)=t^{-1/2}\bigl(1+O(e^{-\pi/t})\bigr).
$$
例如 $t=1/4$ 时，原和中不少整数项尚未衰减，但变换后的表示是 $2\Theta(4)$，其中 $|2\Theta(4)-2|\le4e^{-4\pi}/(1-e^{-4\pi})$，已是很小的误差。这个明确的两端控制也是下一章在整个正实轴上分拆积分所需的依据。

## 习题

<div data-mb-exercise="ch111-ex01">

用 (111.3) 重新估计 $\Theta(1/9)$，给出它与三之间的显式误差上界。说明底数九从哪里来。

</div>

<div data-mb-exercise="ch111-ex02">

在 $x=1/2$ 处使用 (111.2)，证明当 $t\downarrow0$ 时，左边为
$$
 t^{-1/2}\bigl(1-2e^{-\pi/t}+O(e^{-4\pi/t})\bigr).
$$
要求给出 $|k|\ge2$ 的统一余项控制。

</div>

<div data-mb-exercise="ch111-ex03">

证明对固定 $t>0$，$G_t(x)$ 在整数点达到全局最大值 $\Theta(t)$，而且非整数点严格小于该值。不要直接从实空间高斯项逐个比较。

</div>

<div data-mb-exercise="ch111-ex04">

对整数 $d\ge1$，定义 $\Theta_d(t)=\sum_{n\in\mathbb Z^d}e^{-\pi t\sum_{j=1}^d n_j^2}$。证明 $\Theta_d(t)=t^{-d/2}\Theta_d(1/t)$，说明乘积分离时的求和合法性。

</div>

<div data-mb-exercise="ch111-ex05">

证明 $\Theta(t)$ 对实数 $t>0$ 可逐项求导。将 (111.3) 在 $t=1$ 处求导，推出 $\sum_{n\in\mathbb Z}n^2 e^{-\pi n^2}=\Theta(1)/(4\pi)$。

</div>
