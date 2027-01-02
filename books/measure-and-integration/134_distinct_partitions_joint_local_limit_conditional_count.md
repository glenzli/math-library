# 第一百三十四章　互异正整数分拆的二维局部极限定理与条件部件数分布

上一章建立了 Gibbs 分布下部件数与能量的联合中心极限定理。本章通过二维整数 Fourier 反演证明一致局部极限定理。将能量固定为整数 $n$ 后，得到均匀互异正整数分拆的部件数高斯极限及中心窗内分拆数的精确相对渐近。证明需分别处理两个坐标的归一化尺度及全部基本频域的积分。

## 134.1 二维整数特征函数的全频段衰减

沿用第133章的 $K_t,X_t,p_j,k_t,m_t$，令

$$
\Phi_t(\theta,\varphi)=\mathbb E_t e^{i(\theta K_t+\varphi X_t)}
=\prod_{j\ge1}(1-p_j+p_je^{i(\theta+j\varphi)}).
$$

与第132章相同，单个因子的模平方等于 $1-4p_j(1-p_j)\sin^2((\theta+j\varphi)/2)$，故有

$$
|\Phi_t(\theta,\varphi)|\le
\exp\left(-2\sum_{j\ge1}p_j(1-p_j)
\sin^2((\theta+j\varphi)/2)\right).
$$

令 $L=\lfloor1/t\rfloor$，$1\le j\le L$ 时权具有统一的正常数下界。故只需估计

$$
S_L(\theta,\varphi)=\sum_{j=1}^L\sin^2((\theta+j\varphi)/2),
\quad |\theta|,|\varphi|\le\pi .
$$

下面证明：对充分大的 $L$，有绝对常数 $c>0$ 使

$$
S_L(\theta,\varphi)\ge
\begin{cases}
c(L\theta^2+L^3\varphi^2),&|\varphi|\le1/L,\\
cL,&1/L<|\varphi|\le\pi.
\end{cases}
$$

低频情形。若 $|\varphi|\le1/L$，则 $|\theta+j\varphi|\le\pi+1<2\pi$。在紧区间 $[-\pi-1,\pi+1]$ 上，$\sin^2(w/2)\ge c_1 w^2$（比值在零处连续延拓为 $1/4$，其余各点严格正）。因此

$$
S_L\ge c_1\sum_{j=1}^L(\theta+j\varphi)^2
=c_1\left[L(\theta+\tfrac{L+1}{2}\varphi)^2+
\frac{L(L^2-1)}{12}\varphi^2\right].
$$

当 $L\ge2$ 时，第二个平方项的系数至少为 $L^3/16$。又令 $a=\theta+(L+1)\varphi/2$，有 $L\theta^2\le2La^2+2L^3\varphi^2$，故可取统一的正常数 $c$（例如 $c_1/48$，因 $L\theta^2+L^3\varphi^2\le2La^2+3L^3\varphi^2$）得到要求的下界。

中频情形。若 $1/L<|\varphi|\le8\pi/L$ 且 $L\ge16\pi$，取 $h=\lfloor1/|\varphi|\rfloor$，有 $2\le h\le L$ 且 $h\ge1/(2|\varphi|)$。仅取前 $h$ 项，仍有 $|\theta+j\varphi|\le\pi+1$，故

$$
S_L\ge c_1\sum_{j=1}^{h}(\theta+j\varphi)^2
\ge c_1 h^3\varphi^2/16\ge c_2/|\varphi|
\ge c_2L/(8\pi).
$$

高频情形。若 $8\pi/L<|\varphi|\le\pi$，利用有限等比和公式

$$
S_L=\tfrac L2-\tfrac12\operatorname{Re}
\left(e^{i\theta}\sum_{j=1}^L e^{ij\varphi}\right)
\ge\tfrac L2-\frac{\pi}{2|\varphi|}\ge\tfrac{7L}{16}.
$$

结合上述三个区间的估计及权的正下界，得到

$$
\boxed{|\Phi_t(\theta,\varphi)|\le
\begin{cases}
e^{-c(L\theta^2+L^3\varphi^2)},&|\varphi|\le1/L,\\
e^{-cL},&1/L<|\varphi|\le\pi.
\end{cases}}
$$

该界在整个基本频域成立。

## 134.2 二维一致局部极限定理

令 $\Sigma$ 为第133章严格正定的极限协方差，记其中心高斯密度

$$
g_\Sigma(x,y)=\frac1{2\pi\sqrt{\det\Sigma}}
\exp\left(-\frac12(x,y)\Sigma^{-1}(x,y)^\mathsf T\right).
$$

以下证明

$$
\boxed{\sup_{k,n\in\mathbb Z}\left|
t^{-2}\mathbb P_t(K_t=k,X_t=n)-
g_\Sigma(t^{1/2}(k-k_t),t^{3/2}(n-m_t))
\right|\longrightarrow0.}
$$

由整数指数函数在基本频域的正交性及 Fubini 定理得

$$
\mathbb P_t(K_t=k,X_t=n)=\frac1{(2\pi)^2}
\int_{[-\pi,\pi]^2}e^{-i(k\theta+n\varphi)}\Phi_t(\theta,\varphi)d\theta d\varphi.
$$

作变量替换 $\theta=t^{1/2}u,\ \varphi=t^{3/2}v$，Jacobi 行列式为 $t^2$，再中心化，得

$$
t^{-2}\mathbb P_t(K_t=k,X_t=n)
=\frac1{(2\pi)^2}\int_{\mathbb R^2}
e^{-i(u x_{tk}+v y_{tn})}\Psi_t(u,v)\,du\,dv,
$$

其中 $x_{tk}=t^{1/2}(k-k_t)$、$y_{tn}=t^{3/2}(n-m_t)$，$\Psi_t$ 是第133章中心化向量的联合特征函数在矩形
$|u|\le\pi t^{-1/2},\ |v|\le\pi t^{-3/2}$ 内的值，在矩形外作零延拓（仅用于积分比较，不再视为全平面的特征函数）。该矩形随 $t\downarrow0$ 最终包含每个固定点，第133章给出逐点收敛至 $\Psi(u,v)=e^{-(u,v)\Sigma(u,v)^\mathsf T/2}$。

进一步证明 $L^1(\mathbb R^2)$ 收敛。在矩形内满足 $|t^{3/2}v|\le1/L$ 的区域，第1节和 $L\sim t^{-1}$ 给 $\lvert\Psi_t(u,v)\rvert\le e^{-c'(u^2+v^2)}$，此界与 $t$ 无关。上述区域对任意固定 $(u,v)$ 最终均包含该点，故把 $\Psi_t$ 限制于此区并零延拓，由支配收敛定理得向 $\Psi$ 的 $L^1$ 收敛。其余矩形区域的面积至多 $4\pi^2t^{-2}$ ，特征函数模长至多 $e^{-cL}$，故其 $L^1$ 范数趋零。合并两部分，即得到整个平面上的 $L^1$ 收敛。

由高斯密度的 Fourier 反演有 $g_\Sigma(x,y)=(2\pi)^{-2}\int e^{-i(ux+vy)}\Psi(u,v)dudv$；两式相减并利用指数因子的模为一，误差统一不超过 $(2\pi)^{-2}\|\Psi_t-\Psi\|_1$，与整数 $k,n$ 无关。由此得到一致局部极限定理。

## 134.3 固定能量下部件数的局部极限定理

对正整数 $n$ 取 $t=t_n=\sqrt{C/n}$。于是第133章 $m_t=Ct^{-2}+O(1)=n+O(1)$，故 $y_{tn}\to0$。第132章的一维能量局部极限（在尺度 $t^{3/2}$ 下）给

$$
t^{-3/2}\mathbb P_t(X_t=n)\longrightarrow
g_{2C}(0)=\frac1{\sqrt{4\pi C}},
$$

其中 $g_{2C}$ 是方差 $2C$ 的实中心高斯密度。上述极限 $g_{2C}(0)$ 为正常数，因此可将二维联合概率与该一维概率相除。根据第133章，在所有和为 $n$ 的互异部件集合中均匀选择一个，记其部件数为 $\mathsf K_n$；其分布等于 $K_t$ 在 $X_t=n$ 下的条件分布。

令 $\tau^2=1/2-\ell^2/(2C)>0$，并记 $g_{\tau^2}$ 为方差 $\tau^2$ 的中心高斯密度。由高斯回归分解，

$$
g_\Sigma(x,y)=g_{2C}(y)\,
g_{\tau^2}\left(x-\frac{\ell}{2C}y\right).
$$

特别地， $g_\Sigma(x,0)/g_{2C}(0)=g_{\tau^2}(x)$。由于高斯密度有界且在整个空间一致连续，$y_{tn}\to0$ 给
$\sup_x|g_\Sigma(x,y_{tn})-g_\Sigma(x,0)|\to0$。因此：

$$
\boxed{\sup_{k\in\mathbb Z}
\left|t_n^{-1/2}\mathbb P(\mathsf K_n=k)
-g_{\tau^2}\left(t_n^{1/2}(k-k_{t_n})\right)\right|
\longrightarrow0.}
$$

也可以将中心 $k_{t_n}$ 替换为 $\ell/t_n$，因为二者仅差 $O(1)$，乘上 $t_n^{1/2}$ 后趋零，由密度的一致连续性知结果保持不变。该式给出固定能量条件下的部件数局部尺度及中心参数。

## 134.4 条件弱极限与中心区分拆数的相对渐近

上式还蕴含

$$
\boxed{\frac{\mathsf K_n-(\ell/\sqrt C)\sqrt n}{n^{1/4}}
\ \Rightarrow\ N\left(0,\frac{\tau^2}{\sqrt C}\right).}
$$

先对任意有界区间 $[a,b]$，求和局部近似
$\mathbb P(\mathsf K_n=k)=t_n^{1/2}(g_{\tau^2}(x_{tk})+o(1))$，其中 $o(1)$ 对所有整数一致。有界区间内的归一化网格点数为 $O(t_n^{-1/2})$，故总误差 $o(1)$，主项是步长 $t_n^{1/2}$ 的高斯密度 Riemann 和。于是 $\mathbb P(t_n^{1/2}(\mathsf K_n-k_{t_n})\in[a,b])\to\int_a^b g_{\tau^2}$。令区间 $[-A,A]$ 增大，高斯测度质量趋于一，得条件分布紧性及弱收敛；再替换中心和 $t_n^{1/2}=C^{1/4}n^{-1/4}$，得到方框公式。注意不能由一致局部误差直接控制全部整数上的总误差，也不能由弱收敛直接推断矩收敛。

设 $Q(n)$ 为互异部件分拆总数，$Q(n,k)$ 为其中恰含 $k$ 个部件的数。条件分布关系是 $Q(n,k)=Q(n)\mathbb P(\mathsf K_n=k)$。第132章已经证明

$$
Q(n)\sim \frac{1}{4\,3^{1/4}n^{3/4}}e^{\pi\sqrt{n/3}} .
$$

因此对每个固定 $0<A<\infty$，当 $|t_n^{1/2}(k-\ell/t_n)|\le A$ 时，高斯密度在该紧区间具有正常数下界，一致局部极限可写为一致相对渐近

$$
Q(n,k)=
\frac{C^{1/4}}{4\,3^{1/4}n}
e^{\pi\sqrt{n/3}}\,
g_{\tau^2}\left(C^{1/4}n^{-1/4}(k-(\ell/\sqrt C)\sqrt n)\right)(1+o(1)).
$$

相对误差在固定的中心窗口上一致，但不应外推至任意尾部区域，因为远尾密度趋零，一致绝对误差不能直接推出相对误差控制。

## 134.5 习题

<div data-mb-exercise="ch134-ex01">

证明完整基本域上的二维三角和分段下界，包括中频区对 $\theta$ 一致的二次型估计。

</div>

<div data-mb-exercise="ch134-ex02">

从联合特征函数的中心极限及全域模长界证明缩放后的 $L^1(\mathbb R^2)$ 收敛，并用反演推出二维一致局部极限定理。

</div>

<div data-mb-exercise="ch134-ex03">

令 $t_n=\sqrt{C/n}$，验证能量点概率的非零缩放极限，并从二维局部极限推导均匀互异部件分拆的部件数一致局部极限定理。

</div>

<div data-mb-exercise="ch134-ex04">

由条件分布局部极限推导其弱极限及中心、尺度和极限分布的方差参数；说明为何需要单独处理紧性。

</div>

<div data-mb-exercise="ch134-ex05">

使用互异部件分拆总数的精确相对渐近，推导中心窗口内恰含指定部件数的分拆重数的一致相对渐近，并说明尾部限制。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十四章)
