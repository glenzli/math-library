# 第四十四章　圆球上固定两端的测地线走得越长，为什么能量下降方向就越多

前面的 Morse 理论把有限维临界点的下降方向与局部核心盘联系起来。测地线同样是能量泛函的临界点，但它所在的空间由整条路径组成，因此每个临界点的切空间是无限维的。圆球提供了一个完全可计算的例子：沿一条大圆取平行标架，能量 Hessian 分解为独立的一维正弦模态；每达到一个新的半圆长度，就多出一组零方向，随后变成负方向。本章严格计算这些方向及零度，并区分固定端点和可动端点所对应的不同问题。

## 44.1 路径空间与一阶变分

设 $n\ge2$，取单位圆球 $S^n\subset\mathbb R^{n+1}$，固定端点 $p,q\in S^n$。考虑 Sobolev 路径空间

$$
\mathcal P_{p,q}=\{\gamma\in H^1([0,1];S^n):\gamma(0)=p,\ \gamma(1)=q\},
$$

其中一维 $H^1$ 函数取连续代表，端点值因 $H^1\hookrightarrow C^0$ 连续嵌入而良定义。能量泛函为

$$
E(\gamma)=\frac12\int_0^1|\gamma'(t)|^2\,dt.
\tag{44.1}
$$

在任意 $\gamma$ 的小邻域中，可用切向 $H^1$ 向量场 $V$ 作局部坐标：

$$
\Gamma_V(t)=\frac{\gamma(t)+V(t)}{|\gamma(t)+V(t)|},
\qquad V(t)\cdot\gamma(t)=0,\quad V(0)=V(1)=0.
\tag{44.2}
$$

当邻近路径 $\eta(t)$ 满足 $\gamma(t)\cdot\eta(t)>0$ 时，逆坐标为 $V=\eta/\langle\gamma,\eta\rangle-\gamma$。一维 Sobolev 空间的乘积是连续的（由 $H^1\hookrightarrow C^0$ 和弱导数乘积公式），在分母一致非零时平滑标量复合给平滑的局部坐标操作。因此 (44.2) 使 $\mathcal P_{p,q}$ 成为 Hilbert 流形的局部模型，能量 (44.1) 在其中平滑。其切向量为满足上述切向和零端点条件的 $H^1$ 向量场。

在 $s=0$ 处沿 $\Gamma_{sV}$ 求导给

$$
dE_\gamma(V)=\int_0^1\langle\gamma',V'\rangle\,dt.
$$

若 $\gamma$ 为临界路径，取任意紧支撑光滑环境向量测试场 $\varphi(t)$，投影为 $V=\varphi-\langle\varphi,\gamma\rangle\gamma$。因为 $\gamma'\cdot\gamma=0$，得到

$$
0=\int_0^1\left(\langle\gamma',\varphi'\rangle
-|\gamma'|^2\langle\gamma,\varphi\rangle\right)\,dt.
$$

故在分布意义下

$$
\gamma''=-|\gamma'|^2\gamma .
\tag{44.3}
$$

右式为 $L^1$ 函数，因而 $\gamma'\in W^{1,1}$ 并有连续代表。于是右侧连续，$\gamma$ 为 $C^2$，再由方程递推为光滑。由 $\gamma'$ 与 $\gamma$ 正交，可对 $|\gamma'|^2$ 求导得到零，故速度大小为常数 $L\ge0$。反过来，任何满足 (44.3) 的光滑路径对零端点的切向变分均为临界，因此临界路径正是常速度测地线。

当 $L>0$ 时，令 $u=\gamma'(0)/L$，则 $u$ 为 $p$ 处单位切向量，方程的解为

$$
\gamma(t)=p\cos(Lt)+u\sin(Lt).
\tag{44.4}
$$

这也直接说明了球面测地线位于由 $p,u$ 张成的二维平面中。$L=0$ 的临界路径为常值，只有 $p=q$ 时可行。

## 44.2 Hessian 与沿大圆的分解

在临界路径 $\gamma$ 上，采用 (44.2) 的归一化变分。由 $V\perp\gamma$ 且 $|\gamma|=1$，

$$
\left.\frac{\partial\Gamma_{sV}}{\partial s}\right|_{s=0}=V,\qquad
\left.\frac{\partial^2\Gamma_{sV}}{\partial s^2}\right|_{s=0}
=-|V|^2\gamma .
$$

因此能量的二阶变分为

$$
\begin{aligned}
Q_\gamma(V)&=
\left.\frac{d^2}{ds^2}E(\Gamma_{sV})\right|_{s=0}\\
&=\int_0^1\left(|V'|^2+\left\langle\gamma',(-|V|^2\gamma)'\right\rangle\right)\,dt\\
&=\int_0^1(|V'|^2-L^2|V|^2)\,dt .
\end{aligned}
\tag{44.5}
$$

最后一步因为 $\gamma'\cdot\gamma=0$，而 $|\gamma'|=L$。由于在临界点处坐标的二阶修正项不引入一阶导数贡献，这正是能量 Hessian 的二次型；这也可以由 (44.2) 在小 $H^1$ 邻域的平滑性直接得到。

取沿大圆的单位切向场 $e_0(t)=\gamma'(t)/L$，再取 $\operatorname{span}(p,u)^\perp$ 中固定正交基 $e_1,\ldots,e_{n-1}$。每个都是 $\gamma$ 上的切向量，且前者的环境导数为 $e_0'=-L\gamma$、后者环境导数为零。写

$$
V=\xi_0 e_0+\sum_{j=1}^{n-1}\xi_j e_j,\qquad
\xi_j\in H^1_0([0,1];\mathbb R).
$$

由 $\gamma$ 与这些切向量正交、$|e_0'|=L$，有 $|V'|^2=\sum_{j=0}^{n-1}|\xi_j'|^2+L^2\xi_0^2$。代入 (44.5) 得

$$
\boxed{Q_\gamma(V)=\int_0^1|\xi_0'|^2\,dt+
\sum_{j=1}^{n-1}\int_0^1\bigl(|\xi_j'|^2-L^2\xi_j^2\bigr)\,dt.}
\tag{44.6}
$$

纵向变化的 Hessian 始终正定；每个法向分量则对应完全相同的一维 Dirichlet 振荡型二次型。这一式与一般测地线的曲率二阶变分在常截面曲率一时一致，但这里已经在圆球环境坐标上直接证明，不用引用全局 Morse 指数定理。

## 44.3 固定端点的指数和零度

对 $H^1_0([0,1])$ 上的实函数，正弦基 $\sin(j\pi t)$（$j\ge1$）在 $L^2$ 中完备，且 Fourier 正弦部分和在 $H^1_0$ 中收敛（可由端点奇延拓和周期 Fourier 理论给出）。因而法向的一维二次型按正弦模态分解，每个 $j$ 模态的符号由 $(j\pi)^2-L^2$ 决定。

**定理 44.1。** 对非恒常临界路径，其 Hessian 指数（最大负定子空间维数）和零度（双线性 Hessian 的核维数）为

$$
\begin{aligned}
\operatorname{ind}(\gamma)&=(n-1)\#\{j\in\mathbb Z_{\ge1}:j\pi<L\},\\
\operatorname{nul}(\gamma)&=
\begin{cases}
n-1,&L/\pi\text{ 为正整数},\\
0,&\text{其他}.
\end{cases}
\end{aligned}
\tag{44.7}
$$

**证明。** 纵向部分的导数平方积分为正定，只有零函数使之为零。每个法向部分的正弦模态彼此正交，其二次型系数为 $(j\pi)^2-L^2$ 乘正归一常数；因此负模态张成一个有限维负定子空间，其他模态张成一个非负子空间。任何维数更大的负定子空间必须与该非负子空间有非零交，故指数精确等于负模态数。由正弦模态的完备性，若某向量在双线性形式下与全部向量配对为零，则其非零系数只能出现在系数恰为零的模态上。于是零度也如 (44.7)。$\square$

若端点固定且路径为常值，直接在固定的 $n$ 维切空间中取变分，Hessian 为 $\int |V'|^2$，根据零端点条件为正定，因此指数和零度均零。

从 Hilbert 空间角度，(44.6) 中的导数平方项在 $H^1_0$ 上给等价 Hilbert 范数，另一个平方积分项所代表的算子相对该范数是紧的（区间上 $H^1\to L^2$ 紧嵌入）。故 Hessian 是自伴 Fredholm 型，有限维的负空间与核不只是形式 Fourier 计算的结果。这也为将来使用 Hilbert 流形 Morse 理论提供局部条件；本章不单凭它断言全局子水平集的胞腔分解。

## 44.4 端点位置与临界族

若 $p\ne q$ 且 $p\ne -q$，令 $\theta=\arccos\langle p,q\rangle\in(0,\pi)$，则

$$
u_0=\frac{q-p\cos\theta}{\sin\theta}.
$$

所有临界路径由 (44.4) 给出，速度长度分为 $L=\theta+2m\pi$、$u=u_0$，或 $L=2\pi-\theta+2m\pi$、$u=-u_0$，其中 $m$ 为非负整数。这由终点条件给 $\cos L=\cos\theta$、$\sin(L)u=\sin(\theta)u_0$ 直接得到。其零度均为零。最短分支 $L=\theta$ 指数零；其余路径因跨过半圆长度，出现一个个法向负模态。

若 $q=-p$，则 $L=(2m+1)\pi$、$m\ge0$，方向 $u$ 可为任意单位切向量。每个固定 $m$ 的临界族为一个 $S^{n-1}$，其指数 $2m(n-1)$，零度 $n-1$。变动方向 $u$ 的切向量 $\dot u\perp p,u$ 产生 $\sin(Lt)\dot u$，正好张成 (44.7) 的核。这个参数族是紧嵌入的临界子流形：参数映射按式 (44.4) 平滑，取某个 $\sin(Lt)\ne0$ 的固定时刻评价可读回 $u$，因此逆也是平滑的（评价是 $H^1$ 上连续线性操作）。故它在所述 Hilbert 路径空间中满足 Morse–Bott 的临界子流形、Hessian 核等于切空间的局部条件。

若 $q=p$，除恒常路径外，非恒常临界速度长度为 $2m\pi$、$m\ge1$，同样各自组成单位切向量球 $S^{n-1}$，指数为 $(2m-1)(n-1)$，零度为 $n-1$，其核也由变化初始方向得到。这样，固定端点路径空间的全部退化都能明确地定位到特殊端点以及临界方向族上。

## 习题

<div data-mb-exercise="ch44-ex01">

**练习 44.1。** 在 $S^2$ 上两端点夹角为 $\pi/3$ 时，从最短长度开始依次写出前四个非恒常临界路径的长度和指数。

</div>

<div data-mb-exercise="ch44-ex02">

**练习 44.2。** 在 $S^4$ 上固定反足两点，令 $L=3\pi$。求临界子流形维数、Hessian 指数和零度，并写出其核的显式形式。

</div>

<div data-mb-exercise="ch44-ex03">

**练习 44.3。** 给固定两端的球面测地线，设 $L=(5/2)\pi$。在任一个法向标架方向 $e_j$ 上取 $V(t)=\sin(r\pi t)e_j$，分别判断 $r=1,2,3$ 的 Hessian 符号并计算数值（单位球半径一）。

</div>

<div data-mb-exercise="ch44-ex04">

**练习 44.4。** 若圆球改为半径 $R>0$，全长为 $\ell$ 的固定端点测地线在参数区间 $[0,1]$ 上匀速行进。推导 (44.7) 中的长度阈值应该如何改变。

</div>

<div data-mb-exercise="ch44-ex05">

**练习 44.5。** 在 $S^3$ 上固定同一点作为两端，计算速度长度 $2\pi$ 及 $4\pi$ 的临界路径族分别的指数和零度。比较其恒常路径的 Hessian 核。

</div>

[查看本章题解](SOLUTIONS.md#第四十四章)
