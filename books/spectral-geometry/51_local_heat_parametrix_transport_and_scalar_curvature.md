# 第五十一章　把热核的 Euclidean 高斯形状搬到流形上，哪一个短时系数首先读出标量曲率

第十三章建立了闭流形光滑热核，第十五章由热迹恢复 Weyl 主项，但尚未解释一般曲率怎样进入短时热核。本章沿用正规坐标中的体积密度和 Jacobi 场展开，用 Gaussian 核乘一列光滑系数作为局部近似。逐级消除热方程误差会产生沿径向测地线的输运方程；通过截断与热半群估计，可以严格控制近似余项。第一个非平凡对角系数恰为标量曲率的六分之一。

## 51.1 局部高斯核与测地极坐标

设 $(M^n,g)$ 为光滑紧连通无边界黎曼流形，$\Delta=\operatorname{div}\nabla$，取光滑实势 $V$（无势即 $V=0$）。考察 $H=-\Delta+V$ 的热核 $K(t,x,y)$，即 $e^{-tH}$ 的核。标准椭圆谱与正时间热核结论也适用于这个有界光滑势的零阶扰动；它可有有限个负本征值，但半群仍存在且满足 $\|e^{-tH}\|_{\infty\to\infty}\le e^{t\|V_-\|_\infty}$，这是热方程最大值原理给出的（将解乘相应的指数因子作比较）。

固定 $y$，取小于整体注入半径的正规坐标 $x=\exp_y v$，$r=|v|=d(x,y)$。写正规坐标体积元 $d\operatorname{vol}_g(x)=j_y(v)\,dv$，$j_y(0)=1$。极坐标体积元即 $r^{n-1}j_y(r\theta)\,dr\,d\theta$。由 Gauss 引理，径向函数的 Laplace 算子为

$$
 \Delta \phi(r)=\phi''(r)
       +\bigl((n-1)/r+\partial_r\log j_y(r\theta)\bigr)\phi'(r).
$$

因此 $\Delta r^2=2n+2r\partial_r\log j_y$ 且 $|\nabla r|=1$（离开中心）。引入局部 Gaussian

$$
 G(t,x,y)=(4\pi t)^{-n/2}\exp(-r^2/(4t)).
$$

直接求导得

$$
 (\partial_t-\Delta_x)G=G\,\frac{r}{2t}\partial_r\log j_y.
 \tag{51.1}
$$

Euclidean 情形 $j_y=1$，右侧消失；一般几何的偏差正由径向体积展开率决定。

## 51.2 逐级求解径向输运方程

设近似热核在正规邻域写为

$$
 Q_N(t,x,y)=G(t,x,y)\sum_{k=0}^N t^k u_k(x,y).
$$

暂不考虑远处截断。应用乘积法则及 $\nabla G/G=-(r/(2t))\nabla r$，有

$$
 \begin{aligned}
 (\partial_t+H_x)(Gt^k u_k)
 =G\bigl[t^{k-1}\bigl(r\partial_r+k+
     \tfrac r2\partial_r\log j_y\bigr)u_k
       -t^k(\Delta_x-V)u_k\bigr].
 \end{aligned}
 \tag{51.2}
$$

将同次幂相加，希望消去从 $t^{-1}$ 到 $t^{N-1}$ 的系数。对 $u_0$ 方程右端为零，要求在中心取值一，得到

$$
 u_0(x,y)=j_y(v)^{-1/2}.
$$

对 $k\ge1$，递推

$$
 \bigl(r\partial_r+k+\tfrac r2\partial_r\log j_y\bigr)u_k
          =(\Delta_x-V)u_{k-1}.
 \tag{51.3}
$$

沿固定方向乘 $r^{k-1}j_y^{1/2}$，左端成为 $\partial_r(r^k j_y^{1/2}u_k)$，由中心开始积分并消去 $r^k$ 后，

$$
 \boxed{u_k(\exp_y v,y)=j_y(v)^{-1/2}
     \int_0^1 s^{k-1}j_y(sv)^{1/2}
       [(\Delta_x-V)u_{k-1}](\exp_y(sv),y)\,ds.}
 \tag{51.4}
$$

右侧对 $(v,y)$ 光滑，包括 $v=0$：正规邻域内图、密度及已构造的系数光滑，参数积分的权 $s^{k-1}$ 可积，光滑导数可交换积分。于是每一级都定义了唯一在中心光滑的径向解；其它同次齐次解沿射线形为 $r^{-k}j_y^{-1/2}$ 乘仅依赖方向的系数，中心有界即迫使其为零（$k\ge1$）。在对角处由 (51.4) 直接有

$$
 u_k(y,y)=\frac1k[(\Delta_x-V)u_{k-1}](y,y).
 \tag{51.5}
$$

其中导数必须先对两点函数的第一个变量求，再置 $x=y$，不能先令两点相等再对得到的对角函数求导。

## 51.3 从形式展开到真实误差估计

**定理 51.1（局部热核展开）。** 任意固定非负整数 $m$，有一致的对角短时展开

$$
 K(t,y,y)=(4\pi t)^{-n/2}
             \left(\sum_{k=0}^m t^k u_k(y,y)+O(t^{m+1})\right),
                  \qquad t\downarrow0 .
 \tag{51.6}
$$

**证明。** 选固定光滑截断 $\chi(r)$，在远小于注入半径的邻域内等于一，正规邻域边缘前已为零；把上述近似核乘 $\chi$ 并在域外延零。因 $\chi$ 在中心为常数，该核在所有 $(x,y)$ 上光滑（$t>0$）。取 $N\ge m$ 且 $N>n/2$，记截断后的核仍为 $Q_N$。

在 $\chi=1$ 的区域，(51.2)–(51.3) 消去全部低阶误差，只剩 $-G t^N(\Delta_x-V)u_N$。截断导数项支撑在 $r\ge r_0>0$ 的紧区域，任意负幂的 $t$ 乘 $e^{-r_0^2/(4t)}$ 都可被任意固定正幂控制。由紧性和系数光滑性，残余核 $E_N=(\partial_t+H_x)Q_N$ 满足一致界

$$
 |E_N(t,x,y)|\le C t^{N-n/2}\qquad(0<t\le t_0).
 \tag{51.7}
$$

近似核初值为恒等算子：对任意光滑 $\varphi$，积分 $Q_N(t,x,y)\varphi(y)\,d\operatorname{vol}_g(y)$，在 $x$ 的正规坐标取 $y=\exp_x(\sqrt t\,w)$。因 $u_0(x,x)=1$，体积密度在中心也为一，主项由 Euclidean Gaussian 积分趋向 $\varphi(x)$；远离 $x$ 的项指数小，$k\ge1$ 项含 $t^k$，均趋零。由紧性及正规邻域一致界，这一收敛对光滑 $\varphi$ 一致。

对上述积分算子应用热半群的 Duhamel 原理（也可微分 $e^{-(t-s)H}Q_N(s)$ 后关于 $s$ 积分，并取 $s\downarrow0$），得到

$$
 Q_N(t,x,y)-K(t,x,y)
    =\int_0^t [e^{-(t-s)H}E_N(s,\cdot,y)](x)\,ds .
 \tag{51.8}
$$

残余界由 $N>n/2$ 保证可积；平滑测试函数的算子等式对应于连续核等式，亦可先作正的时间截断再取极限。使用半群 $L^\infty$ 界，右侧绝对值至多
$C e^{t\|V_-\|_\infty}\int_0^t s^{N-n/2}ds=O(t^{N+1-n/2})$，一致于 $(x,y)$。在对角，$\chi=1,r=0$，近似式本身为 $(4\pi t)^{-n/2}\sum_{k=0}^N t^k u_k(y,y)$。抛去 $k>m$ 的有界项即得 (51.6)。证毕。

这个论证只建立固定有限阶的渐近展开，不能声称把 $m$ 送至无穷便得到收敛级数。

## 51.4 标量曲率进入第一个系数

《微分流形与黎曼几何》第十六章的 Jacobi 极坐标体积计算给正规坐标展开

$$
 j_y(v)=1-\tfrac16\operatorname{Ric}_y(v,v)+O(|v|^3).
$$

简要地，对于每条径向单位测地线，横截 Jacobi 矩阵 $A(r)$ 具有 $A(0)=0,A'(0)=I$，Jacobi 方程给 $A(r)=rI-r^3R_\theta/6+O(r^4)$，其行列式除以 $r^{n-1}$ 即为 $1-r^2\operatorname{Ric}(\theta,\theta)/6+O(r^3)$，得到所写展开。因而

$$
 u_0(\exp_y v,y)=1+\tfrac1{12}\operatorname{Ric}_y(v,v)+O(|v|^3).
$$

在中心正规坐标的 Laplace 算子对 Hessian 取 Euclidean 迹，故 $\Delta_xu_0(y,y)=\operatorname{Scal}(y)/6$。再用 (51.5) 及 $u_0(y,y)=1$，

$$
 \boxed{u_1(y,y)=\frac{\operatorname{Scal}(y)}{6}-V(y).}
 \tag{51.9}
$$

这样导出曲率的确切系数与势的符号，而非借助个别常曲率模型猜出普适形式。

## 51.5 从对角系数回到热迹和几何量

谱展开使热迹等于对角核的积分；定理 51.1 的一致余项允许逐项积分至固定有限阶。因此

$$
 \boxed{\operatorname{Tr}(e^{-tH})=(4\pi t)^{-n/2}
   \left(|M|+t\int_M(\operatorname{Scal}/6-V)\,d\operatorname{vol}_g
       +O(t^2)\right).}
 \tag{51.10}
$$

无势时，谱决定维数、体积及总标量曲率：领先的 $t$ 次幂决定维数，乘适当幂并取极限给体积，从扣除第一项后的余项再除以 $t$ 取极限给总标量曲率。在可定向闭曲面 $n=2$ 上，$\operatorname{Scal}=2K_G$，Gauss–Bonnet 给 $\int\operatorname{Scal}=4\pi\chi(M)$，故热迹常数项为 $\chi(M)/6$。这是一种直接用短时谱量读取 Euler 示性数的方式，并不需要先恢复整个曲面度量。

## 习题

<div data-mb-exercise="ch51-ex01">

**练习 51.1。** 在 Euclidean 局部坐标且 $V=c$ 为常数时，由递推 (51.4) 求所有 $u_k$，与 $e^{-tc}$ 的展开比较。

</div>

<div data-mb-exercise="ch51-ex02">

**练习 51.2。** 给出由 $\Delta r^2=2n+2r\partial_r\log j_y$ 推出 (51.1) 的详细微分。

</div>

<div data-mb-exercise="ch51-ex03">

**练习 51.3。** 若 $n=4$、选 $N=4$，由 (51.7) 与 Duhamel 估计给真实核与近似核的绝对误差阶，并说明乘以 $(4\pi t)^2$ 后的误差阶。

</div>

<div data-mb-exercise="ch51-ex04">

**练习 51.4。** 对单位圆球 $S^2$ 无势时，根据 (51.10) 计算热迹的前两项；如果是常势 $c$，常数项怎样改变？

</div>

<div data-mb-exercise="ch51-ex05">

**练习 51.5。** 度量整体变为 $\widetilde g=a^2g$（$a>0$），无势时用热迹的缩放与 (51.10) 核对总体积及总标量曲率的缩放次数。

</div>

[查看本章题解](SOLUTIONS.md#第五十一章)
