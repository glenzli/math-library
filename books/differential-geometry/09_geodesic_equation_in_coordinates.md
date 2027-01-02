# 第九章　坐标域中的测地线

欧氏平面的直线运动 $(X,Y)=(1,t)$ 在直角坐标中的二阶导数为零，而其极坐标中的径向分量为 $\sqrt{1+t^2}$，二阶导数非零。因此，坐标分量的普通二阶导数不足以给出坐标无关的加速度概念。不同基点处的速度属于不同切空间，协变微分使沿曲线的速度求导成为内禀运算。本章由此定义测地线，建立初值问题、常速性质及仿射换参条件。

## 9.1 协变导数与测地线方程

设 $(M,g)$ 是带光滑黎曼度量的 $n$ 维流形，$\varphi:U\to\Omega\subset\mathbb R^n$ 是坐标图，$\Omega$ 为开集。记 $\partial_i$ 为坐标基，$g_{ij}=g(\partial_i,\partial_j)$，$(g^{ij})$ 为矩阵 $(g_{ij})$ 的逆。下文把这些系数写成坐标的函数，重复指标从 $1$ 到 $n$ 求和。

《坐标域内的度量联络》给出：光滑正定的度量在坐标域上确定唯一的无挠且与度量相容的联络 $\nabla$。无挠指 $\nabla_XY-\nabla_YX=[X,Y]$；度量相容指对光滑向量场 $X,Y,Z$，
$$
X\bigl(g(Y,Z)\bigr)=g(\nabla_XY,Z)+g(Y,\nabla_XZ).
$$
在坐标重叠处，由式 (8.1) 可将联络限制到交叠开集，因为求导公式仅依赖局部系数。若 $\psi$ 为该交叠开集上的坐标过渡微分同胚，定义另一侧联络为 $\widetilde\nabla_{\psi_*X}(\psi_*Y)=\psi_*(\nabla_XY)$；由于 $\psi$ 是微分同胚，这确定了另一侧任意光滑向量场之间的运算，实双线性及两条乘积法则由链式法则保留。对光滑函数，链式法则给出 $((\psi_*X)f)\circ\psi=X(f\circ\psi)$，取两次并相减即见 $\psi_*[X,Y]=[\psi_*X,\psi_*Y]$。度量是同一张量的两种表示，因而将相容恒等式按同一链式法则变换后仍成立。由第八章定理 8.5 的唯一性，两套坐标确实描述同一个联络。各局部联络因此在交叠域上一致，给出流形上的全局 Levi-Civita 联络（零维流形的切空间均为零，联络只能为零）。写 $\nabla_{\partial_i}\partial_j=\Gamma^k_{ij}\partial_k$，则联络系数为
$$
\Gamma^k_{ij}
=\frac12 g^{k\ell}
\bigl(\partial_i g_{j\ell}+\partial_j g_{i\ell}-\partial_\ell g_{ij}\bigr).
\tag{9.1}
$$

**定义 9.1（沿曲线的协变导数）。** 设 $U$ 是带光滑黎曼度量的坐标域，$I$ 是非空开区间，$\gamma:I\to U$ 是 $C^1$ 曲线。记 $x(t)=\varphi(\gamma(t))$。若 $V(t)=V^j(t)\partial_j|_{\gamma(t)}$ 是沿 $\gamma$ 的向量场，且各分量 $V^j$ 为 $C^1$，定义
$$
\frac{DV}{dt}(t)
=\Bigl(\dot V^k(t)+\Gamma^k_{ij}(x(t))\dot x^i(t)V^j(t)\Bigr)
  \partial_k\big|_{\gamma(t)}
\ \in T_{\gamma(t)}M.
\tag{9.2}
$$

式 (9.2) 直接定义沿曲线向量场的协变导数，不要求将 $V$ 延拓为坐标域上的向量场；曲线重复经过同一基点时，$V$ 可以取不同的值。该式分别包含分量导数和坐标基变化产生的联络项。

可以直接核对换坐标不会改变所得向量。设重叠处的另一组坐标基是 $E_a=A_a^j\partial_j$，写 $V=b^aE_a|_{\gamma(t)}$。将 $V^j=b^a A_a^j(x(t))$ 代入 (9.2)，由链式法则，右端的第 $k$ 个分量成为
$$
\dot b^a A_a^k+b^a\dot x^i\bigl(\partial_i A_a^k+\Gamma^k_{ij}A_a^j\bigr).
$$
按联络的乘积法则，括号中正是 $\nabla_{\partial_i}E_a$ 的第 $k$ 个分量。又由于联络在第一项上只依赖该点的向量值，所得向量是 $\dot b^aE_a|_{\gamma(t)}+b^a\nabla_{\dot\gamma(t)}E_a$。在新坐标基中展开这个向量，就是在新坐标中使用 (9.2)。

**定义 9.2（测地线）。** 设 $U$ 是带光滑黎曼度量的坐标域，$I$ 是非空开区间。若 $C^2$ 曲线 $\gamma:I\to U$ 在每个 $t\in I$ 都满足 $D\dot\gamma/dt=0$，就称它为测地线。常曲线也包括在内。

因为 $\dot\gamma(t)=\dot x^j(t)\partial_j|_{\gamma(t)}$，把 $V=\dot\gamma$ 代入 (9.2)，得到等价的**测地线坐标方程**
$$
\ddot x^k(t)+\Gamma^k_{ij}(x(t))\dot x^i(t)\dot x^j(t)=0,
\qquad k=1,\ldots,n.
\tag{9.3}
$$
在欧氏直角坐标中，度量矩阵为常数，由 (9.1) 知所有联络系数为零，此时 (9.3) 化为坐标分量的二阶导数为零。

## 9.2 测地线初值问题

式 (9.3) 是二阶常微分方程。将速度分量作为附加未知变量，使给定初始位置与初速度的方程化为一阶初值系统。

**命题 9.3（局部存在与唯一）。** 设 $U$ 是光滑黎曼流形 $(M,g)$ 的坐标域。对任意 $t_0\in\mathbb R$、$p\in U$ 和 $v\in T_pM$，存在 $\varepsilon>0$ 和测地线 $\gamma:(t_0-\varepsilon,t_0+\varepsilon)\to U$，使得 $\gamma(t_0)=p$、$\dot\gamma(t_0)=v$。任意两条在含 $t_0$ 的开区间上定义、取值于 $U$ 且满足相同初值的测地线，在定义区间的交集上相同。若 $v=0$，这样的测地线恒等于 $p$。

**证明。** 令 $w^k=\dot x^k$。由 (9.3)，所求系统是
$$
\dot x^k=w^k,\qquad
\dot w^k=-\Gamma^k_{ij}(x)w^iw^j,
$$
初值为 $(x(t_0),w(t_0))=(\varphi(p),d\varphi_p(v))$。式 (9.1) 中的度量矩阵光滑且可逆，因此系统右端在开集 $\Omega\times\mathbb R^n$ 上光滑。

这里引用标准的局部常微分方程定理：欧氏空间开集上的 $C^1$ 向量场，对给定初时刻和集内初值有局部 $C^1$ 解；同初值的解在初时刻附近相同。将它用于上述系统，所得 $w$ 是 $C^1$ 的，故 $\dot x=w$ 保证 $x$ 是 $C^2$ 的。由 (9.3)，$\varphi^{-1}\circ x$ 是所求测地线。

对于两条同初值解，在定义区间的交集中，状态 $(x,w)$ 相等的时刻集包含 $t_0$，且由连续性相对闭。在其中任意时刻再用局部唯一性，该集合又是相对开的。交集是区间，所以两解在整个交集上相同。若 $v=0$，常曲线满足 (9.3) 和初值，由唯一性即得结论。

命题中的存在性是局部的，未保证解始终取值于给定坐标域。解离开某一图域后，可能仍可在其他图中延拓；例如欧氏直线经过极坐标的奇异点。

## 9.3 常速与仿射换参

虽然不同基点处的速度向量通常不能直接比较，但由度量确定的速率是实数。下述命题断言测地线的速率恒定，而非其各坐标速度分量恒定。

**命题 9.4（常速）。** 设 $U$ 是带光滑黎曼度量 $g$ 的坐标域，$\gamma:I\to U$ 是定义在非空开区间上的测地线。则 $\|\dot\gamma(t)\|_g$ 在 $I$ 上恒为某个 $c\ge 0$。若 $c=0$，曲线恒定；若 $c>0$，曲线正则。对每个 $[a,b]\subset I$，曲线在该段的长度为 $c(b-a)$。

**证明。** 先求速率平方的导数，这样不必假定速率非零。将 9.1 节的度量相容公式用于坐标基，得到
$$
\partial_\ell g_{ij}=\Gamma^k_{\ell i}g_{kj}+\Gamma^k_{\ell j}g_{ik}.
$$
因此，对任意 $C^2$ 曲线，沿曲线取值的各项满足
$$
\begin{aligned}
\frac{d}{dt}g(\dot\gamma,\dot\gamma)
&=(\partial_\ell g_{ij})\dot x^\ell\dot x^i\dot x^j
  +2g_{kj}\ddot x^k\dot x^j\\
&=2g_{kj}\bigl(\ddot x^k+\Gamma^k_{\ell i}\dot x^\ell\dot x^i\bigr)\dot x^j\\
&=2g\left(\frac{D\dot\gamma}{dt},\dot\gamma\right).
\end{aligned}
\tag{9.4}
$$
第二个等号用了 $g_{ij}=g_{ji}$，最后一个等号用了 (9.2)。对测地线，右端为零。由中值定理，速率平方在区间 $I$ 上恒定，取非负平方根即得常速。若 $c=0$，正定性给出每一时刻的 $\dot\gamma=0$，故所有坐标分量恒定；若 $c>0$，速度处处非零。对在单张图内的 $C^1$ 曲线及其紧参数区间，本章把长度定义为内禀速率 $\sqrt{g(\dot\gamma,\dot\gamma)}$ 的积分：被积函数连续，且在换图下不变；这一约定在光滑曲线上与第七章定义 7.6 一致。因此该段长度是 $\int_a^b c\,dt=c(b-a)$，常曲线的长度也符合此式。

坐标图的更换不改变测地线的几何对象。重参数化则会改变速度及协变加速度，因而不一定保持仿射参数测地线方程。

**命题 9.5（仿射换参）。** 设 $U$ 是带光滑黎曼度量的坐标域，$I,J$ 是非空开区间，$\gamma:I\to U$ 是测地线，$f:J\to I$ 是 $C^2$ 映射。若 $\gamma$ 不恒定，则 $\gamma\circ f$ 是测地线，当且仅当 $f(s)=as+b$，其中 $a,b\in\mathbb R$。在这些仿射映射中，$a\ne 0$ 时 $f$ 到其像可逆且逆映射光滑；$a=0$ 时复合曲线恒定。若 $\gamma$ 本来就是常曲线，则任意这样的 $f$ 都使 $\gamma\circ f$ 成为测地线。

**证明。** 记 $y(s)=x(f(s))$，以撇号表示对 $s$ 求导。链式法则给出
$$
\begin{aligned}
(y^k)''+\Gamma^k_{ij}(y)(y^i)'(y^j)'
&=(f')^2\bigl[(\ddot x^k+\Gamma^k_{ij}(x)\dot x^i\dot x^j)\circ f\bigr]\\
&\quad+f''(\dot x^k\circ f).
\end{aligned}
\tag{9.5}
$$
因 $\gamma$ 满足 (9.3)，第一项为零。因此 $f''=0$ 足以使复合曲线满足 (9.3)。反过来，若 $\gamma$ 不恒定，命题 9.4 保证 $\dot x(f(s))$ 在每个 $s$ 处都不是零向量。若复合曲线是测地线，(9.5) 就迫使 $f''(s)=0$。在区间 $J$ 上两次使用中值定理，得到 $f(s)=as+b$。当 $\gamma$ 恒定时，复合曲线也恒定，直接满足 (9.3)。

特别地，原速率为 $c>0$ 时，可取弧长参数 $s=c(t-t_0)$，由于逆变换 $t=t_0+s/c$ 为仿射映射，且速度范数乘以 $1/c$，所得曲线仍为测地线，且具有单位速率。

**例 9.6（非仿射重参数化）。** 欧氏直角坐标中的曲线 $\gamma(t)=(t,0)$，$t>0$，满足 (9.3)。取 $f(s)=s^2$，$s>0$，它是保持方向的光滑重参数化。然而复合曲线 $(s^2,0)$ 的二阶导数为 $(2,0)$。由于此坐标中联络系数均为零，复合曲线不是仿射参数测地线。

## 9.4 极坐标中的欧氏直线

**例 9.7（求极坐标下的测地线）。** 在带欧氏度量的平面中，固定 $\alpha\in\mathbb R$，取 $r>0$、$\alpha<\theta<\alpha+2\pi$。由
$$
(X,Y)=(r\cos\theta,r\sin\theta)
$$
得到去掉角度为 $\alpha$ 的闭射线后的坐标域。这一映射在所给范围内一一对应，且雅可比行列式为 $r>0$，所以逆映射给出一支光滑极坐标。求这个坐标域中的测地线方程及其解。

**解。** 对 $X,Y$ 两式求微分，得到
$$
dX=\cos\theta\,dr-r\sin\theta\,d\theta,\qquad
dY=\sin\theta\,dr+r\cos\theta\,d\theta.
$$
因此 $dX^2+dY^2=dr^2+r^2d\theta^2$。度量矩阵和逆矩阵都是对角的，度量系数中唯一非零的一阶偏导是 $\partial_r g_{\theta\theta}=2r$。代入 (9.1)，只有以下联络系数非零：
$$
\Gamma^r_{\theta\theta}=-r,\qquad
\Gamma^\theta_{r\theta}=\Gamma^\theta_{\theta r}=\frac1r.
$$
于是 (9.3) 成为
$$
\ddot r-r\dot\theta^2=0,\qquad
\ddot\theta+\frac{2\dot r}{r}\dot\theta=0.
\tag{9.6}
$$

为解这组方程，记 $e_r=(\cos\theta,\sin\theta)$、$e_\theta=(-\sin\theta,\cos\theta)$，令 $z=(X,Y)=r e_r$。因为 $\dot e_r=\dot\theta e_\theta$、$\dot e_\theta=-\dot\theta e_r$，先有 $\dot z=\dot r e_r+r\dot\theta e_\theta$，再有
$$
\ddot z=(\ddot r-r\dot\theta^2)e_r+
        (r\ddot\theta+2\dot r\dot\theta)e_\theta.
$$
两向量 $e_r,e_\theta$ 线性无关，且 $r>0$，所以 (9.6) 恰好等价于 $\ddot z=0$。给定初始位置 $P$ 和初速度 $V$，在 $z(t)=P+(t-t_0)V$ 留在这张坐标图内的区间上，解就是
$$
r(t)=\|P+(t-t_0)V\|,\qquad
\theta(t)=\operatorname{Arg}_\alpha\bigl(P+(t-t_0)V\bigr),
$$
其中 $\operatorname{Arg}_\alpha$ 取值于 $(\alpha,\alpha+2\pi)$，范数是欧氏范数。反过来，每条极坐标解都由这样的仿射直线运动给出，$V=0$ 时是常曲线。比如在主值极角支 $(-\pi,\pi)$ 内，开头的直线 $(1,t)$ 写成 $r=\sqrt{1+t^2}$、$\theta=\arctan t$。此时 $\ddot r$ 不为零，但它恰好等于 $r\dot\theta^2$。

要区分极角选支的限制和原点处的限制。直线遇到被删射线上的非原点时，可以改选一支极角；到了原点，则没有任何一支极角可用。比如 $z(t)=(t,0)$，两侧分别可取 $\theta=0$ 和 $\theta=\pi$，半径却是 $r=|t|$，在 $t=0$ 不可微。不能把 $r=0$ 代入 (9.6) 来继续求解，但直角坐标中的直线运动在该时刻完全光滑。失效的是坐标，不是欧氏度量或测地线。

## 9.5 测地线方程与全局最短性的区别

测地线方程是沿曲线的局部微分条件，而连接两点的最短性要求与其他路径比较长度。即使曲线全程位于单个图域中，这两个条件也不等价。

**例 9.8（同一对端点之间的长弧与短弧）。** 在 $\mathbb R^2$ 的全局坐标 $(X,Y)$ 中取光滑正定的度量
$$
g=\mathrm e^{1-X^2-Y^2}(dX^2+dY^2).
$$
在任意极角支内，它写成 $g=\mathrm e^{1-r^2}dr^2+r^2\mathrm e^{1-r^2}d\theta^2$。由 (9.1)，
$$
\Gamma^r_{\theta\theta}
=-\frac{1}{2\mathrm e^{1-r^2}}\frac{d}{dr}
   \bigl(r^2\mathrm e^{1-r^2}\bigr)
=r(r^2-1),\qquad
\Gamma^\theta_{\theta\theta}=0.
$$
后一项为零，是因为度量矩阵是对角的，且系数不依赖 $\theta$。取 $\gamma(t)=(\cos t,\sin t)$。在每个时刻附近选一支极角，曲线写成 $r=1$、$\theta=t$ 加一个常数。于是 $\dot r=0$、$\ddot r=\ddot\theta=0$，而两个 $\Gamma^k_{\theta\theta}$ 在 $r=1$ 处都为零。由 (9.3) 及沿曲线求导的坐标无关性，$\gamma$ 是测地线。

取它在 $[0,3\pi/2]$ 上的一段，再取 $\eta(s)=(\cos s,-\sin s)$，$0\le s\le\pi/2$。两条曲线都从 $(1,0)$ 到 $(0,-1)$。度量在单位圆上的缩放因子为 $1$，故两条曲线的速率都是 $1$，长度分别为 $3\pi/2$ 和 $\pi/2$。因此这段测地线不是同端点曲线中全局最短的。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1**　在欧氏平面的直角坐标中，设 $\gamma(t)=(\cos t,\sin t)$，$t\in\mathbb R$。求它的速率和协变加速度。设 $J$ 是非空开区间，判定哪些 $C^2$ 映射 $f:J\to\mathbb R$ 能使 $\gamma\circ f$ 成为测地线。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2**　在 $\mathbb R$ 的全局坐标 $x$ 中取度量 $g=\mathrm e^{2x}dx^2$。对任意 $a,b\in\mathbb R$，求满足 $x(0)=a$、$\dot x(0)=b$ 的测地线及其包含 $0$ 的最大定义区间。若该区间有有限端点，说明为何不能把解延拓到该时刻。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3**　设 $(r(t),\theta(t))$ 是同一支欧氏极坐标中的测地线，速率为 $c$。直接用 (9.6) 证明 $h=r^2\dot\theta$ 是常数。若 $h\ne0$，证明 $r(t)\ge |h|/c$ 并说明等号何时成立；若 $h=0$，求出 $r(t),\theta(t)$ 的形式，并说明它们在这支坐标中的取值限制。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4**　在 $\mathbb R^2$ 上取度量 $g=du^2+(1+u^2)\,dv^2$。求全体非零联络系数，判定在哪些 $u_0$ 上存在整条像都留在 $u=u_0$ 内的非常值测地线。再证明：对任意 $v_0,v_1\in\mathbb R$，沿 $u=0$ 匀速连接 $(0,v_0)$ 与 $(0,v_1)$ 所得的曲线，在所有连接这两点的 $C^1$ 曲线中达到最短长度。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5**　设 $U$ 是带光滑黎曼度量的坐标域，$\gamma:I\to U$ 是定义在非空开区间上的 $C^2$ 正则曲线，$t_0\in I$。令 $s(t)=\int_{t_0}^t\|\dot\gamma(\tau)\|_g\,d\tau$。证明 $s:I\to s(I)$ 是 $C^2$ 微分同胚。再证明：按 $s$ 参数写出的曲线是测地线，当且仅当存在连续函数 $\lambda:I\to\mathbb R$，使得 $D\dot\gamma/dt=\lambda(t)\dot\gamma(t)$ 在整个 $I$ 上成立。

</div>
