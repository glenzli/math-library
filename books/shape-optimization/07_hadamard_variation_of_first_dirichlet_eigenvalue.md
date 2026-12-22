# 第七章　第一 Dirichlet 特征值的 Hadamard 变分公式

如果只把边界的一小段向外挪，第一特征值会下降多少？第六章比较了相同面积下两张完整的形状，本章则要给每段边界分别标价。边界的初始法向速度决定挪了多少，而第一特征函数的法向导数决定这段挪动对频率有多大影响。例如同样向外挪一毫米，靠近位移变化陡峭的边界和变化平缓的边界，谱值下降可以不同。真正的困难是比较定义在两张不同区域上的特征函数；我们先把它们拉回同一个区域，再只比较两个最小值。

## 7.1 先把所有 Rayleigh 商写在同一个区域上

设 $\Omega$ 是平面中非空、有界、连通的光滑区域。令 $X$ 是定义在其邻域的光滑向量场，取光滑的变形族 $\Phi_t$，满足 $\Phi_0=\operatorname{id}$ 且
$$
\Phi_t(x)=x+tX(x)+O(t^2)
\quad\text{在 }\overline\Omega\text{ 的 }C^1\text{ 意义下}.
$$
默认充分小的正、负 $t$ 都可用，$\Phi_t$ 为邻域上的微分同胚。典型是将 $X$ 光滑截断延到整个平面后取 $\operatorname{id}+tX$，小 $|t|$ 时由导数的统一小扰动得到可逆。记 $\Omega_t=\Phi_t(\Omega)$，$\lambda_t=\lambda_1(\Omega_t)$、$\lambda=\lambda_0$。令 $u>0$ 为 $\Omega$ 的第一特征函数，归一化为 $\int_\Omega u^2=1$。

设 $J_t=\det D\Phi_t$，小 $t$ 时它为正。将 $\Omega_t$ 上的试探函数拉回 $\Omega$，由梯度链式法则与换元公式，新的分子、分母为
$$
\begin{aligned}
a_t(w,z)&=\int_\Omega
    J_t (D\Phi_t^{-\mathsf T}\nabla w)\cdot(D\Phi_t^{-\mathsf T}\nabla z)\,dx,\\
b_t(w,z)&=\int_\Omega J_t w z\,dx,\qquad
R_t(w)=a_t(w,w)/b_t(w,w)\quad(w\ne0).
\end{aligned}
\tag{7.1}
$$
边界位移以后，零迹条件仍被拉回成 $w,z\in H_0^1(\Omega)$：先对紧支光滑函数作合成，再按 $H^1$ 连续性和密度扩展。于是所有 $R_t$ 的下确界都在同一个试探空间里取。

**命题 7.1（两个二次型的一阶系数）。** 对 $w\in H_0^1(\Omega)$，
$$
\begin{aligned}
a'_0(w,w)&=\int_\Omega
  \big[(\operatorname{div}X)|\nabla w|^2
       -2\,\nabla w\cdot(DX)^{\mathsf T}\nabla w\big]\,dx,\\
b'_0(w,w)&=\int_\Omega (\operatorname{div}X)\,w^2\,dx.
\end{aligned}
\tag{7.2}
$$
除去常项和一次项后的余项，分别有 $O(t^2)\|\nabla w\|_2^2$ 和 $O(t^2)\|w\|_2^2$ 的统一界。

**证明。** 变形假设给出 $D\Phi_t=I+tDX+O(t^2)$，故 $J_t=1+t\operatorname{div}X+O(t^2)$，而 $D\Phi_t^{-\mathsf T}=I-t(DX)^{\mathsf T}+O(t^2)$。这些都是在闭域上的统一展开。代入（7.1），一次项恰为（7.2），同时对余项得到所列范数控制。

## 7.2 不需要先证明特征函数可微

**引理 7.2（由极小值比较读出导数）。** 有
$$
\left.\frac{d}{dt}\lambda_1(\Omega_t)\right|_{t=0}
=a'_0(u,u)-\lambda\,b'_0(u,u).
\tag{7.3}
$$

**证明。** 先由（7.1）的系数统一趋于 $t=0$ 的系数，得 $a_t(w,w),b_t(w,w)$ 分别与 $a_0(w,w),b_0(w,w)$ 相差一个 $1+O(|t|)$ 的因子，常数不依赖试探函数。比较下确界得 $\lambda_t\to\lambda$。

令 $w_t$ 为 $\Omega_t$ 的正第一特征函数拉回后再按 $b_0(w_t,w_t)=1$ 归一的函数。由 $\lambda_t=R_t(w_t)$ 及前述二次型比较，$a_0(w_t,w_t)\to\lambda$。故任何趋于零的参数序列都可取出子列，使 $w_t$ 弱 $H^1$、强 $L^2$ 收敛。其极限范数为 $1$、非负，且梯度能量至多 $\lambda$，因此是 $u$。梯度范数也收敛到 $u$ 的范数，从而子列强 $H^1$ 收敛。唯一极限说明整个 $w_t\to u$，而无需假设 $dw_t/dt$ 存在。

另一方面，利用两个极小值分别代入对方的极小元，
$$
R_t(w_t)-R_0(w_t)\ \le\ \lambda_t-\lambda\ \le\ R_t(u)-R_0(u).
\tag{7.4}
$$
对 $b_0(w,w)=1$ 且 $w$ 保持在一个 $H^1$ 有界集上的情形，（7.2）给出
$$
R_t(w)-R_0(w)
=t\bigl(a'_0(w,w)-a_0(w,w)b'_0(w,w)\bigr)+O(t^2).
$$
两端分别代 $w=w_t,u$，由强 $H^1$ 收敛，括号内都趋于（7.3）右侧。因此（7.4）的上下界都是同一个一次项加 $o(|t|)$；这对正、负 $t$ 同时成立，给出双侧导数。用到第一特征空间的一维性，不能把这段证明直接照搬给重特征值。

## 7.3 体内的一次项为什么只剩边界

**定理 7.3（Hadamard 公式）。** 保持以上假设，令 $n$ 是外单位法向，$v=X\cdot n$ 是初始法向速度。则
$$
\left.\frac{d}{dt}\lambda_1(\Omega_t)\right|_{t=0}
=-\int_{\partial\Omega}(\partial_n u)^2 v\,ds .
\tag{7.5}
$$
因此，边界向外的局部挪动对一阶变化的贡献为非正；其强弱由归一化特征函数在该处的法向导数平方决定。

**证明。** 由（7.2）、（7.3），导数是
$$
\int_\Omega\Big((\operatorname{div}X)(|\nabla u|^2-\lambda u^2)
            -2\nabla u\cdot(DX)^{\mathsf T}\nabla u\Big)\,dx .
\tag{7.6}
$$
令
$$
Y=(|\nabla u|^2-\lambda u^2)X-2(X\cdot\nabla u)\nabla u .
$$
计算散度时，$X\cdot\nabla|\nabla u|^2$ 抵消由 $D^2u\,X$ 产生的项；剩余的两项 $-2\lambda u(X\cdot\nabla u)$ 与 $-2(X\cdot\nabla u)\Delta u$ 也由 $-\Delta u=\lambda u$ 抵消。于是 $\operatorname{div}Y$ 正是（7.6）的被积函数。用散度定理移到边界。那里 $u=0$，沿边界的导数为零，故 $\nabla u=(\partial_n u)n$；代入得
$$
Y\cdot n=(\partial_n u)^2(X\cdot n)
        -2(\partial_n u)^2(X\cdot n)
        =-(\partial_n u)^2(X\cdot n).
$$
因此得到（7.5）。关于 Hadamard 公式与其他域导数的背景，可参看 [Henrot 与 Pierre, *Shape Variation and Optimization*](https://ems.press/books/etm/149)。

**例 7.4（整体伸缩核对符号）。** 在闭域上选 $X(x)=x$，对应 $\Omega_t=(1+t)\Omega$。由 Rayleigh 商换元，$\lambda_t=(1+t)^{-2}\lambda$，故导数为 $-2\lambda$。用（7.5）可反推出
$$
\int_{\partial\Omega}(\partial_n u)^2(x\cdot n)\,ds=2\lambda .
\tag{7.7}
$$
这个等式是对外法向、特征函数归一化和负号的同时检查。它没有要求 $x\cdot n$ 在每一点都非负。

## 7.4 面积固定时，什么边界才可能驻定

由第三章的面积公式，$\frac{d}{dt}|\Omega_t|\big|_{t=0}=\int_{\partial\Omega}v\,ds$。因此保面积的一阶方向正是平均法向速度为零的方向。

**命题 7.5（保面积驻定的边界条件）。** 在以上光滑类别中，若 $\Omega$ 对所有保面积变形的第一特征值一阶驻定，则 $(\partial_n u)^2$ 在整条边界上为常数。反过来，此条件蕴含对任意保面积变形的一阶驻定。圆盘满足此条件。

**证明。** 每个光滑的边界标量 $v$ 都可延拓为一个光滑向量场的法向速度：在边界的管邻域用最近边界点的 $v n$，再加一个局部截断延出去。若 $\int v=0$，所得 $\Omega_t$ 满足 $|\Omega_t|=|\Omega|+O(t^2)$，可作面积精确修正
$$
\widehat\Omega_t
=\left(\frac{|\Omega|}{|\Omega_t|}\right)^{1/2}\Omega_t .
$$
修正因子为 $1+O(t^2)$，不改初始速度，所以任意零平均的 $v$ 都可用于保面积的一阶检验。记 $g=(\partial_n u)^2$。若 $\Omega$ 驻定，则（7.5）要求 $\int_{\partial\Omega}g v\,ds=0$ 对所有这类 $v$ 成立。取 $v=g-\overline g$，其中 $\overline g$ 为 $g$ 的边界平均，推出 $\int(g-\overline g)^2\,ds=0$，即 $g$ 为常数。反过来，$g$ 常值时只需用保面积方向的零平均性。圆盘的第一特征函数径向，故它满足边界常值条件。这里判定的是一阶驻定；圆盘的全局最优性与等号条件来自第六章，而不是从驻定条件单独推出来。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1（平移和旋转留下的恒等式）。** 令 $g=(\partial_n u)^2$，$J(x_1,x_2)=(-x_2,x_1)$。利用任意平移和绕原点旋转都不改 Dirichlet 谱，证明 $\int_{\partial\Omega} g n\,ds=0$ 与 $\int_{\partial\Omega}g(Jx\cdot n)\,ds=0$。由第一式解释（7.7）为什么不依赖选定的伸缩中心。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2（把盘拉成椭圆，为什么没有一次项）。** 在 $B_R$ 上令 $\Phi_t(x_1,x_2)=((1+t)x_1,(1-t)x_2)$。写出初始法向速度并用（7.5）求一阶变化。然后给出使椭圆面积精确等于 $\pi R^2$ 的整体伸缩因子，说明这一修正仍给同样的导数。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3（构造一个保面积的谱下降方向）。** 假设 $g=(\partial_n u)^2$ 不是常数，以 $v=g-\overline g$ 为初始法向速度，构造一族严格保面积的变形，使 $t>0$ 充分小时 $\lambda_1$ 下降。写出这个一阶下降量，并说明若仅挪动区域内部而 $v$ 为零，会怎样。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4（圆盘的边界应付多少导数）。** 设 $u$ 是 $B_R$ 的正归一化第一特征函数，$\lambda=\lambda_1(B_R)$。不用计算 Bessel 函数的导数，通过（7.7）求边界上的 $(\partial_n u)^2$。再让边界以常法向速度 $c$ 向外移动，核对得到的谱导数与精确改变半径的结果一致。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5（在可精确求解的有角区域上核对）。** 令 $\Omega_t=(0,a(1+\alpha t))\times(0,b(1+\beta t))$。用矩形的第一特征值公式求导数；再把归一化的正第一特征函数代入（7.5）的边积分，在四条开边上逐条直接计算并核对相符。说明这项显式核对为何不等于已经对任意有角区域证明了定理 7.3。

</div>
