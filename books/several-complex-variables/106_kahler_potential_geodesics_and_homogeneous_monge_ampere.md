# 第一百零六章　Kähler 势的测地线与齐次复 Monge–Ampère 方程

前一章用势的直线插值说明了能量的凹性，但直线不一定是由几何决定的最自然路径。如果在每个势处用它自身的体积测量无穷小的势变化，就得到一个随位置变化的内积。这种内积下的测地线方程有非常特别的几何解释：将路径时间补成一个额外复变量后，测地线恰好使总空间中的复 Monge–Ampère 密度消失。这个结果构成研究 Kähler 度量空间的基础，并且可用初等的变分法和分块矩阵直接推导。

## 106.1　势空间上的内积与路径能量

沿用第一百零四章的紧连通 Kähler 流形和 $\mathcal H_\omega$。将一个势处的切向量视为任意光滑实函数，定义内积
$$
          \langle h,k\rangle_\varphi
               =\frac1V\int_X hk\,\omega_\varphi^n .
\tag{106.1}
$$
它对实函数正定，且依赖于当前势。这是 Mabuchi 势空间度量的归一化形式（局部坐标的复 Hessian 归一化同前）。对光滑路径 $\varphi_t\in\mathcal H_\omega$、$0\le t\le1$，令路径能量
$$
                  \mathcal A(\varphi_\bullet)
                  =\frac1{2V}\int_0^1\int_X\dot\varphi_t^2\omega_t^n\,dt,
                     \qquad \omega_t=\omega_{\varphi_t}.
\tag{106.2}
$$
称平滑的固定端点临界路径为此处的光滑测地线。我们只给临界条件，不将无限维度量的全局测地线存在性或最短性提前作为结论。

在局部写 $\omega_t=(i/2\pi)\sum_{j,k}g_{t,j\bar k}\,dz_j\wedge d\bar z_k$，记 $|\partial h|_{g_t}^2=\sum_{j,k}g_t^{j\bar k}(\partial_j h)(\partial_{\bar k}h)$，$g_t^{j\bar k}$ 的逆指标约定如第九十一章。任意实光滑函数 $h$ 都满足
$$
              n\frac{i}{2\pi}\partial h\wedge\bar\partial h
                         \wedge\omega_t^{n-1}
                     =|\partial h|_{g_t}^2\,\omega_t^n .
\tag{106.3}
$$
这是在一点取 $\omega_t$ 的酉基后计算顶次形式：当展开 $n-1$ 次标准形式时，只有补上剩余的同一坐标方向的项才非零；其系数正是方向平方的和。

## 106.2　测地线方程的变分推导

取光滑实变化 $h_t$，满足 $h_0=h_1=0$。由 $X\times[0,1]$ 的紧性与 $\omega_t$ 严格正，对充分小的正负 $\epsilon$，变化后的路径 $\varphi_t+\epsilon h_t$ 同样属于 $\mathcal H_\omega$。对 (106.2) 求变化导数，得到
$$
 \begin{aligned}
 \delta\mathcal A
 &=\frac1V\int_0^1\!\!\int_X
                       \dot\varphi_t\dot h_t\,\omega_t^n\,dt\\
 &\quad+\frac n{2V}\int_0^1\!\!\int_X
                        \dot\varphi_t^2\mathcal D h_t
                                     \wedge\omega_t^{n-1}\,dt.
 \end{aligned}
$$
第一项对时间积分分部，端点项消失，而且 $\frac d{dt}\omega_t^n=n\mathcal D\dot\varphi_t\wedge\omega_t^{n-1}$。第一项遂变成
$$
 -\frac1V\int_0^1\!\!\int_X h_t\ddot\varphi_t\,\omega_t^n\,dt
 -\frac nV\int_0^1\!\!\int_X h_t\dot\varphi_t
                           \mathcal D\dot\varphi_t\wedge\omega_t^{n-1}\,dt.
$$
第二项对空间作分部积分，将 $\mathcal D$ 从 $h_t$ 移到 $\dot\varphi_t^2$。乘法法则
$$
          \mathcal D(f^2)=2f\,\mathcal D f+
                                 2\frac{i}{2\pi}\partial f\wedge\bar\partial f
$$
表明它的第一部分恰好消去刚才的后一项；剩余部分由 (106.3) 写为范数平方。整理得到
$$
    \delta\mathcal A=-\frac1V\int_0^1\!\!\int_X
         h_t\big(\ddot\varphi_t-|\partial\dot\varphi_t|_{g_t}^2\big)
                                               \omega_t^n\,dt.
\tag{106.4}
$$
任意支撑在 $0<t<1$ 中的光滑变化都可取，故平滑临界路径恰满足
$$
                         \ddot\varphi_t-
                                |\partial\dot\varphi_t|_{g_t}^2=0 .
\tag{106.5}
$$
反之该方程使所有固定端点变化的一阶导数为零，故是充分条件。特别地 $\ddot\varphi_t\ge0$，每个固定的空间点上，测地线作为时间函数都是凸的。

## 106.3　在乘积复流形中读出同一方程

在条带 $S=\{s=t+i\theta:0<t<1\}$ 上定义 $\Phi(z,s)=\varphi_t(z)$，不依赖虚部 $\theta$。记 $p_X:X\times S\to X$ 为投影，并令
$$
                    \widetilde\omega=
                          p_X^*\omega+\mathcal D_{X\times S}\Phi.
$$
采用 $s=t+i\theta$ 的导数约定，$\partial/\partial s=(\partial_t-i\partial_\theta)/2$。所以该形式在局部乘积坐标下的 Hermitian 系数矩阵分块为
$$
 G=\begin{pmatrix}
       (g_{t,j\bar k}) & \tfrac12(\partial_j\dot\varphi_t)\\
       \tfrac12(\partial_{\bar k}\dot\varphi_t) & \tfrac14\ddot\varphi_t
    \end{pmatrix}.
$$
左上块始终正定。利用初等 Schur 补（用块三角矩阵消去交叉块）的行列式公式，
$$
          \det G=\frac14\det(g_t)
                    \big(\ddot\varphi_t-|\partial\dot\varphi_t|_{g_t}^2\big).
\tag{106.6}
$$
用同样的块矩阵配方可见，$\widetilde\omega$ 半正定当且仅当括号中的实数非负。当这个数为零时，$\widetilde\omega$ 半正定且行列式为零。结合 (84.2) 在 $n+1$ 维的形式，得到光滑测地线的等价表示
$$
                 \widetilde\omega\ge0,\qquad
                 \widetilde\omega^{n+1}=0.
\tag{106.7}
$$
这个方程中没有正的右端密度，所以称为齐次复 Monge–Ampère 方程。光滑解的等价性已经由 (106.6) 证明；但一般端点间的弱测地线、其正则性和存在性还需额外的退化方程理论。

## 106.4　两个守恒性质

沿任意光滑路径，(105.2) 的二次微分与空间分部积分给
$$
           \frac{d^2}{dt^2}E(\varphi_t)
               =\frac1V\int_X\big(\ddot\varphi_t
                            -|\partial\dot\varphi_t|_{g_t}^2\big)\omega_t^n.
\tag{106.8}
$$
所以沿光滑测地线，Aubin–Mabuchi 能量是时间的仿射函数。并且路径的速度平方 $\|\dot\varphi_t\|_{\varphi_t}^2=V^{-1}\int_X\dot\varphi_t^2\omega_t^n$ 为常数：对其求导后，
$$
 \begin{aligned}
 \frac d{dt}\|\dot\varphi_t\|_{\varphi_t}^2
 &=\frac2V\int_X\dot\varphi_t\ddot\varphi_t\omega_t^n
  +\frac nV\int_X\dot\varphi_t^2 \mathcal D\dot\varphi_t\wedge\omega_t^{n-1}\\
 &=\frac2V\int_X\dot\varphi_t
            \big(\ddot\varphi_t-|\partial\dot\varphi_t|_{g_t}^2\big)\omega_t^n.
 \end{aligned}
$$
第二式利用 $d(\dot\varphi_t^2)=2\dot\varphi_t\,d\dot\varphi_t$ 的空间分部积分；由 (106.5) 即得零。这个结论与有限维 Riemann 度量中测地线的恒定速度性质相符。

## 习题

<div data-mb-exercise="ch106-ex01">

**练习 106.1。** 设 $\varphi_t=\varphi_0+c(t)$，其中 $c(t)$ 为仅依赖时间的实光滑函数。判定这种路径何时是光滑测地线，并求其速度平方。

</div>

<div data-mb-exercise="ch106-ex02">

**练习 106.2。** 设直线势路径 $\varphi_t=(1-t)\varphi+t\psi$。证明它是光滑测地线，当且仅当 $\psi-\varphi$ 为常数。

</div>

<div data-mb-exercise="ch106-ex03">

**练习 106.3。** 在复维 $n=1$ 的乘积坐标中，直接计算 (106.6) 的 $2\times2$ 行列式，核实时间导数前的因子 $1/4$。

</div>

<div data-mb-exercise="ch106-ex04">

**练习 106.4。** 若一条光滑势路径的 $\widetilde\omega\ge0$，但未必满足齐次方程，证明它的 Aubin–Mabuchi 能量沿时间是凸函数；这与第一百零五章的直线路径凹性并不矛盾，说明原因。

</div>

<div data-mb-exercise="ch106-ex05">

**练习 106.5。** 若 $\varphi_t$ 是连接 $\varphi_0$ 和 $\varphi_1$ 的光滑测地线，证明对每个 $x\in X$，有 $\varphi_t(x)\le(1-t)\varphi_0(x)+t\varphi_1(x)$，且沿时间的能量却与两端能量恰好作仿射插值。

</div>

[本章习题解答](SOLUTIONS.md#第一百零六章)
