# 第五十三章　一个点到底能不能承受单位通量

把一个小球保持在电位一、把外面的大球保持在零，再逐渐缩小内球。维持这个差值要付出的能量有时会趋零，有时却保留一个正成本。对非线性的 $p$-Laplace 方程，这个分界恰好由幂指数与空间维数的关系决定。径向几何让计算可以做到精确，还能分清三件常被混在一起的事：点源的通量是否可积、对应函数是否有有限能量，以及丢掉原点后是否还能用弱方程把它补回去。

## 53.1 球面通量不随半径改变

设 $n\ge2,\ 1<p<\infty$，记 $\sigma_{n-1}=|\mathbb S^{n-1}|$ 为单位球面面积。在同心环域 $r<|x|<R$ 取径向函数 $u(x)=U(|x|)$，则 $p$-调和方程要求
$$
                s^{n-1}|U'(s)|^{p-2}U'(s)=\text{常数}.
 \tag{53.1}
$$
这可以从球面通量守恒直接读出，也可用径向测试函数把弱式写为该量的分布导数为零。反过来，若径向通量满足 (53.1)，对任意测试函数在极坐标中积分，径向微分后边界项都为零，因此确实为弱解。记
$$
 \alpha=\frac{p-n}{p-1},\qquad
 I_p(r,R)=\int_r^R s^{-(n-1)/(p-1)}\,ds=
 \begin{cases}
       (R^\alpha-r^\alpha)/\alpha,& p\ne n,\\
       \log(R/r),&p=n .
 \end{cases}
 \tag{53.2}
$$

**命题 53.1（同心环的势和容量）。** 在 $W_0^{1,p}(B_R)$ 上，以 $u\ge1$ 几乎处处于 $B_r$ 为条件，最小化 $\int_{B_R}|\nabla u|^p$。定义所得值为 $\operatorname{cap}_p(B_r;B_R)$，则
$$
 U(s)=\frac{I_p(s,R)}{I_p(r,R)}\quad(r<s<R),\qquad
       \operatorname{cap}_p(B_r;B_R)=\sigma_{n-1}I_p(r,R)^{1-p}.
 \tag{53.3}
$$
内球延拓的值恰为一。

**证明。** 任意候选都可截在 $[0,1]$，不会增大能量，且截断后内球值为一。这样的函数在环域的外侧迹为零、内侧迹为一：内外迹来自同一个 Sobolev 函数，且内球一侧是常数。所列 $U$ 具有这些迹并满足 (53.1)，由 [上一章](52_plaplacian_monotonicity_and_dirichlet_energy.md) 已证的 Dirichlet 最小性质，它给出全体候选中的最小能量。对它直接积分：
$$
 \int_{r<|x|<R}|\nabla U|^p\,dx
   =\sigma_{n-1}I_p(r,R)^{-p}\int_r^R s^{-(n-1)/(p-1)}\,ds .
$$
即得 (53.3)。严格凸性与零外边值也给最小解唯一。$\square$

点的相对容量定义为要在点的某个邻域维持值至少一时的最低成本，等价于 $\lim_{r\downarrow0}\operatorname{cap}_p(B_r;B_R)$。由 (53.2) 得
$$
 \operatorname{cap}_p(\{0\};B_R)
     =\begin{cases}
         0,&p\le n,\\
         \sigma_{n-1}\alpha^{p-1}R^{n-p},&p>n.
       \end{cases}
 \tag{53.4}
$$
这里按邻域而不是按单点的几乎处处条件定义；后者会把单点约束误当成空话。

## 53.2 一个非零的 Dirac 通量

**命题 53.2（径向单位点源）。** 在 $0<|x|<R$，定义
$$
          \Gamma_p(x)=\sigma_{n-1}^{-1/(p-1)} I_p(|x|,R).
 \tag{53.5}
$$
它的通量 $A_p(\nabla\Gamma_p)$ 局部可积，且
$$
                   -\operatorname{div} A_p(\nabla\Gamma_p)=\delta_0
                  \qquad\text{于 }B_R .
 \tag{53.6}
$$
$\Gamma_p$ 在原点附近具有有限 $p$-能量，当且仅当 $p>n$。

**证明。** 由 (53.5) 求导，
$$
                  A_p(\nabla\Gamma_p(x))
                         =-\frac{x}{\sigma_{n-1}|x|^n}.
$$
其模为 $O(|x|^{1-n})$，用极坐标看便知局部可积。通量在原点之外散度为零。在挖去小球的区域对任意 $\varphi\in C_c^\infty(B_R)$ 积分分部，外边界项消失，内边界法向为 $-x/|x|$，所以
$$
 \int_{\varepsilon<|x|<R} A_p(\nabla\Gamma_p)\cdot\nabla\varphi\,dx
      =\frac{1}{\sigma_{n-1}\varepsilon^{n-1}}
                           \int_{|x|=\varepsilon}\varphi\,dS
                    \longrightarrow\varphi(0).
$$
被挖去的体积分趋零，由此得分布等式。$p$-能量的径向积分与 $I_p(0,R)$ 同阶，有限当且仅当 $p>n$。此时 $\Gamma_p$ 有有限连续的中心值；把它在小球内截成常值，便在 $W^{1,p}$ 中趋向它，故它属于 $W_0^{1,p}(B_R)$。$p\le n$ 时，(53.6) 只是一条对局部可积通量的陈述，并不要求 $\Gamma_p$ 自身已经在能量空间中。$\square$

## 53.3 有限能量下，什么时候可以补回原点

**定理 53.3（点可去的能量判据）。** 若 $1<p\le n$，$u\in W^{1,p}(B_R)$，并且 $u$ 在 $B_R\setminus\{0\}$ 上弱 $p$-调和，则 $u$ 在全球上弱 $p$-调和。若 $p>n$，这一结论即使要求 $u$ 连续也不成立。

**证明。** 对 $p\le n$，令 $\eta_r$ 为 (53.3) 的容量势（在小球内取一）。由零点容量，
$\|\nabla\eta_r\|_p\to0$，再由 Poincaré 得 $\|\eta_r\|_p\to0$。对于任意 $\varphi\in C_c^\infty(B_R)$，测试 $\varphi(1-\eta_r)$：它在原点附近为零，可在一个较小的挖孔域内由光滑紧支检验逼近，故弱式在它上面为零。另一方面
$$
 \|\nabla(\varphi\eta_r)\|_p
        \le \|\varphi\|_\infty\|\nabla\eta_r\|_p
                 +\|\nabla\varphi\|_\infty\|\eta_r\|_p\longrightarrow0 .
$$
因为 $A_p(\nabla u)\in L^{p/(p-1)}$，让 $r\downarrow0$ 即得对 $\varphi$ 的全域弱式。若 $p>n$，上一节 $\Gamma_p$ 本身连续且属于能量空间，在原点外 $p$-调和；但 (53.6) 表明原点有非零源，不能补成无源方程。$\square$

这条判据需要先知道 $u$ 具有完整的 $W^{1,p}$ 能量。仅在穿孔域有弱解，不意味着其能量能积到原点。更广泛的拟线性孤立奇点研究见 [Serrin 的原始论文](https://doi.org/10.1007/BF02391014)。

## 习题

<div data-mb-exercise="ch53-ex01">

**53.1** 在 $p=n$ 时取 $r=R e^{-m}$（$m>0$），求环域容量。为什么这是开小内球时出现的对数量级？

</div>

<div data-mb-exercise="ch53-ex02">

**53.2** 对 $n=3,p=2$，从 (53.3) 算出固定外半径 $R$ 时的容量和 $r\downarrow0$ 的首项。

</div>

<div data-mb-exercise="ch53-ex03">

**53.3** 固定 $r>0$，令外球半径 $R\to\infty$。分别在 $p<n$、$p=n$、$p>n$ 三种情形求容量极限，并说明外边界推向无穷，与把内边界缩成点不是一个操作。

</div>

<div data-mb-exercise="ch53-ex04">

**53.4** 当 $p>n$ 时，在 $W_0^{1,p}(B_R)$ 上以 $\|\nabla\varphi\|_p$ 作范数。用 (53.6) 证明点值 $\delta_0$ 可连续延拓，并求它的精确对偶范数。提示：可用 $\Gamma_p$ 本身作扩展泛函的测试。

</div>

<div data-mb-exercise="ch53-ex05">

**53.5** 对 $1<p<n$，判断 $\Gamma_p$ 本身在原点处局部可积的充要条件。比较这个条件、有限能量条件、通量局部可积条件。

</div>

[本章习题解答](SOLUTIONS.md#第五十三章)
