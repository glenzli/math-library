# 第四十章　正解的最大与最小，怎样通过一份对数联系起来

局部上界只说一个球里的峰值不会比平均大太多，还没有说哪里会很低。对于正的齐次椭圆解，可以同时观察它和它的倒数：头一个抓高点，后一个放大低点。两种上界之间缺了一座桥，因为正方向的平均与倒数的平均原本可能同时很大。关键是直接检测解的对数。比值经过对数变成差值，而弱方程恰能提供这个差值在每个小方块里的统一振荡界。

## 40.1 对数和倒数不是随意从方程里拿出来的

沿用[第三十八章](38_elliptic_moser_iteration_and_soft_power_tests.md)的有界可测矩阵 $A$ 与常数 $0<\lambda\le\Lambda$，在 $n\ge3$ 时考虑非负弱解
$$
 -\operatorname{div}(A\nabla u)=0,\qquad u\in H^1_{\rm loc}(\Omega).
$$
这里等式供**有符号**紧支撑测试函数使用，是比次解不等式更强的假设。令 $v=u+\epsilon$（$\epsilon>0$），仍为弱解，且 $v\ge\epsilon$。$\log v$ 与 $v^{-1}$ 局部属于 $H^1$，因为在 $[\epsilon,\infty)$ 上这些复合函数导数有界。

**引理 40.1（两种复合的能量信息）。** 对紧支撑空间截止 $\eta$，
$$
 \int\eta^2|\nabla\log v|^2\le C_{\lambda,\Lambda}\int|\nabla\eta|^2,
 \qquad
 -\operatorname{div}(A\nabla(v^{-1}))\le0
 \quad\text{在弱意义下}.
 \tag{40.1}
$$

**证明。** 以 $\eta^2/v$ 检验 $v$ 的方程。展开梯度后，分母的导数把 $\eta^2$ 的一项变为 $-\eta^2A\nabla\log v\cdot\nabla\log v$；移到另一边，得到
$$
 \int\eta^2 A\nabla\log v\cdot\nabla\log v
       =2\int\eta A\nabla\log v\cdot\nabla\eta.
$$
由椭圆性、有界性和 Young 吸收即得第一式。再令 $F(s)=1/s$。对非负光滑 $\varphi$，用 $F'(v)\varphi$ 检验同一个**等式**。链式法则给
$$
 \int A\nabla F(v)\cdot\nabla\varphi
       =-\int \varphi F''(v)A\nabla v\cdot\nabla v\le0
$$
因为 $F''\ge0$。这些非光滑测试都可在 $H^1_0$ 中逼近：它们有紧支撑，相关复合因子在 $v\ge\epsilon$ 时有界且导数有界。两式常数中都不必出现 $\epsilon$。$\square$

## 40.2 有界平均振荡给出一点指数可积性

取轴平行立方体 $Q$ 使放大四倍的闭块位于 $\Omega$ 内，边长记 $\ell(Q)$。记 $w=\log v$、$w_D=|D|^{-1}\int_Dw$。对任意 $Q$ 的二进制子块 $D$，取 $\eta=1$ 于 $D$ 且支撑在 $2D$，梯度不超过 $C_n/\ell(D)$。由 (40.1) 和立方体 Poincaré，
$$
 |D|^{-1}\int_D|w-w_D|
 \le C_n\ell(D)\left(|D|^{-1}\int_D|\nabla w|^2\right)^{1/2}
 \le\beta_*,
 \tag{40.2}
$$
$\beta_*\ge1$ 只依赖维数和椭圆常数（$2D$ 位于大块内部）。这是二进制有界平均振荡，不是逐点振荡有界。

**引理 40.2（适用于这里的 John–Nirenberg 估计）。** 若局部可积 $w$ 在这套子块上满足 (40.2)，则存在 $a_n>0,D_n<\infty$，使
$$
 |Q|^{-1}\int_Q\exp\bigl(a_n|w-w_Q|/\beta_*\bigr)\le D_n.
 \tag{40.3}
$$

**证明。** 在某块 $D$ 中取极大的二进制子块 $D'$，使 $|D'|^{-1}\int_{D'}|w-w_D|>2\beta_*$。这些块内部互不交，因 (40.2) 总体积至多 $|D|/2$。而 $D'$ 的上一级二进制父块平均不超过阈值，故 $|w_{D'}-w_D|\le2^{n+1}\beta_*$。没被选中块盖住的点，沿越来越小的二进制子块读平均，由微分定理知道 $|w-w_D|\le2\beta_*$ 几乎处处。对每个入选块以其自身平均作基准重复流程；第 $k$ 代剩下的体积至多 $2^{-k}|Q|$，其外的点通过相邻均值的望远镜差，可知 $|w-w_Q|\le k(2^{n+1}+2)\beta_*$（零测的例外忽略）。所需的指数积分现在可按这些阈值分层求和：令 $a_n(2^{n+1}+2)<\log2$，层贡献以一个小于一的几何比下降，便有 (40.3)。$\square$

因此固定一个 $0<q\le\min\{1,a_n/\beta_*\}$。将 $v^{\pm q}$ 写为 $e^{\pm q w_Q}e^{\pm q(w-w_Q)}$，两份常数正好抵消，得到
$$
 \left(|Q|^{-1}\int_Q v^q\right)
 \left(|Q|^{-1}\int_Q v^{-q}\right)\le D_n^2.
 \tag{40.4}
$$

## 40.3 给解和它的倒数分别做上界

**定理 40.3（可测系数的椭圆 Harnack）。** 若 $u\ge0$ 是上述弱解且 $\overline{B_R}\subset\Omega$，则
$$
 \operatorname*{ess\,sup}_{B_{R/2}}u\le H\operatorname*{ess\,inf}_{B_{R/2}}u,
 \tag{40.5}
$$
其中 $H$ 只依赖 $n,\lambda,\Lambda$。

**证明。** 先在固定的立方体 $Q$ 上考虑。对同心球 $B_{\ell(Q)/2}$ 和 $B_{\ell(Q)/4}$，将 38.2 节末尾的任意小幂 Moser 上界分别用于 $v$ 和 $v^{-1}$，两者都是非负次解。写 $B=B_{\ell(Q)/4}$，把外侧球的积分放宽到 $Q$，并将尺度写成平均，得到
$$
 \operatorname*{ess\,sup}_{B}v
   \le C_q\bigl(|Q|^{-1}\textstyle\int_Q v^q\bigr)^{1/q},\qquad
 (\operatorname*{ess\,inf}_{B}v)^{-1}
   \le C_q\bigl(|Q|^{-1}\textstyle\int_Q v^{-q}\bigr)^{1/q}.
$$
相乘、用 (40.4)，给 $B$ 上的 Harnack 界，常数与 $\epsilon$ 无关；$\epsilon\downarrow0$ 保留该不等式。

为得到标准半径，从 $B_{R/2}$ 各中心取边长 $R/(8\sqrt n)$ 的立方体，它们放大四倍仍紧含于 $B_R$。每个中心因此有固定半径 $\rho=R/(32\sqrt n)$ 的球上的比较。对 $B_{R/2}$ 作这样的小球有限覆盖；两个小球的中心可以沿 $B_{R/2}$ 内的线段接以不超过 $1+\lceil R/\rho\rceil$ 段。相邻球的交集有正测度，故前球的本质下界不超过后球的本质上界，局部比较便可逐球相乘。任意两球的上、下界之比受统一常数控制，有限覆盖给 (40.5)。$\square$

对数振荡的经典引理见 [John–Nirenberg 原论文](https://doi.org/10.1002/cpa.3160140317)，正解比较的原始证明见 [Moser 的椭圆 Harnack 论文](https://doi.org/10.1002/cpa.3160140329)。

## 习题

<div data-mb-exercise="ch40-ex01">

**40.1　正仿射函数的倒数。** 设 $A=I$，$v(x)=b+c\cdot x$ 在区域上严格正。直接计算 $\Delta v$ 与 $\Delta(v^{-1})$，并核对 (40.1) 的不等式方向。

</div>

<div data-mb-exercise="ch40-ex02">

**40.2　指数可积性不能随意提高。** 在 $(0,1)$ 取 $w(x)=-\log x$，求其平均 $w_{(0,1)}$。算出 $\int_0^1e^{q(w-w_{(0,1)})}\,dx$ 何时有限，并对从零起始的子区间解释同样的临界指数。

</div>

<div data-mb-exercise="ch40-ex03">

**40.3　前后矩怎样接起来。** 若某正函数满足 (40.4)，并在同一个内球上分别有上界 $\operatorname*{ess\,sup}v\le C(|Q|^{-1}\int_Qv^q)^{1/q}$ 与 $\operatorname*{ess\,sup}v^{-1}\le C(|Q|^{-1}\int_Qv^{-q})^{1/q}$，明确写出内球上的 Harnack 常数。用 Cauchy–Schwarz 说明 (40.4) 的乘积不可能小于一。

</div>

<div data-mb-exercise="ch40-ex04">

**40.4　重叠球不是只在一点相接。** 设 $B_0,\ldots,B_k$ 各自满足同常数 $H$ 的上、下界比较，且相邻球有正测度交集。证明 $\operatorname*{ess\,sup}_{B_0}u\le H^{k+1}\operatorname*{ess\,inf}_{B_k}u$，并说明只相接一个点时这一步为什么不能直接使用。

</div>

<div data-mb-exercise="ch40-ex05">

**40.5　负幂也能安全检测低点。** 对有正下界的弱解 $v$，固定 $q>0$，证明 $v^{-q}$ 也是弱次解。写出检验中出现的二阶幂导数，并说明若将 $v$ 改成一个只有次解假设的函数，哪个符号步骤失去依据。

</div>

[本章习题解答](SOLUTIONS.md#第四十章)
