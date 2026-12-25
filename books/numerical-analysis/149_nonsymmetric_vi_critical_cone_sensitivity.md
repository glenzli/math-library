# 第一百四十九章 非对称变分不等式的临界锥灵敏度

若把平衡点的外力略微往右推，原本贴着边界的坐标可能打开，也可能继续保持为零。对强凸最小化，第146章用临界锥上的二次规划判定这种响应。但对带有旋转项的强单调向量场，即使在平衡点做了线性化，矩阵也不一定对称。把它的对称部分当成 Hessian，会丢掉方向之间传递的力。真正保留下来的不是一个二次目标，而是一个定义在临界锥上的变分不等式。用它作一阶预报时，还能直接估计预报和真实解的差。

## 149.1 多面体投影在基点附近的精确公式

取非空闭凸多面体 $C\subseteq\mathbb R^n$，给定 $z_0\in\mathbb R^n$、$x_0=P_Cz_0$、$n_0=z_0-x_0$。沿用[第146章](146_polyhedral_critical_cone_directional_sensitivity.md)的切锥 $T_C(x_0)$ 和临界锥 $K=T_C(x_0)\cap n_0^\perp$。该章给出方向导数 $P_Kh$。对多面体还可将它写成一个在球内成立的恒等式，而非沿固定方向的渐近式。

**引理（局部投影等式）。** 存在 $\rho>0$，使得对每个 $\|h\|<\rho$ 都有

$$
P_C(z_0+h)=x_0+P_Kh.
$$

**证明。** 取第145章给出的有限闭凸片区 $Q_i$，在 $Q_i$ 上投影为 $z\mapsto D_i z+c_i$。每个不含 $z_0$ 的闭片区都不与某个以 $z_0$ 为中心的正半径开球相交，取有限个半径的正最小值；若每个片区均含 $z_0$，任意正半径均可。于是当 $\|h\|<\rho$，任取一个含 $z_0+h$ 的片区，它也含 $z_0$。由于 $Q_i$ 凸，整条线段 $z_0+t h$（$0\le t\le 1$）在 $Q_i$ 内，所以

$$
P_C(z_0+t h)-x_0=tD_i h.
$$

令 $t\downarrow0$，第146章的方向导数识别 $D_i h=P_Kh$；再取 $t=1$ 即得恒等式。若 $h=0$，两边均为 $x_0$。证毕。

半径由基点相对于固定片区的几何位置决定，可以很小；方向变化不必重新选择半径。这个统一性使得即使扰动方向随步长浮动，也可使用同一个误差估计。

## 149.2 有旋转项时，用锥上的 VI 代替二次规划

设 $F:\mathbb R^n\to\mathbb R^n$ 全局 $m$-强单调、$L$-Lipschitz，其中 $0<m\le L$。对每个 $\beta\in\mathbb R^n$，以 $x(\beta)$ 表示满足

$$
x(\beta)\in C,\qquad
\langle F(x(\beta))-\beta,u-x(\beta)\rangle\ge0\quad(u\in C)
$$

的唯一解。存在性见[第147章](147_strongly_monotone_vi_normal_map_conditioning.md)。固定 $\beta_0$，写 $x_0=x(\beta_0)$，并假设 $F$ 在 $x_0$ 可微，记 $A=DF(x_0)$。对任意 $v$，把 $x_0+tv,x_0$ 代入强单调和 Lipschitz 条件，分别除以 $t^2$ 和 $|t|$ 后令 $t\to0$，得到 $\langle Av,v\rangle\ge m\|v\|^2$、$\|Av\|\le L\|v\|$。无需假设 $A$ 对称。

固定 $a>0$，令 $z_0=x_0+a(\beta_0-F(x_0))$，于是 $x_0=P_Cz_0$，$n_0=z_0-x_0$。对右端改变量 $d\in\mathbb R^n$，定义 $v(d)$ 为

$$
v(d)\in K,\qquad \langle Av(d)-d,w-v(d)\rangle\ge0\quad(w\in K).
$$

临界锥 $K$ 是非空闭凸集，$v\mapsto Av$ 在全空间强单调及 Lipschitz；所以第147章的存在与唯一性论证也适用于此锥问题。用该章可行误差界、取法映射右端为 $ad,ad'$，有

$$
\|v(d)-v(d')\|\le m^{-1}\|d-d'\|.
$$

对 $t>0$，将锥不等式中的试点写成 $w=tw'$ 并除以 $t^2$，可知 $v(td)=t v(d)$；$t=0$ 时也是如此，因为 $v(0)=0$。一般不能取负 $t$，因为 $K$ 未必关于原点对称。

## 149.3 一阶预报的误差由向量场的余项控制

**定理（临界锥近似及其误差）。** 在上节的假设下，令 $\Delta x=x(\beta_0+d)-x_0$，$R(\Delta x)=F(x_0+\Delta x)-F(x_0)-A\Delta x$。对所有充分小的 $\|d\|$，有

$$
\|\Delta x-v(d)\|\le m^{-1}\|R(\Delta x)\|,\qquad
\|\Delta x\|\le m^{-1}\|d\|.
$$

因此当 $t\downarrow0,\ d_t\to d$ 时，$(x(\beta_0+td_t)-x_0)/t\to v(d)$。如果 $DF$ 在 $x_0$ 的一个开球内是 $H$-Lipschitz 的，则小扰动下有更强的估计

$$
\|\Delta x-v(d)\|\le \frac{H}{2m^3}\|d\|^2 .
$$

如果 $F$ 仿射，则在同一小扰动范围内 $\Delta x=v(d)$ 精确成立。

**证明。** 写 $z(\beta)=x(\beta)+a(\beta-F(x(\beta)))$，则 $\Phi_a(z(\beta))=a\beta$。第147章给出 $\|\Delta x\|\le\|d\|/m$ 及 $\|z(\beta_0+d)-z_0\|\le aK_a\|d\|$，其中 $K_a$ 是该章的方程误差常数。取 $\|d\|<\rho/(aK_a)$，则第1节投影等式适用，得到

$$
\Delta x=P_K\bigl(\Delta x-a(A\Delta x-d+R(\Delta x))\bigr).
$$

由投影最优条件，这正是定义 $v$ 的锥 VI、但右端为 $d-R(\Delta x)$。两者解相减并应用上一节的 Lipschitz 界，得第一条估计。因 $F$ 在 $x_0$ 可微，$\|R(\Delta x)\|=o(\|\Delta x\|)$；结合 $\|\Delta x\|\le\|d\|/m$，该误差是 $o(\|d\|)$。若 $d_t\to d$，序列 $d_t$ 有界，故用小扰动 $td_t$ 时余项除以 $t$ 趋零。锥响应的正齐次性给 $v(td_t)/t=v(d_t)$，再用连续性取极限。

若 $DF$ 在一个球内是 $H$-Lipschitz，沿 $x_0$ 到 $x_0+\Delta x$ 的线段积分，

$$
\|R(\Delta x)\|\le
\int_0^1 Hs\|\Delta x\|^2\,ds=\tfrac12H\|\Delta x\|^2
$$

（已缩小 $\|d\|$ 以使线段在该球内），得到二阶界。仿射时 $R$ 恒为零，得到局部精确性。证毕。

二阶误差指的是用可能非线性的 $d\mapsto v(d)$ 作预报而得到的误差；它不要求原解映射存在一个 Fréchet 导数。

## 149.4 对称部分无法替代切向耦合

令 $C=[0,\infty)^2$、$\beta_0=0$、$F(x)=Ax$，其中

$$
A=\begin{pmatrix}1&-2\\2&1\end{pmatrix}.
$$

$A$ 的对称部分是 $I$，故可取 $m=1,L=\sqrt5$。有 $x_0=z_0=0$，这里 $K=C$。在第一象限，变分不等式等价于 $v\ge0$、$y=Av-d\ge0$ 且 $v_i y_i=0$：分别用 $w=v+t e_i$、以及 $v_i>0$ 时的 $w=v-v_i e_i$ 检查必要性；反过来 $\langle y,w-v\rangle=\langle y,w\rangle\ge0$。

取 $d=(1,1)^T$，试 $v=(1,0)^T$，得到 $Av-d=(0,1)^T$，满足条件。如果借用对称部分来最小化 $\tfrac12\|v\|^2-d^Tv$，答案却是 $(1,1)^T$；代回原 $A$ 得 $Av-d=(-2,2)^T$，第一分量为负。更换方向 $d=(1,3)^T$，反而两坐标都能打开：$A^{-1}d=(7/5,1/5)^T$，此时 $Av-d=0$。因此连同一基点的邻域内也不能预先固定活动面，实际方向和原矩阵的非对称部分都参与选择。

## 习题

<div data-mb-exercise="ch149-ex01">

取 $C=[0,\infty)\times\mathbb R$，分别以 $z_0=(-2,3)^T$ 和 $z_0=(0,3)^T$ 为基点。写出 $K$ 并计算第149.1节等式对所有 $\|h\|<\rho$ 成立的最大半径（若无上界则注明）。

</div>

<div data-mb-exercise="ch149-ex02">

不用法映射双边界，直接用锥上两个 VI 证明 $\|v(d)-v(d')\|\le\|d-d'\|/m$。在 $K=\mathbb R_+$、$A=2$ 时求 $v$，说明 Lipschitz 常数的尖锐性与负缩放失败。

</div>

<div data-mb-exercise="ch149-ex03">

对第149.4节的矩阵例求 $v((1,0)^T)$、$v((0,1)^T)$，用它们及 $v((1,1)^T)$ 判断方向响应能否是线性映射。原解映射在基点处为何不能有 Fréchet 导数？

</div>

<div data-mb-exercise="ch149-ex04">

设 $C=[0,\infty)$、$F(x)=x+c(1-\cos x)$、$0<c<1$、$\beta_0=0$。核对 $F$ 强单调和 Lipschitz，算出 $v(d)$，并求 $\lim_{d\downarrow0}(x(d)-v(d))/d^2$。对 $d<0$ 时的误差也作说明。

</div>

<div data-mb-exercise="ch149-ex05">

对方程变量 $z(\beta)=x(\beta)+a(\beta-F(x(\beta)))$，给出用 $v(d)$ 得到的一阶预报 $h(d)$。证明 $\|z(\beta_0+d)-z_0-h(d)\|\le(a+q_a/m)\|R(\Delta x)\|$，并在 $F(x)=x+b,a=1$ 时核对方程变量的变化。这里 $q_a$ 与上章同义。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十九章)
