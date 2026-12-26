# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 以 $M,L,T$ 为行，按题给次序排列各列，有
$$
D=\begin{pmatrix}
1&1&0&0&1\\
1&-3&1&1&-1\\
-2&0&-1&0&-1
\end{pmatrix}.
$$
$\rho,v,\ell$ 的三列线性独立：它们的线性组合若为零，质量行先迫使 $\rho$ 列的系数为零，时间行接着迫使 $v$ 列的系数为零，长度行便迫使 $\ell$ 列的系数也为零。因此矩阵的秩为 $3$。

设力和黏度的指数分别为 $p$ 和 $q$。由命题 1.3，应解 $D\alpha=0$。从质量行、时间行、长度行依次得到
$$
\alpha_\rho=-p-q,\qquad
\alpha_v=-2p-q,\qquad
\alpha_\ell=-2p-q.
$$
所以 $p,q$ 可以任意选取，并唯一确定整个核向量。取 $(p,q)=(1,0)$ 和 $(0,-1)$，得到一组基对应的组合
$$
\Pi_1=\frac{F}{\rho v^2\ell^2},\qquad
\Pi_2=\frac{\rho v\ell}{\mu}.
$$
按命题 1.4，它们独立。任一无量纲单项组合，若 $F$ 和 $\mu$ 的指数为 $p,q$，就是 $\Pi_1^p\Pi_2^{-q}$，且这种表示唯一。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 矩阵及其核方程为
$$
D=\begin{pmatrix}1&2&1\\-1&-2&-1\end{pmatrix},
\qquad
\alpha_1+2\alpha_2+\alpha_3=0.
$$
取 $\alpha_2,\alpha_3$ 为自由分量，得到基向量 $(-2,1,0)^{\mathsf T}$ 和 $(-1,0,1)^{\mathsf T}$。它们对应的组合为 $x_2/x_1^2$ 与 $x_3/x_1$。这对组合在 $x,y,z$ 处的值依次为
$$
(3,2),\qquad (3,2),\qquad (3,3).
$$
由命题 1.6，$y$ 与 $x$ 同轨道，$z$ 与 $x$ 不同轨道。

按定义 1.1，第一、第三个读数都乘以 $\lambda_T/\lambda_L$，第二个读数乘以 $(\lambda_T/\lambda_L)^2$。要把第一个读数从 $2$ 变成 $6$，必须有 $\lambda_T/\lambda_L=3$。这个条件也足以把第二个读数从 $12$ 变成 $108$，把第三个读数从 $4$ 变成 $12$。所以全部倍率为
$$
(\lambda_L,\lambda_T)=(s,3s),\qquad s>0.
$$

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 将核基向量排成矩阵 $B\in\mathbb R^{n\times q}$ 的列。若 $q>0$，这些列线性独立，故 $B^{\mathsf T}:\mathbb R^n\to\mathbb R^q$ 的秩为 $q$，是满射。定义 1.2 给出
$$
\begin{pmatrix}\log\Pi_1(x)\\ \vdots\\ \log\Pi_q(x)\end{pmatrix}
=B^{\mathsf T}\log x.
$$
给定正数 $p_1,\ldots,p_q$，先取 $u\in\mathbb R^n$ 使 $B^{\mathsf T}u=(\log p_1,\ldots,\log p_q)^{\mathsf T}$，再令 $x_j=e^{u_j}$，便得到所需的读数。

对任意 $p=(p_1,\ldots,p_q)$，用一份实现这些组合值的 $x$ 定义 $h(p)=H(x)$。若另一份读数 $y$ 也实现 $p$，命题 1.6 保证 $x,y$ 同轨道，而 $H$ 在单位换算下不变，所以 $H(x)=H(y)$，定义与选择无关。每个 $p$ 都能实现，这既保证了 $h$ 在整个正象限有定义，也保证了它的唯一性。

若 $q=0$，$(0,\infty)^0$ 只含一个空元组，任意 $x$ 都实现它。命题 1.6 此时说所有读数同轨道，故 $H$ 必为常数，$h$ 在空元组上取该常值。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 三列的长度指数都是 $1$，所以 $D=(1\;\;1\;\;1)$。核方程为 $\alpha_1+\alpha_2+\alpha_3=0$，其解唯一写成
$$
\alpha_2(-1,1,0)^{\mathsf T}+\alpha_3(-1,0,1)^{\mathsf T}.
$$
这组基给出的正是 $\Pi_1=x_2/x_1$、$\Pi_2=x_3/x_1$。

在限制域上，$\Pi_2=1+\Pi_1$。两份满足限制的记录若有相同的 $\Pi_1$，就有相同的 $\Pi_2$，再由命题 1.6 得知它们同轨道。反过来，同轨道的记录由命题 1.3 必有相同的 $\Pi_1$。所以在限制域上，一项组合已经足以分离轨道。

令 $s=\Pi_1$。取 $(x_1,x_2,x_3)=(1,s,1+s)$，可见任意 $s>0$ 都能实现。若 $\Pi_1^p\Pi_2^q=1$ 恒成立，取对数得到
$$
p\log s+q\log(1+s)=0\qquad \text{对所有 }s>0.
$$
令 $s\to0^+$，第二项趋于零，而第一项在 $p\ne0$ 时无界，所以 $p=0$。再取 $s=1$，得 $q\log 2=0$，所以 $q=0$。因此，第二项虽可由第一项通过加法恢复，两者却没有非平凡的乘幂恒等关系。分离轨道需要多少读数，与这些读数之间有无乘幂恒等式，是不同的问题。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 记短摆的相对振幅为 $u=a/\ell$。例 1.8 的无量纲关系给出短摆周期 $\tau=\sqrt{\ell/g}\,F(u)$。

方案甲保持起始角，故长摆的起始弧长为 $4a$，相对振幅仍为 $u$。其周期为
$$
\tau_A=\sqrt{\frac{4\ell}{g}}\,F(u)=2\tau.
$$
只需知道两只摆遵循同一个无量纲周期关系，不需要求出 $F$。

方案乙的相对振幅为 $a/(4\ell)=u/4$，故
$$
\frac{\tau_B}{2\tau}=\frac{F(u/4)}{F(u)}.
$$
仅凭单位换算不能把这个比值与 $1$ 排出大小。例 1.8 用运动方程证明了 $F$ 在 $(0,\pi)$ 上严格递增，而 $0<u/4<u<\pi$，所以 $F(u/4)<F(u)$，从而 $\tau_B<2\tau$。这个严格不等式用到了力学，不是矩阵核的结论。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 由 $\nu=\mu/\rho$ 得 $[\nu]=\mathsf L^2\mathsf T^{-1}$。按长度、时间的顺序排两行，所得矩阵为
$$
D'=\begin{pmatrix}
1&1&1&2\\
0&-1&-2&-1
\end{pmatrix}.
$$
设指数向量为 $(a,b,c,d)^\top$。第二行给出 $b=-2c-d$，代入第一行 $a+b+c+2d=0$ 得 $a=c-d$。反过来，这样取 $a,b$，任意 $c,d\in\mathbb R$ 都满足两行方程，因此
$$
\ker D'=\{(c-d,-2c-d,c,d)^\top:c,d\in\mathbb R\}.
$$
由前章 1.2 的判据，四个读数为正，且长度与时间单位可各自取任意正倍率，故此零空间正好给出所有无量纲幂积。代回可写成 $(gL/U^2)^c(\nu/(UL))^d$。

两个时间比分别为
$$
\frac{t_g}{t_a}=\frac{\sqrt{L/g}}{L/U}=\mathrm{Fr},
\qquad
\frac{t_\nu}{t_a}=\frac{L^2/\nu}{L/U}=\mathrm{Re}.
$$
它们就是原来的两个数，没有增加独立参数。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 这里 $\lambda=1/4$、$\kappa=1$。由式（2.3），Reynolds 相似先确定 $s=\kappa/\lambda=4$。Froude 相似再要求 $s^2=\gamma\lambda$，所以 $\gamma=4^2/(1/4)=64$。这两个正比值代回式（2.3）使两边的无量纲数比分别等于 $1$，故满足要求。通过时间之比为
$$
\frac{L_m/U_m}{L_p/U_p}=\frac{\lambda}{s}=\frac{1}{16}.
$$
也就是说，代数上要求模型重力为原型的 $64$ 倍，流速为 $4$ 倍，通过时间为 $1/16$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 由 $\gamma=1$、$\lambda=1/9$，Froude 相似要求 $s=\sqrt{\lambda}=1/3$。由命题 2.4，同时匹配所需的运动黏度比为 $\kappa=\lambda^{3/2}=1/27$。由于
$$
\kappa=\frac{\mu_m/\mu_p}{\rho_m/\rho_p},
$$
所需的动力黏度比为 $2/27$。

若动力黏度相同，$\mu_m/\mu_p=1$，于是 $\kappa=1/2$，而不是 $1$。保留 Froude 相似速度，式（2.3）给出
$$
\frac{\mathrm{Re}_m}{\mathrm{Re}_p}
=\frac{(1/3)(1/9)}{1/2}=\frac{2}{27}.
$$

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 两个压强标度相除给出
$$
\mathrm{We}=\frac{\rho U^2}{\sigma/L}=\frac{\rho U^2L}{\sigma}.
$$
它是无量纲的。设某个无量纲幂积中 $\sigma$ 的指数为 $f$。因为 $\mathrm{We}$ 中 $\sigma$ 的指数是 $-1$，把该幂积乘以 $\mathrm{We}^f$，就消去了 $\sigma$，且结果仍是无量纲幂积。余下五项都是正输入，单位条件与命题 2.2 相同，故结果可以唯一写成 $\mathrm{Fr}^q\mathrm{Re}^r$。原幂积就是 $\mathrm{Fr}^q\mathrm{Re}^r\mathrm{We}^{-f}$。其中 $\mathrm{We}$ 的指数已被 $\sigma$ 的指数唯一确定，另外两个指数也由命题 2.2 唯一确定。

重力、密度和表面张力系数不变时，Froude 相似要求 $s^2=\lambda$，故
$$
\frac{\mathrm{We}_m}{\mathrm{We}_p}
=\frac{\rho_m}{\rho_p}\,s^2\lambda\,\frac{\sigma_p}{\sigma_m}
=\lambda^2.
$$
若 $0<\lambda<1$，该比值严格小于 $1$。运动黏度既不出现在 Froude 相似确定的速度比中，也不出现在 Weber 数中，因此只改运动黏度不能把此比值补到 $1$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 令 $A=\min\{a,b\}$、$B=\max\{a,b\}$。比较两个分子为 $s$ 的项，再比较两个分母为 $s$ 的项，得到
$$
E(s)=\max\left\{\frac{s}{A},\frac{B}{s}\right\}.
$$
这两个正数的乘积恒为 $B/A$，所以较大者不小于 $\sqrt{B/A}$。若两数不等，较大者严格大于这个值；若相等，就达到下界。相等条件是 $s^2=AB$，在 $s>0$ 中恰有一个解。所以
$$
s_{\min}=\sqrt{ab},\qquad E(s_{\min})=\sqrt{\frac{B}{A}}.
$$
当 $\gamma=\kappa=1$ 且 $\lambda=1/16$ 时，$a=1/4$、$b=16$，故 $s_{\min}=2$，最小偏差倍率为 $8$。此时 Froude 数是原型的 $8$ 倍，Reynolds 数是原型的 $1/8$；两个方向的偏差按同一倍率衡量。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 固定 $R>0$ 和 $0<t_1<t_2$。在紧矩形 $[-R,R]\times[t_1,t_2]$ 上，$u_t$ 连续，所以可对有限区间的积分作时间微分。再用式 (3.1) 和空间上的微积分基本定理，

$$
\frac{d}{dt}\int_{-R}^R u(x,t)\,dx
=\int_{-R}^R u_t(x,t)\,dx
=\kappa\bigl(u_x(R,t)-u_x(-R,t)\bigr).
$$

从 $t_1$ 积到 $t_2$，得到

$$
\int_{-R}^R u(x,t_2)\,dx-\int_{-R}^R u(x,t_1)\,dx
=\kappa\int_{t_1}^{t_2}\bigl(u_x(R,t)-u_x(-R,t)\bigr)\,dt.
$$

右侧的绝对值不超过 $\kappa(t_2-t_1)$ 乘以题设中的上确界，因此趋于零。左侧的两个积分分别趋于相应的全轴积分，因为 $u(\cdot,t_i)$ 绝对可积。由此全轴质量在 $t_1,t_2$ 相同，而这两个正时刻可以任取。整个论证只在有限区间内对积分求导。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 令 $\xi=x/t^\beta$，换元得

$$
\int_{\mathbb R}u(x,t)\,dx
=t^{\beta-\alpha}\int_{\mathbb R}F(\xi)\,d\xi .
$$

剖面积分非零，而左侧不随 $t$ 变，所以 $\alpha=\beta$。另一方面，链式法则给出

$$
u_t=t^{-\alpha-1}(-\alpha F-\beta\xi F'),\qquad
\kappa u_{xx}=\kappa t^{-\alpha-2\beta}F''.
$$

代入式 (3.1)，对每个 $\xi\in\mathbb R$ 和 $t>0$ 都有

$$
-\alpha F(\xi)-\beta\xi F'(\xi)
=\kappa t^{1-2\beta}F''(\xi).
$$

这里固定 $\xi$ 时，可以随 $t$ 选取 $x=t^\beta\xi$。若 $F''\equiv0$，则 $F$ 是仿射函数；绝对可积性迫使它为零，与积分非零矛盾。取一点 $\xi_0$ 使 $F''(\xi_0)\ne0$，再比较 $t=1$ 和 $t=2$，得到 $2^{1-2\beta}=1$，故 $\beta=1/2$，从而 $\alpha=1/2$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 对定义式求导得 $G'+\eta G/2=1$。再求一次导数，就得到式 (3.4)。由于 $e^{s^2/4}$ 是偶函数，$\int_0^\eta e^{s^2/4}\,ds$ 是奇函数；外面的因子是偶函数，所以 $G$ 是奇函数，每个对称区间上的积分都为零。

但对 $\eta\ge1$ 和 $\eta-1/\eta\le s\le\eta$，有 $0\le\eta^2-s^2=(\eta-s)(\eta+s)\le2$。因此

$$
G(\eta)\ge
\int_{\eta-1/\eta}^{\eta}e^{-(\eta^2-s^2)/4}\,ds
\ge \frac{e^{-1/2}}{\eta}.
$$

右侧在 $[1,\infty)$ 上的积分发散，故 $G$ 不绝对可积。对称截断时的正负抵消，并不能提供命题 3.4 所要求的有限质量。$G$ 不是质量为零的相似剖面。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 写 $\eta=x/\ell(t)$，则 $\ell'(t)=\ell(t)/(2t)$，固定 $x$ 时 $\eta_t=-\eta/(2t)$。于是

$$
v_t=-\frac{\ell(t)^{-p}}{2t}(pG+\eta G'),\qquad
\kappa v_{xx}=\frac{\ell(t)^{-p}}{t}G''.
$$

所以式 (3.1) 等价于 $G''+\eta G'/2+pG/2=0$。直接求导得

$$
G'=(1-\eta^2/2)e^{-\eta^2/4},\qquad
G''=(-3\eta/2+\eta^3/4)e^{-\eta^2/4}.
$$

因此 $G''+\eta G'/2=-G$。由于 $G$ 不恒为零，所求指数恰为 $p=2$。

函数 $G$ 是奇函数，而且 $\int_{\mathbb R}|G(\eta)|\,d\eta=2\int_0^\infty \eta e^{-\eta^2/4}\,d\eta=4$。在每个 $t>0$ 换元 $x=\ell(t)\eta$，可知 $v(\cdot,t)$ 绝对可积，且其积分为 $\ell(t)^{-1}\int_{\mathbb R}G=0$。

最后，$\ell(t/\lambda^2)=\ell(t)/\lambda$，所以 $v(x/\lambda,t/\lambda^2)=\lambda^2 v(x,t)$。按定义 3.1，$S_\lambda^{1,2}v=\lambda v$，而非 $v$，只要 $\lambda\ne1$。这不违反命题 3.5：命题在质量为零时只排除同一相似类中的非零解，并不排除其他零质量解。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 任取 $\lambda>0$。由题设的封闭性，$v=S_\lambda^{1,2}u$ 也属于 $\mathcal C$。对任意有界连续的 $\varphi$，在定义 3.1 的缩放式中作换元 $x=\lambda y$，有

$$
\int_{\mathbb R}v(x,t)\varphi(x)\,dx
=\int_{\mathbb R}u(y,t/\lambda^2)\varphi(\lambda y)\,dy.
$$

函数 $y\mapsto\varphi(\lambda y)$ 仍有界连续，且在 $y=0$ 取值 $\varphi(0)$。由定义 3.7 和 $u$ 的点初值，右侧在 $t\downarrow0$ 时趋于 $M\varphi(0)$。于是 $u,v$ 同在 $\mathcal C$ 中，又有同一个初值。由题设的唯一性，$v=u$。因 $\lambda$ 任意，$u$ 满足定义 3.3。

取 $\varphi\equiv1$，上面的换元和 $v=u$ 表明，时刻 $t$ 与时刻 $t/\lambda^2$ 的质量相同。任意两个正时刻都能这样配对，故质量恒定；再由式 (3.7) 在 $\varphi\equiv1$ 时的极限，可知这个常数就是 $M$。现在命题 3.5 的条件齐备，故 $u=u_M$。

若 $u$ 的初值改为 $M\delta_a$，同一次换元所得的极限是 $M\varphi(\lambda a)$，所以 $v$ 的初值为 $M\delta_{\lambda a}$。当 $a\ne0$ 且 $\lambda\ne1$ 时，两个位置不同。例如 $\varphi(x)=e^{-(x-a)^2}$ 在两处取值不同，且 $M\ne0$，故两种初值的读数不同。此时不能把 $u$ 与 $v$ 当成具有同一初值的两个解来应用唯一性。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 无量纲剖面只依赖 $m$，所以其半宽与峰值在这次比较中不变。物理半宽与 $R(t)$ 成正比，峰高与 $M/R(t)$ 成正比。由尺度定义，
$$
\frac{R_{\mathrm{new}}(\tau t)}{R(t)}
=(\lambda^{m-1}\tau)^{1/(m+1)},\qquad
\frac{(\lambda M)/R_{\mathrm{new}}(\tau t)}{M/R(t)}
=\lambda^{2/(m+1)}\tau^{-1/(m+1)}.
$$
要使半宽不变，须取 $\tau=\lambda^{-(m-1)}$，这时峰高正好乘以 $\lambda$。投放总量更大而仍想看到相同的半宽，需要更早观察，因为较高浓度使有效扩散系数更大。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** $m=3$ 时 $q=1/2,k=1/12$，故 $V(y)=(r^2-y^2)_+^{1/2}/\sqrt{12}$。半圆面积给出
$$
1=\int_{\mathbb R}V=\frac{\pi r^2}{2\sqrt{12}},\qquad r=\left(\frac{4\sqrt3}{\pi}\right)^{1/2}.
$$
当 $y\uparrow r$ 时，$V'(y)=-y/(\sqrt{12}\sqrt{r^2-y^2})$ 趋于 $-\infty$，而 $(V^3)'(y)=-yV(y)/4$ 趋于零，与前沿外的零通量接合。弱方程要求的是 $(u^3)_{xx}$ 的分布作用，并不要求 $u$ 的普通空间导数有界。这里 $(V^3)'$ 在接合处连续，空间分部积分不出现通量跳变带来的附加点源。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 换元 $y=rs$，利用归一化，二阶矩为
$$
r^2\frac{\int_{-1}^1 s^2(1-s^2)^q\,ds}{\int_{-1}^1(1-s^2)^q\,ds}.
$$
函数 $s(1-s^2)^{q+1}$ 两端为零，其导数为 $(1-s^2)^q-(2q+3)s^2(1-s^2)^q$。将导数积分，得到上述分数为 $1/(2q+3)$。

令 $M_2=\int y^2V(y)\,dy$。换元得 $\int x^2u(x,t)\,dx=M R(t)^2 M_2$，而 $\int u(x,t)^m\,dx=M^m R(t)^{1-m}\int V^m$。对剖面方程 $(V^m)'=-\alpha yV$ 乘 $y$ 后积分；由于 $V^m$ 紧支撑，分部积分给出 $\int V^m=\alpha M_2$。又有 $R'(t)=\alpha D M^{m-1}/R(t)^m$，故
$$
\frac{d}{dt}\int x^2u(x,t)\,dx=2M R(t)R'(t)M_2=2D\int u(x,t)^m\,dx.
$$
这里的二阶矩恒等式直接来自紧支撑剖面和尺度关系，没有扩张测试函数的适用范围。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 在弱式中令 $X=x-x_0,\ T=t+t_0$，测试函数变成 $\phi(T-t_0,X+x_0)$。将它延伸为 $T\le t_0$ 时的零，仍是正时间的光滑紧支撑测试函数，因为原测试函数在 $t=0$ 附近已经为零。由 $u$ 的弱式，$\widetilde u$ 仍满足方程。$t=0$ 的初始浓度是
$$
\frac{M}{R(t_0)}V\!\left(\frac{x-x_0}{R(t_0)}\right),
$$
由换元后对有界连续测试函数取极限可验证；此时不再是点质量。正浓度区域为 $|x-x_0|<R(t+t_0)\sqrt{C/k}$，包括 $t=0$ 时的非零宽度。

若仍能以 $M V_0((x-x_0)/R(t))/R(t)$ 表示它，代入 $x=x_0$ 得 $V_0(0)=R(t)V(0)/R(t+t_0)$。右端在任意 $t>0$ 时为正，却在 $t\downarrow0$ 时趋于零，不能是同一个常数。所以平移保留方程和质量，不保留以 $t=0$ 为起点的那个相似尺度。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 令 $A_q=\int_{-1}^1(1-s^2)^q\,ds$。换元 $z=\sqrt q\,s$，在 $[-\sqrt q,\sqrt q]$ 外延伸为零，得到
$$
\sqrt q\,A_q=\int_{\mathbb R}(1-z^2/q)_+^q\,dz .
$$
被积函数逐点趋于 $e^{-z^2}$，并由不等式 $(1-v)_+\le e^{-v}$（$v\ge0$）可用 $e^{-z^2}$ 支配。故 $\sqrt q\,A_q\to\sqrt\pi$。

由归一化 $C^{q+1/2}=\sqrt k/A_q$，又 $kq=1/(2m(m+1))\to1/4$，得到
$$
C^{q+1/2}\longrightarrow \frac1{2\sqrt\pi},\qquad C\longrightarrow 1,\qquad
C^q\longrightarrow\frac1{2\sqrt\pi}.
$$
第二个极限由取对数并除以 $q+1/2$ 得到，第三个由除以 $\sqrt C$ 得到。无量纲半宽 $\sqrt{C/k}$ 因此趋于无穷。对每个固定 $y$，用 $qk/C\to1/4$ 得
$$
V_m(y)=C^q(1-ky^2/C)_+^q\longrightarrow\frac{e^{-y^2/4}}{2\sqrt\pi}.
$$
对足够接近一的 $m$，前因子 $C^q$ 有统一上界，且 $qk/C\ge1/8$，故 $|V_m(y)|$ 由常数倍的 $e^{-y^2/8}$ 支配。对差应用支配收敛即得 $L^1$ 收敛。这也解释了有限前沿如何在极限中与第三章的非紧支撑高斯一致。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 除以 $|b-a|$，条件恰为 $H_\varepsilon(x)\ge\theta$。由显式公式等价于
$$
x\ge 1+\varepsilon\log\bigl(r_\varepsilon+\theta(1-r_\varepsilon)\bigr).
$$
由于括号中介于 $r_\varepsilon$ 与 $1$ 之间，右边位于 $(0,1)$，所以所求区间从该点到出口。乘回物理长度 $L$，区带宽度为
$$
\frac DU\left[-\log\bigl(r_\varepsilon+\theta(1-r_\varepsilon)\bigr)\right].
$$
除以 $D/U$ 后令 $r_\varepsilon\to0$，得到 $\log(1/\theta)$。再由 $\int_0^1 e^{(x-1)/\varepsilon}\,dx=\varepsilon(1-r_\varepsilon)$，有
$$
\int_0^1 H_\varepsilon(x)\,dx=\varepsilon-\frac{r_\varepsilon}{1-r_\varepsilon}.
$$
端点值的变化可保持固定，而这份积分随扩散区带缩小而趋于零。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 除以正的 $|U|C_*/L$ 后，方程是 $-\varepsilon u''-u'=0$，$\varepsilon>0$。令 $v(x)=u(1-x)$，则 $v$ 满足 $-\varepsilon v''+v'=0$，且 $v(0)=b,v(1)=a$。由定理 5.1，
$$
u(x)=b+(a-b)H_\varepsilon(1-x).
$$
当 $a\ne b$，极限在每个 $[\delta,1]$ 上一致等于 $b$，层在左端，物理厚度是 $D/|U|$；若 $a=b$ 则解为常数、没有层。把原齐次方程的系数形式地换成负值仍可求出同一个精确解，但原极限论证用的是 $e^{-1/\varepsilon}\to0$、从右端往左衰减，不能继续沿用。反射坐标以后，交换了边界数据与流入侧，才是正参数的同一个问题。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 对 $p\in(0,1]$，由带余项的 Taylor 公式，
$$
\frac{e^{px}-1}{p}=x+\tfrac p2x^2+\rho_x,\qquad
\frac{e^p-1}{p}=1+\tfrac p2+\rho_1,\qquad
0\le\rho_x\le e p^2/6
$$
对所有 $0\le x\le1$ 成立。令 $A=x+\tfrac p2(x^2-x)$，则 $0\le A\le1$，而
$$
\left(x+\tfrac p2x^2+\rho_x\right)-A(1+\tfrac p2+\rho_1)
=\rho_x-\tfrac{p^2}4(x^2-x)-A\rho_1 .
$$
由于 $|x^2-x|\le1/4$，余项绝对值不超过 $(e/3+1/16)p^2$。除以正的分母 $1+p/2+\rho_1\ge1$ 不会放大这一界，故可取 $C=e/3+1/16$。特别地，$p\downarrow0$ 时 $H_\varepsilon$ 在全区间趋于一条直线，而不是趋于只在端点跳变的函数。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 外部解是 $v(x)=x^2$，且 $v(1)=1=b$，因此定理 5.2 的首要层系数 $d$ 为零。由于 $g'=2$ 为常数，精确解为
$$
u_\varepsilon(x)=x^2+2\varepsilon(x-H_\varepsilon(x)).
$$
所以 $\|u_\varepsilon-v\|_\infty\le2\varepsilon$。但在出口处
$$
u_\varepsilon'(1)-v'(1)=2\varepsilon\left(1-\frac1{\varepsilon(1-r_\varepsilon)}\right)
=2\varepsilon-\frac2{1-r_\varepsilon}\longrightarrow-2.
$$
故出口导数甚至不逐点趋于外部导数，当然不可能在全区间一致收敛。其机制是振幅仅为 $O(\varepsilon)$ 的出口修正项在厚度 $O(\varepsilon)$ 内变化，导数仍可保持为一阶量。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 所求单边差分为
$$
\frac{u_\varepsilon(1)-u_\varepsilon(1-h)}h
=\frac{(b-a)(1-e^{-h/\varepsilon})}{h(1-r_\varepsilon)}.
$$
真实出口导数为 $(b-a)/[\varepsilon(1-r_\varepsilon)]$，不为零。因此比值为 $(1-e^{-s})/s$，其中 $s=h/\varepsilon$。当 $s\to0$，此比值趋于 $1$；当 $s$ 趋于固定正数 $s_0$，它趋于 $(1-e^{-s_0})/s_0$，严格介于 $0$ 和 $1$（用 $1-e^{-s_0}=\int_0^{s_0}e^{-t}\,dt$ 即知）；当 $s\to\infty$，比值至多 $1/s$，趋于零。这个差分若不解析层的厚度，即使浓度读数没有舍入误差，也会系统性低估梯度的绝对值。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** $\beta=2$、$\ell=\varepsilon/2$，且 $\Phi(1-z)=2z-z^2/2$。因此 $F_\varepsilon(s)=e^{-s+\varepsilon s^2/8}$ 在 $0\le s\le2/\varepsilon$ 内成立，区间外延拓为零。对固定 $s$，$(F_\varepsilon(s)-e^{-s})/\varepsilon$ 趋于 $s^2e^{-s}/8$。在区间内，由指数的中值估计，差商绝对值至多 $s^2e^{-3s/4}/8$，因为 $\varepsilon s^2/8\le s/4$。在区间外，绝对值为 $e^{-s}/\varepsilon\le(s/2)e^{-s}$。两段都可积，故差商在 $L^1$ 中趋于同一个极限。

对任一 $s$ 取尾积分，$L^1$ 的余项给出一致的 $o(\varepsilon)$。而 $\int_s^\infty z^2 e^{-z}\,dz=(s^2+2s+2)e^{-s}$，在 $s=0$ 得 $Z_\varepsilon=1+\varepsilon/4+o(\varepsilon)$。归一化后，整个放大区间上
$$
H_\varepsilon(1-\ell s)=e^{-s}+\frac{\varepsilon}{8}(s^2+2s)e^{-s}+o(\varepsilon).
$$

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** $v'=g/\alpha=1+2x$，故 $v=x+x^2$，$v(1)=2$，组合近似为 $x+x^2-2H_\varepsilon(x)$。因 $\|v''\|_\infty=2$，式 (6.3) 给 $|u-u_{\mathrm{app}}|\le (2\varepsilon/a_*)(x-H_\varepsilon(x))$，一致误差不超过 $2\varepsilon/a_*$。若 $\alpha=2$，误差满足 $\mathcal L_\varepsilon(u-u_{\mathrm{app}})=2\varepsilon$，两端为零；而 $\mathcal L_\varepsilon[\varepsilon(x-H_\varepsilon)]=2\varepsilon$，两端也为零。由唯一性，误差精确为 $\varepsilon(x-H_\varepsilon)$。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 相对层高就是 $(u(x)-u_L)/(u_R-u_L)=H_\varepsilon(x)$，不论 $u_R-u_L$ 的符号。因 $H_\varepsilon$ 严格递增，$x_{\theta_2}>x_{\theta_1}$。式 (6.6) 给
$$
\frac{x_{\theta_2}-x_{\theta_1}}{\ell}
=\frac{1-x_{\theta_1}}{\ell}-\frac{1-x_{\theta_2}}{\ell}
\longrightarrow \log(1/\theta_1)-\log(1/\theta_2)
=\log(\theta_2/\theta_1).
$$
另一方面 $u'(1)=(u_R-u_L)H_\varepsilon'(1)$ 且 $\varepsilon/\ell=\beta$。由定理 6.2，$\varepsilon u_\varepsilon'(1)\to\beta(u_R-u_L)$。边界层很薄并没有使这个缩放后的梯度消失。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 令 $z=1-x$，则 $u'(x)=-\widetilde u'(z)$、$u''(x)=\widetilde u''(z)$。所以变换后的问题为
$$
-\varepsilon\widetilde u''(z)-\alpha(1-z)\widetilde u'(z)=g(1-z),
\quad \widetilde u(0)=u_R,\quad \widetilde u(1)=u_L.
$$
新速度 $-\alpha(1-z)>0$。无源时内区趋于新的入口值 $u_R$，层在新坐标的右端 $z=1$，即原坐标的左端 $x=0$，长度尺度为 $\varepsilon/|\alpha(0)|$。这仍是沿传播方向的出口速度大小，并没有因为改坐标而改用原右端的速度。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 对固定 $s$ 展开 $\alpha(1-z)=\beta-\alpha'(1)z+o(z)$ 并积分：
$$
\Phi(1-\ell s)/\varepsilon
=s-\varepsilon\frac{\alpha'(1)}{2\beta^2}s^2+o(\varepsilon).
$$
故 $(F_\varepsilon(s)-e^{-s})/\varepsilon$ 点态趋于 $\alpha'(1)s^2 e^{-s}/(2\beta^2)$。在放大区间内，定理 6.2 的指数估计给出支配函数 $Ks^2e^{-\eta s}/(2\beta^2)$；在外部因 $s>\beta/\varepsilon$，有 $e^{-s}/\varepsilon\le(s/\beta)e^{-s}$。支配收敛及 $\int_0^\infty s^2e^{-s}\,ds=2$ 因此给出所求。由于 $\ell H_\varepsilon'(1)=1/Z_\varepsilon$，第一修正为 $-\alpha'(1)\varepsilon/\beta^2$，当 $\alpha'(1)<0$ 时为正。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 题解。** 令 $p=m+1$，则 $\Phi(1-z)=cz^p/p$ 是精确式。由 $\ell^p=p\varepsilon/c$，放大后
$$
H_\varepsilon(1-\ell s)=\frac{\int_s^{1/\ell}e^{-z^p}\,dz}{\int_0^{1/\ell}e^{-z^p}\,dz}.
$$
换元 $t=z^p$ 给 $C_p=\Gamma(1/p)/p=\Gamma(1+1/p)$。当 $m=1$ 时 $p=2$，$C_2=\sqrt\pi/2$，故 $\ell H_\varepsilon'(1)\to2/\sqrt\pi$，等价于 $\sqrt{\varepsilon}\,H_\varepsilon'(1)\to\sqrt{2c/\pi}$。厚度的幂次是平方根，而不是按非退化出口计算得到的一次幂。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 题解。** 令 $F(s)=C_p^{-1}\int_s^\infty e^{-z^p}\,dz$。它从 $F(0)=1$ 严格连续下降到 $0$，所以有唯一 $s_\theta>0$ 满足
$$
\int_{s_\theta}^\infty e^{-z^p}\,dz=\theta C_p .
$$
在 $s_\theta$ 两边任取充分接近的正数，$F$ 的值分别严格高于、低于 $\theta$。由定理 7.1 的一致近似，两处精确层函数也夹住 $\theta$；它对放大变量严格下降，所以所对应的 $(1-x_\theta)/\ell$ 夹在两处之间。任意逼近左右两界即得收敛。当 $p=2$，$s_\theta$ 是非负半轴上密度 $2e^{-z^2}/\sqrt\pi$ 的上尾分位点：右边恰占概率 $\theta$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 题解。** 由式 (7.2) 对 $s$ 求导，中心处 $\ell H_\varepsilon'(c)$ 等于分母的倒数，因为分子导数为 $e^{-0^2}=1$。该分母趋于 $\sqrt\pi$，故极限为 $1/\sqrt\pi$。若 $c=1/2$，积分区间两端关于零对称，所以在中心分子恰是分母的一半，任何 $\varepsilon>0$ 都有 $H_\varepsilon(c)=1/2$。真实解 $u_\varepsilon=u_L+(u_R-u_L)H_\varepsilon$，故
$$
u_\varepsilon'(c)=\frac{u_R-u_L}{\sqrt\pi\,\ell}+o(1/\ell)
=(u_R-u_L)\sqrt{\frac{\kappa}{2\pi\varepsilon}}+o(\varepsilon^{-1/2}).
$$

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 题解。** $\Psi(x)=\kappa(x-1/2)^2/2$，所以积分密度关于 $1/2$ 对称。用 $t\mapsto1-t$ 将分子变成从 $x$ 到 $1$ 的积分，即得 $H_\varepsilon(1-x)=1-H_\varepsilon(x)$。由式 (7.3) 两个分量均等价于 $(2\varepsilon/\kappa)e^{\Psi(1)/\varepsilon}$，所以
$$
\varepsilon H_\varepsilon'(1)
=\frac{\varepsilon e^{\Psi(1)/\varepsilon}}{I_L+I_R}\longrightarrow \kappa/4.
$$
写 $\ell=2\varepsilon/\kappa$。从 $1-\ell s$ 到 $1$ 的积分除以 $\ell e^{\Psi(1)/\varepsilon}$，以 $1-t=\ell z$ 换元后在固定 $0\le z\le s$ 上，指数趋于 $-z$，故积分趋于 $1-e^{-s}$。总分母除以同一量趋于 $2$，于是
$$
H_\varepsilon(1-\ell s)\longrightarrow 1-\tfrac12(1-e^{-s})
=\tfrac12+\tfrac12e^{-s}.
$$

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 题解。** 因 $\Psi(1)-\Psi(0)=\kappa(1-2c)/2>0$，两个等价式相除给出
$$
\frac{I_L}{I_R}\sim \frac{1-c}{c}\exp\left(-\frac{\kappa(1-2c)}{2\varepsilon}\right).
$$
所以 $I_L+I_R\sim I_R$。由原积分比求导，
$$
\varepsilon H_\varepsilon'(1)
=\frac{\varepsilon e^{\Psi(1)/\varepsilon}}{I_L+I_R}\longrightarrow \kappa(1-c).
$$
左端的同一个表达式改用 $e^{\Psi(0)/\varepsilon}$，多一个指数趋零因子，所以 $\varepsilon H_\varepsilon'(0)\to0$。命题 7.3 又给出内区极限 $0$，与左端值已经相合；整个 $0$ 到 $1$ 的主要变化集中在右端附近，而非左右各一半。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**解 8.1。** 常数外解为 $2$，层幅为 $A=-2,B=1$，所以 $u=2-2\zeta_0+\zeta_1$；它满足两端条件且内部残差为零。指数近似为 $v_*=2-2e^{-x/\varepsilon}+e^{-(1-x)/\varepsilon}$，在左端多出 $e^{-1/\varepsilon}$、右端少去 $2e^{-1/\varepsilon}$。两者内部都满足同一方程，故由 (8.2) 得 $\|u-v_*\|_\infty\le2e^{-1/\varepsilon}$；右端已经达到这个大小，所以等号成立。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**解 8.2。** 中点 $\zeta_0+\zeta_1=2\sinh(1/(2\varepsilon))/\sinh(1/\varepsilon)=1/\cosh(1/(2\varepsilon))$，最后用了双角恒等式。故中点误差为 $2\varepsilon^2[1-1/\cosh(1/(2\varepsilon))]$；对正参数，双曲余弦严格大于 $1$，括号在 $0$ 与 $1$ 之间。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**解 8.3。** 两端与 $f$ 相符，故不加层的近似就是 $f$，且 $\|u-f\|_\infty\le e\varepsilon^2$。改取 $f_2=(1+\varepsilon^2)e^x$ 时，左端比 $1$ 多 $\varepsilon^2$，右端比 $e$ 多 $e\varepsilon^2$，所以
$$
v_2=(1+\varepsilon^2)e^x-\varepsilon^2\zeta_0-e\varepsilon^2\zeta_1 .
$$
两端精确，残差 $f-\mathcal L_\varepsilon v_2=\varepsilon^4 e^x$，从而误差至多 $e\varepsilon^4$。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**解 8.4。** $\sqrt{\kappa/r}=\sqrt{10^{-4}}=0.01$，以物理长度的单位计。$\varepsilon=0.01/2=0.005$。左层指数写作 $e^{-X/0.01}$，它等于 $e^{-3}$ 需要 $X/0.01=3$，即 $X=0.03$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**解 8.5。** 精确解 $u=\zeta_0$。函数 $w=e^{-x/\varepsilon}-\zeta_0$ 满足齐次方程，边界值为 $0$ 与 $e^{-1/\varepsilon}$；若它有负的内部最小值，则 $w-\varepsilon^2w''<0$，矛盾。所以 $0\le\zeta_0\le e^{-x/\varepsilon}$。在 $[\eta,1]$ 上它至多 $e^{-\eta/\varepsilon}\to0$；全区间的左端值恒为 $1$，故不能全区间一致趋零。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解 9.1。** $\delta=0.002\log32\approx0.00693147<1/4$。两端各八格，格宽 $\delta/8\approx0.00086643$；中间十六格，格宽 $(1-2\delta)/16\approx0.06163357$。在转接点，指数值为 $e^{-\delta/\varepsilon}=e^{-2\log32}=1/1024$。细版网格分配的不是固定物理长度，而是能从振幅降到指定阈值的区间。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解 9.2。** $2\varepsilon\log32=(1/5)\log32>1/4$，故 $\delta=1/4$。左、右各八格占四分之一区间，中间十六格占半区间，故每格都宽 $1/32$。$E''=100e^{-10x}$，最大值是 $100$，所以命题 9.1 中的一般插值误差估计在每格给 $100/(8\cdot32^2)=25/2048$，亦为全区间上界。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解 9.3。** 中点的连线值是两端的平均 $(1+e^{-h/\varepsilon})/2$，真值为 $e^{-h/(2\varepsilon)}$。令 $t=e^{-h/(2\varepsilon)}$，二者的差为 $(1-2t+t^2)/2$。当 $h=4\varepsilon$，它为 $(1-e^{-2})^2/2>0$。保持比例不变，这个无量纲量不随长度单位缩小，因此它本身给全区间最大误差一个固定正下界。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解 9.4。** 左侧细格宽 $4\sigma\varepsilon\log N/N$，故左指数在细区的插值误差至多 $(4\sigma\log N/N)^2/8=2\sigma^2(\log N)^2/N^2$，右指数对称。各自越过转接点后，指数和它的插值在 $[0,N^{-\sigma}]$，故尾部误差至多 $N^{-\sigma}$。固定 $\sigma\ge2$ 时这项至多 $N^{-2}$；固定 $\sigma<2$ 时 $N^{-\sigma}$ 不被 $N^{-2}(\log N)^2$ 一致控制，所以这两条界不再能导出同样的收敛阶。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解 9.5。** 此时 $v_*=e^{-x/\varepsilon}$，并由前章估计得 $\|u-v_*\|_\infty\le e^{-1/\varepsilon}$。把 $f=0,A=1,B=0$ 代入 (9.3)，再用 (9.4)，于是
$$
\|u-I_Nu\|_\infty\le 2e^{-1/\varepsilon}+8(\log N)^2/N^2.
$$
这个计算的 $I_Nu$ 使用真解节点值。换成用差分算得的节点值，至少还要估计数值节点与真节点的差；网格布点本身没有给出这项估计。

</div>


## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** $\epsilon=\beta A^2/k=1/50$，而 $\sqrt{m/k}=1/2$，所以物理周期的一阶截断值为 $\pi(1-3/400)=397\pi/400$。振幅变为 $2A$ 时，$\epsilon$ 变为原来的四倍（$2/25$）；首项相对周期改变量 $-3\epsilon/8$ 也变为原来的四倍，从 $-3/400$ 变为 $-3/100$。二阶及更高项未必遵循这个四倍关系。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 当 $\epsilon>-1$ 时，对任何 $\theta\in[0,\pi/2]$，括号严格正且随 $\epsilon$ 严格增大，故其负半次幂严格减小；积分也严格减小。当 $\epsilon\downarrow-1$，非负被积函数逐点增加至 $\sqrt2/\cos\theta$（端点允许为无穷），它在 $\pi/2$ 附近的反常积分发散。由单调收敛，周期趋于无穷。恰取 $\epsilon=-1$ 时，$q=1$ 使 $q+ \epsilon q^3=0$，与给定零速度初值组成一个平衡解；由唯一性，解恒为一，并不离开这个端点往返。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** 将 $h=\tfrac12(1+\sin^2\theta)$ 写成积分里的系数，有
$$
(1+\epsilon h)^{-1/2}=1-\tfrac12\epsilon h+\tfrac38\epsilon^2h^2+O(\epsilon^3)
$$
且余项一致。$\sin^4\theta=(3-4\cos2\theta+\cos4\theta)/8$，所以四分之一周期上的平均 $\sin^2\theta$ 为 $1/2$，平均 $\sin^4\theta$ 为 $3/8$。因此平均 $h$ 为 $3/4$，平均 $h^2$ 为 $19/32$。代入给
$$
\frac{T_\epsilon}{2\pi}=1-\tfrac38\epsilon+\tfrac{57}{256}\epsilon^2+O(\epsilon^3).
$$
取倒数，二阶项为 $(3/8)^2-57/256=-21/256$，故 $\Omega_\epsilon=1+\frac38\epsilon-\frac{21}{256}\epsilon^2+O(\epsilon^3)$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 比较 $\epsilon$ 一阶系数，得 $w_{\rm old}''+w_{\rm old}=-\cos^3s$，修正初值均为零。将右边拆成 $-\tfrac34\cos s-\tfrac14\cos3s$。因为 $(s\sin s)''+s\sin s=2\cos s$，且 $\cos3s$ 在 $d^2/ds^2+1$ 下变成 $-8\cos3s$，所以
$$
w_{\rm old}(s)=-\tfrac38 s\sin s+\tfrac1{32}(\cos3s-\cos s).
$$
补入 $-\cos s/32$ 使位移修正初值为零，各导数在零点也都为零。第一项的系数随 $s$ 长大：例如在 $s=\pi/2+2j\pi$ 时绝对值正比于 $s$。这是固定旧相位的一阶修正不再一致有界，不能当成真正的振幅增长。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 把误差插入中间量 $Q_{\rm app}(\Omega_\epsilon s)$。与精确解比较的第一段差由定理 10.2 一致不超过 $C_1\epsilon^2$。第二段差由中值定理和 $\|Q_{\rm app}'\|_\infty$ 的统一上界控制，不超过 $C_2|\Omega_\epsilon-1-3\epsilon/8|\,|s|\le C_3\epsilon^2|s|$。相加便得要求的估计。在 $|s|\le L/|\epsilon|$ 内，第二项至多为 $C_3L|\epsilon|$，故总误差为 $O(|\epsilon|)$，常数可依赖固定的 $L$。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** 平均向量场是 $1$，故 $z_\epsilon(t)=x_0+\epsilon t$。原式可直接积分，$x_\epsilon(t)=x_0+\epsilon t+\epsilon(1-\cos t)$。差的最大值是 $2\epsilon$，第一次在 $t=\pi$ 取得。给定任意固定 $L>0$，当 $\epsilon$ 足够小，$L/\epsilon$ 大于 $\pi$，所以慢时间窗口上的最大距离也恰为 $2\epsilon$，不是更高阶。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 冻结 $x$ 后，$\sin t$ 的周期均值为零，所以 $z_\epsilon(t)=x_0$。设 $w(t)=\sinh x_\epsilon(t)$，则
$$
w'(t)=\cosh(x_\epsilon)\epsilon\sin t\,\tanh(x_\epsilon)
=\epsilon\sin t\,w(t),
$$
因此 $w(t)=\sinh x_0\,e^{\epsilon(1-\cos t)}$，包括 $x_0=0$。对任意实常数 $a$，$v\mapsto \operatorname{arsinh}(ae^v)$ 的导数为 $ae^v/\sqrt{1+a^2e^{2v}}$，绝对值不超过一。从 $v=0$ 到 $v=\epsilon(1-\cos t)$ 应用中值定理，即得位移不超过 $2\epsilon$，这里没有任何终止时刻约束。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 对充分小的 $\epsilon$，$\omega=\sqrt{1-\epsilon^2\gamma^2}>0$。由特征根 $-\epsilon\gamma\pm i\omega$ 与初值，精确解为
$$
q(t)=e^{-\epsilon\gamma t}\left(\cos(\omega t)+\frac{\epsilon\gamma}{\omega}\sin(\omega t)\right).
$$
第一项与 $e^{-\epsilon\gamma t}\cos t$ 的差至多 $|1-\omega|t$。由于 $1-\omega=\epsilon^2\gamma^2/(1+\omega)\le\epsilon^2\gamma^2$，在窗口内这项至多 $L\gamma^2\epsilon$。第二项至多 $\epsilon\gamma/\omega=O(\epsilon)$，因为 $\omega$ 远离零。这就从另一种计算验证了误差量级。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 状态方程的扰动矩阵为 $-\cos2t\,e_2e_1^{\mathsf T}$，其中 $e_1,e_2$ 是标准坐标向量。乘上 $R(-t)$ 和 $R(t)$，用 $s=\sin t,c=\cos t$，旋转坐标得到
$$
u'=\epsilon\cos2t
\begin{pmatrix}sc&s^2\\-c^2&-sc\end{pmatrix}u.
$$
乘 $\cos2t$ 的两条对角项平均为零；另两项分别由 $s^2=(1-\cos2t)/2$ 和 $c^2=(1+\cos2t)/2$ 给平均 $-1/4$。故平均矩阵是 $\begin{pmatrix}0&-1/4\\-1/4&0\end{pmatrix}$，沿初向量 $(1,-1)^{\mathsf T}$ 的特征值为 $1/4$。旋转坐标中乘在 $\epsilon$ 后的系数矩阵范数不超过一（旋转前扰动矩阵的范数就是 $|\cos2t|$），平均矩阵范数为 $1/4$，所以在 $0\le t\le L/\epsilon$ 内两条轨道均落在半径 $e^L\sqrt2$ 的球内。用局部版定理 11.1，得到
$$
u(t)=e^{\epsilon t/4}(1,-1)^{\mathsf T}+O(\epsilon)
$$
在该窗口一致。原状态是 $R(t)u(t)$；此式对固定 $L$ 有效，而估计常数并不受控于 $L\to\infty$，故还不是对任意长时间的指数增长证明。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 周期是 $2\pi/\epsilon$，平均为零，平均解恒等于零；但原解是 $x(t)=\sin(\epsilon t)$，在 $t=\pi/(2\epsilon)$ 正好为一。在证明中，零均值项的原函数 $H(t)=\epsilon^{-1}\sin(\epsilon t)$ 的上确界已是 $\epsilon^{-1}$，不再有与 $\epsilon$ 无关的界。乘上 $\epsilon$ 只得到常数量级；周期固定的要求正是用来避免这件事。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** 置 $p_0(t)=\int_0^t p(s)ds$。则 $P=p_0 a$、$g=p\,p_0(D_ya)a$。但 $p\,p_0=\tfrac12(p_0^2)'$，在一周平均为零。更强地，令 $\Phi_s$ 为自主方程 $\dot y=a(y)$ 的全时流（$a$ 有界 Lipschitz，正负时间均有解）。原方程解为 $x_\epsilon(t)=\Phi_{\epsilon p_0(t)}(x_\epsilon(0))$，由链式法则直接验证；$p_0(kT)=0$，故每个整周期回到原处。这一精确结论用到了只有一个空间方向场。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** $x_\epsilon(t)=x_0+\epsilon\sin t$。对正弦展开得
$$
\dot y_\epsilon(t)=\epsilon\sin x_0\sin t+
\epsilon^2\cos x_0\sin^2 t+O(\epsilon^3),
$$
余项对 $t$ 一致。积分后，
$$
y_\epsilon(t)=y_0+\epsilon\sin x_0(1-\cos t)
+\epsilon^2\cos x_0\left(\frac t2-\frac{\sin 2t}{4}\right)
+O(\epsilon^3 t).
$$
一次快项至多 $O(\epsilon)$，二次有界快项至多 $O(\epsilon^2)$，而余项在指定区间也是 $O_L(\epsilon)$，故留下 $y_0+\epsilon^2t\cos x_0/2$ 作为平均位置。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 两个漂移的差为
$$
\overline{D_yf\,c}
=\left(D_y\frac1T\int_0^T f(t,y)dt\right)c(y)=0
$$
（在有限区间内可逐状态求导）。不过 $\widetilde P(0,y)=c(y)$，故原初值与新初值通常不等；它们满足 $x_\epsilon(0)=y_\epsilon(0)+\epsilon c(y_\epsilon(0))$。若 $c,D_yc$ 有界且 $\epsilon$ 足够小，仍可逆，初值差为 $O(\epsilon)$，但不能再写完全相同。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 解为 $x(t)=x(0)+\epsilon t+\epsilon\sin t$。在 $t=L\epsilon^{-2}$，位移为 $L/\epsilon+O(\epsilon)$，其首阶来自非零均值 $1$。一个有界的、速率为 $\epsilon^2$ 的漂移在这段时间只能给 $O(1)$ 位移，漏掉的是 $1/\epsilon$ 的量级。本章的零均值假设不是可以随意删掉的技术条件。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 对 $f(-t,y)$，取零时刻为零的原函数为 $-P(-t,y)$；于是二次项是 $-g(-t,y)$，周期平均为 $-\overline g(y)$。对 $-f(t,y)$，原函数是 $-P(t,y)$，而 $D_y f$ 也改符号，乘积两负相消，所以仍为 $\overline g(y)$。第一种更换改变快周期的顺序，第二种并未改变不同作用发生的次序。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 此时 $\overline B$ 的两个非对角元都是 $-a/4$，增长特征值为 $a/4$，可取特征向量 $(1,-1)^\mathsf T$。用这份初值，命题 13.1 加上 $R(t)$ 给
$$
q(t)=e^{\epsilon a t/4}(\cos t-\sin t)+O_L(\epsilon)
\quad(0\le t\le L/\epsilon).
$$
这只保证固定慢时间上的近似，而且真增长方向可以与该向量相差 $O(\epsilon)$。要推出对每个充分小的固定 $\epsilon$ 真有随周期次数指数增长的模态，需要定理 13.2 从一个周期矩阵的模大于 $1$ 的乘子来证。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 写 $s=\theta/2$。系数调制是原调制的 $t\mapsto t+s$，而旋转共轭中的矩阵满足 $R(-t)=R(s)R(-(t+s))$、$R(t)=R(t+s)R(-s)$。故新矩阵为 $B_\theta(t)=R(s)B(t+s)R(-s)$。对任一完整周期积分给 $\overline B_\theta=R(s)\overline B R(-s)$，特征值不变。变化的是增长或衰减的相位方向：平均特征向量被 $R(s)$ 旋转了。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 原方程是常系数简谐振子，准确频率 $\sqrt{1+\epsilon d}=1+\epsilon d/2+O(\epsilon^2)$。平均矩阵为 $(d/2)\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$，所以旋转坐标的慢运动是 $R(\epsilon d t/2)$；乘回 $R(t)$，首阶角速度正是 $1+\epsilon d/2$。若 $d\ne0$ 则 $|a|<2|d|$，属有界区。$d=0$ 恰是无扰振子，虽也有界，但不需要借助严格判别。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 置 $q(t)=e^{-\epsilon\gamma t}v(t)$，直接微分消去一阶导，得到
$$
\ddot v+[1+\epsilon(d-\epsilon\gamma^2+a\cos2t)]v=0.
$$
新偏置 $d-\epsilon\gamma^2$ 在足够小 $\epsilon$ 时仍留在原严格共振区域。定理 13.2 的矩阵展开和分离的特征根估计在该参数的小闭邻域上一致，故 $v$ 的最大指数率为 $\epsilon\sqrt{a^2-4d^2}/4+O(\epsilon^2)$。回乘衰减因子后，$q$ 的最大率为
$$
\epsilon\left(\frac{\sqrt{a^2-4d^2}}4-\gamma\right)+O(\epsilon^2).
$$
括号严格正则有增长模态，严格负则两个模态都衰减；恰为零时必须考察更高阶。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 此时 $\overline B=\left(\begin{smallmatrix}0&0\\-d&0\end{smallmatrix}\right)$，平方为零，平均解为 $Y_1(t)=Y_1(0)$、$Y_2(t)=Y_2(0)-\epsilon d t Y_1(0)$。在固定慢时间区间内这解释了线性变化；但 $\overline B$ 的两个根都为零，$N_\epsilon$ 的小扰动可把重根向实轴或非实方向分开。仅凭到 $O(\epsilon)$ 的 $N_\epsilon$ 近似不能区分，且命题 13.1 的近似也没有覆盖任意大的慢时间。因此不能把此线性变化直接当成精确周期谱的长期判据。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**14.1。** $d^2+4\gamma^2=25$，所以 $A_*=6/5$、$B_*=8/5$，振幅为 $2$。$\cos\phi_*=3/5$、$\sin\phi_*=4/5$，相位在第一象限。平均输入功率为 $\epsilon F B_*/2=8\epsilon$，也等于 $\epsilon\gamma r_*^2$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**14.2。** $(\epsilon F/2)t\sin t$ 满足方程和零初值，故是精确解。平均方程从原点给 $\overline A=0,\ \overline B=F\tau/2$，所以旋回的位移为同一函数。但其第二个坐标是 $\overline B\cos t=(\epsilon F/2)t\cos t$，而精确位移求导还有 $(\epsilon F/2)\sin t$；这项正是所述 $O(\epsilon)$ 差别。“旋回包络给出的第二坐标”不等于对近似位移额外作一次包括慢变项的导数。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**14.3。** 原稳态为 $r_*\cos(t-\phi_*)$。方程仅通过外力显式依赖时间，故用 $t-\theta$ 替换 $t$ 即把驱动相位改成题设，新的稳态是 $r_*\cos(t-\theta-\phi_*)$。幅值仍为 $r_*$，相对新外力仍滞后 $\phi_*$，与参考时钟选择无关。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**14.4。** 吸收功率是 $\epsilon\gamma F^2/(d^2+4\gamma^2)$，峰值在 $d=0$，一半意味着分母为峰值分母的两倍，所以 $|d|=2\gamma$。振幅为 $F/\sqrt{d^2+4\gamma^2}$，一半振幅意味着分母的平方为峰值处的四倍，故 $|d|=2\sqrt3\,\gamma$，两种半宽不同。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**14.5。** 精确频率 $\omega_\epsilon=\sqrt{1+\epsilon d}$，平均频率 $\omega_a=1+\epsilon d/2$。由 Taylor 展开（或平方差）可知 $\omega_a-\omega_\epsilon=\epsilon^2d^2/8+O(\epsilon^3)>0$。取 $t_\epsilon=\pi/(\omega_a-\omega_\epsilon)$，两相位相差正好 $\pi$。近似状态是 $(\cos(\omega_at_\epsilon),-\sin(\omega_at_\epsilon))$；精确状态是 $(\cos(\omega_\epsilon t_\epsilon),-\omega_\epsilon\sin(\omega_\epsilon t_\epsilon))$，与和它相同相位的单位向量之差小于 $|\omega_\epsilon-1|$。所以二者距离至少为 $2-|\omega_\epsilon-1|$，趋于 $2$。这里没有正阻尼，且时刻为 $\epsilon^{-2}$ 阶，既不符合命题 14.3 的条件，也超出固定慢时间窗口。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**15.1。** 乘 $\cos t$ 后，奇数个正弦一类的积在整个周期上积分为零；剩下的项是 $A^3\cos^4 t+3AB^2\cos^2t\sin^2t$。其均值为 $3A^3/8+3AB^2/8=3A(A^2+B^2)/8$。乘 $\sin t$ 后对称地得到 $3B(A^2+B^2)/8$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**15.2。** $u=d+cs$ 取反，但 $H(s)=s(u^2+4\gamma^2)$ 不变，所以三支响应与折叠发生的平均振幅相同。相位的 $A$ 取反、$B$ 不变。迹 $-2\gamma$ 不变、行列式 $H'(s)/4$ 也不变，故平均稳定分类相同。原系统主周期响应吻合这些主阶振幅，但每一支还有随参数而异的高阶修正；平均式没有给出两个精确周期解之间的共轭或幅值相同的恒等式，不能作这个断言。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**15.3。** 当 $d=0$，$H'(s)=3c^2 s^2+4\gamma^2>0$，而 $H(0)=0$、$H(s)\to\infty$，所以对每个 $F>0$ 正根唯一并由定理 15.2 线性渐近稳定。若代入纯基频 $r\cos(t-\phi)$，所有线性项和驱动都在基频，立方却贡献 $\epsilon\alpha r^3\cos(3t-3\phi)/4$。只要 $\epsilon>0,\alpha\ne0,r>0$，这个三倍频项无法被任何其它项抵消，所以纯基频不可能是精确解。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**15.4。** $H'(s)=3s^2-16s+17$，临界点为 $s_1=(8-\sqrt{13})/3$ 与 $s_2=(8+\sqrt{13})/3$，都严格正。$H''(s)=6s-16$ 在前者为负、后者为正。$r=\sqrt s$ 与正平方根 $F=\sqrt H$ 保持各自的序，因此前者对应局部最大、后者对应局部最小。真实周期支的折叠外力为 $\sqrt{s_j[(s_j-4)^2+1]}+O(\epsilon)$，$j=1,2$，两处均由定理 15.4 保证。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**15.5。** $H(s)=s[(s-3)^2+3]=(s-2)^3+8$，在正轴上严格递增，仅导数在 $s=2$ 消失。因此每个 $F>0$ 仍只有一个正根，不存在三支区间。当 $F^2=8$ 时，$H'(2)=H''(2)=0$，$H'''(2)=6$；这不是局部极大或极小，且平均平衡的 Jacobian 此时奇异。非退化折叠证明使用了非零的二阶导，不能直接处理此三次退化点；须把失谐等参数一同纳入更高阶展开。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 低频平方的三项为 $w_1^2e^{-2i\theta}$、$2|w_1|^2$、$\bar w_1^2e^{2i\theta}$。高频两项为 $w_2e^{-2i\theta},\bar w_2e^{2i\theta}$，只有头尾分别配对使指数为零，剩下的常项为 $\kappa(w_1^2\bar w_2+\bar w_1^2w_2)/4$。高频基频改成 $3$ 后，其指数变为 $\pm3$，与低频平方的 $0,\pm2$ 相加不能等于零，故一次平均不保留该耦合。这不排除更高阶扰动另有贡献。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** $w_1^2\bar w_2=i$，所以其虚部为一。由作用量公式得 $I_1'=-4g=-1$、$I_2'=2g=1/2$，故 $J_0'=I_1'+2I_2'=0$。它们的作用量绝对变化率并非相同；高频的能量权重是低频的两倍，低频能量减一与高频能量加一才相互抵消。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 若 $w_1(0)=0$，则 $w_1$ 恒为零、$w_2(T)=w_2(0)e^{-i\sigma T}$ 是原初值的解，因唯一性就是所求，所以没有向低频的传递。若 $w_2(0)=0,w_1(0)\ne0$，则 $w_2'(0)=-igw_1(0)^2\ne0$，有
$$
w_2(T)=-igw_1(0)^2T+O(T^2),\qquad
I_2(T)=g^2|w_1(0)|^4T^2+O(T^3).
$$
后一种初始重复驱动由低频平方直接供给。两种纯模态初值在平均方程中不具有交换对称性。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** $|w_2|^2$ 在变换下不变，而 $w_1^2\bar w_2$ 多出 $e^{2i\alpha}e^{-2i\alpha}=1$，其共轭也不变，所以 $\mathcal H$ 不变。对自治的 $\mathcal H$，沿解有
$$
\mathcal H'=\sum_j\bigl(\mathcal H_{w_j}(-i\mathcal H_{\bar w_j})
+\mathcal H_{\bar w_j}(i\mathcal H_{w_j})\bigr)=0.
$$
第二项使用 $\mathcal H$ 实值且 $\bar w_j'$ 是 $w_j'$ 的共轭。故除了这一相位对称导致的模态守恒账，还可直接得到平均 Hamiltonian 的常值。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 对差方程使用积分因子，有
$$
y(T)-Y(T)=e^{-T}\int_0^T e^s\cos(s/\epsilon)\,ds
=\operatorname{Re}\frac{e^{iT/\epsilon}-e^{-T}}{1+i/\epsilon}.
$$
分子模至多 $2$、分母模至少 $1/\epsilon$，所以差不超过 $2\epsilon$，这里对任意 $T\ge0$ 成立。它依赖该例中阻尼带来衰减的积分核；定理 16.2 的证明只在固定慢时间用 Lipschitz 与 Grönwall，常数会随时间增加，不提供任意长时间的统一控制。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 高能量比为 $2J/M=\tanh^2(\Omega T)$。等于 $1/2$ 时应取 $\tanh(\Omega T)=1/\sqrt2$（$T>0$），故
$$
T=\frac{\operatorname{artanh}(1/\sqrt2)}{g\sqrt{2M}} .
$$
此时 $I_2=J=M/4$、$I_1=M-2J=M/2$。两作用量不相等，但主阶能量 $I_1$ 与 $2I_2$ 都等于 $M/2$，恰均分。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 代 (17.4) 得 $u_*=(\sqrt{17}-1)/4$，所以
$$
J_{\max}=\frac{9-\sqrt{17}}8,\qquad
\frac{2J_{\max}}M=\frac{9-\sqrt{17}}8 .
$$
它严格小于一，且在有限的慢时间就可到达。若失谐为零，同一初值下 $J$ 向 $M/2=1$ 渐近，不在有限时间达到这个上端，能量比例的极限才是一。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 将第二式的分母提取 $|\sigma|$：
$$
u_*=\frac{4|g|M}{|\sigma|\,[\sqrt{1+32g^2M/\sigma^2}+1]}.
$$
方括号趋于二，故 $u_*\sim2|g|M/|\sigma|$，平方得要求。这是对 (16.3) 的参数 $\sigma$ 作大值极限；连接到原快系统时，定理 16.2 只为每个固定的 $\sigma$ 提供充分小 $\epsilon$ 的保证，不能不加论证把同样误差常数视作对所有 $\sigma$ 一致。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** $w_1$ 恒为零，$w_2(T)=w_2(0)e^{-i\sigma T}$，因此 $J=M/2$、$E=\sigma M/2$。把这个能量代入 (17.1) 得
$$
P(J)=(M-2J)^2\left(4g^2J-\frac{\sigma^2}{4}\right).
$$
当 $2g^2M>\sigma^2/4$ 时，最后的括号在 $J=M/2$ 严格正，故左邻域允许，且是非退化双根。等号或反号时，光靠这一能量层在左侧没有 $P>0$ 的近邻（等号时括号在 $J<M/2$ 为负）。在允许情形，$\sqrt{P(J)}$ 与 $M/2-J$ 同阶，所以其它分支若从左趋向，所需时间随剩余间距倒数的对数发散；纯高频解自身没有开始这条过渡。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 沿轨道 $P(J)\ge0$，所以 $E^2\le4g^2(M-2J)^2J$。由 $M-2J\le M$，
$$
J\ge\frac{E^2}{4g^2M^2}>0 .
$$
再用 $J\le M/2$ 得
$$
M-2J\ge \frac{|E|}{2|g|\sqrt{M/2}}>0.
$$
二者分别排除纯低频和纯高频端点。它们本质上说明非零的 Hamiltonian 交叉项需要两支同时有振幅；不是慢轨道在某个端点会停留多久的问题。

</div>

## 第十八章　慢扫鞍结的尺度与 Airy 延迟

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

代入 $t=\ell s,x=m y$，三项系数分别是 $\epsilon m/\ell,a\ell,bm^2$。令它们相等，先有 $m=\epsilon/(b\ell)$，再有 $\ell^3=\epsilon^2/(ab)$。因此
$$
\ell=\left(\frac{\epsilon^2}{ab}\right)^{1/3},\qquad
m=\left(\frac{a\epsilon}{b^2}\right)^{1/3}.
$$
约去公共系数后仍是 $y'=s+y^2$，而冻结的负根仍映成 $y=-\sqrt{-s}$。故进入解的归一化极点还是 $s=\alpha$，慢参数极点为 $\alpha(\epsilon^2/(ab))^{1/3}$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

取 $u(s_0)=1,\ u'(s_0)=-h$，线性问题为 $u''+s u=0$。在 $s_1$ 之前 $u$ 无零点，$y=-u'/u$ 满足原初值问题。$u(s_1)=0$ 而 $u'(s_1)\ne0$，否则唯一性会给 $u\equiv0$，和 $u(s_0)=1$ 矛盾。由 Taylor 公式，
$$
-\frac{u'(s)}{u(s)}\sim-\frac{1}{s-s_1}=\frac{1}{s_1-s}\qquad(s\uparrow s_1).
$$
因此从左边趋于正无穷，而不是负无穷，不可能作为有限值解跨过 $s_1$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

令 $z=-t/\epsilon^{2/3}>0$。由（18.4）乘回状态尺度 $\epsilon^{1/3}$，
$$
x_*(t)=-\sqrt{-t}-\frac{\epsilon}{4|t|}
       +O\!\left(\epsilon^2 |t|^{-5/2}\right),
\qquad |t|/\epsilon^{2/3}\to\infty .
$$
故首个差项为 $-\epsilon/(4|t|)$，表示轨迹落在冻结负根的更低一侧。它相对根的大小为 $\epsilon/(4|t|^{3/2})$，在 $|t|$ 进入 $\epsilon^{2/3}$ 量级时不再是渐近小量。这个比较只定位失效尺度，没有在该区间里继续使用远处展开。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

慢参数的极点相对折叠延迟为 $\alpha\epsilon^{2/3}=\alpha\cdot10^{-2}\approx0.02338107$。快钟使用 $\tau=t/\epsilon$，相应延迟为 $\alpha\epsilon^{-1/3}=10\alpha\approx23.38107$。扫参速率 $\epsilon$ 减小，所需额外经过的参数距离变小，而对应的快时钟等待变长。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

设 $z=-s>0$，以 $\mathcal R(y)=y'-(s+y^2)$ 为残差。对冻结曲线 $-\sqrt z$，右端恰是零，但导数为 $1/(2\sqrt z)$，故残差非零。若 $y=-\sqrt z-c/z$，那么
$$
y'=\tfrac12 z^{-1/2}-c z^{-2},\qquad
s+y^2=2c z^{-1/2}+c^2z^{-2}.
$$
所以残差是 $(1/2-2c)z^{-1/2}-(c+c^2)z^{-2}$。消掉首项要求 $c=1/4$，和（18.4）中的第一个 Airy 比值修正相同。这只解释了远离折叠的第一修正，不能推出正时刻的极点常数。

</div>

## 第十九章　有限初值如何选中 Airy 支，有限阈值何时跨过

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

将（19.2）除以增长解和衰减解的相应值，得
$$
c=\frac{\operatorname{Ai}(T)}{\operatorname{Bi}(T)}
\frac{\operatorname{Ai}'(T)/\operatorname{Ai}(T)+\sqrt T}
     {-\sqrt T-\operatorname{Bi}'(T)/\operatorname{Bi}(T)} .
$$
第二因子的分子为 $-1/(4T)+O(T^{-5/2})$，分母渐近为 $-2\sqrt T$，所以它渐近于 $1/(8T^{3/2})$，是正的。第一因子渐近于 $\frac12e^{-(4/3)T^{3/2}}$。乘得
$$
c\sim\frac1{16T^{3/2}}\,e^{-(4/3)T^{3/2}}>0.
$$
冻结吸引根并不是精确进入轨迹，但在远处用它作为初值只混进很小的增长支。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

先取一个足够小的固定正数 $c$，在 $s=-T$ 指定
$$
y_{\mathrm{in}}=
\frac{\operatorname{Ai}'(T)+c\operatorname{Bi}'(T)}
     {\operatorname{Ai}(T)+c\operatorname{Bi}(T)} .
$$
分母正。由于固定 $T>0$ 的 $\operatorname{Ai}'(T)<0$，还可令 $c$ 足够小使分子仍负。以 $x(t_{\mathrm{in}})=\epsilon^{1/3}y_{\mathrm{in}}$ 作为每个 $\epsilon$ 的初值，线性表示和初值唯一性给出同一个归一化混合系数 $c$。这里 $T$ 没有随 $\epsilon$ 增长，不能得到 $c=O(e^{-\text{常数}/\epsilon})$。对足够小的非零 $c$，零点也会偏离 $\alpha$；原单位下变动仍乘整体的 $\epsilon^{2/3}$ 尺度。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

$\epsilon^{2/3}=10^{-4}$，故极点主项为 $\alpha\cdot10^{-4}\approx2.338107\cdot10^{-4}$。阈值修正为 $\epsilon/h=2\cdot10^{-6}$，所以
$$
t_h\approx 2.338107\cdot10^{-4}-2\cdot10^{-6}
=2.318107\cdot10^{-4}.
$$
这里是慢参数值；这是取两项的近似，不声称忽略的项恰好为零。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

将 $\operatorname{Ai}(-s_*(c))+c\operatorname{Bi}(-s_*(c))=0$ 对 $c$ 求导，在 $c=0,s_*=\alpha$ 处给
$$
s_*'(0)=\frac{\operatorname{Bi}(-\alpha)}{\operatorname{Ai}'(-\alpha)} .
$$
用 Wronskian 并代入 $\operatorname{Ai}(-\alpha)=0$，得 $-\operatorname{Ai}'(-\alpha)\operatorname{Bi}(-\alpha)=1/\pi$。故
$$
s_*'(0)=-\frac1{\pi\,\operatorname{Ai}'(-\alpha)^2}<0.
$$
增加一点正的增长支系数会把极点向较早的 $s$ 移动。符号来自零点处的 Wronskian，不依赖图像目测。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

用第十八章给出的 $\ell=(\epsilon^2/(ab))^{1/3}$、$m=(a\epsilon/b^2)^{1/3}$，吸引进入解的极点在 $t_*=\ell\alpha$，归一化阈值为 $H=h/m$。由本章极点附近的估计，达到阈值的归一化位置比 $\alpha$ 早 $H^{-1}+O(H^{-3})$，恢复慢参数得
$$
t_h=\alpha\left(\frac{\epsilon^2}{ab}\right)^{1/3}
-\frac{\epsilon}{b h}+O(\ell m^3/h^3).
$$
用的是 $\ell m=\epsilon/b$。因此慢扫率与二次曲率 $b$ 和阈值 $h$ 决定首个提前量；线性扫参系数 $a$ 进入极点主项，但在首个阈值修正中抵消。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1 解。** $8=2^3$，对应指数为三。由命题20.2，全部正连续解为
$$
 F(x)=x^3P(\log_2 x),
$$
其中 $P$ 是任意正连续一周期函数。比如取 $P(t)=2+\cos(2\pi t)$，始终严格为正，而且 $P(t+1)=P(t)$。于是 $F(2x)=8F(x)$，但周期因子并非常数，因此不是纯幂律。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2 解。** 两倍率的指数均为二。若 $\log3/\log2$ 为有理数 $m/n$（$m,n$ 为正整数），则 $n\log3=m\log2$，进而 $3^n=2^m$。左式只含素因子3、右式只含素因子2，与整数唯一分解矛盾，所以两对数之比是无理数。由定理20.4，正连续函数只能为 $F(x)=F(1)x^2$。这里第二种尺度与第一种不可公度，排除了非恒定的对数周期因子。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3 解。** $16=4^2$，可选
$$
 F(x)=x^2[2+\cos(2\pi\log_4 x)].
$$
因为把 $x$ 乘四时周期因子的自变量加一，所以严格有 $F(4x)=16F(x)$。而乘二时自变量只加 $1/2$，余弦翻转符号。具体地 $F(1)=3$，$F(2)=4[2+\cos(\pi)]=4$，并不等于 $4F(1)=12$。所以只知道倍率四上的幂律，不能推出倍率二上的幂律。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4 解。** 将 $\lambda=q^{1/2}$ 代入响应比。第一列 $x=q^n$ 的周期因子为 $1+\delta$，缩放后为 $1-\delta$，故
$$
 \alpha_{\rm eff}(q^n;\lambda)=
 \alpha+\frac{2}{\log q}\log\frac{1-\delta}{1+\delta}<\alpha .
$$
第二列 $x=q^{n+1/2}$ 正好交换两个因子，故
$$
 \alpha_{\rm eff}(q^{n+1/2};\lambda)=
 \alpha+\frac{2}{\log q}\log\frac{1+\delta}{1-\delta}>\alpha .
$$
两种有效指数在各自无限尺度序列上保持不同常数，且偏离量相反。这不是大尺度后自动消失的有限尺度误差，而是由离散尺度周期性产生。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5 解。** 在 (20.1) 下，定理20.1 给 $F(x)=2x^\alpha$。因此 $F(e)=2e^\alpha=6$，解得 $\alpha=\log3$。于是 $m(\lambda)=\lambda^{\log3}$、$F(x)=2x^{\log3}$。没有尺度协变条件时，满足两个给定函数值的正连续函数有无穷多个。例如
$$
 F(x)=2x^{\log3}\exp[(\log x)(\log x-1)]
$$
在 $x=1,e$ 的额外指数均为零，仍具有给定数值，但指数修正并非线性于 $\log x$，因此不是同一个幂律函数。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1 解。** 对固定 $\lambda>0$，
$$
 \frac{F(\lambda x)}{F(x)}
 =\lambda^\alpha\left(1+\frac{\log\lambda}{\log x}\right)^\beta\longrightarrow\lambda^\alpha.
$$
因此正则变动指数为 $\alpha$。直接求导可得 $xF'(x)/F(x)=\alpha+\beta/\log x\to\alpha$，与命题21.1一致。若 $\alpha\ne0$，对充分大的 $x$ 导数的符号等于 $\alpha$ 的符号，故最终单调；若 $\alpha=0$，符号由 $\beta$ 决定，$\beta=0$ 时为常数，因此这些情形均满足最终单调性。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2 解。** 该函数为 $x^{1/2}(\log x)^{-1}$，由21.1 知指数 $\alpha=1/2>-1$ 且最终递增，因此 (21.4) 适用。得到
$$
 \int_e^x \frac{\sqrt y}{\log y}dy
 \sim\frac{x\sqrt x}{(3/2)\log x}
 =\frac23\frac{x^{3/2}}{\log x}.
$$
这不是精确的纯幂 $Cx^{3/2}$，还保留慢变因子 $1/\log x$；积分本身以指数 $3/2$ 正则变动并趋于无穷。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3 解。** 指数为 $-2<-1$，且 $F$ 最终递减，故尾积分由 (21.5) 给出
$$
 \int_x^\infty\frac{\log y}{y^2}dy\sim\frac{xF(x)}1=\frac{\log x}{x}.
$$
直接积分，
$$
 \int_x^\infty\frac{\log y}{y^2}dy
 =\left[-\frac{\log y+1}{y}\right]_x^\infty
 =\frac{\log x+1}{x}.
$$
其与上述渐近主项的比值为 $1+1/\log x\to1$，核对正确。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4 解。** 对每个固定倍率，$F(\lambda x)/F(x)\to\lambda^{-1}$，故所有实数 $p$ 对应的正则变动指数都是 $-1$。令 $s=\log y$，则
$$
 \int_e^x\frac{dy}{y(\log y)^p}
 =\int_1^{\log x}s^{-p}ds
 =\begin{cases}
 \big((\log x)^{1-p}-1\big)/(1-p),&p\ne1,\\
 \log\log x,&p=1 .
 \end{cases}
$$
若 $p<1$，第一项趋于正无穷；若 $p=1$，第二项也发散；若 $p>1$，第一项趋于有限值 $1/(p-1)$。同一个临界幂指数可以对应三类累积行为，慢变因子给出了额外信息。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5 解。** 对数周期因子正且夹在 $1-\delta$ 与 $1+\delta$ 之间，因而其对数有界。因此
$$
 \frac{\log F(x)}{\log x}
 =\alpha+\frac{\log[1+\delta\cos(2\pi\log_q x)]}{\log x}
 \longrightarrow\alpha.
$$
然而对固定倍率 $\lambda=\sqrt q$，分别沿 $x=q^n$ 与 $x=q^{n+1/2}$ 有响应比
$$
 \lambda^\alpha\frac{1-\delta}{1+\delta},\qquad
 \lambda^\alpha\frac{1+\delta}{1-\delta}.
$$
两者不同，故该倍率下的响应比没有唯一极限，违反正则变动的定义 (21.1)。仅有全局对数增长指数，不能排除持续的对数周期修正。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1** 无常数时指数 $\alpha=2$、对数幂 $\gamma=1$，故逆尺度为 $\sqrt2\, y^{1/2}(\log y)^{-1/2}$。原响应乘了三，取逆增加因子 $3^{-1/2}$，所以

$$
F^{-1}(y)\sim\sqrt{\frac{2y}{3\log y}}.
$$

也可将右端直接代回：因其对数与 $\log y$ 之比趋 $1/2$，$3V(y)^2\log V(y)/y=2\log V(y)/\log y\to1$，再用定理22.2 得到同样结论。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2** 展开 $F(x)=x^{3/2}+x^{7/6}$，两个幂次为正且导数都为正，故严格递增。它与 $x^{3/2}$ 渐近等价，且取 $V(y)=y^{2/3}$ 有

$$
F(V(y))/y=1+y^{-2/9}\to1.
$$

因此 $F^{-1}(y)\sim y^{2/3}$。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3** 内层趋于无穷且指数为 $1/3$；外层最终递增、指数为二，故复合指数为 $2/3$。计算对数 $\log H(x)=\frac13\log x+2\log\log x\sim\frac13\log x$。而 $H(x)^2=x^{2/3}(\log x)^4$，所以

$$
F(H(x))=\frac{x^{2/3}(\log x)^4}
{\frac13\log x+2\log\log x}
\sim3x^{2/3}(\log x)^3.
$$

这保留了比例规律不能单独给出的慢变因子及常数三。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4** 令 $G=F^{-1}$，由常数推广，$V(y)/G(y)\to16^{1/4}=2$。故候选逆尺度大了一倍；将它缩为 $V(y)/2$ 可纠正渐近常数。确实，由固定倍率的比例律，$F(V(y)/2)/F(V(y))\to2^{-4}=1/16$，乘上原比值十六，乘积便趋于一。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5** 对固定 $c>0$，$(\log(cx)/\log x)^2\to1$，指数为零。函数严格递增且无界，其逆函数为 $G(y)=e^{\sqrt y}$（$y>0$）。取固定倍率四，则 $G(4y)/G(y)=e^{\sqrt y}\to\infty$；若有有限指数 $\nu$，同一比值本应趋于有限正数 $4^\nu$，矛盾。缺少的正是定理要求的原响应指数 $\alpha>0$。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1** 换元 $t=xu$ 得卷积为 $x B(3/2,1/2)$。再令 $u=\sin^2\theta$，$0<\theta<\pi/2$，Beta 被积式与微分的乘积为 $2\sin^2\theta\,d\theta$，故

$$
B(3/2,1/2)=\int_0^{\pi/2}2\sin^2\theta\,d\theta=\frac\pi2,
\qquad H(x)=\frac{\pi x}2.
$$

这又是幂函数恰好严格齐次的例子，故主项不是近似，而是精确式。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2** 指数分别为一、二，常数为 $B(2,3)=1!2!/4!=1/12$，故 $H(x)\sim x^4/12$。直接计算乘积 $(1+t)(1+x-t)^2$ 的最高总次数项 $t(x-t)^2$，积分为

$$
\int_0^x t(x-t)^2dt
=x^4\left(\frac12-\frac23+\frac14\right)
=\frac{x^4}{12}.
$$

其余项至多为二次，积分至多为三次，确证同一主项。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3** $F$ 最终递增，指数为二。由 Gamma 递推 $\Gamma(3)=2$，所以

$$
\mathcal L F(z)\sim
2z^{-3}\log(1/z).
$$

初始有限段积分不超过 $e$，而右侧趋无穷，改变该段的具体数值不影响主项。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4** 直接积分得 $H(x)=1-(1+x)^{-1}$，它最终为正、递增且趋于一，故指数为零。定理23.2 给 $\mathcal L H(z)\sim\Gamma(1)H(1/z)/z\sim z^{-1}$。原函数 $F$ 指数为 $-2$，远端累计有限，所以卷积由其总质量一决定；$xF(x)G(x)\sim x^{-1}$ 反而趋零。这不满足定理23.1 的 $\alpha>-1$ 条件。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5** 换元 $u=zt$，分别得 $\mathcal L F(z)=\Gamma(p)z^{-p}$、$\mathcal L G(z)=\Gamma(r)z^{-r}$。卷积本身为 $H(x)=B(p,r)x^{p+r-1}$，其变换为

$$
B(p,r)\Gamma(p+r)z^{-(p+r)}
=\Gamma(p)\Gamma(r)z^{-(p+r)}.
$$

它恰等于两个原变换之积；由于所有积分均为正且有限，Tonelli 与换元都合法。

</div>

## 第二十四章

[回到本章习题](24_positive_measure_laplace_tauberian_and_scaled_mass.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** 每个 $j=0,1,\ldots$ 对变换贡献 $e^{-sj}$，所以几何级数给
$$
H(s)=\frac{1}{1-e^{-s}}\sim s^{-1},\qquad U(t)=\lfloor t\rfloor+1\sim t.
$$
这是 $\rho=1$、$C=1$、$L=1$；$\Gamma(2)=1$。固定 $x>0$，$\lfloor tx\rfloor+1$ 除以 $t$ 也趋于 $x$，与 (24.2) 相符。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 当 $s\downarrow0$ 时，$e^{-su}$ 非减地趋向一，故 $H(s)\uparrow M$。这是指数 $\rho=0$、正常数 $M$ 的情形。所有目标矩等于一，故 $R=\delta_1$；它表示缩放后的 $u$ 质量集中在零，不表示原来的测度本来就集中在零。直接考察累计量也有 $U(t)\uparrow M$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 由 (24.2)，$U(t)\sim (3/2)t^2\log t$。因此
$$
\frac{\mu((t,2t])}{U(t)}
=\frac{U(2t)}{U(t)}-1\longrightarrow 2^2-1=3.
$$
对数项的倍率趋于一，平方项的倍率为四；区间长度只够描述密度不变时的情况。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 当 $\rho=1$，目标的 $u$ 概率有密度 $e^{-u}$，所以 $y^k$ 的期望为 $\int_0^\infty e^{-(k+1)u}\,du=1/(k+1)$。当 $\rho=2$，密度为 $ue^{-u}$，一轮分部积分给
$$
\int_0^\infty ue^{-(k+1)u}\,du
=\frac{1}{k+1}\int_0^\infty e^{-(k+1)u}\,du
=\frac{1}{(k+1)^2}.
$$
在 $k=0$ 时两积分都等于一，也核对了归一化。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 因为核满足 $e^{-2u/t}\le e^{-u/t}$ 且测度为正，$H(2/t)/H(1/t)\le1$。若 (24.1) 在 $\rho<0$ 仍成立，慢变因子的倍率趋于一，该比例反而趋于 $2^{-\rho}>1$，矛盾。

</div>

## 第二十五章

[回到本章习题](25_monotone_density_recovery_and_oscillation_obstruction.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** 此处 $C=12$、$\rho=4$、$L=1$。由 $\Gamma(5)=24$ 和 $\Gamma(4)=6$，
$$
U(x)\sim\frac{12}{24}x^4=\frac{x^4}{2},
\qquad
f(x)\sim\frac{12}{6}x^3=2x^3 .
$$
两个常数相差四倍，正是累计量指数给出的因子。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** 由夹逼结论 $f(x)\sim\rho U(x)/x$，得 $f$ 最终正，且固定 $\lambda>1$ 时
$$
\frac{f(\lambda x)}{f(x)}\longrightarrow\lambda^{\rho-1}.
$$
若最终非增，左端至多为一，排除 $\rho>1$。若最终非减，左端至少为一，排除 $0<\rho<1$。在 $\rho=1$ 时该比较不区分两个方向。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** 取复指数积分的虚部，得 $\int_0^\infty e^{-st}\sin t\,dt=\operatorname{Im}(1/(s-i))=1/(1+s^2)$，该项在 $s\downarrow0$ 时有界，远小于常数项的 $s^{-1}$。但在 $t=\pi/2+2\pi n$ 时 $f(t)=3/2$，在 $t=3\pi/2+2\pi n$ 时 $f(t)=1/2$，两列都趋于无穷，所以 $f$ 没有点态极限。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** 积分得 $U(x)=\log(1+x)$，故
$$
\frac{xf(x)}{U(x)}=\frac{x}{(1+x)\log(1+x)}\longrightarrow0.
$$
这只说明 $f(x)$ 比尺度 $U(x)/x$ 更小一个渐近阶，并没有令 $f(x)$ 在任何有限的 $x\ge0$ 消失。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** 固定 $\lambda>1$ 并取 $m=\lfloor n/\lambda\rfloor$、$N=\lfloor\lambda n\rfloor$。当 $n$ 够大，三点都进入单调区间，且 $m<n<N$。若非减，则
$$
\frac{U_n-U_m}{n-m}\le a_n\le\frac{U_N-U_n}{N-n}.
$$
若非增，则交换两个界。都除以 $U_n/n$，左右差商的极限分别是
$$
\frac{1-\lambda^{-\rho}}{1-\lambda^{-1}},\qquad
\frac{\lambda^{\rho}-1}{\lambda-1};
$$
取整误差除以 $n$ 趋零。先用固定 $\lambda$ 取得上下极限之界，再令 $\lambda\downarrow1$，两个界同趋于 $\rho>0$，故 $a_n\sim \rho U_n/n$。

</div>


## 第二十六章习题解答

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

$\alpha=1/2,\gamma=-1/2$ 均大于 $-1$，取 $c=3,d=-2$，由 (26.3)
$$
 I(x)=2x^{3/2}-4x^{1/2}+o(x^{1/2}).
$$
固定下端只改变常数，不影响该发散次项。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

不能。取 $x_0=e$，$F(x)=x+2/x+1/(x\log x)$，最后一项是 $o(1/x)$，符合假设。但它的累计积分为 $\log\log x-\log\log e=\log\log x$，所以扣掉主幂与 $2\log x$ 后仍会发散（加固定常数）。定理26.2 仅保证余项 $o(\log x)$，没有承诺余项收敛。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

直接积分得
$$
 I(x)=2\log x+\frac32(1-x^{-2})
     =2\log x+\frac32-\frac32x^{-2}.
$$
常数 $C=3/2$，衰减修正 $-3x^{-2}/2$，与临界情形 (26.6) 一致。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

两指数都小于 $-1$，用 (26.7) 得
$$
 \int_x^\infty F(y)dy=4x^{-1}+\frac53 x^{-3}+o(x^{-3})
 =4x^{-1}[1+\tfrac5{12}x^{-2}+o(x^{-2})].
$$
相对次阶系数是 $5/12$，不同于原函数相对系数 $5/4$。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

$\int_e^x y\log y\,dy=\frac12x^2\log x-\frac14x^2-[\frac12 e^2-\frac14 e^2]$，相对修正为 $-1/(2\log x)$，对应 $\kappa=2,p=1$。另一方面
$$
 \int_x^\infty y^{-2}\log y\,dy=\frac{\log x+1}{x}.
$$
相对修正为 $+1/\log x$，对应 $\kappa=-1,p=1$，与 (26.9) 的统一系数 $-p/\kappa$ 一致。

</div>

## 第二十七章习题解答

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

$\rho=3,q=1> -1$，所以由 (27.3)，主项系数 $2\Gamma(4)=12$，次项系数 $5\Gamma(2)=5$：
$$
 H(s)=12s^{-3}+5s^{-1}+o(s^{-1}).
$$

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

$\rho=2,q=-1,d=3$，处在临界情形，故
$$
 H(s)=2s^{-2}+3s\log(1/s)+o(s\log(1/s)).
$$
相对于主项，修正比值是 $(3/2)s^3\log(1/s)+o(s^3\log(1/s))$。不能令 Gamma 系数 $\Gamma(1+q)$ 在 $q=-1$ 直接取值。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

取充分大的 $X$ 使 $x^2+dx^{-2}$ 在 $x\ge X$ 为正且严格增，在 $[0,X]$ 以非减连续函数连接到该值，并令它在两个不同正点 $a<b<X$ 上分别有足够的正原子质量（可在较早段加上原子并相应调整连接的线性部分）。将其中质量 $m>0$ 从点 $b$ 移到点 $a$，总质量不变，仍为正测度，累计函数只在 $[a,b)$ 增加 $m$。因此远场幂系数完全不变，而 $\int(V_{\rm new}-V_{\rm old})dx=m(b-a)$，故 (27.5) 的 $s$ 系数恰增加 $m(b-a)$。也可直接由变换差 $m(e^{-sa}-e^{-sb})=m(b-a)s+O(s^2)$ 核对。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

求导有
$$
 U'=3x^2+d+\sin(\sqrt x)+\tfrac12\sqrt x\cos(\sqrt x),
$$
主项 $3x^2$ 压过所有修正，最终严格正。再求导得 $6x$ 加上 $O(1)$（其中第四项的导数含 $-\frac14\sin(\sqrt x)$ 及衰减余项），所以最终严格增。$\rho=3,q=1,\gamma=1/2$ 满足 $q+2\gamma=2<3$，故定理27.2 给 $H(s)=6s^{-3}+ds^{-1}+o(s^{-1})$。但 $(U-x^3)/x=d+\sin(\sqrt x)$ 不具有极限，无法将 $d$ 视为累计量真实的一阶修正系数。这与原密度的最终单调相容。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

$\rho=3,c=1,q=1,D=-2$，有 $\Gamma(4)=6,\Gamma(2)=1$。$\tau=\operatorname{sgn}D=-1$，故要求 $\tau V=x^3-U(x)$ 单调不减，与题设相同。定理27.3 给
$$
 U(x)=x^3-2x+o(x).
$$
负的变换修正要求对余累计取反后作为正累计使用；若原余量 $U-x^3$ 单调不减，符号方向就不符合这一充分条件。

</div>


## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

$t=(y/5)^{1/3}$，$\alpha=3,\beta=1,a=6$。因此 $F^{-1}(y)=t[1-2/t+o(1/t)]=(y/5)^{1/3}-2+o(1)$。原尺度的绝对次项为常数 $-2$，相对次项为 $-2/t$；余项的绝对误差趋零，相对误差为 $o(t^{-1})$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

$F^{-1}(y)=\sqrt{y-4}$ 对 $y>4$。置 $t=\sqrt y$，二项式展开给
$$
 \sqrt{y-4}=t(1-4/t^2)^{1/2}=t-2/t+O(t^{-3}).
$$
原相对展开为 $F(x)=x^2(1+4x^{-2})$，即 $a=4,\beta=2,\alpha=2$。式 (28.2) 的绝对修正为 $-(4/2)t^{1-2}=-2/t$，与直接计算一致，且确实趋零。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

直接计算 $V^3=t^3-t+1/(3t)-1/(27t^3)$，再加 $V=t-1/(3t)$，得 $F(V)=V^3+V=t^3-1/(27t^3)$。除以 $y=t^3$，得到 $F(V)/y=1-1/(27t^6)$。由于 $\beta=2$，这比 $t^{-2}$ 小，(28.4) 保证 $V-G(y)=o(t^{-1})$，即候选有正确的逆尺度第二项。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

$\alpha=-1,\beta=1,\gamma=2,\delta=1,c=2,d=4,a=3,b=-2$。相对修正指数竞争为一和二，较小的是一，系数 $\alpha b=2$。复合为
$$
 F(H(x))=\frac12x^{-2}(1+2x^{-1}+o(x^{-1}))
            =\frac12x^{-2}+x^{-3}+o(x^{-3}).
$$
外层修正相对阶为 $x^{-2}$，而来自内层的未知 $o(x^{-1})$ 可能大于它，如 $x^{-3/2}$。故不能唯一确定绝对 $x^{-4}$ 的系数。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

新增项 $z^{-\eta}=o(1)$，所以 $F_\eta(z)=z^{1/2}(1-\tfrac12 z^{-1/2}+o(z^{-1/2}))$ 的原二项展开不变。复合精确为
$$
 F_\eta(x^2+x)=x-\frac1{8x}+O(x^{-2})+
                       (x^2+x)^{-\eta}.
$$
最后项等价于 $x^{-2\eta}$。若 $0<\eta<1/2$，它比 $1/x$ 大，故复合为 $x+x^{-2\eta}+o(x^{-2\eta})$；若 $\eta>1/2$，则为 $x-1/(8x)+o(x^{-1})$。这两种不同次项都符合原来两项信息。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

$\alpha=2,\gamma=-1,b=0,K=1$，$A=\log(Y/2)$。由 (29.5)，
$$
 F^{-1}(y)=\sqrt y\sqrt{Y/2}
     \left[1+\frac{\log(Y/2)}{2Y}+o(Y^{-1})\right].
$$
这里 $x^2/\log x$ 在充分大 $x$ 上严格递增，所用逆函数合法；负的对数幂仍产生正的 $\gamma^2$ 次项。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

$\alpha=\gamma=1,b=2,K=1$，因此
$$
 u=Y-\log Y+\frac{\log Y-2}{Y}+o(Y^{-1}),\qquad
 F^{-1}(y)=\frac yY
       \left[1+\frac{\log Y-2}{Y}+o(Y^{-1})\right].
$$
其中 $-2/Y$ 是原函数常数二的相对修正带入反演后的贡献，而正的 $\log Y/Y$ 是重新计算对数因子的贡献。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

令 $u=\log x$、$t=\sqrt y/2$，方程为 $u^2+6u=t^2$，充分大正根为 $u=-3+\sqrt{9+t^2}=t-3+O(t^{-1})$。所以精确逆函数为 $\exp(-3+\sqrt{9+y/4})$，其与 $e^t$ 之比趋 $e^{-3}$。这正是 (29.7) 中 $p=2,\beta=1,a=6$ 给的临界常数 $e^{-a/p}=e^{-3}$。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

置 $v=\sqrt{\log x}$，有 $v^2+v=y$，正根为 $v=(\sqrt{1+4y}-1)/2$。于是
$$
 \log F^{-1}(y)=v^2
 =y+\frac12-\sqrt{y+1/4}
 =y-\sqrt y+\frac12+O(y^{-1/2}).
$$
因此比值等于 $\exp(-\sqrt y+1/2+O(y^{-1/2}))$，趋于零。这例中的原相对修正仅为 $(\log x)^{-1/2}$，但逆尺度的对数偏差发散为 $-\sqrt y$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

原式为 $F(x)=\log x[1+(\log x)^{-\eta}]$，因 $\eta>\beta$，有 $(\log x)^{-\eta}=o((\log x)^{-\beta})$，以题给 $\beta$ 表达确实是 $a=0$。但使用真正的 $\eta$ 作为指数并取 $p=1,a=1$，(29.7) 给 $\log G(y)=y-y^{1-\eta}+o(y^{1-\eta})$，故 $G(y)/e^y\to0$。只知道 $u-t=o(t^{1-\beta})$ 不能推出 $u-t\to0$，因此不能推出逆尺度的相对误差趋零。

</div>


## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

记 $L(x)=2+\sin(\log\log x)\in[1,3]$。固定 $\lambda>0$ 时，$\log\log(\lambda x)-\log\log x=\log(1+\log\lambda/\log x)\to0$。正弦函数为 Lipschitz，故 $|L(\lambda x)-L(x)|\to0$；再除以 $L(x)\ge1$ 得比值趋一。乘回 $\lambda^\alpha$ 即得 (30.1)。对数尺度上 $g(t)=\log(2+\sin(\log t))$（$t>1$）。取 $x=\exp(\exp(\pi/2+2\pi n))$ 与 $x=\exp(\exp(3\pi/2+2\pi n))$，慢变因子分别为三与一，故没有极限。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

因 $\lambda_0>0$，充分大的 $x$ 有 $\lambda(x)\in[\lambda_0/2,2\lambda_0]$。于是
$$
 \left|\frac{F(\lambda(x)x)}{F(x)}-\lambda_0^\alpha\right|
 \le
 \sup_{\lambda\in[\lambda_0/2,2\lambda_0]}
 \left|\frac{F(\lambda x)}{F(x)}-\lambda^\alpha\right|
 +|\lambda(x)^\alpha-\lambda_0^\alpha|\to0.
$$
首项由一致收敛，次项由连续性。原逐点极限只为每个固定倍率提供一个最终尺度阈值，未直接保证变化倍率共享该阈值，必须补上统一性。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

固定任意 $\eta>0$，取 (30.5) 对应的 $X$，对 $x\ge X$ 用 $X$ 作比较基点，
$$
 C^{-1}F(X)(x/X)^{\alpha-\eta}
 \le F(x)\le C F(X)(x/X)^{\alpha+\eta}.
$$
取对数除以 $\log x$，其下极限至少为 $\alpha-\eta$，上极限至多为 $\alpha+\eta$。让 $\eta$ 趋零得到极限 $\alpha$。如果 $\alpha>0$，可选 $\eta<\alpha$，则上述下界随 $x$ 趋无穷，所以 $F(x)\to\infty$；不需 $F$ 单调。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

括号趋一且为正，所以 $F$ 正则变动指数为 $-3/2$，定理30.4给
$$
 \int_x^\infty F(y)dy\sim 2xF(x)\sim2x^{-1/2}.
$$
直接展开积分，主项 $\int_x^\infty y^{-3/2}dy=2x^{-1/2}$，而振荡项绝对值至多为
$$
 \frac12\int_x^\infty y^{-5/2}dy=\frac13x^{-3/2}.
$$
故直接误差已有 $O(x^{-3/2})$，比所求主项低一阶，无需求振荡积分的精确值。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

对 $x>1,\lambda\ge1$，归一化比值为
$$
 \frac{\log(\lambda x)}{\log x}
 =1+\frac{\log\lambda}{\log x}.
$$
固定 $x$ 时误差随 $\lambda$ 无界，所以 $\lambda\in[1,\infty)$ 上的上确界是无穷，不能一致趋零。即使选取 $\lambda(x)=x$，其比值也恒为二。定理30.2只针对固定的紧正区间，而此例的倍率可以无界增长，故不冲突。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

选 $x_1=e,c(x)=1,\epsilon(s)=\beta/\log s$。由于
$$
 \int_e^x\frac{\beta}{s\log s}ds=\beta\log\log x
$$
及 $\epsilon(s)\to0$，其指数恰为 $(\log x)^\beta$。若 $\beta<0$，该积分趋负无穷，指数项趋零。慢变不要求积分有有限极限。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

令 $x_1=e,c(x)=1,\epsilon(s)=\cos(\log\log s)/\log s$。换元 $u=\log\log s$，有
$$
 \int_e^x\frac{\epsilon(s)}s ds
 =\int_0^{\log\log x}\cos u\,du=\sin(\log\log x).
$$
故 (31.5) 成立，且 $|\epsilon(s)|\le1/\log s\to0$，由定理31.1的反向结论 $L$ 慢变。沿 $x_n=\exp(\exp(\pi/2+2\pi n))$，取值 $e$；沿 $y_n=\exp(\exp(3\pi/2+2\pi n))$，取值 $e^{-1}$，故不收敛。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

先求 $D\log F_*=xF_*'/F_*$，再求导得
$$
 D^2\log F_*=
 \frac{xF_*'}{F_*}+\frac{x^2F_*''}{F_*}
 -\left(\frac{xF_*'}{F_*}\right)^2.
$$
由 (31.7)，左边趋零，第一项趋 $\alpha$，最后的平方趋 $\alpha^2$。移项得 $x^2F_*''/F_*\to\alpha^2-\alpha$。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

记 $P_n(D)=D(D-1)\cdots(D-n+1)$。对 $n=1$ 恒等式显然；若 $P_n(D)F_*=x^n F_*^{(n)}$，对两边应用 $D-n$，由乘积求导得
$$
 (D-n)(x^nF_*^{(n)})=x^{n+1}F_*^{(n+1)}.
$$
因 $D$ 的多项式彼此可交换，归纳证明恒等式。令 $H=\log F_*$，则 $DF_*=F_* DH$。一般的 $D^jF_*/F_*$ 是 $DH,\ldots,D^jH$ 的多项式：从 $Q_0=1$、$Q_{j+1}=DQ_j+(DH)Q_j$ 逐次得到，其中 $D$ 对任意 $D^rH$ 作用产生 $D^{r+1}H$。在 $DH\to\alpha$ 且 $D^rH\to0$（$r\ge2$）时，该多项式只有 $(DH)^j$ 的项保留，因归纳中 $DQ_j$ 的每项都至少含一个高阶导数。因此 $D^jF_*/F_*\to\alpha^j$。将 $P_n$ 的有限多项式展开代入即得
$$
 \frac{x^n F_*^{(n)}}{F_*}\to P_n(\alpha)
 =\alpha(\alpha-1)\cdots(\alpha-n+1).
$$
若某个因子为零，对应的极限是零，不意味着存在非零领先渐近项。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

记 $L(x)=1+\sin(x^2)/(4x)>0$。因 $L(x)\to1$，$x^2/F(x)\to1$，且 $x^2$ 的对数导数为二、高阶对数导数为零。原函数却有
$$
 xF'/F=2+\frac{x\cos(x^2)/2-\sin(x^2)/(4x)}
                         {1+\sin(x^2)/(4x)}.
$$
沿 $x_n=\sqrt{2\pi n}$，正弦为零、余弦为一，所求量为 $2+x_n/2\to+\infty$；沿 $y_n=\sqrt{(2n+1)\pi}$，正弦为零、余弦为负一，所求量为 $2-y_n/2\to-\infty$。函数等价不能推出导数等价。

</div>


## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

括号中的修正绝对值不超过 $1/(2\log x)\to0$，且始终正，故 $F(x)\sim x^2$，指数为二。定理32.2保证存在指数 $1/2$ 的渐近逆。具体令 $H(y)=\sqrt y$，则
$$
 F(H(y))/y=1+\frac{\sin(y^{3/2})}{2\log\sqrt y}\to1,
 \qquad
 H(F(x))/x=\sqrt{1+\frac{\sin(x^3)}{2\log x}}\to1.
$$
无需假设原响应最终单调或控制其导数。事实上正负振荡的导数项会随 $x^3$ 的相位快速变化，而函数值的相对近似仍有效。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

取 $M(y)\equiv1/4$，则 $M(y)L(yM(y))=1$、$L(x)M(xL(x))=1$ 对充分大的输入均严格成立。$F(x)=4x$ 的精确逆为 $G(y)=y/4$，恰等于 $yM(y)$。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

令 $s=\log y$，有 $\log(y/L(y))=s-2\log s$，故
$$
 \frac{L(y/L(y))}{L(y)}
 =\left(1-\frac{2\log s}{s}\right)^2\to1.
$$
由 (32.7)，$L^\#(y)\sim1/L(y)=(\log y)^{-2}$。这里不是直接用固定倍率极限，而是显式核对移动倍率后的比值。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

在 (32.6) 中 $C=9,\alpha=3,\gamma=6,\eta=-3$。因此常数为 $9^{-1/3}3^2=9^{2/3}$，对数与双层对数的指数分别为 $-2,1$。最终
$$
 G(y)\sim9^{2/3}y^{1/3}(\log y)^{-2}\log\log y.
$$
也可直接代回：$\log G(y)\sim(\log y)/3$，$\log\log G(y)\sim\log\log y$，因此候选的三次方给 $81y(\log y)^{-6}(\log\log y)^3$，乘以原响应的其他因子 $9((\log y)/3)^6(\log\log y)^{-3}$ 的主项，恰得 $81\cdot9/3^6=1$ 倍的 $y$。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

有
$$
 \frac{F(H_1(y))}{F(H_2(y))}
 =\frac{F(H_1(y))/y}{F(H_2(y))/y}\to1 .
$$
两输入均趋于无穷，且 $F$ 指数正，由引理32.1给 $H_1/H_2\to1$，其中完全没有要求 $H_i$ 单调。反例取 $F(x)=\log x$，$H_1=e^y,H_2=e^{y+1}$，则两个复合比值分别为一与 $(y+1)/y\to1$，但是 $H_1/H_2=e^{-1}$，并不趋一。零指数下唯一性失败。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

置 $t=\log x$，固定 $\lambda>0$，由中值定理 $(t+\log\lambda)^{1/3}-t^{1/3}\to0$，指数化得慢变。又
$$
 \log\frac{L(x)}{(\log x)^p}=t^{1/3}-p\log t\to+\infty,
$$
故商趋无穷。因 $\gamma=1/3<1/2$，由定理33.1及倒数共轭判据，$L^\#(y)\sim\exp[-(\log y)^{1/3}]$。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

令 $u=\sqrt t$，方程为 $u^2-2u=s$，最终正根 $u=1+\sqrt{1+s}$（另一根为负）。故
$$
 t=(1+\sqrt{1+s})^2=s+2+2\sqrt{1+s}.
$$
由 $s=\log y$，得 $t-s=2+2\sqrt{s}+O(s^{-1/2})$，共轭 $L^\#(y)\sim e^2 \exp(2\sqrt{\log y})$。乘回 $L(y)=\exp(-2\sqrt{\log y})$，乘积趋 $e^2$，与 (33.8) 的 $e^{a^2/2}$ 一致。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

这里 $2\gamma-1=1/5$、$3\gamma-2=-1/5$，且 $a^2\gamma=27/5$。由 (33.7)
$$
 \log L^\#(y)=-3s^{3/5}+\tfrac{27}{5}s^{1/5}+O(s^{-1/5}).
$$
余项绝对值趋零，故确可指数化为相对等价
$L^\#(y)\sim\exp[-3(\log y)^{3/5}+(27/5)(\log y)^{1/5}]$。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

$\gamma/(1-\gamma)=4$。由定理33.3与命题33.4，最少需严格超过四轮，即五轮。少一轮 $k=4$ 时 (33.15) 的幂指数为零，领先系数 $a(-a\gamma)^4=(-4/5)^4=256/625$，故
$$
 \frac{\exp(t_4(s))}{\exp(t(s))}
      \to\exp(256/625)\ne1 .
$$
四轮虽把绝对对数误差压到有界，但还留下不可忽略的常数倍率。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

式 (33.15) 给 $k=1$ 的误差主项为 $2(-3/2)s^{1/2}=-3s^{1/2}$，趋负无穷，故比值趋零；$k=2$ 时主项为 $2(9/4)s^{1/4}=(9/2)s^{1/4}$，趋正无穷，故比值趋无穷。另一方面 $t_k,t$ 均在 $I_s$，且 $I_s$ 两端与 $s$ 的比值趋一，所以 $t_k/t\to1$。这说明只控制对数的相对误差不能确保指数化后的相对误差。

</div>
