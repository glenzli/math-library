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
