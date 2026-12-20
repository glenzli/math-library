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
