# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由 (1.1)，
$$
\varepsilon z_\varepsilon'+z_\varepsilon
=(\varepsilon y_\varepsilon'+y_\varepsilon)
 -(\varepsilon x_\varepsilon'+x_\varepsilon)
=-\varepsilon x_\varepsilon'=\varepsilon x_\varepsilon,
\qquad z_\varepsilon(0)=d.
$$
除以 $\varepsilon$，乘以积分因子 $e^{t/\varepsilon}$，再由微积分基本定理在 $[0,t]$ 上积分，得到
$$
z_\varepsilon(t)=d e^{-t/\varepsilon}
 +\int_0^t e^{-(t-s)/\varepsilon}x_\varepsilon(s)\,ds.
$$
由命题 1.2，$x_\varepsilon=x_{\mathrm{out}}$，所以按 (1.7)，$y_\varepsilon-y_{\mathrm c,\varepsilon}=z_\varepsilon-d e^{-t/\varepsilon}$，正是上式的积分项。又因 $|x_\varepsilon(s)|=|x_0|e^{-s}\le |x_0|$，有
$$
|y_\varepsilon(t)-y_{\mathrm c,\varepsilon}(t)|
\le |x_0|\int_0^t e^{-(t-s)/\varepsilon}\,ds
=|x_0|\varepsilon(1-e^{-t/\varepsilon}).
$$
特别地，这给出了全区间上一致误差至多为 $|x_0|\varepsilon$ 的界。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 对 (1.8) 求导，得到
$$
y_\varepsilon'(t)-y_{\mathrm c,\varepsilon}'(t)
=\frac{x_0}{1-\varepsilon}
 \bigl(e^{-t/\varepsilon}-\varepsilon e^{-t}\bigr).
$$
在 $t=0$，右端等于 $x_0$。因此任意 $[0,T]$ 上导数误差的上确界都至少为 $|x_0|>0$，不可能一致趋零。

对 $t\ge\delta>0$，用 $e^{-t}\le1$ 及 $1/(1-\varepsilon)\le2$，得到
$$
|y_\varepsilon'(t)-y_{\mathrm c,\varepsilon}'(t)|
\le 2|x_0|(e^{-\delta/\varepsilon}+\varepsilon)
\le 2|x_0|\left(1+\frac1\delta\right)\varepsilon.
$$
最后一步使用命题 1.4 证明中的 $e^{-\delta/\varepsilon}\le\varepsilon/\delta$。右端不依赖 $t$，给出了所需的一致界。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 记 $M_\varepsilon=\|E_\varepsilon\|_{\infty,[a_\varepsilon,\infty)}$。由 (1.5)，在 $t\ge a_\varepsilon$ 上有
$$
M_\varepsilon\le |d|e^{-a_\varepsilon/\varepsilon}+2|x_0|\varepsilon .
$$
另一方面，由 (1.4)，在 $t=a_\varepsilon$ 处用反三角不等式，得到
$$
M_\varepsilon\ge |E_\varepsilon(a_\varepsilon)|
\ge |d|e^{-a_\varepsilon/\varepsilon}-2|x_0|\varepsilon .
$$
因此 $M_\varepsilon$ 和 $|d|e^{-a_\varepsilon/\varepsilon}$ 的差的绝对值至多为 $2|x_0|\varepsilon$。由于 $d\ne0$ 固定，所求充要条件是
$$
\frac{a_\varepsilon}{\varepsilon}\longrightarrow+\infty .
$$
确实，该比值趋于正无穷时指数项趋于零；若该比值不趋于正无穷，就有一列趋于零的参数使比值有上界，指数项沿这列参数便有正的下界。

取 $a_\varepsilon=L\varepsilon$，上述两条界给出 $M_\varepsilon\to |d|e^{-L}$。取 $a_\varepsilon=\varepsilon\log(1/\varepsilon)$，则 $e^{-a_\varepsilon/\varepsilon}=\varepsilon$，所以对每个 $0<\varepsilon\le1/2$，
$$
M_\varepsilon\le (|d|+2|x_0|)\varepsilon .
$$

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。**

1. 在固定时刻 $t=T>0$，由 (1.8)，
   $$
   \frac{y_\varepsilon(T)-y_{\mathrm c,\varepsilon}(T)}{\varepsilon}
   =\frac{x_0}{1-\varepsilon}(e^{-T}-e^{-T/\varepsilon})
   \longrightarrow x_0e^{-T}.
   $$
   右端不为零。区间上确界除以 $\varepsilon$ 至少是上式左端的绝对值，因而不趋于零。

2. 记修正后的近似为 $\widetilde y_\varepsilon$。由 (1.8)，
   $$
   y_\varepsilon(t)-\widetilde y_\varepsilon(t)
   =\varepsilon\left(\frac{x_0}{1-\varepsilon}-A\right)
     (e^{-t}-e^{-t/\varepsilon}).
   $$
   若误差在全区间上一致为 $O(\varepsilon^2)$，则在固定时刻 $t=1$，误差除以 $\varepsilon$ 后必须趋于零。而由上式，这个商趋于 $(x_0-A)e^{-1}$，所以只能取 $A=x_0$。取此值后，
   $$
   y_\varepsilon(t)-\widetilde y_\varepsilon(t)
   =\frac{\varepsilon^2x_0}{1-\varepsilon}(e^{-t}-e^{-t/\varepsilon}),
   \qquad
   \|y_\varepsilon-\widetilde y_\varepsilon\|_{\infty,[0,\infty)}
   \le 2|x_0|\varepsilon^2.
   $$
   这里仍用了 $0\le e^{-t}-e^{-t/\varepsilon}\le1$ 和 $1-\varepsilon\ge1/2$。在 $t=0$，新加项为零，故 $\widetilde y_\varepsilon(0)=y_0$；$x$ 分量没有改动，初值仍为 $x_0$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 记 $\delta=\sqrt{\varepsilon}$，$q=e^{-1/\delta}$。仿照例 2.1，先找特解：$(1+x)''=0$，所以 $1+x$ 本身就是特解。它已满足左端值，在右端却多出 $2$。用式（2.2）的齐次基底修正，得到唯一解
$$
z_\varepsilon(x)=1+x-2S_R(x).
$$

左端内解满足 $-U_L''+U_L=1$、$U_L(0)=1$，且远处趋于 $1$。排除增长指数，再代入端值，衰减项的系数为零，故 $U_L=1$。右端相应的常数项为 $2$，端值为零，故 $U_R(Y)=2-2e^{-Y}$。扣掉与外解共有的常数，得到复合式
$$
V_\varepsilon(x)=1+x-2e^{-(1-x)/\delta}.
$$
它满足 $L_\varepsilon V_\varepsilon=1+x$，且 $V_\varepsilon(0)=1-2q$、$V_\varepsilon(1)=0$。对 $w=z_\varepsilon-V_\varepsilon$，命题 2.1 的条件以 $R=0$、$B=2q$ 成立，所以 $\|w\|_\infty\le2q$。又有 $w(0)=2q$，故均匀误差恰为 $2e^{-1/\sqrt{\varepsilon}}$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 记 $\delta=\sqrt{\varepsilon}$，并令
$$
D_\varepsilon(x)=e^{-x/\delta}+2e^{-(1-x)/\delta}.
$$
由式（2.6），$v_\varepsilon-u_0=-D_\varepsilon$。设 $M_\varepsilon=\max_{x\in I_\varepsilon}|u_\varepsilon(x)-u_0(x)|$，由三角不等式的两个方向，
$$
\left|M_\varepsilon-\max_{x\in I_\varepsilon}D_\varepsilon(x)\right|
 \le E_\varepsilon(v_\varepsilon)\longrightarrow0,
$$
其中极限来自命题 2.2。

若 $I_\varepsilon$ 不是单点，$D_\varepsilon''=D_\varepsilon/\delta^2>0$ 排除了内部最大值。简记 $a=a_\varepsilon$，则
$$
D_\varepsilon(1-a)-D_\varepsilon(a)
 =e^{-a/\delta}-e^{-(1-a)/\delta}\ge0.
$$
因此最大值是 $2e^{-a_\varepsilon/\delta}+e^{-(1-a_\varepsilon)/\delta}$；在 $a_\varepsilon=1/2$ 的单点情形，这就是该点的值。后一项不超过 $e^{-1/(2\delta)}$，故 $M_\varepsilon-2e^{-a_\varepsilon/\delta}\to0$。于是 $M_\varepsilon\to0$ 当且仅当 $a_\varepsilon/\delta\to\infty$。若 $a_\varepsilon=c\delta$，则 $M_\varepsilon\to 2e^{-c}$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 特解仍是 $f+2\varepsilon$。它在两个端点都比所需端值多出 $2\varepsilon$，所以由式（2.2）的端值性质，
$$
z_\varepsilon=f+2\varepsilon-2\varepsilon(S_L+S_R).
$$
对 $w=z_\varepsilon-f$，有 $L_\varepsilon w=2\varepsilon$，端值均为零，故命题 2.1 给出 $\|w\|_\infty\le2\varepsilon$。由式（2.4），$S_L(1/2)$ 和 $S_R(1/2)$ 都趋于零。于是 $w(1/2)/\varepsilon\to2$，结合上界得到 $\|w\|_\infty/\varepsilon\to2$。

记 $\delta=\sqrt{\varepsilon}$。对固定的 $X\ge0$，当 $\varepsilon$ 充分小时，$\delta X\in[0,1]$。由式（2.4），
$$
S_L(\delta X)=e^{-X}\frac{1-e^{-2/\delta+2X}}{1-e^{-2/\delta}}
 \longrightarrow e^{-X},
\qquad
0\le S_R(\delta X)\le e^{-1/\delta+X}\longrightarrow0.
$$
因此所求极限为 $2(1-e^{-X})$。这不矛盾：未除以 $\varepsilon$ 时，误差一致趋于零，所以 $z_\varepsilon(\delta X)\to1$，首项内解确是常数。除以 $\varepsilon$ 后，才看得见振幅为 $\varepsilon$ 量级的过渡。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 记 $\delta=\sqrt{\varepsilon}$、$t=1/\delta$、$q=e^{-t}$。由式（2.2）求导，两个基底函数的导数绝对值都在双曲余弦的自变量达到 $t$ 时取最大值，故
$$
\|S_L'\|_\infty=\|S_R'\|_\infty
 =\frac{\cosh t}{\delta\sinh t}.
$$
当 $0<\varepsilon\le1$ 时，$t\ge1$，所以 $\cosh t/\sinh t=(1+e^{-2t})/(1-e^{-2t})$ 不超过常数 $C_0=(1+e^{-2})/(1-e^{-2})$。对式（2.9）求导，得到
$$
\|(u_\varepsilon-v_\varepsilon)'\|_\infty
 \le \frac{C_0}{\delta}(3q+4\varepsilon).
$$
命题 2.2 的证明给出 $q/\varepsilon\le6/t\le6$，故右边不超过 $22C_0\delta$。

另一方面，由式（2.6），
$$
\delta(v_\varepsilon-u_0)'=e^{-x/\delta}-2e^{-(1-x)/\delta}.
$$
右边随 $x$ 严格递减，端点值是 $1-2q$ 和 $q-2$，所以其最大绝对值趋于 $2$。两个导数范数乘以 $\delta$ 后相差不超过 $\delta\|(u_\varepsilon-v_\varepsilon)'\|_\infty\le22C_0\varepsilon$。因此 $\delta\|(u_\varepsilon-u_0)'\|_\infty\to2$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 令
$$
\phi(x)=B+\frac{R}{2\varepsilon}x(1-x).
$$
由 $|w''|\le R/\varepsilon$ 可知 $(\phi\pm w)''\le0$，所以 $\phi+w$ 与 $\phi-w$ 都是凹函数。两者的端值都非负，而凹函数在两端连线的上方，因此它们在整段上都非负。这说明 $|w(x)|\le\phi(x)$。由 $x(1-x)\le1/4$ 得 $\|w\|_\infty\le B+R/(8\varepsilon)$。

取 $w(x)=x(1-x)$，则 $B=0$，$R=2\varepsilon$，且 $\|w\|_\infty=1/4=R/(8\varepsilon)$。对这个固定的非零函数，$\varepsilon\to0^+$ 时 $R\to0$，而 $\|w\|_\infty$ 不变。因而即使端值为零，也不存在题述的常数 $C$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 由 $\cos^2\theta=(1+\cos 2\theta)/2$，在一个周期 $\pi$ 上，按定义 3.2 取均值得 $1/2$。直接积分可得
$$
\bar x(t)=x_0+\frac t2,\qquad
x_\varepsilon(t)=x_0+\frac t2+
\frac{\varepsilon}{4}\bigl[\sin(2t/\varepsilon+2\phi)-\sin(2\phi)\bigr].
$$
两个正弦值之差的绝对值不超过 $2$，所以 $|x_\varepsilon(t)-\bar x(t)|\le\varepsilon/2$，与 $t$ 和 $\phi$ 无关。若先平均余弦再平方，则右端变成 $0$，所得轨道恒为 $x_0$。在任意固定 $t>0$ 处，实际位置与该轨道的绝对偏差趋于 $t/2$，而不是趋于零。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** $f(x,\theta)=1+|x|\cos\theta$ 连续，在相位上以 $2\pi$ 为周期。由 $\bigl||x|-|y|\bigr|\le|x-y|$ 及 $|\cos\theta|\le1$，其状态 Lipschitz 常数可取 $L=1$，不要求在 $x=0$ 处可微。按定义 3.2 和引理 3.3，
$$
\bar f(x)=1,\qquad \bar x(t)=t-1,\qquad G(x,\theta)=|x|\sin\theta.
$$
在 $[0,2]$ 上，$V_2=1$，且 $B_2=\max_{0\le s\le2}|s-1|=1$。代入命题 3.4，得到
$$
|x_\varepsilon(t)-(t-1)|\le (1+4\pi)e^2\varepsilon,
\qquad 0\le t\le2.
$$
取 $C=(1+4\pi)e^2$。当 $0<\varepsilon<1/C$ 时，$x_\varepsilon(2)\ge 1-C\varepsilon>0$，而 $x_\varepsilon(0)=-1$。由连续性，至少存在一个零点。若 $t_*$ 是 $[0,2]$ 内任一零点，将 $t=t_*$ 代入误差界即得 $|t_*-1|\le C\varepsilon$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 初相的改变不影响右端的连续性和状态 Lipschitz 常数，故由命题 3.4 证明中使用的全局 Lipschitz 存在唯一性定理，$z_\varepsilon$ 在 $[0,T]$ 上有唯一解。记
$$
I^\phi_\varepsilon(t)=
\int_0^t g(\bar x(s),s/\varepsilon+\phi_\varepsilon)\,ds.
$$
积分相减，并在右端加减 $f(\bar x(s),s/\varepsilon+\phi_\varepsilon)$，可得
$$
|z_\varepsilon(t)-\bar x(t)|
\le |\delta_\varepsilon|+
L\int_0^t |z_\varepsilon(s)-\bar x(s)|\,ds+|I^\phi_\varepsilon(t)|.
$$
把 $[0,t]$ 分成长为 $\varepsilon P$ 的整段和至多一段余段。对一段 $[a,b]$，把状态冻在 $\bar x(a)$ 后，积分为
$$
\varepsilon\bigl[G(\bar x(a),b/\varepsilon+\phi_\varepsilon)
-G(\bar x(a),a/\varepsilon+\phi_\varepsilon)\bigr].
$$
由引理 3.3，整段上的两个相位相差 $P$，所以差为零。在余段上，虽然 $a/\varepsilon$ 是 $P$ 的整数倍，但 $a/\varepsilon+\phi_\varepsilon$ 不必是，原函数在左端不一定为零。两端的值各自以 $B_T$ 为绝对上界，故冻结后的余段积分至多为 $2\varepsilon B_T$。

对每段，冻结误差不超过 $\int_a^b 2LV_T(s-a)\,ds=LV_T(b-a)^2$，因为 $g$ 的状态 Lipschitz 常数可取 $2L$，且平均轨道的速度不超过 $V_T$。各段的长度平方和不超过 $\varepsilon Pt$，所以 $|I^\phi_\varepsilon(t)|\le \varepsilon(2B_T+LPV_TT)$。最后用命题 3.4 证明末尾的积分不等式，取 $A=|\delta_\varepsilon|+\varepsilon(2B_T+LPV_TT)$，就得到所求上界。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 积分给出 $x_\varepsilon(t)=\varepsilon^{1-\alpha}\sin(t/\varepsilon)$。只要 $\pi\varepsilon/2\le T$，正弦在 $[0,T]$ 上就能取到 $1$，故最大绝对偏差恰为 $\varepsilon^{1-\alpha}$。当 $\alpha<1$ 时它趋于零，实际轨道一致收敛到零轨道；当 $\alpha=1$ 时它恒为 $1$；当 $\alpha>1$ 时它趋于无穷大。

在临界指数 $\alpha=1$ 下，固定任意 $t>0$，取
$$
\varepsilon_n=\frac{t}{2\pi n+\pi/2},\qquad
\widetilde\varepsilon_n=\frac{t}{2\pi n+3\pi/2}
\qquad(n=1,2,\ldots).
$$
两列都趋于零，但 $x_{\varepsilon_n}(t)=1$，而 $x_{\widetilde\varepsilon_n}(t)=-1$。因此在这个固定时刻也没有极限。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 按定义 3.2，$\bar f(x)=-ax$，所以 $\bar x(t)=x_0e^{-at}$。令 $d=x_\varepsilon-\bar x$，则 $d'=-ad+\sin(t/\varepsilon)$、$d(0)=0$。乘以积分因子 $e^{at}$ 后积分，得到
$$
d(t)=\int_0^t e^{-a(t-s)}\sin(s/\varepsilon)\,ds.
$$
取 $F_\varepsilon(s)=\varepsilon(1-\cos(s/\varepsilon))$。它满足 $F_\varepsilon(0)=0$、$F_\varepsilon'(s)=\sin(s/\varepsilon)$，且 $0\le F_\varepsilon(s)\le2\varepsilon$。分部积分给出
$$
d(t)=F_\varepsilon(t)-a\int_0^t e^{-a(t-s)}F_\varepsilon(s)\,ds.
$$
因 $a\ge0$，积分项连同系数 $a$ 非负，且不超过 $2\varepsilon(1-e^{-at})\le2\varepsilon$；这里用到 $a\int_0^t e^{-a(t-s)}\,ds=1-e^{-at}$，该等式在 $a=0$ 时也成立。于是 $d(t)$ 是两个位于 $[0,2\varepsilon]$ 内的数之差，故 $|d(t)|\le2\varepsilon$。当 $a=0$ 时，第二项为零，上界在 $t=\pi\varepsilon$ 处取到。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 由 $\dot x=2$，有 $x(t)=\bar x(t)=x_0+2t$。令 $d=y-3x$，则 $\dot d=-(2/\varepsilon)d-6$。设 $d_0=y_0-3x_0$，用积分因子得
$$
d(t)=d_0e^{-2t/\varepsilon}-3\varepsilon(1-e^{-2t/\varepsilon}).
$$
所以真实快变量是 $3(x_0+2t)+d(t)$。加层的近似为 $3(x_0+2t)+d_0e^{-2t/\varepsilon}$，二者之差恰为 $-3\varepsilon(1-e^{-2t/\varepsilon})$。初始偏差衰减后，因目标仍以速度 $6$ 向上移动，追踪差趋于 $-3\varepsilon$，并不回到零。式（4.2）的强迫项常数为 $HM/a=3$，对此例正好达到。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 由 $\cos$ 与 $\tanh$ 的绝对值不超过 $1$、一阶导数绝对值不超过 $1$，可取 $M=2$、$H=1$、$L_x=L_y=1$，于是 $L_0=2$。初始偏差为 $d_0=1$，$q_\varepsilon=e^{-3t/\varepsilon}$。由式（4.2），
$$
|x(t)-\bar x(t)|\le\frac{\varepsilon}{3}e^{2t}(1-q_\varepsilon+2t)
\le \varepsilon e^2,\qquad 0\le t\le1.
$$
加入层项的快近似为 $\sin(\bar x(t))+q_\varepsilon(t)$。其误差由式（4.2）第三条不超过
$$
\varepsilon e^2+\frac{2\varepsilon}{3}(1-q_\varepsilon)
\le \varepsilon(e^2+2/3).
$$
这里既没有把真实的 $x$ 当成已知，也没有求出 $\bar x$，只用了所有可能轨迹上都成立的界。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 当 $t\ge t_\varepsilon$，$at/\varepsilon\ge\log(1/\varepsilon)$，所以 $q_\varepsilon(t)\le\varepsilon$，给出 $|d_0|q_\varepsilon(t)\le|d_0|\varepsilon$。反过来，在 $f=h=0$ 时，追踪差精确为 $d(t)=d_0e^{-at/\varepsilon}$。若只等 $t=C\varepsilon$，则 $|d(t)|=|d_0|e^{-aC}$ 是与 $\varepsilon$ 无关的正数，不是 $O(\varepsilon)$。等一个固定数目的快时间常数只能把初偏差缩小固定倍数；若要把固定偏差压到随 $\varepsilon$ 缩小的尺度，所需快时间会随 $\log(1/\varepsilon)$ 增大。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 反号后快变量为 $y(t)=\varepsilon e^{at/\varepsilon}$，而 $x(T)=\int_0^T\tanh(\varepsilon e^{as/\varepsilon})\,ds$。对任意 $0<\tau<T$，在 $[\tau,T]$ 上 $y(s)\ge\varepsilon e^{a\tau/\varepsilon}\to+\infty$，因为其对数为 $\log\varepsilon+a\tau/\varepsilon\to+\infty$。故在该区间 $\tanh y(s)\to1$ 一致成立。又在 $[0,T]$ 上 $0\le\tanh y\le1$，因而
$$
T-\tau\le\liminf_{\varepsilon\downarrow0}x(T)
\le\limsup_{\varepsilon\downarrow0}x(T)\le T .
$$
令 $\tau\downarrow0$ 即得 $x(T)\to T$。虽然形式外解始终为零，初始偏差也趋于零，快回复力的符号却使任何正偏差增长，而非像式（4.2）的指数层那样衰减。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 必要性只看 $t=0$：真实快变量为 $y_0(\varepsilon)$，外解的快变量为 $h(x_0)$。若全区间误差是 $O(\varepsilon)$，这个差也必是 $O(\varepsilon)$。

反之设 $|d_0|\le D\varepsilon$，其中 $D$ 与 $\varepsilon$ 无关。用三角不等式、式（4.2）第一、二条，对 $0\le t\le T$ 有
$$
|y(t)-h(\bar x(t))|\le |d_0|q_\varepsilon(t)+
\frac{\varepsilon HM}{a}(1-q_\varepsilon(t))+H E_x(t).
$$
前两项是 $O(\varepsilon)$；由于 $|d_0|\le D\varepsilon$、$t\le T$ 且 $e^{L_0t}\le e^{L_0T}$，第三项也统一为 $O(\varepsilon)$。因此初值误差的条件已经足够，不要求各 $\varepsilon$ 都严格落在目标图上。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 此时 $f_0(x)=\tanh x$、$h'(x)=1$、$f_y(x,h(x))=\cosh^{-2}x$。由式（5.1），
$$
g(x)=-\tfrac12\tanh x,\qquad
f_1(x)=-\tfrac12\tanh x\,\cosh^{-2}x,\qquad
H_\varepsilon(x)=x-\tfrac{\varepsilon}{2}\tanh x .
$$
因 $y_0=x_0$，$w_0=\varepsilon\tanh(x_0)/2$，所以 $|w_0|\le\varepsilon/2$。这些函数满足定理 5.3 的有界导数条件，且其小参数条件在充分小的 $\varepsilon$ 下成立。因此在固定 $[0,T]$ 上，慢误差为 $O(\varepsilon^2)$；快误差在 $t\ge(2\varepsilon/a)\log(1/\varepsilon)=\varepsilon\log(1/\varepsilon)$ 时达到 $O(\varepsilon^2)$。若 $x_0=0$，$w_0=0$，所以同一个定理允许快误差也从 $0$ 时刻起为二阶。如果 $x_0$ 是固定非零数，快误差在 $0$ 时刻已有大小 $\tfrac12|\tanh x_0|\varepsilon$，不能全时段称为二阶。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 正根满足 $r_+=1-\varepsilon r_+^2$，故 $0<r_+\le1$。由此
$$
r_+-(1-\varepsilon)=\varepsilon(1-r_+^2)
=\varepsilon^2r_+^2(1+r_+)\in[0,2\varepsilon^2].
$$
若 $y_0=r_+x_0$，取 $x(t)=x_0e^{r_+t}$、$y(t)=r_+x(t)$，直接由特征方程核对两式及初值。这是精确运动。形式一阶图由 $h=x,f_0=x$ 得 $g=-x$，于是 $f_1=-x$，修正的慢解为 $z(t)=x_0e^{(1-\varepsilon)t}$。由指数函数的中值定理，且 $r_+,1-\varepsilon\le1$，对 $0\le t\le T$，
$$
|x(t)-z(t)|\le |x_0|\,t e^t|r_+-(1-\varepsilon)|
\le 2|x_0|\,T e^T\varepsilon^2 .
$$
所以这一例的二阶结论可以直接通过精确解验证，没用到定理中的全局有界性。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 有 $M=2$，$H=H_2=L_x=L_y=M_{yy}=1$，$M_{xy}=0$，所以 $L_0=2$。代入式（5.3）–（5.4）得
$$
G_0=1,\quad G_1=2,\quad B=3,\quad K=5,\quad C=\tfrac12,\quad L_*=5.
$$
小参数条件 $3\varepsilon\le a/2=1$ 给 $0<\varepsilon\le1/3$。在 $x=0$，$h(0)=0$、$h'(0)=1$、$f_0(0)=1$，所以 $g(0)=-1/2$、$H_\varepsilon(0)=-\varepsilon/2$，于是 $w_0=\varepsilon/2$。定理 5.3 给出
$$
\begin{aligned}
|w(t)|&\le(\varepsilon/2)e^{-t/\varepsilon}
          +5\varepsilon^2(1-e^{-t/\varepsilon}),\\
|x(t)-z(t)|&\le \varepsilon^2e^{5t}\left(\tfrac12+\tfrac{11}2 t\right).
\end{aligned}
$$
慢误差中的第一项来自初始层的面积：初偏差只有一阶大小，持续时间也是一阶，所以它对慢变量只留下二阶影响。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 快方程独立给 $y(t)=e^{-t/\varepsilon}$。慢方程积分后用 $r=e^{-s/\varepsilon}$ 换元，得到
$$
x(t)=\varepsilon\int_{e^{-t/\varepsilon}}^1\frac{\sin r}{r}\,dr .
$$
因 $h\equiv0$，$f_0=g=f_1=0$，所以只修图而取慢初值 $x_0=0$ 时，近似仍恒为零。然而固定 $t>0$ 后，$x(t)/\varepsilon\to I>0$，故这个误差不可能是 $O(\varepsilon^2)$。

若把外部慢初值改为 $\varepsilon I$，修正慢方程仍为零速度，故其近似在慢时间上恒为 $\varepsilon I$。由 $|\sin r/r|\le1$，
$$
|x(t)-\varepsilon I|
=\varepsilon\int_0^{e^{-t/\varepsilon}}\frac{\sin r}{r}\,dr
\le \varepsilon e^{-t/\varepsilon}.
$$
对 $0<\varepsilon\le1$、$t\ge\varepsilon\log(1/\varepsilon)$，右端不超过 $\varepsilon^2$。但 $t=0$ 时已把原本为零的慢初值抬高 $\varepsilon I$，仍有一阶误差。如果既要求零时刻相容又要保留二阶外部精度，还需把慢初层本身配进近似，不能只改常数初值。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 代入图 $q_\varepsilon(x)$ 得切向速度 $q_\varepsilon'(x)f(x,q_\varepsilon(x))$；快方程给的速度是 $-a k(x)$。两者相减，除以原方程中快时间系数后的图残差是
$$
R_{q,\varepsilon}(x)=a k(x)+(h'(x)+\varepsilon k'(x))f(x,h(x)+\varepsilon k(x)).
$$
由于 $f$ 有界且对 $y$ 有统一 Lipschitz 界，$h',k,k'$ 都有界，故
$$
|R_{q,\varepsilon}(x)-[a k(x)+h'(x)f_0(x)]|
\le\varepsilon\bigl(H L_y\|k\|_\infty+M\|k'\|_\infty\bigr)
$$
对每个 $x$ 成立。若 $R_{q,\varepsilon}$ 一致为 $O(\varepsilon)$，在固定 $x$ 令 $\varepsilon\downarrow0$，就有 $a k(x)+h'(x)f_0(x)=0$。因为 $a>0$，这等价于式（5.1）的 $k=g$，所以在这一类试探图中一阶改正是唯一的。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 写 $P=\begin{pmatrix}p&q\\q&r\end{pmatrix}$。矩阵方程依次给 $4r=1,\ 4q-5r=0,\ 4p-10q=1$，所以
$$
P=\begin{pmatrix}33/32&5/16\\5/16&1/4\end{pmatrix}.
$$
$p>0$、$\det P=41/256>0$，故 $P$ 正定。由 $\lambda_{\max}(P)\le\operatorname{tr}P=41/32$，可取 $\alpha=16/41$。在快时间方程 $u'=-Au$ 中，从 $u=(1,1)^{\mathsf T}$ 出发，$Au=(2,-3)^{\mathsf T}$，所以欧氏范数平方的导数为 $-2\langle u,Au\rangle=2>0$。共同度量中的衰减与这个欧氏瞬态不冲突。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** $A(x)$ 的反对称部分在 $A^{\mathsf T}+A$ 中抵消，故 $A^{\mathsf T}+A=2\operatorname{diag}(2,4)\succeq4I$，可取 $\alpha=2$。$|f|\le2$，$L_x=L_y=1$ 可由 $\sin$、$\tanh$ 的导数界得到；$h'(x)=(-\sin x,\cos x)^{\mathsf T}$，所以 $H=1$，从而 $L_0=2$。若 $z$ 解 $\dot z=\sin z+\tanh(\cos z)$、$z(0)=x_0$，定理给出
$$
\begin{aligned}
\|y(t)-h(x(t))\|&\le e^{-2t/\varepsilon}\|y_0-h(x_0)\|
       +\varepsilon(1-e^{-2t/\varepsilon}),\\
|x(t)-z(t)|&\le\varepsilon e^{2t}\bigl(\|y_0-h(x_0)\|/2+t\bigr).
\end{aligned}
$$
旋转耦合没有降低这个共同二次型给出的收缩率。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 两个矩阵的非对角部分平方为零，所以指数的展开在这一部分的一次项结束。按先 $A_1$ 再 $A_2$ 的顺序，一周期的矩阵为
$$
e^{-A_2}e^{-A_1}=e^{-2}\begin{pmatrix}1&c\\c&1+c^2\end{pmatrix}.
$$
去掉因子 $e^{-2}$ 后，迹是 $2+c^2$，行列式为 $1$，故较大的特征值是 $(2+c^2+c\sqrt{c^2+4})/2=(c+\sqrt{c^2+4})^2/4$。它随 $c>0$ 严格增加，在 $c=e-e^{-1}$ 时等于 $e^2$，所以所求范围为 $c>e-e^{-1}$。此时沿相应特征方向每个周期增长，而各 $A_i$ 的两个特征值都是 $1$。这反驳的是“逐个稳定就能在任意切换下衰减”，不是式（6.2）：若存在共同的 $P,\alpha$，把引理 6.2 的估计在两段上相乘，就会给出一周期范数不超过 $e^{-2\alpha}<1$，与增长矛盾。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 快解为 $y(t)=e^{-At/\varepsilon}y_0$。利用 $\int_0^t e^{-As/\varepsilon}ds=\varepsilon A^{-1}(I-e^{-At/\varepsilon})$，
$$
x(t)=x_0+\varepsilon b^{\mathsf T}A^{-1}(I-e^{-At/\varepsilon})y_0.
$$
慢约化解是 $z(t)=x_0$。对固定 $t>0$，矩阵指数按命题 6.4 的度量趋零，所以 $(x(t)-z(t))/\varepsilon\to b^{\mathsf T}A^{-1}y_0$。当右侧非零且数据固定时，真实误差不能比一阶小；若它是零，误差只剩 $\varepsilon$ 倍的指数小尾项。即使 $y_0\ne0$，快偏差在慢速度所能读到的方向上也可能彼此抵消。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** $x(t)=t$，故在 $0\le t\le1$ 时有 $\varepsilon\dot y=-t^2y$，从而 $y(t)=\exp(-t^3/(3\varepsilon))$。对 $0<\varepsilon\le1/3$，首次达到 $e^{-1}$ 的时间为 $(3\varepsilon)^{1/3}\le1$。它与 $\varepsilon$ 的比是 $3^{1/3}\varepsilon^{-2/3}$，会趋于无穷。这不是系数太大或无界造成的，而是起点的回复率为零，式（6.2）没有可能取统一的正下界 $\alpha$；正是这个下界在定理中给出了 $\varepsilon$ 级的层厚。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 快解为 $y=d e^{-t/\varepsilon}$，$F_\varepsilon=0$，冻结驱动是 $k(s)=d^2e^{-2s}/(1+d^2e^{-2s})$。由于
$$
\frac{d}{ds}\log(1+d^2e^{-2s})=-2k(s),
$$
可得 $\Delta=\tfrac12\log(1+d^2)$、$B(s)=\tfrac12\log(1+d^2e^{-2s})$，精确慢解为
$$
x(t)=x_0+\frac{\varepsilon}{2}\log\frac{1+d^2}{1+d^2e^{-2t/\varepsilon}}.
$$
这里 $D_y f(x,0)=0$，但当 $d\ne0$ 时 $\Delta>0$。固定的非零层幅持续时间虽短，整个非线性驱动在快时间上的积分是常数量级，故在慢时间上确实有一阶位移。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** $h=0$，所以 $g=0$、$F_\varepsilon(x)=\ell x$，且 $\Delta=b^{\mathsf T}A^{-1}y_0$、$B(s)=b^{\mathsf T}A^{-1}e^{-As}y_0$。利用 $y(t)=e^{-At/\varepsilon}y_0$ 和慢方程的积分因子，直接得到
$$
x(t)=e^{\ell t}x_0+\varepsilon b^{\mathsf T}(A+\varepsilon\ell I)^{-1}
                  (e^{\ell t}I-e^{-At/\varepsilon})y_0.
$$
这里 $(A+\varepsilon\ell I)^{-1}$ 存在，由命题 6.4 的 $P$ 与 $\ell\ge0$，且它的 $P$ 算子范数不超过 $1/\alpha$。复合近似的公式只需将上述逆矩阵换为 $A^{-1}$。由
$$
(A+\varepsilon\ell I)^{-1}-A^{-1}
=-\varepsilon\ell(A+\varepsilon\ell I)^{-1}A^{-1},
$$
逆矩阵的误差是 $O(\varepsilon)$。固定时窗里 $e^{\ell t}I-e^{-At/\varepsilon}$ 有界，因此原式与复合式相差 $O_T(\varepsilon^2)$。这证明不要求 $f$ 全局有界；它只针对这一可独立求解的线性模型。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 因为 $Dh=0$，$g=0,\ F_\varepsilon=1$。令 $a_0=2+\sin x_0\ge1$，冻结后的快偏差是 $d e^{-a_0 s}$，驱动为 $k(s)=d e^{-a_0s}/(1+d^2e^{-2a_0s})$。从 $\frac{d}{ds}\arctan(d e^{-a_0s})=-a_0 k(s)$ 得
$$
\Delta=\frac{\arctan d}{a_0},\qquad
X_{\mathrm{c}}(t)=x_0+t+\frac{\varepsilon}{a_0}
              \bigl(\arctan d-\arctan(d e^{-a_0t/\varepsilon})\bigr).
$$
故 $X_{\mathrm{c}}(0)=x_0$，且 $\dot X_{\mathrm{c}}(0)=1+d/(1+d^2)$，与原系统两项都吻合。只取修正外解 $Z(t)=x_0+\varepsilon\Delta+t$，则初值和初速度对一般非零 $d$ 都不同；外解的精度适用于初始层已消退之后。这里 $A$ 随 $x$ 变化，复合式一般不等于精确解。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** $f_0(x)=\sin x$，$g(x)=-\tfrac12\sin x$，所以 $F_\varepsilon(x)=\sin x-\tfrac{\varepsilon}{2}\cos x\sin x$。在 $x_0=0$ 冻结时，$h_0=0$、$d_0=\pi/2$，故 $k(s)=\sin((\pi/2)e^{-2s})$。用 $u=(\pi/2)e^{-2s}$ 换元得
$$
\Delta=\frac12\int_0^{\pi/2}\frac{\sin u}{u}\,du ,
$$
在 $u=0$ 用连续值 $1$。严格凹性使 $\sin u>2u/\pi$ 在 $0<u<\pi/2$ 成立，且同一区间有 $\sin u<u$。分别积分即得 $1/2<\Delta<\pi/4$。若直接按小偏差线性化，得到的是上界 $\pi/4$，不是本例实际的位移系数。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 由 $P$ 范数中的冻结收缩性，$\|k(s)\|\le L_y\|d_0\|_P e^{-\alpha s}$，故 $\Delta$ 和 $B(s)$ 都是 $O(\varepsilon)$，一致于 $s\ge0$。乘上 $\varepsilon$ 后，改起点和尾项均只有二阶。令 $Z_0$ 解同一个修正慢方程，但从 $x_0$ 启动，则 $\|Z-Z_0\|\le e^{LT}\varepsilon\|\Delta\|=O_T(\varepsilon^2)$。定理 7.1 于是给 $\sup_{0\le t\le T}\|x(t)-Z_0(t)\|=O_T(\varepsilon^2)$。

快跟踪要检查 $w(0)=y_0-q_\varepsilon(x_0)$。若 $y_0=h(x_0)$，则 $w(0)=-\varepsilon g(x_0)$，一般只是一阶；若按修正图准备到 $O(\varepsilon^2)$，则 $w(0)$ 已是二阶。保留式（7.6）推导中的初值因子，可写成 $\|w(t)\|_P\le e^{-\alpha t/(2\varepsilon)}\|w(0)\|_P+C\varepsilon^2$。故后者从起点就是二阶，而前者一般要等到 $t\ge (2\varepsilon/\alpha)\log(1/\varepsilon)$ 才能保证同阶。因 $q_\varepsilon$ 有统一 Lipschitz 界，改为与 $q_\varepsilon(Z_0(t))$ 比较也保持上述结论。

</div>


## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** 平衡的二次式为 $x^2-cyx-y=0$，根为 $x_\pm=(cy\pm\sqrt{c^2y^2+4y})/2$。对小正 $y$ 展开平方根，得到 $x_\pm=\pm\sqrt y+(c/2)y+O(y^{3/2})$。代回 $F_x=cy-2x$，在正支路取 $-\sqrt{c^2y^2+4y}<0$，在负支路取其相反数，故正支路吸引，负支路排斥。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 换元后有 $(\varepsilon K/L)X'=-a Ls-b K^2 X^2$。三个系数须相等，即 $\varepsilon K/L=aL=bK^2$。由 $K=\sqrt{aL/b}$ 得 $L^3=\varepsilon^2/(ab)$，从而
$$
L=(\varepsilon^2/(ab))^{1/3},\qquad
K=(a\varepsilon/b^2)^{1/3}.
$$
两尺度严格正，除以公因子得到 $X'=-s-X^2$。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 代入 $-t=k\varepsilon^{2/3}$，得 $0\le e\le\varepsilon^{1/3}/(4k)$，而 $h=\varepsilon^{1/3}\sqrt k$，故 $0\le e/h\le1/(4k^{3/2})$。在内层变量中 $s=-k$，重标误差 $X-\sqrt k$ 至多 $1/(4k)$。当 $k$ 大时，相对误差小；仍令 $k\varepsilon^{2/3}$ 小于外层的固定初始尺度，便能同时处于近折叠区域和准静态小误差区域。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 误差方程 (8.5) 不因初值改变。下屏障 $0$ 的右边值严格向上，上屏障 $U=\varepsilon/(4(-t))$ 处的误差导数不超过零，而 $U'>0$。只要初值在闭屏障之间，包括恰在端点的情形，解向前都不可能穿出去，所以结论照旧。依固定 $y$ 分析，负支路 $x=-\sqrt y$ 的线性化为 $2\sqrt y/\varepsilon>0$，偏离在近邻被放大，不是一条吸引支路。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 在 $[-t_0,-\eta]$ 上，$-t\ge\eta$，(8.4) 给 $\sup e\le\varepsilon/(4\eta)$，所以对固定 $\eta$ 一致趋零。若 $\eta=\varepsilon^\gamma$，绝对误差上界为 $\varepsilon^{1-\gamma}/4$，相对误差上界为 $\varepsilon^{1-3\gamma/2}/4$。所以 $0<\gamma<2/3$ 可推出相对跟踪，$\gamma=2/3$ 只给常量级界，$\gamma>2/3$ 甚至不给一个变小的界。这并不是说单凭上界已证明后两种情形误差一定大。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 若 $s\in[-1,0]$ 且 $X_R=5/4$，右边 $-s-X_R^2\le1-(5/4)^2<0$。所以从不超过 $5/4$ 的初值出发，轨迹不可能向上穿过这个常值屏障，特别 $X_R(0)\le5/4$。同样取 $R\to\infty$ 得 $X_*(0)\le5/4$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 在 $[0,1]$，原方程的右边不低于 $-1-X^2$，且 $X_*(0)\ge1/2$。比较解 $Y(s)=\tan(\arctan(1/2)-s)$ 在 $[0,1]$ 有限，所以 $X_*\ge Y$，而 $X_*$ 自身不增，故解有限且可过 $1$，于是 $s_*>1$。另一方面，只要解尚存在就有 $X_*(s)\le B_0-s^2/2$。到 $s_0=\sqrt{2(B_0+1)}$ 时，若还存在，则已不超过 $-1$。令 $Z=-X_*$，从此 $Z\ge1$、$(1/Z)'\le-1$，故至多再坚持一单位时间。这也涵盖了在 $s_0$ 之前就发散的情形。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 在单零点附近，$u_*(s)=u_*'(s_*)(s-s_*)+o(|s-s_*|)$、$u_*'(s)=u_*'(s_*)+o(1)$，且 $u_*'(s_*)\ne0$。两式相除得 $X_*(s)\sim1/(s-s_*)=-1/(s_*-s)$。任何由同一 Riccati 比值表示获得的单零点发散，都同时在分子和分母含相同的非零导数因子，故首项系数不依赖初值；发散时刻本身却可以依赖初值。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 在 $s<0$，下屏障 $H(s)=\sqrt{-s}/2$ 的导数为 $-1/(4\sqrt{-s})$，而代入方程右边得到 $-s-H^2=3(-s)/4>0$，所以新解在 $H$ 之上。导数上界 $-s$ 又保证它在每个有限的 $[-R,0]$ 上向上有界。原来的 $X_R$ 也在这个下屏障之上。两解差的绝对值乘以 $\exp(-\int(X_R+\widetilde X_R))$ 随时间变化，在 $[-R,-1]$ 上这因子不超过 $\exp(-\int_{-R}^{-1}\sqrt{-v}\,dv)$。初始差至多 $O(\sqrt R)$，故到 $-1$ 已趋零，之后两解仍非负、差不增，到零也趋零。任意早于零的固定紧区间可用同样估计。两个零点处的初值于是都趋向 $X_*(0)$，再用命题 9.2 的线性首次过零连续性，得到同一首发散常数。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 令 $L=(\varepsilon^2/(ab))^{1/3}$、$K=(a\varepsilon/b^2)^{1/3}$，重标方程为 $X'=-s-X^2$。在 $t=-t_0$，冻结正平衡为 $\sqrt{a t_0/b}$，除以 $K$ 正是 $\sqrt{t_0/L}$，所以缩放初态为 (9.1) 的 $R=t_0/L\to\infty$。由 (9.5) 的论证，原时间延迟为
$$
L(s_*+o(1))=\varepsilon^{2/3}(ab)^{-1/3}(s_*+o(1)).
$$
相应的扫动参数为 $-aL(s_*+o(1))=-\varepsilon^{2/3}a^{2/3}b^{-1/3}(s_*+o(1))$。它为负，意思是轨迹越过了静态折叠参数 $y=0$；若报越过的正距离，应取其绝对值。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** $a^2/(2\varepsilon)=4$，因此最小幅度 $e^{-4}$。由对称二次积分，正侧返回在 $s=2$。相位增量 $\omega(2-(-2))/\varepsilon=3\cdot4/(1/2)=24$，与半径是否增长无关。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 置 $R/r_0=2$，式 (10.3) 给 $s_R=\sqrt{\varepsilon}\sqrt{\kappa^2+2\log 2}$。现在进入幅度的衰减因子 $e^{-\kappa^2/2}$ 本身不随 $\varepsilon$ 变，所以正侧距离是 $O(\sqrt\varepsilon)$；固定 $a>0$ 时最小幅度指数小，退出点趋向 $a$ 而非零。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** $\log(1/r_0)=3/(2\varepsilon)$，故 $s_R=\sqrt{1+3}=2$，对每个 $\varepsilon>0$ 都成立。取 $r_0=1$ 时只须补回负侧积分的收缩，$s_R=1$；新增的指数小初值需要再补 $3/2$ 的正增益积分。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 对 $s\ge0$ 有 $J(s)=\int_{-1}^0u\,du+\int_0^s u^2\,du=-1/2+s^3/3$。返回解 $s=(3/2)^{1/3}$；当放大为 $e$ 倍时，要使 $J(s)=\varepsilon$，故 $s=(3/2+3\varepsilon)^{1/3}$。两解都是正侧唯一解，因为 $J$ 严格递增。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 第一种在 $s=a$ 返回阈值。第二种从 $0$ 起满足 $r(s)=\varepsilon e^{s^2/(2\varepsilon)}$，当 $0<\varepsilon<1$ 时求得 $s_R=\sqrt{2\varepsilon\log(1/\varepsilon)}$。令 $x=1/\varepsilon$，有 $\log x/x\to0$，故 $s_R/a\to0$。两种初值在 $s=0$ 的大小分别为 $e^{-a^2/(2\varepsilon)}$ 和 $\varepsilon$，不在同一尺度。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** 式 (11.2) 在 $s=-a$ 时指数为零，积分为零，给 $1/q(-a)=1/q_0$。记倒数为 $v$，对右端按 Leibniz 法则求导得 $v'=-(2s/\varepsilon)v+2/\varepsilon$，故 $q'=-v'/v^2$ 在 $s=-a$ 等于 $-2q_0(a+q_0)/\varepsilon<0$，也就是径向方程的右端。若 $q_0=0$，原方程唯一解是 $q\equiv0$，倒数不存在。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 在 $0\le s\le1$，$a^2-s^2\ge3$，故 $0<q(s)\le3e^{-3/\varepsilon}$，特别是 $q(1)\to0$。在 $s=3$ 已离开阈值 $a=2$ 的任意固定小邻域，代入定理 11.2 的第二段（例如 $\gamma=1/2,M=4$）给 $q(3)\to3$。前者的极限并不是冻结正平衡 $1$。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** $\xi=0$，初值项的极限为 $1/q_0=1$，左右积分端点各为 $1/a=1/2$。倒数极限为 $2$，故 $q(a)\to1/2$。误删左端后倒数只得 $3/2$，错误地报 $2/3$；虽然中段可忽略，但从初始端出发的窄段不能一并删掉。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 过渡曲线为 $Q(\xi)=1/(1+2e^{-2\xi})$。令 $Q=1/2$ 得 $e^{-2\xi}=1/2$，故 $s_*=1+(\varepsilon/2)\log 2+o(\varepsilon)$。修正项严格为正，充分小时首次达到阈值在 $1$ 之后；这也与 $Q(0)=1/3$ 相符。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 此时 $\varepsilon q'=2sq-2\gamma q^2$。令 $u=\gamma q$，则 $\varepsilon u'=2su-2u^2$ 且 $u(-a)=\gamma q_0$。定理 11.2 给外区 $q(s)\to s/\gamma$，定理 11.3 给过渡极限
$$
\frac{a/\gamma}{1+(1+a/(\gamma q_0))e^{-2a\xi}}.
$$
$\gamma$ 改变饱和幅度平方，也通过 $a/(\gamma q_0)$ 改变过渡曲线的水平位置；进入与退出的慢参数主阶仍由 $a$ 决定。

</div>


## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** 平稳权为 $\pi_0=b/(a+b)$、$\pi_1=a/(a+b)$，所以 $\overline f=\pi_0 f_0+\pi_1 f_1$。第零行是 $a(h_1-h_0)=f_0-\overline f=a(f_0-f_1)/(a+b)$，故 $\delta:=h_1-h_0=(f_0-f_1)/(a+b)$。再由 $\pi h=0$ 得 $h_0=-\pi_1\delta$、$h_1=\pi_0\delta$；第一行于是也成立。这个差的符号对应本章写的是 $Qh=f-\bar f$，并不是其负号版本。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** 向量 $f-\overline f$ 是两状态生成矩阵的特征向量，特征值 $-(a+b)$（若向量为零，等式仍然成立）。所以由快生成矩阵，条件均值 $\mathbb E_i[f_{J_s^\varepsilon}-\overline f]=e^{-(a+b)s/\varepsilon}(f_i-\overline f)$。从 $0$ 积到 $T$，
$$
\mathbb E_i(X_T^\varepsilon-x_T)=
 \frac{\varepsilon}{a+b}(1-e^{-(a+b)T/\varepsilon})(f_i-\overline f).
$$
这是一阶 $O(\varepsilon)$ 的偏差；（12.2）给均方根 $O(\sqrt\varepsilon)$，并不因为偏差小就也降到 $O(\varepsilon)$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 平稳速度方差是 $\pi_0\pi_1\Delta^2$。按前题的条件期望，自相关的协方差为 $\pi_0\pi_1\Delta^2 e^{-(a+b)|s|/\varepsilon}$。故积分方差除以 $\varepsilon$ 为
$$
2\pi_0\pi_1\Delta^2\int_0^{T/\varepsilon}(T-\varepsilon r)e^{-(a+b)r}\,dr
\ \longrightarrow\ \frac{2T ab\Delta^2}{(a+b)^3}.
$$
最后一步可把被积函数在 $r>T/\varepsilon$ 设零，再用控制收敛。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 取 $Q=0$、$f_0=0,f_1=1$，选择平稳律 $\pi=(1/2,1/2)$ 得平均速度 $1/2$。但从状态零出发始终处在它，慢位置恒为 $x_0$，和平均轨迹在时间 $T$ 相差 $T/2$，与 $\varepsilon$ 无关，所以不满足（12.2）。即使改选某一个单状态的平稳律，也只能匹配相应的起始状态，无法覆盖另一状态。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 写 $\overline v=\pi_0v_0+\pi_1v_1$，平均方程是 $\dot x=\overline v\sin x$。在 $(0,\pi)$ 内分离变量，得
$$
x_t=2\arctan\bigl(e^{\overline v t}\tan(x_0/2)\bigr).
$$
这个式子对任意有限 $t$ 仍在 $(0,\pi)$，且当 $\bar v=0$ 给常值。取练习 12.1 中驱动换成 $v_0,v_1$ 后得到的归一化常量 $h_i^0$，令 $h(x,i)=h_i^0\sin x$，便满足 Poisson 方程。它及导数 $h_i^0\cos x$ 均有界。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** $\pi_0=\pi_1=1/2$，由（12.1）得 $h_1-h_0=-1/\lambda$。两种跳跃在平稳权下的总速率为 $\lambda$，故 $D=\lambda(1/\lambda)^2=1/\lambda$。$A=0$ 时 $C_T=TD=T/\lambda$，和例题 12.2 的精确方差除以 $\varepsilon$ 之极限一致。这里一个结论证明分布收敛，另一个直接核对方差数值。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 由练习 12.1，$h_1-h_0=-\Delta/(a+b)$。两个方向的正确子跳跃平方相同，其平稳速率权的和为 $\pi_0a+\pi_1b=2ab/(a+b)$。所以 $D=2ab\Delta^2/(a+b)^3$。在无反馈的慢方程中，$C_T=TD$，正好是练习 12.3 算出的方差系数。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 在（13.2）中置 $r=T-s$，得到
$$
C_T=D\int_0^T e^{-2\gamma r}\,dr
=D\frac{1-e^{-2\gamma T}}{2\gamma}.
$$
$\gamma\downarrow0$ 时，被积因子一致趋于一，给 $C_T\to DT$。对任何正的 $\gamma$，旧扰动在传播到终点的过程中被衰减，故 $D>0$ 时方差严格小于无反馈的 $DT$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 对任意 $\zeta=(\zeta_1,\zeta_2)$，
$$
\zeta^{\mathsf T}C_T\zeta
=d_0\int_0^T(\zeta_1v_1 e^{-\gamma_1r}+\zeta_2v_2 e^{-\gamma_2r})^2\,dr .
$$
若为零，连续的括号在全区间为零。看 $r=0$ 的值与导数，因为 $\gamma_1\ne\gamma_2$，必有 $\zeta_1v_1=\zeta_2v_2=0$；又两分量 $v_i$ 均非零，所以 $\zeta=0$。故 $C_T$ 正定且秩二。虽然每一时刻只输入沿 $v$ 的扰动，不同年龄的扰动经过不同衰减后会覆盖两个方向。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 若所有 $b_i$ 相同，则右端 $b-\bar b=0$，归一化的正确子 $h$ 恒零，故 $D=0$。若 $D=0$，其定义中各项非负，而每个 $\pi_i>0$，所以对所有 $q_{ij}>0$ 的边须 $h_j=h_i$。不可约性把这种相等传至所有状态，因此 $h$ 为常数，$Qh=0$，这等价于所有 $b_i=\bar b$。

</div>


## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 平稳律为 $(b,a)/(a+b)$。设 $\delta_b=b_1-b_2$，则 $f_1=a\delta_b/(a+b)$，而第一条 Poisson 方程为 $a(h_2-h_1)=f_1$。所以两方向跳跃增量的外积皆为 $\delta_b\delta_b^{\mathsf T}/(a+b)^2$，平稳跳转权重之和为 $2ab/(a+b)$。故 $D=2ab\,\delta_b\delta_b^{\mathsf T}/(a+b)^3$，秩至多一，非零时恰为一。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** $u^{\mathsf T}Du$ 是以 $\pi_i q_{ij}$ 加权的 $[u^{\mathsf T}(h_j-h_i)]^2$ 之和。若为零，沿每条正率边的 $u^{\mathsf T}h$ 不变，由不可约性全状态常数，故 $u^{\mathsf T}f=Q(u^{\mathsf T}h)=0$。反过来，若该投影为零，则 $u^{\mathsf T}h$ 属于 $Q$ 的核，仍为常数，所有平方项为零。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 正确子表示中鞅的期望为零，端点之差至多 $2\max_i|h_i|$，得到上界。两态时中心化空间一维，$Qf=-(a+b)f$。从状态 $i$ 开始有 $\mathbb E_i f_{J_u^\varepsilon}=e^{-(a+b)u/\varepsilon}f_i$，故均值为 $\sqrt\varepsilon f_i(1-e^{-(a+b)t/\varepsilon})/(a+b)$。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 由上题的条件均值及平稳性，协方差函数为 $v e^{-s|t-u|/\varepsilon}$。在时间方形上积分并乘 $\varepsilon^{-1}$，对角线零测，利用两半对称得
$$
\operatorname{Var}W^\varepsilon(t)
=\frac{2v}{s}\left[t-\frac{\varepsilon}{s}(1-e^{-st/\varepsilon})\right].
$$
极限为 $2vt/s$。因 $v=ab(b_1-b_2)^2/s^2$，这正是习题 14.1 的 $D$ 乘时间。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 新过程为 $\varepsilon^{1/2-\gamma}W^\varepsilon$。若 $\gamma<1/2$，路径范数按紧性有界于概率意义下，乘趋零的常数后在一致范数中依概率趋零。若 $\gamma>1/2$，取 $u$ 使 $u^{\mathsf T}Du>0$ 和固定 $t>0$。投影 $u^{\mathsf T}W^\varepsilon(t)$ 趋于无零点原子的正态律。对任意固定 $R$，其绝对值不超过 $R\varepsilon^{\gamma-1/2}$ 的概率趋零：先用固定正半宽比较，再令该半宽降到零。因此该时刻放大的投影不紧，路径律也不紧。

</div>


## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 共同的常数项在相减时完全抵消，所以每个 $\varepsilon$ 下 $Z^\varepsilon=W^\varepsilon$。$A(t)=0$，故极限为 $D^{1/2}B_t$，核为 $(t\wedge s)D$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** $\Phi(t,u)=e^{-\lambda(t-u)}$，故 $t\ge s$ 时核为
$$
D\int_0^s e^{-\lambda(t+s-2u)}du
=\frac{D}{2\lambda}\bigl[e^{-\lambda(t-s)}-e^{-\lambda(t+s)}\bigr].
$$
取 $t=s\to\infty$ 得 $D/(2\lambda)$。这只在先取极限后描述极限过程，不说明原快慢模型的稳态和尺度极限可交换。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** $\cos(\pi/2)=0$ 且解唯一，故 $x_t\equiv\pi/2$；$A(t)=-\sin(\pi/2)=-1$，因此 $dZ_t=-Z_t\,dt+\sqrt D\,dB_t$。原驱动的非线性在平方根尺度下只通过轨道上的一阶导数保留；Taylor 余项在有限窗消失，确定线性漂移作用于 Brownian 输入，结果仍是高斯。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 积分方程的输入从 $W^\varepsilon$ 改为 $z_0^\varepsilon+W^\varepsilon$，仍在一致范数下依分布收敛并有紧的范数。Gronwall 与 Taylor 界照样给零余项。对极限输入用线性映射 $\mathcal T$，确定的常量初值给出 $\Phi(t,0)z_0$，这是新增均值；加确定路径不改变协方差。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** $A^2=0$，故 $\Phi(t,u)=I+(t-u)A$。将第二列的外积积分，得到
$$
C(t)=\begin{pmatrix}
t^3/3&t^2/2\\
t^2/2&t
\end{pmatrix}.
$$
其行列式 $t^4/12$ 在 $t>0$ 为正，所以秩二，尽管 $D$ 的秩仅为一。原因是不同注入时刻的同一噪声方向经过传播后指向不同方向。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** 写 $A(\theta)=\int_0^\theta a(\sigma)\,d\sigma$，则 $U_\theta=A(\theta)X$，故
$$
P B(x)=D X(x)X(x)\int_0^P a(\theta)A(\theta)\,d\theta=0,
$$
因为后一个积分为 $(A(P)^2-A(0)^2)/2=0$。设 $\Psi_X^t$ 为 $X$ 的自治流，真实轨道是 $\Psi_X^{\varepsilon A(\theta)}(x_0)$，对 $\theta$ 求导直接验证原方程，允许 $A$ 减小（此时沿自治流倒走）。$A(P)=0$ 便使一圈映射恰好恒等，不仅仅是它的二阶项为零。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 对冻结的 $(u,v)$，$U_\theta=(1-\cos\theta,\sin\theta\,\tanh u)$。由于只有第二场分量随状态变化，
$$
D F_\theta\,U_\theta
=(0,\cos\theta\,\operatorname{sech}^2u(1-\cos\theta)).
$$
平均 $\cos\theta$ 为零、$\cos^2\theta$ 为 $1/2$，故 $B=(0,-\tfrac12\operatorname{sech}^2 u)$。直接求原轨道得 $u(\theta)=u_0+\varepsilon(1-\cos\theta)$。代入第二分量的整圈增量，
$$
v(2\pi)-v_0
=\varepsilon\int_0^{2\pi}\cos\theta\,\tanh\bigl(u_0+\varepsilon(1-\cos\theta)\bigr)\,d\theta
=-\pi\varepsilon^2\operatorname{sech}^2 u_0+O(\varepsilon^3).
$$
最后一步按 $u_0$ 展开一次，零阶余弦积分为零，余项统一有界，所得首项正是 $2\pi\varepsilon^2 B$ 的第二分量。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 命题 16.1 的展开不使用零均值，直到把一阶积分设为零的那一步。因此一般情形的真实周期映射为
$$
x+\varepsilon P\overline F(x)+\varepsilon^2 P B(x)+O(\varepsilon^3).
$$
对自治场 $\varepsilon\overline F+\varepsilon^2 C$，一圈的中途位移先写成 $\varepsilon\theta\overline F(x)+O(\varepsilon^2)$。将它代入状态依赖的 $\overline F$，得到周期映射
$$
x+\varepsilon P\overline F(x)+\varepsilon^2
  \bigl(P C(x)+\tfrac12P^2 D\overline F(x)\,\overline F(x)\bigr)+O(\varepsilon^3).
$$
这里 $C$ 只需有界且 Lipschitz，就可把 $C(x(\theta))$ 换成 $C(x)$ 而在总误差中付出 $O(\varepsilon^3)$；下式定义的 $C$ 在原假设下满足它。两式比较给
$$
C=B-\tfrac12P D\overline F\,\overline F.
$$
直接令 $C=B$ 会重复计入自治平均场在一圈中因状态已移动而产生的二阶效应。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 若 $F_{P-\theta}=F_\theta$，由零均值
$$
U_{P-\theta}=-\int_{P-\theta}^P F_\sigma\,d\sigma=-U_\theta.
$$
而 $D F_{P-\theta}=D F_\theta$，所以式（16.2）的被积场在时间反射下变号，一圈平均为零。这个论证只给二阶抵消。

若 $F_{P-\theta}=-F_\theta$，令 $z(\theta)$ 为前半圈的轨道。后半圈设 $x(\theta)=z(P-\theta)$，在中点两式连续接上，且 $x'(\theta)=-\varepsilon F_{P-\theta}(x(\theta))=\varepsilon F_\theta(x(\theta))$。由解唯一，这就是后半圈轨道。因此 $x(P)=z(0)$，即整圈精确回到初值。第二种不是仅改变配对时的积分符号，而是确实把前半圈轨道按反方向重走。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 在长度 $P$ 的一个周期内，$F$ 的原函数为 $U_\tau^F=P\,U_{\tau/P}^G$。在式（16.2）用 $\theta=\tau/P$ 换元，得到 $B_F=P B_G$。若仍用 $s=\varepsilon^2\tau$ 作慢时间，则有效方程为 $dy/ds=P B_G(y)$。也可先把快时间改为 $\theta=\tau/P$，得到 $dx/d\theta=(\varepsilon P)G_\theta(x)$，故一周期问题的真正小参数是 $\eta=\varepsilon P$。用 $G$ 应用定理 16.2，在其二阶时间 $s'=\eta^2\theta=\varepsilon^2P\tau$ 上，近似方程为 $dy/ds'=B_G(y)$，对任一固定的 $s'$ 区间，误差为 $O(\eta)$。由此即使 $P$ 随参数变化，只要 $\varepsilon P\le1$ 且趋零，这个改钟表述的界仍只依赖 $G$ 与所取的 $s'$ 区间。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 原函数是 $A_1=\sin\theta,A_2=1-\cos\theta$，故 $\mathcal A_{12}=\int_0^{2\pi}\sin^2\theta\,d\theta=\pi$。由式（17.2），$B=[X_1,X_2]/2$。对所给场，$[X_1,X_2]=\partial_y$。直接求解得 $x(\theta)=x_0+\varepsilon\sin\theta$，$y'=\varepsilon\sin\theta(x_0+\varepsilon\sin\theta)$。一圈的 $x$ 增量为零，而 $y$ 增量为 $\pi\varepsilon^2$，恰是 $2\pi\varepsilon^2 B$ 的纵向分量；此例中的二阶读数正好等于整圈精确变化。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** $M_X^2=M_Y^2=0$，故单阶段矩阵分别为 $I+\varepsilon M_X,I+\varepsilon M_Y,I-\varepsilon M_X,I-\varepsilon M_Y$。作用从左往右依次进行，写成矩阵乘积时较晚的矩阵在左，所以整圈为
$$
(I-\varepsilon M_Y)(I-\varepsilon M_X)(I+\varepsilon M_Y)(I+\varepsilon M_X)
=\begin{pmatrix}
1-\varepsilon^2&-\varepsilon^3\\
\varepsilon^3&1+\varepsilon^2+\varepsilon^4
\end{pmatrix}.
$$
二阶项为 $\varepsilon^2\operatorname{diag}(-1,1)$，正是 $\varepsilon^2(M_YM_X-M_XM_Y)$。若把矩阵乘积顺序按时间顺写到另一侧，符号便会写反；这里以 $X$ 先作用于初始列向量固定顺序。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 改起始相位只沿同一闭合原函数路径换起点，并把整个路径平移到新起点坐标为零；线积分中变化的常数乘 $\int a_j=0$，故面积不变。将所有系数同时否定则使每个 $A_i$ 和 $dA_j$ 都变号，两个符号相消，面积也不变。倒放给新的原函数 $-A_i(P-\theta)$，积分 $\int A_i^{\rm new}(\theta)a_j(P-\theta)\,d\theta$ 中只多一个负号，故面积全反号。由式（17.2），二阶场在前两种操作下不变，在第三种下反号。几何上，两个坐标同时取负是在各二维平面转半圈，保留取向；倒放改变的是绕行取向。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** $A_1=\sin\theta,A_2=1-\cos\theta,A_3=\sin\theta+(1-\cos2\theta)/2$。有 $\mathcal A_{12}=\int\sin^2\theta\,d\theta=\pi$；$\mathcal A_{13}=\int\sin\theta(\cos\theta+\sin2\theta)\,d\theta=0$，因为不同整数频率在整周期正交且同频正余弦也正交。对 $\mathcal A_{23}$，展开 $(1-\cos\theta)(\cos\theta+\sin2\theta)$；除 $-\cos^2\theta$ 外各项整圈积分都为零，所以 $\mathcal A_{23}=-\pi$。代入式（17.2）得
$$
B=\tfrac12\bigl([X_1,X_2]-[X_2,X_3]\bigr)=\tfrac12[X_1+X_3,X_2].
$$
第二个频率这次没有形成任何非零交叉面积项，所以只在原函数图形中可见，二阶漂移不读它。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 记横坐标初值为 $x$。第一小环保持横坐标，给纵向增量 $\varepsilon(f(x+\varepsilon)-f(x))$。沿 $X$ 移到 $x+\varepsilon$ 后，反向小环减去 $\varepsilon(f(x+2\varepsilon)-f(x+\varepsilon))$；最后沿 $-X$ 返回，并不再改变纵坐标。因此精确的合成增量为
$$
-\varepsilon\bigl(f(x+2\varepsilon)-2f(x+\varepsilon)+f(x)\bigr)
=-\varepsilon^3 f''(x)+O(\varepsilon^4).
$$
展开用 $f$ 在该初值附近的 $C^3$ 性。三阶系数恰在 $f''(x)=0$ 时为零；在固定正步长下，精确增量为零的条件则是这里的二阶有限差分为零，未必等同于单点的二阶导数为零。若 $f$ 在所经历的区间仿射，两种抵消同时成立；若 $f(x)=x^2$，精确值为 $-2\varepsilon^3$。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** 此时 $X_0=-A'(R)/A(R)$，故系数公式分子为零而分母为正，$\lambda=0$。从任何 $s=-R$ 的这一点出发，初值唯一性都把后续轨迹限制在同一个 $X_*(s)$ 上。早期起点对一般初值带只留下指数小的影响，但这个选择是精确位于所选轨迹上，并不是再做一次近似。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** $A'/A+\sqrt R=-1/(4R)+O(R^{-5/2})$，而 $B'/B+\sqrt R\sim2\sqrt R$。代入比例，
$$
\lambda\sim\frac{A(R)}{8R^{3/2}B(R)}
       \sim\frac{e^{-4R^{3/2}/3}}{16\pi R^{3/2}}.
$$
它是正的小量。由 $s_\lambda-s_*=-\lambda/A'(-s_*)^2+O(\lambda^2)$，极点略早。指数衰减中的指数没有改变，另有一个由恰从静态平衡进入产生的 $R^{-3/2}$ 前因子。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 对每个阈值，距同一个原时间极点 $t_p=\varepsilon^{2/3}s_\lambda$ 的时间差是 $\varepsilon/D_i+O(\varepsilon^{5/3}/D_i^3)$。故
$$
t_{D_2}-t_{D_1}
=\varepsilon\left(\frac1{D_1}-\frac1{D_2}\right)
+O\!\left(\varepsilon^{5/3}(D_1^{-3}+D_2^{-3})\right).
$$
首项确实为正，较深的负阈值更晚到达。两个时间使用同一条轨迹的同一个 $t_p$，相减时把初值移位从原式中完全消掉，并非只把指数误差估得较小。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 对 $X_0$ 微分系数比值，分子用 Wronskian 化简，得
$$
\frac{d\lambda}{dX_0}=-\frac1{(B'(R)+X_0 B(R))^2}<0 .
$$
设 $W_\lambda(z)=A(z)+\lambda B(z)$，在零点 $z=-s_\lambda$ 有 $W_\lambda B'-W_\lambda' B=1$。因 $W_\lambda=0$，得到 $B/W_\lambda'=-1/(W_\lambda')^2$。隐函数求导给 $ds_\lambda/d\lambda=B/W_\lambda'<0$，两重负号说明 $X_0$ 增大时极点后移。这是对简单零点的小初值变化给的精确方向，不需要比较两个渐近余项。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 写 $t=c_t\varepsilon^{2/3}s$、$x=c_x\varepsilon^{1/3}X$。要得到两个系数均为一的负号方程，需 $c_x=\beta c_t^2$ 且 $\alpha c_t c_x=1$，故
$$
c_t=(\alpha\beta)^{-1/3},\qquad c_x=\beta^{1/3}\alpha^{-2/3}.
$$
固定过去时刻的正平衡入射尺度在换元下仍为 $X_0$ 与 $\sqrt R$ 同阶。主延迟为 $c_t\varepsilon^{2/3}s_*$。缩放阈值为 $D/(c_x\varepsilon^{1/3})$，所以换回时间后提前量为 $\varepsilon c_t c_x/D=\varepsilon/(\alpha D)$。这是端点读数的首个修正，有限进入的偏差仍指数小。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解。** 将时间换成 $u=t-c\varepsilon^{2/3}$ 后，$-t+c\varepsilon^{2/3}=-u$，仍为无偏原型；初始深度仅改动 $O(\varepsilon^{2/3})$，保有固定正范围及初值倍数条件。无偏的 $u_D/\varepsilon^{2/3}$ 趋于 $s_*$，换回 $t_D/\varepsilon^{2/3}$ 则趋于 $s_*+c$。因此 $O(\varepsilon^{2/3})$ 的加性误差与首项同阶，不能保证无偏的极点常数不变。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解。** 不管振荡多快，一致界是 $b_\varepsilon=\varepsilon$，故
$$
\left|t_D-\left(\varepsilon^{2/3}s_*-\varepsilon/D\right)\right|
\le\varepsilon+O(\varepsilon^{5/3}/D^3+\varepsilon^{2/3}e^{-c_0/\varepsilon})
$$
对固定 $D$ 成立。这保证首项不变，只给相对于包含阈值修正的公式有 $O(\varepsilon)$ 误差。定理完全没使用振荡的周期性或平均零，所以不能单靠它声称 $o(\varepsilon)$；进一步抵消需要另外证明。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解。** 由于 $x=\varepsilon^{1/3}X$，余项除以 $\varepsilon^{2/3}$ 后是 $\gamma\varepsilon^{1/3}X^3$，所以 $X'=-s-X^2+\gamma\varepsilon^{1/3}X^3$。在下降条带内 $|x|\le D$，由 $|\gamma x^3|\le|\gamma|D\,x^2$，若 $|\gamma|D\le1/2$ 就满足比较要求（$\gamma=0$ 不用这一限制）。在定理的初值匹配下，固定 $D>0$ 的离开时刻仍满足 $t_D/\varepsilon^{2/3}\to s_*$。这里没得到 cubic 扰动对于次阶阈值读数的公式。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解。** 将 $R$ 固定成 $L$，有 $A'(L)+X_*(-L)A(L)=0$。因此恰从 $X_*(-L)+\eta$ 出发时，
$$
\lambda=-\frac{\eta A(L)}
 {B'(L)+(X_*(-L)+\eta)B(L)}
$$
是一个与 $\varepsilon$ 无关的非零小量（分母在 $\eta$ 足够小时为正）。因为 $B(-s_*)\ne0$，混合解在原本的 $s_*$ 不为零；其近处首零点 $s_\lambda$ 不等于 $s_*$。同一极点展开仍说明 $s_D\to s_\lambda$，但固定的小偏差不会因 $\varepsilon\to0$ 自动消失。定理 19.2 明确要求进入时的重标值趋于 $X_*(-L)$，排除了这种反例。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解。** 斜率估计给 $d(1/Y)/dt\le-1/(2\varepsilon)$。对充分小的 $\varepsilon$，$Y$ 从 $M\varepsilon^{1/3}<D$ 增长，到阈值时 $1/Y$ 由 $1/(M\varepsilon^{1/3})$ 降到 $1/D$，所以至多耗时
$$
2\varepsilon\left(\frac1{M\varepsilon^{1/3}}-\frac1D\right)
=\frac{2\varepsilon^{2/3}}M-\frac{2\varepsilon}{D}.
$$
这是从一个内层取样点开始、用较松的平方项下界得到的单侧保证，既不是从真实极点回推的时间，也没有匹配的另一侧估计。余项还会改变开始下降的时刻，故不能从这一上界读取精确的 $-\varepsilon/D$ 次阶系数。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1。** 若 $\nabla H(z_h(t_0))=0$，未扰动向量场在该点为零，过该点的恒轨道与 $z_h$ 有相同初值；常微分方程解的唯一性会迫使 $z_h$ 恒定，矛盾。$J\nabla H(z_0)$ 与 $\nabla H(z_0)$ 垂直且都非零，故指定线段横截轨道。沿该线用向量 $\nabla H(z_0)$ 求方向导数，$H$ 的导数为 $|\nabla H(z_0)|^2>0$，因此它可作局部坐标。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2。** $F=-\gamma y^2$，所以 $M=-\gamma\int_{\mathbb R}y_h(t)^2\,dt<0$。非平凡力学同宿轨道不可能 $y_h\equiv0$，积分又有限且严格为正。符号与相位无关，有一致的负界，故定理 20.1 排除继续该同宿段得到的两支在所考察截面相交；不能只凭这个积分排除未被纳入的其他全局回返。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3。** 因 $J^T=-J$，沿旧轨道
$$
\nabla H(z_h)\cdot J\nabla K(z_h)
=-\nabla K(z_h)\cdot J\nabla H(z_h)
=-\frac d{dt}K(z_h(t)).
$$
两端都趋同一个 $p$，所以积分是 $-[K(p)-K(p)]=0$，没有相位依赖。一阶函数恒零，没有简单根，故这一判据本身不给出横截相交。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4。** $F=Ay_h(t)\cos(\omega(t+s))$。展开余弦加法公式后，含 $\cos(\omega t)$ 的积分因 $y_h$ 为奇而为零，剩下
$$
M(s)=-A\sin(\omega s)\int_{\mathbb R}\dot x_h(t)\sin(\omega t)\,dt
=A\omega\sin(\omega s)\int_{\mathbb R}x_h(t)\cos(\omega t)\,dt .
$$
最后一步分部积分，边界项由 $x_h(t)\to0$ 消去。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5。** 在新积分中令 $u=t+\tau$，得到 $\widetilde M(s)=\int F(z_h(u),u+s-\tau)\,du=M(s-\tau)$。函数的根整体平移 $\tau$，根的导数不变。因而简单性和是否有这样的局部横截根都与轨道计时起点无关。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1。** 设 $u=\operatorname{sech}t,\ v=\tanh t$，有 $u'=-uv,\ v'=u^2,\ u^2+v^2=1$。于是 $x_h''=\sqrt2u(v^2-u^2)=\sqrt2u(1-2u^2)=x_h-x_h^3$。代入能量得 $H=u^2v^2-u^2+u^4=0$，且 $(x_h,y_h)$ 两端都趋零。未扰动方程在 $(x,y)\mapsto(-x,-y)$ 下保持不变，故负环即正环两分量同时取负。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2。** 耗散的能量项是 $-\gamma y_h^2$，翻转 $y_h$ 不改变它。外力能量项 $Ay_h\cos(\omega(t+s))$ 则整体反号。因此去掉推力后两支的 $M$ 都为 $-4\gamma/3<0$，对全部相位均离零有正距离；充分小非零扰动下，继续的主截面分支不相交。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3。** 记 $C=4\gamma/(3\sqrt2\pi)$、$c=\pi/2$，则门槛是 $C\cosh(c\omega)/\omega$。小频率时为 $C/\omega$ 的主项，大频率时为 $Ce^{c\omega}/(2\omega)$ 的主项。对其对数求导得 $c\tanh(c\omega)-1/\omega$；置 $v=c\omega$，驻点满足 $v\tanh v=1$。左边在正半轴严格递增，从零到无穷，所以恰有一个解；导数在其前负、后正，故这是唯一最小点。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4。** 只需把（21.2）的相位换为 $\theta=\omega s+\varphi$。当 $A=2A_{\rm crit}$，正环满足 $\sin\theta=1/2$，即 $\theta=\pi/6,5\pi/6$（模 $2\pi$）；负环满足 $\sin\theta=-1/2$，即 $\theta=7\pi/6,11\pi/6$。对应 $s=(\theta-\varphi)/\omega$（模 $T=2\pi/\omega$）。这四个相位上的 $\cos\theta$ 都非零，故每个根都是简单根。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5。** 两支函数为 $\pm A\sqrt2\pi\omega\sin(\omega s)/\cosh(\pi\omega/2)$，根为 $s=0,T/2$（模 $T$），在两个根处余弦为 $\pm1$，根皆简单。于是对小的非零扰动，两支均有相应的横截同宿交点。驱动可写成来自 $K(x,y,t)=-Ax\cos(\omega t)$ 的时间依赖 Hamiltonian 向量场，但不再自治。沿旧轨道求 $K$ 的完整时间导数时还要加 $\partial_t K$，故不能用两端 $K$ 相消来推出这个 Melnikov 函数为零。

</div>

## 第二十二章　单摆周期的小振幅展开与分界对数渐近

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

线性极限周期为 $\pi$，到四阶的近似为

$$
T_2=\pi\left(1+\frac1{16}+\frac9{1024}\right)=\frac{1097\pi}{1024}.
$$

归一化余项上界为 $k^6/(1-k^2)=(1/64)/(3/4)=1/48$。因为所有遗漏项为正，绝对周期误差满足 $0\le T-T_2\le\pi/48$。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

记 $I_n$ 为 $\sin^{2n}$ 的积分。将 $\sin^{2n-1}v$ 与 $\sin v\,dv$ 分部积分，端点项为零，得

$$
I_n=(2n-1)(I_{n-1}-I_n),\qquad I_n=\frac{2n-1}{2n}I_{n-1}.
$$

从 $I_0=\pi/2$ 起，

$$
I_1=\pi/4,\quad I_2=3\pi/16,\quad I_3=5\pi/32,\quad I_4=35\pi/256.
$$

二项系数 $b_3=5/16,\ b_4=35/128$，乘积分的归一化系数 $2I_n/\pi=b_n$ 后得到 $25/256$ 与 $1225/16384$。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

正弦展开给出

$$
k=A/2-A^3/48+O(A^5),\quad
k^2=A^2/4-A^4/48+O(A^6),\quad
k^4=A^4/16+O(A^6).
$$

代入 $1+k^2/4+9k^4/64+O(k^6)$，

$$
1+\frac{A^2}{16}+\left(-\frac1{192}+\frac9{1024}\right)A^4+O(A^6)
=1+\frac{A^2}{16}+\frac{11A^4}{3072}+O(A^6).
$$

如果直接用 $k=A/2$，二阶项正确，但四阶项会错写为 $9/1024$，遗漏了 $-1/192$。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

令 $u=\sin v$，则 $du=\cos v\,dv$，被积式化为 $(1-\cos v)/\sin v=\tan(v/2)$。原积分为

$$
[-2\log\cos(v/2)]_0^{\pi/2}=\log2.
$$

基准积分 $\operatorname{arsinh}(1/\delta)=\log(2/\delta)+o(1)$，而真积分 $K(k)=\log(4/\delta)+o(1)$。乘以周期因子 $4/\omega$，遗漏有限常数使真实周期与基准近似之差趋于 $4\log2/\omega$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

能量缺口缩为 $\Delta/16$，其平方根缩为原来的 $1/4$。两次周期的差为

$$
\frac4\omega\left[
\log\frac{4\sqrt2\omega}{\sqrt{\Delta/16}}
-\log\frac{4\sqrt2\omega}{\sqrt\Delta}+o(1)\right]
=\frac4\omega\log4+o(1).
$$

故后一次周期比前一次长的时间趋于 $(8/\omega)\log2$。固定角振幅时 $k$ 不变，周期恰为 $4K(k)/\omega$，所以频率从 $\omega$ 加倍到 $2\omega$ 会使周期精确减半。

</div>

## 第二十三章　慢变谐振子的作用量与长时间相位近似

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

将 $I=(X^2+Y^2)/2$ 求导，

$$
\dot I=X(\omega Y+aX)+Y(-\omega X-aY)=a(X^2-Y^2).
$$

另外

$$
(XY)'=X(-\omega X-aY)+Y(\omega Y+aX)=\omega(Y^2-X^2).
$$

常频时 $\dot\omega=0$，所以 $a=0$，第一个等式给出 $\dot I=0$，作用量精确守恒；能量 $E=\omega_0 I$ 同样守恒。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

这里 $\Omega'=1$，故

$$
A_0=\sup_{[0,1]}\frac1{2(1+s)}=\tfrac12,\quad
\rho(s)=\frac1{2(1+s)^2},\quad
\rho'(s)=-\frac1{(1+s)^3}.
$$

所以 $B_0=1/2,B_1=1,M=e$。代入定理，

$$
|I(t)-I(0)|\le\varepsilon I(0)\left[\frac{e+1}{2}+e\right]
=\frac{3e+1}{2}\varepsilon I(0),\qquad 0\le t\le1/\varepsilon.
$$

Gronwall 粗界仅给 $e^{-1}I(0)\le I(t)\le eI(0)$，只证明作用量不至于无界，不证明误差随 $\varepsilon$ 消失；小误差来自积分抵消。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

实际频率 $\omega=\omega_0e^{\kappa\varepsilon t}$，相位为

$$
\Phi(t)=\frac{\omega_0}{\kappa\varepsilon}(e^{\kappa\varepsilon t}-1).
$$

初始归一化位置为 $X_0=\sqrt{\omega_0}q_0$，速度归一化值为零。因此

$$
q_{\rm app}(t)=q_0e^{-\kappa\varepsilon t/2}\cos\Phi(t),\qquad
p_{\rm app}(t)=-\omega_0q_0 e^{\kappa\varepsilon t/2}\sin\Phi(t).
$$

定理保证与真实解的归一化误差为 $O(\varepsilon\sqrt{\omega_0}|q_0|)$。若 $q_0\ne0$，初始能量非零，则

$$
\frac{E(S/\varepsilon)}{E(0)}
=\frac{\Omega(S)}{\Omega(0)}\frac{I(S/\varepsilon)}{I(0)}
=e^{\kappa S}(1+O(\varepsilon)).
$$

若 $q_0=0$，解恒为零，能量比没有定义。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

这里 $F=(1+\varepsilon t)^{-1/2}$，于是

$$
\dot F=-\frac{\varepsilon}{2}(1+\varepsilon t)^{-3/2},\qquad
\ddot F=\frac{3\varepsilon^2}{4}(1+\varepsilon t)^{-5/2}.
$$

所以

$$
\ddot q_{\rm app}+\omega^2 q_{\rm app}
=\frac{3\varepsilon^2}{4(1+\varepsilon t)^2}q_{\rm app}.
$$

由于 $\omega(0)=1,\ a(0)=\varepsilon/2$，初始速度为 $p_0-\varepsilon q_0/2$。残差为二阶，却已经有一阶初始速度偏差，且积分时间可以达到 $1/\varepsilon$ 量级。因而仅知残差的量级不能给出二阶统一误差。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

实际频率为 $\omega=\omega_0/(1+\varepsilon t)^2$，故

$$
F=(1+\varepsilon t)/\sqrt{\omega_0},\qquad
\ddot F=0,\qquad
\Phi(t)=\frac{\omega_0t}{1+\varepsilon t}.
$$

又有 $2\dot F\omega+F\dot\omega=0$，残差公式给出 $F(A\cos\Phi+B\sin\Phi)$ 为精确解。由 $q(0)=A/\sqrt{\omega_0}=q_0$，得 $A=\sqrt{\omega_0}q_0$。初始速度

$$
p_0=\frac{\varepsilon A}{\sqrt{\omega_0}}
+\sqrt{\omega_0}B
$$

给出 $B=(p_0-\varepsilon q_0)/\sqrt{\omega_0}$。与第三节相比，$A=X_0$ 不变，$B=Y_0-\varepsilon q_0/\sqrt{\omega_0}$，相差一阶慢变修正。

</div>

## 第二十四章

[回到本章习题](24_nonlinear_action_period_and_parameter_derivatives.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** $\int_0^1\sqrt{1-u^2}\,du$ 是单位圆的四分之一面积，即 $\pi/4$。代入 $C_1=(4/\pi)(\pi/4)=1$ 得 $I=E/\sqrt\lambda$，而 $I_E=1/\sqrt\lambda$，所以 $T=2\pi/\sqrt\lambda$，与频率 $\sqrt\lambda$ 一致。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** $m=2$ 给 $I\propto E^{3/4}\lambda^{-1/4}$，$T\propto E^{-1/4}\lambda^{-1/4}$。固定 $\lambda$，把 $E$ 加倍，作用量乘 $2^{3/4}$、周期乘 $2^{-1/4}$；固定 $E$ 把 $\lambda$ 加倍，二者都乘 $2^{-1/4}$。四次阱在同一形状下振幅越大，周期反而越短。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 由 $\dot q=p$、$\dot p=-\partial_qV$ 与齐次性，
$$
 (qp)'=p^2-q\partial_qV=2E-2(m+1)V .
$$
轨道闭合使左端在一周期的时间平均为零，所以 $\langle V\rangle=E/(m+1)$。又 $\partial_\lambda V=V/\lambda$、$I_E=[(m+1)/(2m)]I/E$；相乘取负得 $I_\lambda=-I/(2m\lambda)$，正是 (24.4) 在固定能量时的偏导。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 在零点的冻结运动是 $q(t)=\sqrt{2E}\cos(t+\phi)$，此时 $I=E$。由 (24.3)，
$$
 \left.\frac{dE}{d\lambda}\right|_{I,\,0+}
   =\langle q^4\rangle=4E^2\cdot\frac38=\frac32 I^2 .
$$
只需取右边的参数邻域；两转向点在 $\lambda=0$ 处都非退化，所以冻结积分和定作用量曲线的右侧导数存在。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 写 $x=q/\lambda$，两转向点变为 $W(x)=E$ 的一对固定点，且 $dq=\lambda dx$。在 (24.1) 的两式中，除这个 $\lambda$ 之外其余项都不变。所以 $I_\lambda=I/\lambda$、$T=\lambda T(E,1)$。由 (24.2)，冻结平均为 $-2\pi I/(\lambda T)$。这表达了一个周期内位置变化的时间权重，不能只对允许的位置区间做等权平均。

</div>

## 第二十五章

[回到本章习题](25_adiabatic_invariance_in_slowly_varying_single_wells.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1** 冻结流保持 $H_\lambda(z)$ 并保持 $\lambda$，所以 $\{C(H_\lambda(z),\lambda),H_\lambda\}=0$。添加项不改 $\{U,H_\lambda\}=h$。$C$ 和其固定 $z$ 的偏导，在相同的紧区域上都有界，故新修正的时间导数仍由 $\ddot\lambda$ 和 $\dot\lambda^2$ 两个二阶小因子控制，结论不变。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2** 固定起点正能量，$m=2$ 的能量倍率为 $2^{1/3}(1+O(\varepsilon))$。幅度由 $A=(4E/\lambda)^{1/4}$ 得倍率 $2^{-1/6}(1+O(\varepsilon))$；冻结角频率为 $2\pi/T=E/[(3/4)I]$，而 $I/I(0)=1+O(\varepsilon)$，故频率倍率是 $2^{1/3}(1+O(\varepsilon))$。势阱更硬时，能量可以上升而幅度同时变小。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3** 因 $\dot\lambda=0$ 在两端成立，此时 $I=J$。但 $|J(S/\varepsilon)-J(0)|\le (S/\varepsilon)\sup|\dot J|=O(\varepsilon)$，并未再多得到一阶。仅知道 $|\dot J|\le C\varepsilon^2$ 不够，因为函数 $\varepsilon^2t$ 本身就能在长度 $S/\varepsilon$ 的区间上累积到 $S\varepsilon$。若要更细的实际端点估计，需要额外的抵消论证。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4** $\partial_\lambda V=q^4\le V/\lambda_-$，所以 $|\dot E|\le|\dot\lambda|E/\lambda_-$。对固定 $E(0)>0$ 应用两个方向的指数界，得到
$$
 E(0)e^{-M/\lambda_-}\le E(t)\le E(0)e^{M/\lambda_-},
 \qquad M=\int_0^S|\Lambda'(s)|\,ds.
$$
而 $V\ge q^2/2$，故 $|q|,|p|$ 均由上界控制。这既补足了定理的环带假设，也保证解在所需有限区间内可延拓。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5** 写 $\alpha=(m+1)/(2m)$。由 (24.4) 和 $\dot E=(\dot\lambda/\lambda)V$，
$$
 \frac{d}{dt}\log I
 =\frac{\dot\lambda}{\lambda}\left(\alpha\frac VE-\frac1{2m}\right)
 =-\frac{\dot\lambda}{4m\lambda E}\,\dot W,
 \qquad W=qp .
$$
最后一步使用 $\dot W=2E-2(m+1)V$；这条恒等式对实际慢变轨道也逐点成立。于是修正量的导数只剩 $W$ 乘以 $\dot\lambda/(4m\lambda E)$ 的导数；$W$ 有界，且该系数的导数含 $\ddot\lambda$ 或 $\dot\lambda(\dot\lambda,\dot E)$，在紧正环带上一致为 $O(\varepsilon^2)$。

</div>

## 第二十六章

[返回第二十六章](26_two_level_avoided_crossing_and_weber_scattering.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

左端瞬时最低能态趋于 $e_1$，右端瞬时最低能态趋于 $e_2$。$g=0$ 时矩阵始终对角，所以从左端 $e_1$ 出发，右端仍是 $e_1$（至多差相位）。固定 $g>0$ 且 $\varepsilon\downarrow0$，由定理 26.1，固定基保持概率趋零，末态主要为 $e_2$，即跟随最低能支。以能隙 $\Delta=2g$ 与裸能级差斜率 $v=2a$ 表示保持概率，是 $\exp[-\pi\Delta^2/(2\varepsilon v)]$。它不是右端最低能态的概率，后者在理想无限扫频中为其补数。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

由 $f'=-i\tau f-i\lambda h$ 微分，
$f''=-if-i\tau f'-i\lambda h'$。用 $h'=-i\lambda f+i\tau h$，交叉项 $-\tau\lambda h$ 与 $+\lambda\tau h$ 抵消，留下 $f''=-(\tau^2+\lambda^2+i)f$。$z'=e^{i\pi/4}\sqrt2$、$(z')^2=2i$，故 Weber 系数为 $1/2-i\lambda^2/2-z^2/4$，即 $\nu=-i\delta$。先对 $h'=-i\lambda f+i\tau h$ 微分则出现 $+ih$，其余计算同样消掉交叉项，最后得到 $h''+(\tau^2+\lambda^2-i)h=0$。虚常数来自时间依赖的对角项，不是额外吸收。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

右端归一化解有 $f=e^{-i(\tau^2/2+\delta\log(\sqrt2\tau))}(1+O(\tau^{-2}))$。只乘 $e^{i\tau^2/2}$ 后，前因子为 $e^{-i\delta\log(\sqrt2\tau)}$。当 $\delta>0$，沿 $\tau_n=e^{2\pi n/\delta}/\sqrt2$ 取极限为 $1$，沿 $\widetilde\tau_n=e^{(2\pi n+\pi)/\delta}/\sqrt2$ 则为 $-1$。因此虽然模可以收敛为一，复系数本身并不收敛；需要 (26.3) 的对数部分。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

由题给恒等式和 $\Gamma(-i\delta)=\overline{\Gamma(i\delta)}$，
$$
 |\beta|^2=\frac{4\pi}{\lambda^2}e^{-\pi\delta}
            \frac{\delta\sinh(\pi\delta)}{\pi}
          =2e^{-\pi\delta}\sinh(\pi\delta)=1-e^{-2\pi\delta},
$$
其中 $\lambda^2=2\delta$。再用 $1/\Gamma(i\delta)=i\delta+O(\delta^2)$，得 $\beta/\lambda\to-i\sqrt\pi\,e^{-i\pi/4}=\sqrt\pi\,e^{-3i\pi/4}$。这个相位是第 26.3 式的当前约定下的值；变动定相不会改变 $|\beta|^2$。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

将 (26.2) 两式取共轭，令 $\widetilde f=-\bar h,\ \widetilde h=\bar f$，逐式得到 $i\widetilde f'=\tau\widetilde f+\lambda\widetilde h$、$i\widetilde h'=\lambda\widetilde f-\tau\widetilde h$。两列内积为 $-\bar f\bar h+\bar h\bar f=0$，范数相同；行列式为 $|f|^2+|h|^2$，归一化后为一。以两列组成基本解 $F$，若右端去相位极限为 $I$，则左端去相位极限就是 $S_\lambda^{-1}$，其第二列由第一列的上述共轭变换唯一给定。取伴随便能还原完整的 $SU(2)$ 矩阵。

</div>

## 第二十七章

[返回第二十七章](27_coherent_double_pass_phase_and_finite_window_bounds.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

由初值问题唯一性，$U_-(R,-R)=XU_+(R,-R)X$。又 $P_-=X P_+X$，代入 (27.3) 后中间的 $X^2=I$ 抵消，得到 $S_-(R)=XS_+(R)X$。理想情况下
$$
 S_-=\begin{pmatrix}\bar\alpha&\beta\\-\bar\beta&\alpha\end{pmatrix},\quad
 S_+^{-1}=\begin{pmatrix}\bar\alpha&\bar\beta\\-\beta&\alpha\end{pmatrix}.
$$
两者相等当且仅当 $\beta=\bar\beta$，也就是在本相位约定中 $\beta$ 是实数（包括 $\beta=0$）。这不是一般的反扫恒等式。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

令中段矩阵 $G=P_-(-R)D(\varphi)P_+(R)^*$，实验室基的总矩阵是 $U_-(R,-R)\,G\,U_+(R,-R)$。从左乘 $P_-(R)^*$、从右乘 $P_+(-R)$，得到
$$
 P_-(R)^* U_- P_-(-R)\,D(\varphi)\,P_+(R)^*U_+P_+(-R)
 =S_-(R)D(\varphi)S_+(R).
$$
外端因子都是对角单位模：对确定的固定基入射态，它只乘一个整体相位；对某一个固定基出射投影，也只乘一个相位。两者都不改该振幅的模方，所以无需读出外端的相位。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

写 $\sin^2(\varphi/2+\arg\beta)=[1-\operatorname{Re}(e^{i\varphi+2i\arg\beta})]/2$。高斯特征函数给 $\mathbb E e^{i\varphi}=e^{i\varphi_0-\sigma^2/2}$；按 $2\pi$ 周期取模也不改变这个特征值。因而
$$
 \mathbb E P_{1\to2}
 =2p(1-p)\left[1-e^{-\sigma^2/2}\cos(\varphi_0+2\arg\beta)\right].
$$
$\sigma=0$ 恢复完全相干的条纹；$\sigma\to\infty$ 则只剩 $2p(1-p)$，相位起伏的条纹幅度按 $e^{-\sigma^2/2}$ 减小。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

对单窗，(27.5) 给未经去相位的演化误差至多 $\epsilon_\pm$，去相位用的因子幺正性不改范数。再加上两窗各自的截断误差 $C_\lambda/R$，以及中段误差 $\epsilon_D$。逐个替换乘积的三个因子，因其余幺正因子范数为一，得总振幅误差不超过 $2C_\lambda/R+\epsilon_++\epsilon_-+\epsilon_D$。将模方差写成模的差乘模的和，后一项不超过二，所以概率误差至多
$$
 4C_\lambda/R+2(\epsilon_++\epsilon_-+\epsilon_D),
$$
也可与概率的显然上界 $1$ 取较小者。这里 $\epsilon_\pm$ 是矩阵范数的积分而非任意一点的系数误差。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

$4p(1-p)\le1$ 当且仅当 $p=1/2$ 取等；正耦合下对应 $\lambda=\sqrt{\log 2/\pi}$。还必须使 $\sin^2(\varphi/2+\arg\beta)=1$，即 $\varphi=\pi-2\arg\beta$ 模 $2\pi$。这两项可以独立调节，因而理想双通过的确能完全翻转。相位完全随机时只能比较 $2p(1-p)$；最大值仍在 $p=1/2$，但只剩 $1/2$，不能由两次概率独立相乘来替代相干的完全翻转。

</div>


## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

从 $P^2=P$ 求导得 $P'P+PP'=P'$；左右同时乘 $P$，得到 $2PP'P=PP'P$，故 $PP'P=0$。左右乘 $Q=I-P$ 则得 $QP'Q=0$。因此
$$
 [K,P]=(P'P-PP')P-P(P'P-PP')=P'P+PP'=P'.
$$
在 $P'=0$ 的点，定义 $K=P'P-PP'$ 即为零。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

$P'=0$，于是 $K=0,X=0$；两个传播算子 (28.2)、(28.5) 满足完全相同的初值问题，故 $U_A=U_\varepsilon$，误差恒为零。此时 $W=I$，选定空间内 $H=\lambda I$，所以 (28.13) 精确成为 $U_\varepsilon(s)P=e^{-(i/\varepsilon)\int_0^s\lambda}P$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

令 $w(s)=v'(s)=(-\sin s,\cos s)^T$，则 $w'=-v$，$Q=ww^T$。$H$ 在 $v$ 上为零、在 $w$ 上为二，故选定 $\lambda=0$ 时谱隙 $g=2$，$R=Q/2$。$P'=wv^T+vw^T$，所以
$$
 K=wv^T-vw^T=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
 \qquad X=\tfrac12(wv^T+vw^T).
$$
也可直接在正交基 $(v,w)$ 中核对 $[H,X]=K$。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

在 $(v,w)$ 基下 $X$ 的非对角元均为 $1/2$，故其范数 $1/2$。求导得 $X'=ww^T-vv^T$，特征值 $\pm1$，故范数一。$K$ 是二维正交的直角转动生成矩阵，范数一。所以 (28.10) 给 $C_S\le1+(1+1/2)S=1+3S/2$，从而 (28.11) 的误差上界为 $\varepsilon(1+3S/2)$。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

$P(0)\psi_0=\psi_0$、$\|\psi_0\|=1$。由 (28.12)，余空间范数不超过 $\varepsilon C_S$，平方后得到 $\varepsilon^2C_S^2$。由于 $U_\varepsilon$ 酉且 $I-P(s)$ 为正交投影，该平方范数还不超过一。所以统一界可取 $\min(1,\varepsilon^2C_S^2)$；振幅的 $O(\varepsilon)$ 误差带来平方范数的 $O(\varepsilon^2)$ 上界。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

$\mathcal A=G^*G'$，方程解为 $T_{\mathcal A}(s)=G(s)^*G(0)$（直接求导核对）。实际空间输运的标架表达式为 $F(s)T_{\mathcal A}(s)=F_0G(s)G(s)^*G(0)=F_0G(0)=F(0)$，故原空间向量保持不变。也符合 $P'=K=0$ 从而 $W=I$ 的内禀定义。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

$\widetilde v(2\pi)=-\widetilde v(0)$，端点因子为 $e^{i\pi}=-1$；新连接为 $i(1/2+\sin^2(\theta/2))d\phi$，积分为 $i\pi+i2\pi\sin^2(\theta/2)$。在 (29.7) 中将端点相位 $i\pi$ 与积分里的新增 $i\pi$ 相消，仍得 $\exp[-i2\pi\sin^2(\theta/2)]$。若漏掉端点比较，会得到多一个负号的错误返回值。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

$\cos\theta=1/2$，故正向因子为 $e^{-i\pi/2}=-i$，反向积分符号相反，返回因子为 $e^{i\pi/2}=i$。二者乘积为一，因为沿反向路径的平行输运恰撤销原输运。这与 (29.9) 的直接计算一致。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

所给标架满足 $F'=KF$，且列在 $\operatorname{im}P(s)$ 内。于是 $F^*F'=F^*KF=F^*PKPF=0$。其坐标传播 $T_{\mathcal A}=I$，但实际输运返回矩阵为 $F(0)^*F(S)$，在闭合投影路径上这是一个酉比较矩阵，不必恒等。几何信息在这个标架中从连接矩阵转移到了端点比较因子。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

直和投影及 $K=[P',P]$ 均为两个块的直和，故 $W$ 和返回矩阵分别在两块中独立输运。在两条路径的初始单位向量作标架时，返回矩阵为对角矩阵，两个特征值分别为
$$
 e^{-i\pi(1-\cos\theta_1)},\qquad
 e^{-i\pi(1-\cos\theta_2)}.
$$
换任意初始正交标架只会以一个固定酉矩阵共轭该返回矩阵，因此这两个特征值（含重数）保持不变。

</div>


## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

对 $a=x,y$，微分 $P^2=P$ 得 $P_aP+PP_a=P_a$。左、右同时乘以 $P$，得 $2PP_aP=PP_aP$，故 $PP_aP=0$；同时乘 $Q=I-P$ 得 $QP_aQ=0$。于是 $P_a=PP_aQ+QP_aP$ 只有非对角块，$P_xP_y$ 与 $P_yP_x$ 两个非对角矩阵相乘均只有对角块（$PQ=QP=0$）。这样的乘积与 $P$ 交换，所以其差 $[P_x,P_y]$ 也与 $P$ 交换。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

在原点 $v=e_1$、$v_x=e_2$、$v_y=\mathrm i e_2$，$Q$ 为投向 $e_2$ 的投影。所以
$$
 v_x^*Qv_y-v_y^*Qv_x=\mathrm i-(-\mathrm i)=2\mathrm i .
$$
另一方面，
$$
 P_x=e_2e_1^*+e_1e_2^*=\begin{pmatrix}0&1\\1&0\end{pmatrix},
 \quad
 P_y=\mathrm i e_2e_1^*-\mathrm i e_1e_2^*
     =\begin{pmatrix}0&-\mathrm i\\\mathrm i&0\end{pmatrix}.
$$
直接相乘给 $[P_x,P_y]=2\mathrm i\operatorname{diag}(1,-1)$，与 $v=e_1$ 合同取二次型也是 $2\mathrm i$。两种方式得到相同曲率。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

令 $\chi=x^2+xy$，则 $v=e^{\mathrm i\chi}v_0$ 给 $A=\mathrm i(2x+y)$、$B=\mathrm i x$。因其为标量，交换子零，且 $\partial_xB-\partial_yA=\mathrm i-\mathrm i=0$。沿任意闭合路径，积分的连接为 $\mathrm i\oint d\chi=0$，坐标返回因子为 $e^0=1$。这也因为投影 $P=v_0v_0^*$ 始终常值，原先的连接只是变化的相位标架所产生。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

正向矩阵为 $T_h=I-h^2\Omega+O(h^3)$，反向矩阵因线性传播可逆而为 $T_h^{-1}=I+h^2\Omega+O(h^3)$。这里 $(h^2\Omega)^2=O(h^4)$，吸收到余项内。两者相减、除以 $h^2$，极限 $-2\Omega$。若 $\Omega=2\mathrm i$，即 $-4\mathrm i$。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

同一次内禀输运在新基点标架的矩阵为 $G_0^*T_hG_0$；由定理30.1，曲率亦为 $G_0^*\Omega G_0$。所以新展开是 $I-h^2G_0^*\Omega G_0+O(h^3)$，其中酉变换保持算子范数。返回矩阵和曲率分别仅作酉相似变换，迹由迹循环性不变，特征多项式由行列式的乘法性不变，故各自的特征值不变。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

此时 $g=e^{\mathrm i m\phi}$，故 $\bar gg'=\mathrm i m$，积分为 $2\pi\mathrm i m$，绕数为 $m$。按 (31.6) 的符号约定 $C(P)=-m$。球面取向反转使全局二形式积分变号，故整数改为 $m$；等价地，北半球的正向边界也会反转，绕数符号改变。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

由 $1-Z=2\sin^2(\theta/2)$、$X-\mathrm iY=e^{-\mathrm i\phi}\sin\theta$，在 $Z<1$ 的区域
$$
 v_S=\begin{pmatrix}
 (X-\mathrm iY)/\sqrt{2(1-Z)}\\
 \sqrt{(1-Z)/2}
 \end{pmatrix}.
$$
范数平方为 $(X^2+Y^2)/(2(1-Z))+(1-Z)/2$，用 $X^2+Y^2=1-Z^2$ 化简为 $(1+Z)/2+(1-Z)/2=1$。在南极 $Z=-1,X=Y=0$，该式为 $(0,1)^{\mathsf T}$，分母为二且根号自变量正。故在其邻域由光滑笛卡尔坐标函数和正实平方根构成光滑延拓。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

该纬圈的北球冠积分为 $\mathcal I_N=\mathrm i\pi(1-\cos(\pi/3))=\mathrm i\pi/2$，来自对 $\sin\theta$ 积分。整个球面积分为 $2\pi\mathrm i$，所以正向南球冠的积分为 $3\pi\mathrm i/2$。为了让它的边界仍沿给定纬圈的正向，取负向南球冠，则积分为 $\mathcal I_{-S}=-3\pi\mathrm i/2$。两者相差 $2\pi\mathrm i$，故
$$
 e^{-\mathcal I_N}=e^{-\mathrm i\pi/2}
 =e^{3\mathrm i\pi/2}=e^{-\mathcal I_{-S}}=-\mathrm i.
$$
这核对了有向曲面选择与同一返回相位相容。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

$P^*=P$ 蕴含 $\overline P$ 同样自伴；$(\overline P)^2=\overline{P^2}=\overline P$，复共轭是可逆反线性映射，保持像维数。因此 $\widetilde P$ 为秩一正交投影。由 (31.1)，$\widetilde{\mathcal F}=\overline{\mathcal F}$，而 $\mathcal F$ 为纯虚二形式，故等于 $-\mathcal F$。积分中分母 $2\pi\mathrm i$ 的约定固定不变，得到 $C(\widetilde P)=-C(P)$。对 (31.7) 的 $P$，整数为一，所以其共轭投影的整数为 $-1$。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

由于 $U_t$ 不依赖球面坐标，有 $(P_t)_x=U_t(P_0)_xU_t^*$、$(P_t)_y=U_t(P_0)_yU_t^*$。故
$$
 \operatorname{tr}(P_t[(P_t)_x,(P_t)_y])
 =\operatorname{tr}(U_t P_0[(P_0)_x,(P_0)_y]U_t^*)
 =\operatorname{tr}(P_0[(P_0)_x,(P_0)_y]).
$$
因此 $\mathcal F_t=\mathcal F_0$，比积分不变更强。若 $C(P_0)=1$，那么任何这类变换得到的投影仍有整数一，而常投影因导数零具有整数零，所以不可能变成常投影。

</div>
