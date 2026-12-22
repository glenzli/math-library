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
