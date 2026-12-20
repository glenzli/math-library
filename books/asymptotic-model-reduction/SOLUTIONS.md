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
