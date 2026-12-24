# 第三十三章　原点附近的奇性怎样决定径向 Green 核的低质量极限

上一章从实积分构造了修正 Bessel 方程的两种独立解，并用大自变量渐近确定了它们的 Wronskian。对于径向边值问题，原点的行为与无穷远一样重要：一个解必须在中心保持有界，另一个解负责满足远端衰减条件。当质量参数趋零时，零阶和非零整数阶的情况又不同，前者留下对数奇性，后者给出一种幂次型核。本章严格计算小自变量渐近，并以已确定的 Wronskian 拼接径向 Green 核，比较无限半径和固定有限半径下的低质量行为。

## 33.1　衰减支在原点的两种奇性

沿用 (32.5) 的定义。为研究 $x\downarrow0$，在积分中令 $u=(x/2)e^t$。于是 $u$ 从 $x/2$ 走到无穷，$dt=du/u$，而
$$
       x\cosh t=u+\frac{x^2}{4u},\qquad
       \cosh(nt)=\tfrac12\left((2u/x)^n+(x/(2u))^n\right).
$$
因此对于 $n\ge1$，
$$
 \begin{aligned}
 x^n K_n(x)
 &=2^{n-1}\int_{x/2}^\infty
       e^{-u-x^2/(4u)}u^{n-1}\,du\\
 &\quad+\frac{x^{2n}}{2^{n+1}}\int_{x/2}^\infty
       e^{-u-x^2/(4u)}u^{-n-1}\,du .
 \end{aligned}
 \tag{33.1}
$$
零阶时两个幂项本来相同，公式简化为
$$
       K_0(x)=\int_{x/2}^\infty e^{-u-x^2/(4u)}\frac{du}{u}.
 \tag{33.2}
$$

**定理 33.1（小自变量主项）。** 对固定整数 $n\ge1$，
$$
         K_n(x)\sim 2^{n-1}(n-1)!x^{-n}
         \qquad(x\downarrow0).
 \tag{33.3}
$$
对 $n=0$，存在一个有限常数 $C_0$，使
$$
        K_0(x)=-\log x+C_0+o(1),\qquad
 C_0=\log2+\int_0^1\frac{e^{-u}-1}{u}\,du
               +\int_1^\infty\frac{e^{-u}}u\,du .
 \tag{33.4}
$$

**证明。** 在 (33.1) 的第一个积分中，把下端以下的被积函数延为零。对每个固定 $u>0$，当 $x\downarrow0$ 时它趋于 $e^{-u}u^{n-1}$，且由同一个函数控制。因 $n\ge1$，它在零与无穷远均可积，支配收敛给积分极限 $\Gamma(n)=(n-1)!$。第二个积分带系数后的绝对值不超过
$$
       \frac{x^{2n}}{2^{n+1}}\int_{x/2}^\infty u^{-n-1}\,du
       =\frac{x^n}{2n}\longrightarrow0 .
$$
得到 (33.3)。

对零阶，当 $0<x<2$，从 (33.2) 减去 $\int_{x/2}^1du/u=\log(2/x)$，再将剩余积分分成 $[x/2,1]$ 及 $[1,\infty)$ 两段。若将额外的 $e^{-x^2/(4u)}$ 因子换成一，整个积分改变的绝对值不超过
$$
 \int_{x/2}^\infty e^{-u}\frac{1-e^{-x^2/(4u)}}u\,du
 \le\frac{x^2}{4}\int_{x/2}^\infty\frac{du}{u^2}
 =\frac x2 .
$$
因此
$$
 K_0(x)-\log(2/x)
 =\int_{x/2}^1\frac{e^{-u}-1}{u}\,du
       +\int_1^\infty\frac{e^{-u}}u\,du+o(1).
$$
第一段被积函数在零附近有有限极限 $-1$，第二段因指数衰减可积。令 $x$ 趋零，得到 (33.4)。

结论中特意保留零阶对数的有限常数，而不只写 $K_0(x)\sim-\log x$。后面的 Green 核若涉及两个这样发散的项相减，能否证明常数抵消取决于此处控制了 $o(1)$ 的绝对误差。

## 33.2　原点的正则条件与 Wronskian 跳跃

考虑正半径 $r\in(0,\infty)$、质量参数 $\kappa>0$ 和整数 $n\ge0$ 的径向算子
$$
 \mathcal L_{n,\kappa}u
    =-u''-\frac1r u'+\left(\frac{n^2}{r^2}+\kappa^2\right)u .
 \tag{33.5}
$$
这是将普通的修正 Bessel 方程用 $x=\kappa r$ 换元后写成的形式。以下只研究此标量径向微分算子及其数学边值问题。定义
$$
 A(r)=I_n(\kappa r),\qquad B(r)=K_n(\kappa r).
$$
两函数满足 $\mathcal L_{n,\kappa}u=0$。由 (32.3)，$A$ 在原点附近有界；由定理33.1，$B$ 在原点附近发散。由 (32.10)，$A$ 在无穷远增长，$B$ 在无穷远衰减。根据链式法则和 (32.11)，它们对径向变量的 Wronskian 恰为
$$
     A(r)B'(r)-A'(r)B(r)
       =\kappa W[I_n,K_n](\kappa r)=-1/r .
 \tag{33.6}
$$

**定理 33.2（无限半径上的径向 Green 核）。** 若外力 $f$ 连续且支撑是 $(0,\infty)$ 的一个紧子集，则满足 $\mathcal L_{n,\kappa}u=f$、原点附近有界、无穷远趋零的唯一解为
$$
 \begin{aligned}
 G_{n,\kappa}(r,s)&=I_n(\kappa\min(r,s))K_n(\kappa\max(r,s)),\\
 u(r)&=\int_0^\infty G_{n,\kappa}(r,s) f(s)\,s\,ds .
 \end{aligned}
 \tag{33.7}
$$

**证明。** 对固定 $s$，该核在 $r<s$ 与 $r>s$ 分别为 $A(r)B(s)$ 与 $A(s)B(r)$，在两侧均满足齐次方程，并在 $r=s$ 连续。径向导数的右减左跳跃为 $A(s)B'(s)-A'(s)B(s)=-1/s$，所以
$$
   \mathcal L_{n,\kappa}^{(r)}G_{n,\kappa}(r,s)=\frac{\delta_s(r)}s
$$
在分布意义下成立。此处的 $1/s$ 与径向积分的权重 $s\,ds$ 相配，这说明不能把核直接与无权重 Lebesgue 测度混用。

更直接地，将积分解写成
$$
 u(r)=B(r)\int_0^r A(s)f(s)s\,ds
       +A(r)\int_r^\infty B(s)f(s)s\,ds.
$$
第一次微分时两个积分上端所贡献的项相消，第二次微分的源项由 (33.6) 给出 $-f$，所以 $\mathcal L_{n,\kappa}u=f$ 点态成立。因 $f$ 的支撑远离原点且有界，在较小 $r$ 处仅剩 $A(r)$ 的常数倍，故有界；在充分大 $r$ 处仅剩 $B(r)$ 的常数倍，故趋零。若有两个解，其差为全正轴上的齐次解，应是 $C_1A+C_2B$。由原点有界性及 $B$ 发散得 $C_2=0$，由无穷远衰减性及 $A$ 增长得 $C_1=0$，证明唯一性。

## 33.3　固定外半径的 Dirichlet 核

若将远端条件换为 $u(R)=0$，其中 $R>0$ 固定，则在外侧使用的齐次解可以由
$$
          B_R(r)=B(r)-\frac{B(R)}{A(R)}A(r)
 \tag{33.8}
$$
构造。因 $A(R)>0$，比值有意义；在 $r=R$ 它恰为零，而 $W[A,B_R]=W[A,B]$ 不变。

**推论 33.3（有限半径 Green 核）。** 对连续紧支撑于 $(0,R)$ 的 $f$，有界原点、零外端的解的核为
$$
 G_{n,\kappa}^{R}(r,s)=
 I_n(\kappa r_<)\left[
 K_n(\kappa r_>)-
 \frac{K_n(\kappa R)}{I_n(\kappa R)}I_n(\kappa r_>)
 \right],
 \quad r_<=\min(r,s),\ r_>=\max(r,s).
 \tag{33.9}
$$
核对 $0<r,s<R$ 严格为正。

**证明。** 以 $B_R$ 替换定理33.2 证明中的 $B$。源点仍由相同 Wronskian 给出导数跳跃 $-1/s$，在外端满足零值，在原点仍由正则支保持有界。齐次差在原点有界后仅剩 $A$ 的倍数，而 $A(R)>0$ 及零外端值迫使倍数为零，故唯一。由 (32.11)，
$$
       \left(\frac{K_n(x)}{I_n(x)}\right)'
         =-\frac1{x I_n(x)^2}<0.
$$
因为 $\kappa r_><\kappa R$，(33.9) 中的中括号等于 $I_n(\kappa r_>)$ 乘比值 $K_n/I_n$ 在两个自变量的正差。两个 $I_n$ 都为正，所以核为正。

对于固定 $r,s,\kappa>0$，让 $R\to\infty$，因为大变量下 $K_n/I_n$ 趋零，有限半径核收敛至 (33.7)。这再次验证无限远条件选中了正确的衰减支。

## 33.4　低质量极限中的零阶例外

**定理 33.4（固定点的低质量极限）。** 固定 $r,s>0$。当 $n\ge1$，全半径核满足
$$
 \lim_{\kappa\downarrow0}G_{n,\kappa}(r,s)
      =\frac1{2n}\left(\frac{r_<}{r_>}\right)^n.
 \tag{33.10}
$$
而在零阶有
$$
 G_{0,\kappa}(r,s)=-\log\kappa-\log r_>+C_0+o(1).
 \tag{33.11}
$$
若固定有限外半径 $R>\max(r,s)$，则低质量极限总有限：
$$
 \lim_{\kappa\downarrow0} G^R_{n,\kappa}(r,s)=
 \begin{cases}
 \dfrac1{2n}\left[
      \left(\dfrac{r_<}{r_>}\right)^n-
      \left(\dfrac{r_<r_>}{R^2}\right)^n
      \right],&n\ge1,\\[4pt]
 \log(R/r_>),&n=0.
 \end{cases}
 \tag{33.12}
$$

**证明。** 对正阶，用 (32.3) 和 (33.3) 分别代入 $I_n(\kappa r_<)$、$K_n(\kappa r_>)$ 的主项。幂次 $\kappa^n$ 与 $\kappa^{-n}$ 抵消，系数为 $2^{n-1}(n-1)!/(2^n n!)=1/(2n)$，给 (33.10)。零阶 $I_0(\kappa r_<)=1+O(\kappa^2)$，用 (33.4) 得 (33.11)，其中 $O(\kappa^2|\log\kappa|)=o(1)$，故余项仍为 $o(1)$。

有限半径核正阶的第二项
$$
 I_n(\kappa r_<)I_n(\kappa r_>)
                  \frac{K_n(\kappa R)}{I_n(\kappa R)}
$$
通过同样的主项替换，趋于 $\frac1{2n}(r_<r_>/R^2)^n$，给 (33.12) 第一行。零阶时，三个 $I_0$ 因子（包括分母）的相应比均为 $1+O(\kappa^2)$。因此两项各有
$$
 \begin{aligned}
 I_0(\kappa r_<)K_0(\kappa r_>)
        &=-\log\kappa-\log r_>+C_0+o(1),\\
 I_0(\kappa r_<)I_0(\kappa r_>)
        \frac{K_0(\kappa R)}{I_0(\kappa R)}
        &=-\log\kappa-\log R+C_0+o(1).
 \end{aligned}
$$
相减后发散对数与有限常数同时抵消，留下 $\log(R/r_>)$。

这些是固定正半径点的核值极限。它们并不自动给出全空间算子范数收敛，也未允许 $R$ 与 $1/\kappa$ 同时按任意比率趋无穷；那需要对空间区域和积分权重给出进一步统一估计。

## 33.5　习题

<div data-mb-exercise="ch33-ex01">

**33.1** 用 (32.3) 与 (33.3) 求 $I_n(x)K_n(x)$ 在 $x\downarrow0$ 的极限（整数 $n\ge1$），分别写出 $n=1,2$ 的结果。

</div>

<div data-mb-exercise="ch33-ex02">

**33.2** 利用 (33.4)，对固定 $a,b>0$ 求 $K_0(ax)-K_0(bx)$ 在 $x\downarrow0$ 的极限，并说明为什么仅知道 $K_0(x)\sim-\log x$ 不足以证明这个差值极限。

</div>

<div data-mb-exercise="ch33-ex03">

**33.3** 对第33.2节的核直接计算 $r=s$ 处径向导数的右减左跳跃，并说明为何在源积分中需要权重 $s\,ds$。

</div>

<div data-mb-exercise="ch33-ex04">

**33.4** 当 $n=2,r=1,s=2,R=4$ 时，求无限半径及有限半径 Green 核的低质量极限，并比较两者。

</div>

<div data-mb-exercise="ch33-ex05">

**33.5** 取零阶 $r=1,s=2$。说明无限半径核在 $\kappa\downarrow0$ 的发散主项；若固定 $R=4$，给出有限半径核的极限并解释为什么不能用前一个发散结论否定后一个有限极限。

</div>

[查看习题解答](SOLUTIONS.md#第三十三章)
