# 第一百二十五章　超 Poincaré 不等式的积分判据与热半群范数估计

本章通过积分半群范数所满足的微分不等式，建立从超 Poincaré 不等式导出超有界性的充分判据，并给出多项式、次指数及带对数修正的指数型系数所对应的半群短时间范数估计。

## 125.1 半群范数的充分积分判据

沿用概率空间 $(X,\mu)$、非负自伴算子 $A$、对称保持常数的 Markov 半群 $P_t=e^{-tA}$ 和能量 $\mathcal E(f)=\|A^{1/2}f\|_2^2$。假设满足超 Poincaré 不等式

$$
\|f\|_2^2\le r\mathcal E(f)+\beta(r)\|f\|_1^2 .
$$

系数函数 $\beta$ 可在较大的 $r$ 不满足特定表达式；只要求不等式对下文所选正 $r$ 成立。

固定非零 $f\in L^1\cap L^2$，令 $u(t)=\|P_t f\|_2^2/\|f\|_1^2$，则 $t>0$ 时

$$
u'(t)=-2\mathcal E(P_t f)/\|f\|_1^2\le0 .
$$

由 $L^1$ 收缩性及超 Poincaré 不等式得 $u(t)\le r\mathcal E(P_tf)/\|f\|_1^2+\beta(r)$。设存在 $U>0$（由常数函数测试事实上必有 $U\ge2$）和正连续函数 $r(v)$（$v\ge U$），使

$$
\beta(r(v))\le v/2,\qquad
\Psi(v)=\int_v^\infty\frac{r(w)}{w}\,dw<\infty\quad(v\ge U).
$$

由于被积函数严格正连续，$\Psi$ 严格递减、连续且 $\lim_{v\to\infty}\Psi(v)=0$，因此在值域 $(0,\Psi(U)]$ 有反函数。

**定理（充分积分准则）。** 对每个 $t>0$，

$$
\|P_t\|_{1\to2}^2\le C(t),\qquad
C(t)=
\begin{cases}
\Psi^{-1}(t),&0<t<\Psi(U),\\
U,&t\ge\Psi(U),
\end{cases}
$$

并且 $\|P_t\|_{1\to\infty}\le C(t/2)$。

**证明。** 当 $u(t)>U$ 时，取 $r=r(u(t))$ 得

$$
u'(t)\le-u(t)/r(u(t)).
$$

如果在某固定 $t$ 有 $u(t)>U$，由于 $u$ 非增，所有 $0<s\le t$ 都满足同一阈值条件。对 $\Psi(u(s))$ 求导，$\Psi'(v)=-r(v)/v$，故

$$
\frac{d}{ds}\Psi(u(s))=-\frac{r(u(s))}{u(s)}u'(s)\ge1.
$$

从任意 $0<s<t$ 积分，利用非负的起始值 $\Psi(u(s))$，令 $s\downarrow0$，得 $\Psi(u(t))\ge t$。若 $t\ge\Psi(U)$，这与 $u(t)>U$ 矛盾；若 $t<\Psi(U)$，由严格递减性得 $u(t)\le\Psi^{-1}(t)$。当 $u(t)\le U$ 时，由反函数定义域内的值至少为 $U$，该估计同样成立。由此得到与初值的 $\|f\|_2$ 无关的统一 $L^1\to L^2$ 界。由 $L^1\cap L^2$ 在 $L^1$ 中稠密及概率空间 $L^2$ 到 $L^1$ 连续嵌入，延拓与原 $L^1$ 收缩半群一致；再由对称性和对偶性获得 $L^2\to L^\infty$ 相同的算子范数估计，利用 $P_t=P_{t/2}P_{t/2}$ 即得到后一式。证毕。

这里 $\Psi$ 的有限性是任意初值在有限时间后降至统一阈值的充分条件。如果某个给定的 $\beta$ 及由它选出的 $r(v)$ 不满足积分条件，该积分方法不适用；不能据此断言半群不具有超有界性，因为该 $\beta$ 本身可能只是非最优上界。

## 125.2 多项式型超 Poincaré 不等式

若 $\beta(r)\le Kr^{-d/2}$ 对 $0<r\le1$ 成立，$d>0,K\ge1$，选择 $U=2K$ 和

$$
r(v)=(2K/v)^{2/d},\quad v\ge U .
$$

它不超过一且 $\beta(r(v))\le v/2$。积分为

$$
\Psi(v)=(2K)^{2/d}\int_v^\infty w^{-1-2/d}dw
=\frac d2(2K)^{2/d}v^{-2/d}.
$$

求反函数得到 $C(t)\lesssim 1+t^{-d/2}$，所以 $1\to\infty$ 范数的短时间指数与第123章所得估计一致。该积分判据保持原估计的指数。

## 125.3 次指数型超 Poincaré 不等式

设存在 $A_0\ge1,B>0,0<\alpha<1$，使 $0<r\le1$ 时

$$
\beta(r)\le A_0\exp(B r^{-\alpha}).
$$

取 $U=2A_0 e^B$ 并令

$$
r(v)=\left(\frac B{\log(v/(2A_0))}\right)^{1/\alpha},\quad v\ge U .
$$

则 $0<r(v)\le1$ 且代入上界得到 $v/2$。作换元 $y=\log(w/(2A_0))$，得

$$
\begin{aligned}
\Psi(v)
&= B^{1/\alpha}\int_{\log(v/(2A_0))}^\infty y^{-1/\alpha}\,dy\\
&=\frac{\alpha B^{1/\alpha}}{1-\alpha}
\left(\log(v/(2A_0))\right)^{-(1-\alpha)/\alpha}.
\end{aligned}
$$

积分有限的条件为 $\alpha<1$。取反函数，

$$
\Psi^{-1}(t)=2A_0
\exp\left[
\left(\frac{\alpha B^{1/\alpha}}{(1-\alpha)t}\right)^{\alpha/(1-\alpha)}
\right]
$$

（该表达式仅在反函数的定义域内适用）。因此存在常数 $C_1,C_2$ 只依赖上述参数，使

$$
\boxed{\|P_t\|_{1\to\infty}\le C_1\exp(C_2t^{-\alpha/(1-\alpha)}),\quad 0<t\le1.}
$$

若 $\alpha=1$，上述 $r(v)$ 对应 $\int^\infty dy/y$ 发散，积分比较不再保证有限时间超有界性。第124章标准高斯测度的半群具有指数型超 Poincaré 不等式，但不存在 $1\to2$ 有界性，说明仅有纯指数型系数上界一般不能推出超有界性。若 $\alpha>1$，积分也发散；这样的上界更弱。积分发散仅说明该判据不适用，不能断言具体半群不具有超有界性。

## 125.4 对数修正的指数型不等式及双指数界

在指数幂等于一的情形，加入适当的对数修正，可使积分判据成立。例如设 $p>1$、$A_0\ge1,B>0$，当 $r$ 充分小时有

$$
\beta(r)\le A_0\exp\left(\frac{B}{r[\log(e/r)]^p}\right).
$$

对充分大的 $v$，记 $y=\log(v/(2A_0))>1$，并选

$$
r(v)=\frac{D}{y(\log y)^p},\qquad D\ge2^p B .
$$

当 $y$ 充分大时 $r(v)$ 在假设的小参数范围内，且

$$
\log(e/r(v))=1-\log D+\log y+p\log\log y\ge\tfrac12\log y.
$$

于是 $B/[r(v)(\log(e/r(v)))^p]\le(2^p B/D)y\le y$，故 $\beta(r(v))\le v/2$。选择足够大的 $U$ 使上述关系对 $v\ge U$ 都成立。相应积分为

$$
\Psi(v)=D\int_{\log(v/(2A_0))}^\infty \frac{dy}{y(\log y)^p}
=\frac{D}{p-1}\big[\log\log(v/(2A_0))\big]^{-(p-1)} .
$$

最后一步用 $\log y$ 代换，且 $p>1$ 恰为该积分收敛的条件。其反函数在适用范围为 $\Psi^{-1}(t)=2A_0\exp(\exp((D/((p-1)t))^{1/(p-1)}))$。由充分判据，使用 $C(t/2)$ 并在超过阈值时间采用常数 $U$，可得，

$$
\|P_t\|_{1\to\infty}
\le C_1\exp\!\left[\exp\left(C_2t^{-1/(p-1)}\right)\right],
\qquad 0<t\le1,
$$

其中常数依赖 $A_0,B,p,U$。与前一节的单指数范数估计不同，这里的短时间估计具有双指数形式，但在每个固定正时间仍为有限值。若 $p\le1$，采用相同的函数尺度会导致积分发散，不能由该判据导出超有界性。

## 125.5 积分判据与标量比较方程

积分判据对应标量微分方程 $u'=-u/r(u)$ ；从初值 $u_0$ 下降到 $v<u_0$ 所需时间为

$$
\int_v^{u_0}\frac{r(w)}{w}\,dw.
$$

若其随 $u_0\to\infty$ 有统一有限上界，就能得到与初始范数无关的正时间上界，即 $L^1\to L^2$  范数估计。对于纯指数型准则，比较方程约为 $u'=-cu\log u$，当 $c>0$ 时该比较方程的解 $u(t)=u(0)^{e^{-ct}}$ 见第124章，在任意有限时间仍随初值增长而无界。对于次指数或上述对数改进，函数 $r(u)$ 在无穷远处衰减得更快，使相应积分收敛。

![从大初值下降至固定阈值的模型积分时间](assets/figures/ch125-comparison-arrival-time.svg)

图125.1　固定阈值 v=e，令横轴 z=ln u₀。模型参数函数取 r(w)=1/w、1/(ln w)²、1/ln w，下降时间分别是 e⁻¹−e⁻ᶻ、1−1/z 和 ln z。前两者有有限上限，而第三个随初值增长无界。此图解释充分积分判据，不断言任意真实半群的实际下降时间等于模型值。

下一章将使用有限 $L^1\to L^\infty$ 界推出热半群的迹和离散谱的上界，并讨论其与紧预解算子的区别。

## 125.6 习题

<div data-mb-exercise="ch125-ex01">

推导归一化半群平方范数的微分不等式，并严格证明 $\Psi(u(t))\ge t$ 对阈值以上的情形成立，再得到超有界性估计。

</div>

<div data-mb-exercise="ch125-ex02">

由多项式 $\beta(r)$ 计算积分反演及对应半群幂次，并与 Nash 方法所得估计比较。

</div>

<div data-mb-exercise="ch125-ex03">

对 $\beta(r)\le A_0e^{B r^{-\alpha}}$、$0<\alpha<1$，求 $r(v),\Psi(v),\Psi^{-1}(t)$，推导准确的 $t$ 指数。

</div>

<div data-mb-exercise="ch125-ex04">

在纯指数上界的 $\alpha=1$ 情形计算发散积分，并说明为何积分发散不能直接推出某个具体半群不具有超有界性。

</div>

<div data-mb-exercise="ch125-ex05">

对对数修正的指数型上界，验证第125.4节所选参数函数，计算 $p>1$ 时的积分并导出双指数界；说明 $p=1$ 时积分判据为何不适用。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十五章)
