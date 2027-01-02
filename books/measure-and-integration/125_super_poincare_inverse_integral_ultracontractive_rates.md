# 第一百二十五章　超 Poincaré 不等式的积分判据与热半群范数估计

前两章分别讨论多项式超 Poincaré 与超收缩的等价，以及指数型准则不足以保证超收缩的 Gaussian 反例。本章把半群比较中的微分不等式改写成一个可直接计算的反函数积分判据，覆盖介于多项式与纯指数之间的准则，并给出对数临界附近的平滑尺度。关键是估计范数下降到指定水平所需的累计时间；将比较式分离变量后，平滑界取决于反函数的积分是否收敛。

## 125.1 一般时间积分判据

沿用概率空间 $(X,\mu)$、非负自伴算子 $A$、对称保常数的 Markov 半群 $P_t=e^{-tA}$ 和能量 $\mathcal E(f)=\|A^{1/2}f\|_2^2$。假定有超 Poincaré 上界

$$
\|f\|_2^2\le r\mathcal E(f)+\beta(r)\|f\|_1^2 .
$$

允许 $\beta$ 在较大的 $r$ 不按同一公式控制；只需要选择下文用到的正 $r$ 时成立。

固定非零 $f\in L^1\cap L^2$，令 $u(t)=\|P_t f\|_2^2/\|f\|_1^2$，则 $t>0$ 时

$$
u'(t)=-2\mathcal E(P_t f)/\|f\|_1^2\le0 .
$$

由 $L^1$ 压缩，超 Poincaré 给 $u(t)\le r\mathcal E(P_tf)/\|f\|_1^2+\beta(r)$。设存在 $U>0$ 和正连续函数 $r(v)$（$v\ge U$），使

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

从任意 $0<s<t$ 积分，丢弃起始的非负 $\Psi(u(s))$，令 $s\downarrow0$，得 $\Psi(u(t))\ge t$。若 $t\ge\Psi(U)$，这与 $u(t)>U$ 矛盾；若 $t<\Psi(U)$，由严格递减性得 $u(t)\le\Psi^{-1}(t)$。当 $u(t)\le U$ 时界自然成立。因此对所有初值给与 $\|f\|_2$ 无关的统一 $L^1\to L^2$ 界。稠密延拓至 $L^1$，再由对称性获得 $L^2\to L^\infty$ 同样的范数界，利用 $P_t=P_{t/2}P_{t/2}$ 即得到后一式。证毕。

这里 $\Psi$ 的有限性是大初值能在有限时间进入统一有界区域的充分条件。如果某个给定的 $\beta$ 及由它选出的 $r(v)$ 不满足积分条件，这个证明机制失效；不能直接得出半群一定不超收缩，因为该 $\beta$ 本身可能只是很粗的上界。

## 125.2 多项式情形的恢复

作为核对，若 $\beta(r)\le Kr^{-d/2}$ 对 $0<r\le1$ 成立，$d>0,K\ge1$，选择 $U=2K$ 和

$$
r(v)=(2K/v)^{2/d},\quad v\ge U .
$$

它不超过一且 $\beta(r(v))\le v/2$。积分为

$$
\Psi(v)=(2K)^{2/d}\int_v^\infty w^{-1-2/d}dw
=\frac d2(2K)^{2/d}v^{-2/d}.
$$

取反得到 $C(t)\lesssim 1+t^{-d/2}$，所以 $1\to\infty$ 范数的小时间幂次恰恢复第123章。一般积分准则在此并未引入新的指数损失。

## 125.3 次指数型超 Poincaré 准则

设存在 $A_0\ge1,B>0,0<\alpha<1$，使 $0<r\le1$ 时

$$
\beta(r)\le A_0\exp(B r^{-\alpha}).
$$

取 $U=2A_0 e^B$ 并令

$$
r(v)=\left(\frac B{\log(v/(2A_0))}\right)^{1/\alpha},\quad v\ge U .
$$

则 $0<r(v)\le1$ 且代入上界恰为 $v/2$。作换元 $y=\log(w/(2A_0))$，得

$$
\begin{aligned}
\Psi(v)
&= B^{1/\alpha}\int_{\log(v/(2A_0))}^\infty y^{-1/\alpha}\,dy\\
&=\frac{\alpha B^{1/\alpha}}{1-\alpha}
\left(\log(v/(2A_0))\right)^{-(1-\alpha)/\alpha}.
\end{aligned}
$$

积分有限严格使用 $\alpha<1$。取反函数，

$$
\Psi^{-1}(t)=2A_0
\exp\left[
\left(\frac{\alpha B^{1/\alpha}}{(1-\alpha)t}\right)^{\alpha/(1-\alpha)}
\right]
$$

（只在反函数值域内使用）。因此存在常数 $C_1,C_2$ 只依赖上述参数，使

$$
\boxed{\|P_t\|_{1\to\infty}\le C_1\exp(C_2t^{-\alpha/(1-\alpha)}),\quad 0<t\le1.}
$$

若 $\alpha=1$，上述 $r(v)$ 对应 $\int^\infty dy/y$ 发散，比较不再保证有限时间超收缩。第124章标准 Gaussian 的确具有指数型准则而不存在 $1\to2$ 有界性，说明在纯指数上界这一类中不能普遍推出严格平滑。若 $\alpha>1$，积分也发散；这样的上界更弱。不能把发散直接解释为某个具体半群失败，只能说这一族上界不再能统一推出上述结论。

## 125.4 对数改善与双指数平滑

即使指数幂恰为一，加入足够的对数改善后仍能重新得到有限积分。例如设 $p>1$、$A_0\ge1,B>0$，当 $r$ 充分小时有

$$
\beta(r)\le A_0\exp\left(\frac{B}{r[\log(e/r)]^p}\right).
$$

对充分大的 $v$，记 $y=\log(v/(2A_0))$，并选

$$
r(v)=\frac{D}{y(\log y)^p},\qquad D\ge2^p B .
$$

当 $y$ 充分大时 $r(v)$ 在假设的小参数范围内，且

$$
\log(e/r(v))=1-\log D+\log y+p\log\log y\ge\tfrac12\log y.
$$

于是 $B/[r(v)(\log(e/r(v)))^p]\le(2^p B/D)y\le y$，故 $\beta(r(v))\le v/2$。选择足够大的 $U$ 使上述关系对 $v\ge U$ 都成立。其积分明确为

$$
\Psi(v)=D\int_{\log(v/(2A_0))}^\infty \frac{dy}{y(\log y)^p}
=\frac{D}{p-1}\big[\log\log(v/(2A_0))\big]^{-(p-1)} .
$$

最后一步用 $\log y$ 代换，且 $p>1$ 是正好保证可积的条件。由反函数比较，

$$
\|P_t\|_{1\to\infty}
\le C_1\exp\!\left[\exp\left(C_2t^{-1/(p-1)}\right)\right],
\qquad 0<t\le1,
$$

这里常数可依赖 $A_0,B,p,U$。与上一节单指数平滑相比，这给出了在纯指数临界附近的双指数短时间界；它虽然很大，但对固定正时间仍是有限的。若 $p\le1$，同样的反函数尺度导致积分发散，不能由此建立超收缩。

## 125.5 一个便于使用的比较解释

积分准则背后是标量下降方程 $u'=-u/r(u)$ 的从无穷远下降所需时间。形式上从一个初值 $u_0$ 降至 $v<u_0$ 所需时间为

$$
\int_v^{u_0}\frac{r(w)}{w}\,dw.
$$

若其随 $u_0\to\infty$ 有统一有限上界，就能对任意高峰初值给统一的正时间上界，这正是 $L^1\to L^2$ 平滑的尺度。对于纯指数型准则，比较方程约为 $u'=-cu\log u$，其解 $u(t)=u(0)^{e^{-ct}}$ 已在第124章分析，任意有限时间仍依赖初始大值。对于次指数或上述对数改进，函数 $r(u)$ 在无穷大的衰减更快，使积分重新有限。

下一章将使用有限 $L^1\to L^\infty$ 界推出热半群迹和离散谱的上界，并讨论其与紧预解算子的严格差别。

## 习题

<div data-mb-exercise="ch125-ex01">

推导归一化半群平方范数的微分不等式，并严格证明 $\Psi(u(t))\ge t$ 对阈值以上的情形成立，再得到超收缩界。

</div>

<div data-mb-exercise="ch125-ex02">

由多项式 $\beta(r)$ 计算反函数积分及对应半群幂次，核对与 Nash 方法的一致性。

</div>

<div data-mb-exercise="ch125-ex03">

对 $\beta(r)\le A_0e^{B r^{-\alpha}}$、$0<\alpha<1$，求 $r(v),\Psi(v),\Psi^{-1}(t)$，推导准确的 $t$ 指数。

</div>

<div data-mb-exercise="ch125-ex04">

在纯指数上界的 $\alpha=1$ 情形计算发散积分，并解释何以发散并不等于已证明某个具体半群无超收缩。

</div>

<div data-mb-exercise="ch125-ex05">

对对数改善的指数型上界，验证第4节给出的选择函数，计算 $p>1$ 时的积分并导出双指数界；说明 $p=1$ 时比较为何失败。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十五章)
