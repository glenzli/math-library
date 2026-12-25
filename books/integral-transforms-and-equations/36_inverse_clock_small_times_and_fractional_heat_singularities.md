# 第三十六章　每一层都是平滑高斯，为什么分数热核的中心仍可能无穷大

第三十五章通过逆稳定时钟混合普通高斯核，得到质量一的非负分数热核。但混合测度会在接近零的运行时间中留下不少权重。高斯本身在这些短时间的中心高度很大，因而混合后的核不一定有界。本章先从正跳过程的构造出发求出逆时钟的小值概率，再推导热核中心的维数分界，并算出奇性前的精确系数。整个论证无需假设逆时钟已经具有光滑密度。

## 36.1　小运行时间能跨过一段固定物理时间吗

沿用第三十四章的稳定跳过程 $D_s$ 与逆时钟 $E_t$，$0<\alpha<1$。跳强度为
$$
 \ell(dr)=\frac{\alpha}{\Gamma(1-\alpha)}r^{-1-\alpha}dr .
$$
给定物理时间 $t>0$，记 $F_t(s)=\mathbb P(E_t\le s)$。短运行时间内跨越任一固定 $t$，最直接的方式是出现一个大小大于 $t$ 的跳跃；但许多小跳也可能共同跨越这个长度。需要证明后者在所需的一阶渐近中没有同样大的贡献。

**定理 36.1（逆时钟靠近零的概率）。** 对固定 $t>0$，
$$
 F_t(s)\sim c_t s\quad(s\downarrow0),\qquad
 c_t=\frac{t^{-\alpha}}{\Gamma(1-\alpha)} .
 \tag{36.1}
$$
特别地，存在有限的 $B_t$ 使 $F_t(s)\le B_t s$ 对所有 $s>0$ 成立。

**证明。** 先以 $(t,\infty)$ 上的跳跃数估计下界。这部分为速率 $\ell((t,\infty))=c_t$ 的 Poisson 过程，一旦在时间 $s$ 内出现这类跳跃就有 $E_t\le s$，故 $F_t(s)\ge1-e^{-s c_t}$。

为求上界，固定 $0<\eta<t/2$ 及 $0<\delta<t-\eta$。将 $D_s$ 分成大小超过 $\delta$ 的有限强度跳和 $J_s$ 与其余小跳和 $S_s$，两者独立。记大跳数 $N_s$，有 $N_s\sim{\rm Poisson}(s\ell((\delta,\infty)))$。因为 $E_t\le s$ 蕴含 $D_s\ge t$（由路径右连续、单调及逆时钟定义），后一个事件必落在以下四类的并集：
$$
 \begin{array}{l}
 \text{至少出现一个大于 }t-\eta\text{ 的跳跃};\\
 N_s\ge2;\\
 N_s=1,\ S_s\ge\eta;\\
 N_s=0,\ S_s\ge t.
 \end{array}
$$
确实，若只有一个不大于 $t-\eta$ 的跳跃，其余总长至少 $\eta$；没有大跳时必须由小跳跨过 $t$。固定 $\delta,\eta$ 时，第一类概率至多 $s\ell((t-\eta,\infty))$，第二类为 $O(s^2)$。第三类由独立性和 Markov 不等式上界为 $O(s)\mathbb E S_s/\eta=O(s^2)$。第四类概率至多
$$
 \mathbb E S_s/t
 =\frac{s}{t}\int_0^\delta r\ell(dr)
 =\frac{s\alpha}{t(1-\alpha)\Gamma(1-\alpha)}\delta^{1-\alpha}.
$$
所以
$$
 \limsup_{s\downarrow0}\frac{F_t(s)}s
 \le \ell((t-\eta,\infty))+
       \frac1t\int_0^\delta r\ell(dr).
$$
先令 $\delta\downarrow0$，再令 $\eta\downarrow0$，右侧趋向 $c_t$。结合前面的下界得到 (36.1)。小 $s$ 时由渐近式给线性上界，大 $s$ 时用 $F_t(s)\le1$ 取得同样形式的全局上界。$\square$

这说明决定热核中心行为的，恰是逆时钟分布在零附近的线性累计质量；推导不要求求出整个时间分布。

## 36.2　负矩的有限范围与精确值

对 $\beta>0$，可以用层积分或 Stieltjes 分部积分写成
$$
 \mathbb E E_t^{-\beta}=\beta\int_0^\infty s^{-\beta-1} F_t(s)ds .
 \tag{36.2}
$$
这由每个 $x>0$ 的恒等式 $x^{-\beta}=\beta\int_x^\infty s^{-\beta-1}ds$ 再用 Tonelli 得到。由 (36.1)，该负矩有限当且仅当 $0<\beta<1$；因为零附近被积函数与 $c_t s^{-\beta}$ 成正比，而无穷远处由 $F_t\le1$ 控制。

**命题 36.2（有限负矩公式）。** 对 $0<\beta<1$，
$$
 \mathbb E E_t^{-\beta}
     =\frac{\Gamma(1-\beta)}{\Gamma(1-\alpha\beta)}t^{-\alpha\beta}.
 \tag{36.3}
$$

**证明。** 用第三十四章测度变换式 (34.4) 和 Tonelli，
$$
 \begin{aligned}
 \int_0^\infty e^{-\mu t}\mathbb E E_t^{-\beta}\,dt
 &=\mu^{\alpha-1}\int_0^\infty s^{-\beta}e^{-s\mu^\alpha}ds\\
 &=\Gamma(1-\beta)\mu^{\alpha\beta-1}.
 \end{aligned}
$$
另一方面，时钟的分布伸缩 $E_t\overset{\rm d}=t^\alpha E_1$ 与负矩有限性给 $\mathbb E E_t^{-\beta}=A_\beta t^{-\alpha\beta}$，其中 $A_\beta=\mathbb E E_1^{-\beta}$。其时间 Laplace 变换为 $A_\beta\Gamma(1-\alpha\beta)\mu^{\alpha\beta-1}$（因 $\alpha\beta<1$）。匹配系数得到 (36.3)。$\square$

若直接对 (36.3) 延伸到 $\beta\ge1$，会失去概率负矩的意义。可积范围由时钟在零附近的分布质量决定，而不是由 Gamma 函数表达式能否形式计算决定。

## 36.3　高斯混合的中心高度为何随维数改变

继续使用热核 (35.1)，固定 $t>0$。它在每个 $x\ne0$ 有有限值，因为作为 $s>0$ 的函数，$s^{-d/2}\exp(-|x|^2/(4s))$ 有界。由支配收敛，$q_t$ 在远离原点的区域连续；它沿半径 $r=|x|$ 非增，且由于每一层高斯为正，$r>0$ 时严格正。以下直接求 $r\downarrow0$ 的精确渐近。

**定理 36.3（中心的三个维数情形）。** 固定 $t>0$，有
$$
 \begin{array}{ll}
 d=1:& q_t(0)=\dfrac{t^{-\alpha/2}}{2\Gamma(1-\alpha/2)}
                 <\infty,\quad \lim_{r\downarrow0}q_t(r)=q_t(0),\\[2mm]
 d=2:& q_t(r)\sim\dfrac{c_t}{2\pi}\log(1/r),\\[2mm]
 d>2:& q_t(r)\sim\dfrac{c_t\Gamma(d/2-1)}{4\pi^{d/2}}r^{2-d}.
 \end{array}
 \tag{36.4}
$$
这里的 $\log(1/r)$ 表示固定单位下的局部渐近；换用 $\log(R/r)$（固定 $R>0$）不改变领先系数。

**证明。** 一维在 $r=0$ 的核值为 $(4\pi)^{-1/2}\mathbb E E_t^{-1/2}$。命题36.2及 $\Gamma(1/2)=\sqrt\pi$ 给第一式，单调收敛给径向极限。

先处理 $d>2$。记 $\phi(u)=u^{-d/2}\exp[-1/(4u)]$，作变量 $s=r^2u$ 得
$$
 r^{d-2} q_t(r)=(4\pi)^{-d/2}
       \int_0^\infty\phi(u)\,d\!\left(\frac{F_t(r^2u)}{r^2}\right).
 \tag{36.5}
$$
设 $H_r(u)=F_t(r^2u)/r^2$，由定理36.1知 $H_r(u)\le B_t u$，且对每个正 $u$ 有 $H_r(u)\to c_t u$。在 (36.5) 作 Stieltjes 分部积分，端点处 $\phi H_r=0$：零端由指数衰减，无穷远端由 $d/2>1$。故右侧的积分等于 $-\int_0^\infty H_r\phi'\,du$。函数 $u|\phi'(u)|$ 可积，因为零端指数衰减、无穷远端为 $O(u^{-d/2})$。支配收敛给其极限 $-c_t\int u\phi'(u)du=c_t\int\phi(u)du$。以 $v=1/(4u)$ 代换，
$$
 \int_0^\infty u^{-d/2}e^{-1/(4u)}du
          =4^{d/2-1}\Gamma(d/2-1).
$$
代回即为所需幂奇性和系数。

最后处理 $d=2$，此时上述无穷远积分不再收敛，必须保留一个对数范围。固定 $\delta>0$，令 $0<r^2<\delta$，将
$$
 4\pi q_t(r)=\int_0^\infty s^{-1}e^{-r^2/(4s)}dF_t(s)
$$
在 $(0,r^2],(r^2,\delta],(\delta,\infty)$ 三段分解。第一段令 $s=r^2u$ 后，变为 $\int_0^1 u^{-1}e^{-1/(4u)}d H_r(u)$。因 $H_r(u)\le B_tu$，端点配对和分部积分在 $0<u\le1$ 上给一个与 $r$ 无关的有限上界。第三段至多 $\delta^{-1}$。对于中间段，去掉指数因子所引入的误差至多
$$
 \frac{r^2}4\int_{(r^2,\delta]} s^{-2}dF_t(s)
 \le C_t,
$$
最后的界由 Stieltjes 分部积分以及 $F_t(s)\le B_t s$ 得到（常数可依赖 $\delta,t$）：例如积分至多 $B_t/\delta+2B_t/r^2$。而
$$
 \int_{(r^2,\delta]}s^{-1}dF_t(s)
 =\delta^{-1}F_t(\delta)-r^{-2}F_t(r^2)
              +\int_{r^2}^{\delta}\frac{F_t(s)}{s^2}ds .
$$
前两个量有界。由 $F_t(s)/s\to c_t$，在任意给定误差容许下先选足够靠近零的固定分割点，便得最后积分除以 $\log(1/r^2)$ 趋 $c_t$。故 $4\pi q_t(r)\sim c_t\log(1/r^2)=2c_t\log(1/r)$。$\square$

中心奇性并不破坏质量守恒：二维对数奇性及高维 $r^{2-d}$ 奇性在空间原点附近都可积。它们只说明，相比普通热核，逆时钟混合的正则化能力存在维数相关的上限。

## 习题

<div data-mb-exercise="ch36-ex01">

**36.1　半阶时钟的极小运行时间概率。** 用第三十四章给出的半阶逆时钟密度 $e^{-s^2/(4t)}/\sqrt{\pi t}$ 直接求 $F_t(s)/s$ 在 $s\downarrow0$ 的极限，与 (36.1) 比较。

</div>

<div data-mb-exercise="ch36-ex02">

**36.2　中心有限的半阶一维核。** 取 $\alpha=1/2,d=1$，利用 (36.3) 计算中心高度，并写出它关于时间的幂次。

</div>

<div data-mb-exercise="ch36-ex03">

**36.3　三维和四维的中心系数。** 对一般 $\alpha,t$，由 (36.4) 写出 $d=3$、$d=4$ 的领先奇性系数，并验证它们均随时间按 $t^{-\alpha}$ 缩放。

</div>

<div data-mb-exercise="ch36-ex04">

**36.4　有限负矩与临界发散。** 利用 (36.2) 和 (36.1)，证明 $\mathbb E E_t^{-1}=\infty$，并给出 $\alpha=1/2$ 时负 $1/2$ 阶矩的确切值。

</div>

<div data-mb-exercise="ch36-ex05">

**36.5　中心局部质量。** 对 $d=3$，求 $\int_{|x|<r}q_t(x)dx$ 在 $r\downarrow0$ 的领先等价式，以解释中心发散与总质量有限为什么不矛盾。

</div>

[查看本章题解](SOLUTIONS.md#第三十六章)
