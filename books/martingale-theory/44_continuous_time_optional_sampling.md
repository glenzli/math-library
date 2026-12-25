# 第四十四章　时刻由观察决定，还能怎样取条件平均

一台仪器在随机时刻完成测量。可以规定它一报到就停止记录，也可以规定等到某个截止时刻便离开。若暂时只能在秒表的网格上操作，收到报告之后会推迟到下一个刻度。随着网格变细，这段延迟最终消失。在[第二章](02_stopping_time_gambling_free.md)，有限个刻度已经足够证明停下来的平均值。连续时间还需要解决两个问题：怎样说明停下时知道什么，以及为何这段消失的延迟不会留下期望误差。

## 44.1 只用当时能知道的事件

固定 $0<T<\infty$，滤过 $(\mathcal F_t)_{0\le t\le T}$ 满足[第四十三章](43_continuous_time_martingale_regularization.md)的通常条件。停时 $\tau$ 取值于 $[0,T]$，且 $\{\tau\le t\}\in\mathcal F_t$ 对每个 $t$ 成立。几乎必然有界的停时可先与界 $T$ 取最小。定义停时的信息域为
$$
\mathcal F_\tau
=\{A\in\mathcal F_T:A\cap\{\tau\le t\}\in\mathcal F_t\ \text{对所有 }0\le t\le T\}.
\tag{44.1}
$$
这是一个 $\sigma$-代数。每个 $t$ 的截取事件 $\{\tau\le t\}$ 已在 $\mathcal F_t$ 中，所以取补后仍满足（44.1），可数并则可以与截取交换。若 $\sigma\le\tau$，则 $\mathcal F_\sigma\subseteq\mathcal F_\tau$：对 $A\in\mathcal F_\sigma$，$A\cap\{\tau\le t\}$ 是 $A\cap\{\sigma\le t\}$ 与 $\{\tau\le t\}$ 的交。若 $\tau=t_0$ 是常数，（44.1）正好返回 $\mathcal F_{t_0}$。

例如，对于适应且右连续的实过程 $X$，令 $\rho_a=\inf\{s\in[0,T]:X_s>a\}$，空集下确界取 $+\infty$。对 $0<t\le T$，取第四十三章的稠密网格 $D$，有
$$
\{\rho_a<t\}=\bigcup_{\substack{s\in D\\s<t}}\{X_s>a\}.
$$
若在 $t$ 前某时刻严格越线，右连续性保证该时刻附近的右侧网格点也越线；反向包含直接由定义给出。取 $t_n\downarrow t$、$t_n>t$，相交并用滤过右连续性，得到 $\{\rho_a\le t\}\in\mathcal F_t$ 对 $t<T$ 成立。于是 $\rho_a\wedge T$ 是停时，在 $T$ 时其不超过 $T$ 的事件为全空间。这个构造用的是严格越线。首次越线的下确界可以恰好落在 $X$ 等于 $a$ 的时刻。

给定 $t$ 时 $X_t$ 是 $\mathcal F_t$ 可测，这还不能直接判定在随机时刻的取值属于哪个信息域。需要先控制过程在时间和样本两方面的联合可测性。

**引理 44.1（停时读数的可测性）。** 若实过程 $X$ 适应且每条路径右连续，则对每个 $t$，$(s,\omega)\mapsto X_s(\omega)$ 在 $[0,t]\times\Omega$ 上是 $\mathcal B([0,t])\otimes\mathcal F_t$ 可测的。这个性质称为渐进可测。若 $\tau$ 是停时，则 $X_\tau$ 对 $\mathcal F_\tau$ 可测。

**证明。** 对每个 $t>0$，用 $[0,t]$ 的二进网格把任何 $s\in[0,t]$ 向上取整，用该网格点的 $X$ 近似 $X_s$。每个阶梯函数的值只用有限个不晚于 $t$ 的 $X$，因此在乘积 $\sigma$-代数中可测。右连续性给出逐点极限。$t=0$ 时，该结论由适应性直接得到。

$\tau\wedge t$ 是 $\mathcal F_t$ 可测的 $[0,t]$ 值变量，因为不晚于任一 $r<t$ 的事件就是 $\{\tau\le r\}$。映射 $\omega\mapsto(\tau(\omega)\wedge t,\omega)$ 对乘积 $\sigma$-代数可测，可在生成它的矩形上验证。因此 $X_{\tau\wedge t}$ 为 $\mathcal F_t$ 可测，且任一 Borel 集 $C\subseteq\mathbb R$ 都满足
$$
\{X_\tau\in C\}\cap\{\tau\le t\}
=\{X_{\tau\wedge t}\in C\}\cap\{\tau\le t\}\in\mathcal F_t.
$$
以（44.1）得结论。

## 44.2 取样值仍是同一终值的条件平均

下面的等式会同时处理固定截止的任意取样和按两次停时先后作比较。沿用第四十三章的修正，取实值可积鞅 $M$ 具有 càdlàg 路径。

**定理 44.2（有界停时的条件取样）。** 对任意 $[0,T]$ 值停时 $\sigma\le\tau$，$M_\tau,M_\sigma$ 都可积，且
$$
M_\tau=\mathbb E[M_T\mid\mathcal F_\tau],
\qquad
\mathbb E[M_\tau\mid\mathcal F_\sigma]=M_\sigma
\quad\text{几乎必然}.
\tag{44.2}
$$
特别地，$\mathbb E M_\tau=\mathbb E M_0$。

**证明。** 先设 $\tau$ 只在有限网格 $0=t_0<\cdots<t_m=T$ 上取值。若 $A\in\mathcal F_\tau$，则 $A\cap\{\tau=t_j\}$ 属于 $\mathcal F_{t_j}$：当 $j>0$，用 $A\cap\{\tau\le t_j\}$ 减去 $A\cap\{\tau\le t_{j-1}\}$；$j=0$ 时由定义直接得到。于是
$$
\mathbb E[\mathbf 1_A M_\tau]
=\sum_{j=0}^m\mathbb E[\mathbf 1_{A\cap\{\tau=t_j\}} M_{t_j}]
=\sum_{j=0}^m\mathbb E[\mathbf 1_{A\cap\{\tau=t_j\}} M_T]
=\mathbb E[\mathbf 1_A M_T].
$$
有限项相加保证 $M_\tau$ 可积，引理 44.1 保证它的可测性。所以第一式对这类停时成立。

对一般 $\tau$，在第 $n$ 张二进网格中令 $\tau_n$ 为不早于 $\tau$ 的第一个网格点。它是停时：对任意确定时刻 $t$，$\{\tau_n\le t\}$ 就是 $\{\tau\le d\}$，其中 $d$ 是这张网格中不晚于 $t$ 的最后一点。网格嵌套给 $\tau_n\downarrow\tau$，且 $\mathcal F_\tau\subseteq\mathcal F_{\tau_n}$。由右连续性，$M_{\tau_n}\to M_\tau$ 几乎必然。

这些取样值同为可积的 $M_T$ 的条件平均，所以允许有大值的不同路径仍受到同一个尾部估计。具体地，令 $B_{n,K}=\{|M_{\tau_n}|>K\}$，对 $K,R>0$ 有
$$
\mathbb E[|M_{\tau_n}|\mathbf 1_{B_{n,K}}]
\le \mathbb E[|M_T|\mathbf 1_{B_{n,K}}]
\le \mathbb E[|M_T|\mathbf 1_{\{|M_T|>R\}}]
+R\frac{\mathbb E|M_T|}{K}.
$$
第一步用条件期望取绝对值的不等式及 $B_{n,K}\in\mathcal F_{\tau_n}$。最后用 $\mathbb E|M_{\tau_n}|\le\mathbb E|M_T|$ 和 Markov 不等式。先取大 $R$，再取大 $K$，得到一致可积性。[第四章](04_martingale_convergence_uniform_integrability.md)命题 4.4 给 $M_\tau\in L^1$ 且 $M_{\tau_n}\to M_\tau$ 在 $L^1$ 中成立。

任取 $A\in\mathcal F_\tau$，它也在每个 $\mathcal F_{\tau_n}$ 中，因此对每个 $n$ 都有 $\mathbb E[\mathbf 1_A M_{\tau_n}]=\mathbb E[\mathbf 1_A M_T]$。取极限并用引理 44.1 即得第一式。对其中的 $\sigma$ 也用第一式，再由 $\mathcal F_\sigma\subseteq\mathcal F_\tau$ 取塔式条件期望，得到第二式。令 $\sigma=0$ 并取期望给出最后的等式。

**推论 44.3（停止过程）。** 在定理 44.2 的条件下，若 $\tau$ 为任意 $[0,T]$ 值停时，则 $M^\tau_t=M_{t\wedge\tau}$ 在原滤过上仍为 càdlàg 鞅。

**证明。** 引理 44.1 与定理 44.2 给出适应性和可积性；把路径在 $\tau$ 以后固定在 $M_\tau$ 仍保持右连续和有限左极限。给定 $s\le t$ 与 $A\in\mathcal F_s$，在 $A\cap\{\tau\le s\}$ 上，$M^\tau_t=M^\tau_s$。对另一个事件 $B=A\cap\{\tau>s\}$，它属于 $\mathcal F_{s\wedge\tau}$：用（44.1）截到 $u<s$ 时交集为空，截到 $u\ge s$ 时就是 $B\in\mathcal F_s\subseteq\mathcal F_u$。对 $s\wedge\tau\le t\wedge\tau$ 应用（44.2），得到在 $B$ 上作指示加权的两个期望相同。合并两个事件便得鞅等式。

## 44.3 报告迟到本身也是信息

**例题 44.4（读数还没有到）。** 设等候时间 $U$ 在 $(0,1)$ 上均匀分布，仪器一完成就报告 $U$。终值是 $Y=\mathbf 1_{\{U>3/4\}}$，表示测量是否会长过 $3/4$。令 $M_t$ 为按截至 $t$ 的报告所作的条件平均。在 $\sigma=U\wedge(1/4)$ 及 $\tau=U\wedge(1/2)$ 两次记录，求两次记录读数和 $\mathbb E[M_\tau\mid\mathcal F_\sigma]$。

**解。** 取 $(0,1)$ 上完备的均匀概率。$\mathcal F_t$ 中的事件在 $\{U\le t\}$ 上可用已经报告的 $U$ 判定，在 $\{U>t\}$ 上只能是全体或空集，允许相差零概率事件。这给出递增且完备的滤过。若 $t_n\downarrow t<1$，各 $\{U>t_n\}$ 递增穷尽 $\{U>t\}$。一个事件若在各 $\mathcal F_{t_n}$ 中，则它在每个正概率的尾部 $\{U>t_n\}$ 上指示值几乎必然为常数。尾部嵌套使这些常数相同，故该事件也在 $\mathcal F_t$ 中，验证了右连续性。

在 $t<1$，若报告已到便知道 $Y$；若未到，则 $U$ 在 $(t,1)$ 上条件均匀，故
$$
M_t=
\begin{cases}
\mathbf 1_{\{U>3/4\}},&U\le t,\\
\bigl(1-\max(t,3/4)\bigr)/(1-t),&U>t.
\end{cases}
$$
$M_1=Y$。未报告分支在到达前连续变化，报告时切换至已知的终值，故这是 càdlàg 鞅。$\{U\le t\}$ 可由截至 $t$ 的报告确定，故 $\sigma,\tau$ 都是有界停时。第一次读数在 $U\le1/4$ 时为零，否则为 $1/3$。第二次读数在 $U\le1/2$ 时为零，否则为 $1/2$。因此 $\mathbb E M_\tau=(1/2)(1/2)=1/4=\mathbb E Y$，定理 44.2 给 $\mathbb E[M_\tau\mid\mathcal F_\sigma]=M_\sigma$。也可直接核对。第一次没有收到报告的事件 $C=\{U>1/4\}$ 属于 $\mathcal F_\sigma$：截到 $t<1/4$ 时它与 $\{\sigma\le t\}$ 不交，截到 $t\ge1/4$ 时它属于 $\mathcal F_t$。又 $\mathcal F_\sigma\subseteq\mathcal F_{1/4}$，在 $C$ 上无从区分不同的 $U$，所以第二次仍未收到报告的条件概率为 $(1/2)/(3/4)=2/3$，乘上该读数 $1/2$ 得 $1/3$。在 $C$ 外，两次读数都为零。

**反例 44.5（用未经修正的值在脉冲处取样）。** 第四十三章反例 43.2 的 $X_t=\mathbf 1_{\{U=t\}}$ 在全信息滤过下是真鞅，$U$ 也是有界停时。但 $X_U=1$，而 $X_1=0$ 几乎必然。对 càdlàg 修正恒零过程，相同规则给的是零。在确定时刻几乎必然相等，不能把两种版本的取样值互相替换。

《随机微积分》第八章从连续时间的停止过程进一步构造局部积分。局部鞅在每个局部化区间内满足鞅条件。要用取样等式比较取消局部化后的值，仍需给出相应的可积性控制。

## 习题

[查看本章题解](SOLUTIONS.md#第四十四章)

<div data-mb-exercise="ch44-ex01">

**练习 44.1（有条件地跳过第二次揭晓）。** 沿用练习 43.1 的 $A,B,Y$ 与滤过。若 $A=1$，在 $1/3$ 停止，否则等到 $2/3$。证明这是停时，写出事件 $C$ 属于 $\mathcal F_\tau$ 的两条截取条件，并求 $M_\tau$ 的分布。

</div>

<div data-mb-exercise="ch44-ex02">

**练习 44.2（不对称的布朗出界）。** 设 $B$ 是从零开始的标准布朗运动，适应于满足通常条件的滤过，未来增量独立于已有信息。给定 $a,b>0$，令 $\rho=\inf\{t\ge0:B_t>a\text{ 或 }B_t<-b\}$。对 $\tau_T=\rho\wedge T$，从布朗增量的条件矩及定理 44.2 得 $\mathbb EB_{\tau_T}=0$、$\mathbb EB_{\tau_T}^2=\mathbb E\tau_T$。再证明 $\mathbb E\rho=ab$ 与 $\mathbb P(B_\rho=a)=b/(a+b)$。

</div>

<div data-mb-exercise="ch44-ex03">

**练习 44.3（第一次越线的账）。** 设 $M$ 为非负 càdlàg 真鞅，$\lambda>0$。记 $A=\{\sup_{s\le T}M_s>\lambda\}$、$\tau=\inf\{s\le T:M_s>\lambda\}\wedge T$。验证 $A\in\mathcal F_\tau$ 与 $M_\tau\ge\lambda$ 在 $A$ 上成立，由此直接证明 $\lambda\mathbb P(A)\le \mathbb E[M_T\mathbf 1_A]$。

</div>

<div data-mb-exercise="ch44-ex04">

**练习 44.4（越来越早停止，信息也取交）。** 设一列 $[0,T]$ 值停时 $\tau_n$ 逐点递减到停时 $\tau$，滤过右连续。证明 $\bigcap_n\mathcal F_{\tau_n}=\mathcal F_\tau$。用引理 43.3 给出定理 44.2 中 $M_{\tau_n}\to M_\tau$ 在 $L^1$ 中收敛的另一证明。

</div>

<div data-mb-exercise="ch44-ex05">

**练习 44.5（没有固定截止时的一份共同终值）。** 设 $[0,\infty)$ 上的 càdlàg 鞅有可积变量 $Y$ 使每个 $t$ 都满足 $M_t=\mathbb E[Y\mid\mathcal F_t]$。对几乎必然有限的停时 $\tau$，用 $\tau\wedge n$ 证明 $M_\tau=\mathbb E[Y\mid\mathcal F_\tau]$，其中 $\mathcal F_\tau$ 用（44.1）的条件检验所有有限 $t$，且以 $\mathcal F$ 作为环境。说明第二章简单随机游走首达 $1$ 的例子怎样表明只假设每个确定时刻可积是不够的。

</div>
