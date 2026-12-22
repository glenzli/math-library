# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解**

$\tau\in\mathcal T_1$ 只能取 $1$ 或 $2$。按定义 1.1，它是停止时刻当且仅当 $\{\tau=1\}\in\mathcal F_1$：在时刻 $0$ 一定未停，在时刻 $2$ 一定已停，只有时刻 $1$ 的事件需要检查。时刻 $1$ 的信息分成 $B_1=0$ 和 $B_1=1$ 两块，所以可以在这两块上各自选择停或继续，共有四条规则。

若停在时刻 $1$，收益是 $2B_1$；若等到时刻 $2$，由于给定 $B_1$ 后 $B_2$ 仍等可能取 $0$ 和 $1$，条件期望为 $B_1+\frac12$。于是：

| 在时刻 $1$ 停下的条件 | 给定 $B_1=0$ 的条件期望 | 给定 $B_1=1$ 的条件期望 |
|---|---:|---:|
| 从不停 | $\frac12$ | $\frac32$ |
| 仅当 $B_1=0$ | $0$ | $\frac32$ |
| 仅当 $B_1=1$ | $\frac12$ | $2$ |
| 总是停 | $0$ | $2$ |

仅当 $B_1=1$ 才停的规则同时达到两列的最大值。它的无条件期望为 $\frac12\cdot\frac12+\frac12\cdot 2=\frac54$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解**

现在 $X_1=Y_1-c$、$X_2=Y_2-2c$。由例题 1.6 的独立性和定理 1.4，时刻 $1$ 的继续价值是 $5-2c$。看到 $10$ 时，立即停所得的 $10-c$ 比继续多 $5+c>0$，所以一定停。看到 $0$ 时，立即停所得的 $-c$ 比继续多 $c-5$，所以在 $c\ge5$ 时按最早规则停，在 $c<5$ 时继续。$c=5$ 是平手。

因此时刻 $0$ 的继续价值是
$$
C_0=\tfrac12(10-c)+\tfrac12\max\{-c,5-2c\}
=\begin{cases}
\dfrac{15-3c}{2},&0\le c\le5,\\[4pt]
5-c,&c>5.
\end{cases}
$$
立即停得 $5$ 分。比较可知，$C_0>5$ 当且仅当 $c<\frac53$，而 $C_0=5$ 恰在 $c=\frac53$ 时成立。所以
$$
S_0=\begin{cases}
\dfrac{15-3c}{2},&0\le c<\dfrac53,\\[4pt]
5,&c\ge\dfrac53.
\end{cases}
$$
若 $c<\frac53$，先走一步，看到 $10$ 停，看到 $0$ 则走到时刻 $2$ 再停。若 $c\ge\frac53$，最早最优规则在时刻 $0$ 停；其中 $c=\frac53$ 时，先走一步再采取最优选择也能达到同一个值。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解**

对甲，时刻 $1$ 已知道最后会得到 $4$ 还是 $0$。由式 (1.1)，在 $a$ 上 $S_1(a)=\max\{2,4\}=4$，在 $b$ 上 $S_1(b)=\max\{2,0\}=2$。时刻 $0$ 的继续价值是 $3$，比立即停的 $1$ 大，所以 $S_0=3$。最早规则先走到时刻 $1$，在 $b$ 上停，在 $a$ 上等到时刻 $2$。

对乙，时刻 $1$ 继续的条件期望为 $\frac12(4+0)=2$，恰好和停下相同。所以 $S_1=2$，而 $S_0=\max\{1,2\}=2$。按定理 1.4，最早规则在时刻 $1$ 停，不区分两条经历。

一般地，若 $\tau$ 对 $\mathcal G$ 是停止时刻，则对每个 $s$，事件 $\{\tau\le s\}$ 属于 $\mathcal G_s$，因而属于 $\mathcal F_s$。按定义 1.1，原来可用的每条规则在信息增加后仍可用，而且执行同一规则的收益 $X_\tau$ 不变。因此在较大的规则集合上取 $\mathbb E[X_\tau]$ 的最大值，不会比原来的最大值小。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解**

1. 从 $S_T=X_T$ 开始逆向归纳。若 $S_{s+1}=\mathbb E[X_T\mid\mathcal F_{s+1}]$，按引理 1.2 的两次平均规则，继续价值为
   $$
   C_s=\mathbb E[S_{s+1}\mid\mathcal F_s]
   =\mathbb E[X_T\mid\mathcal F_s].
   $$
   又因 $S_{s+1}\ge X_{s+1}$，引理 1.2 的单调性给出 $C_s\ge\mathbb E[X_{s+1}\mid\mathcal F_s]\ge X_s$。于是按式 (1.1)，$S_s=C_s$。归纳得到所求公式，而等到 $T$ 正好取得这个条件期望。若假设中的不等式逐点严格，则每个 $s<T$ 都有 $S_s>X_s$。第一次接触只能在 $T$，而定理 1.4 说明任何最优规则都不能比它更早。因此唯一最优规则是等到 $T$。
2. 同样从 $S_T=X_T$ 开始。若 $S_{s+1}=X_{s+1}$，则 $C_s=\mathbb E[X_{s+1}\mid\mathcal F_s]\le X_s$。由式 (1.1) 得 $S_s=X_s$，归纳完成。对每个起点 $t$，立即停获得 $X_t$，因此最优。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解**

把定理 1.4 证明中的 $U$ 换成已证相等的 $S$，则式 (1.2) 中的 $D_s$ 就是 $C_s$。右边是若干非负量之和的条件平均。因为每一点都有正概率，它等于零当且仅当各项逐点为零。所以最优恰好要求：

- 停下时：$S_\tau=X_\tau$。
- 仍继续时：对每个 $t\le s<T$，在 $\{\tau>s\}$ 上有 $S_s=C_s$。

下面检查 $\rho_t$。当 $t\le r<T$ 时，$\{\rho_t\le r\}$ 是事件 $\{X_s>C_s\}$（$t\le s\le r$）的并，属于 $\mathcal F_r$；当 $r<t$ 时它是空集，到 $r=T$ 时它是全空间。因此 $\rho_t\in\mathcal T_t$。若它在 $T$ 以前停下，当时必有 $X_s>C_s$，所以按式 (1.1) 有 $S_s=X_s$；若停在 $T$，也有 $S_T=X_T$。而在仍继续的时刻，有 $X_s\le C_s$，于是 $S_s=C_s$。两个条件都满足，故 $\rho_t$ 最优。

最后，若某条最优规则 $\tau$ 在某条经历上比 $\rho_t$ 晚，则该经历上的 $s=\rho_t$ 必小于 $T$。此时 $X_s>C_s$，所以 $S_s=X_s>C_s$，但 $\tau>s$ 又要求 $S_s=C_s$。这不可能。因此任一最优规则都逐点满足 $\tau\le\rho_t$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 按 $(a,b)$ 的顺序记表，则 $V_0=(3,6)$。从 $b$ 立即停得 $6$ 分，任何得分都不超过 $6$，所以对所有 $N\ge 0$，$V_N(b)=V(b)=6$。当 $N\ge 1$ 时，从 $a$ 可以立即得 $3$ 分，也可以继续到 $b$，使从那里起算的值 $6$ 多乘一次折扣。由第 2.2 节的递推，
$$
V_N=(\max\{3,6\beta\},6)\quad(N\ge 1).
$$
依命题 2.4 取极限，$V=(\max\{3,6\beta\},6)$。从 $a$ 出发，若 $\beta<1/2$，立即停严格更好；若 $\beta>1/2$，先继续到 $b$ 再停严格更好；若 $\beta=1/2$，两种做法都得 $3$ 分，因此两种首步动作都最优。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 取状态 $s_0,\ldots,s_{N+1}$。对 $0\le i\le N$，从 $s_i$ 继续一步必到 $s_{i+1}$；从 $s_{N+1}$ 继续则留在原地。令 $g(s_i)=0$（$0\le i\le N$），$g(s_{N+1})=M$，从 $x=s_0$ 出发。

在时刻 $N$ 或之前停下只能得零，所以 $V_N(s_0)=0$。第一次能取得正奖励是在时刻 $N+1$，那时停止恰好得到 $M\beta^{N+1}$。更早停得零，更晚停所得不超过 $M\beta^{N+1}$，永不停止也得零。因此 $V(s_0)=M\beta^{N+1}$，误差达到命题 2.4 的上界。这个构造包括 $N=0$ 的情形。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 由命题 2.4，$TV=V$。用三角不等式与命题 2.3，
$$
\|u-V\|_\infty
\le \|u-Tu\|_\infty+\|Tu-TV\|_\infty
\le \|u-Tu\|_\infty+\beta\|u-V\|_\infty.
$$
移项后除以 $1-\beta>0$，即得所求误差界。

对指定的表 $u$，两个状态的估计继续项分别是
$$
\beta(Pu)(a)=\tfrac14(2+8)=\tfrac52,\qquad
\beta(Pu)(b)=\tfrac12\cdot 8=4.
$$
与各自的停止项取最大值得 $Tu(a)=5/2$、$Tu(b)=8$，因此 $\|Tu-u\|_\infty=1/2$，误差界给出 $\|u-V\|_\infty\le 1$。由命题 2.3 证明中的加权平均估计，每个继续项 $\beta(Pu)(x)$ 与真正的继续项 $\beta(PV)(x)$ 相差至多 $1/2$。故
$$
\beta(PV)(a)\ge\tfrac52-\tfrac12=2>g(a),\qquad
\beta(PV)(b)\le 4+\tfrac12=\tfrac92<g(b).
$$
所以 $a$ 严格取继续分支，$b$ 严格取停止分支。命题 2.6 保证照此行事可取得停止值。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 在单状态例中，停在时刻 $t$ 得 $-\beta^t$，永不停止得零，所以 $V(s)=0$。截断后，在允许的时刻里停得越晚，扣分越少。对每个 $t\le N$，都有 $-\beta^t\le-\beta^N$，而固定在 $N$ 停止就取得 $-\beta^N$。故 $V_N(s)=-\beta^N$。取 $M=1$，误差为 $\beta^N>\beta^{N+1}$。命题 2.4 的证明原本用了强制停下的得分非负，这里不能再用。

一般地，有限截断允许的规则仍是无限视野允许的规则，所以 $V_N(x)\le V(x)$。对任意停时 $\tau$，在 $\tau\le N$ 的路径上截断不改变得分。在 $\tau>N$ 的路径上，原规则的得分至多为 $M\beta^{N+1}$，而截断规则的得分是 $\beta^N g(X_N)\ge -M\beta^N$。故
$$
Y_\tau-Y_{\tau\wedge N}\le M\beta^{N+1}+M\beta^N.
$$
如命题 2.4 的证明那样取期望，再对 $\tau$ 取上确界，得到对每个 $x\in S$ 都成立的界
$$
0\le V(x)-V_N(x)\le M(1+\beta)\beta^N.
$$

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 称一条有限路径可走，如果它的每一步转移概率都为正。允许长度为零的路径。假设从某个状态出发没有可走路径到达 $D$，记 $R$ 为从该状态沿可走路径能到达的状态集合。$R$ 非空，与 $D$ 不相交，并且从 $R$ 中任何状态一步转移到的、概率为正的状态仍在 $R$ 中。

因 $R$ 有限，可取 $z\in R$ 使 $V(z)=\max_{y\in R}V(y)$。由命题 2.4 的不动点方程和命题 2.6 对 $D$ 的定义，$z\notin D$ 意味着
$$
0\le g(z)<V(z)=\beta(PV)(z)\le\beta V(z).
$$
最后一个不等式是因为参与平均的状态都在 $R$ 中。这与 $V(z)>0$、$\beta<1$ 矛盾。因此，从每个状态都有可走路径到达 $D$。

为每个状态选一条这样的路径。取整数 $m\ge 1$，使所选路径的长度都不超过 $m$；令 $\delta$ 为这些路径的概率中的最小值。每条路径的概率是其各步条件转移概率之积，长度为零时取 $1$。因为状态数有限且每个乘积都为正，$\delta>0$。所以从任一状态出发，在至多 $m$ 步内命中 $D$ 的概率至少为 $\delta$。

在时刻 $km$，给定当时的全部记录，如果仍未命中 $D$，由马尔可夫性质，接下来的 $m$ 步内命中 $D$ 的条件概率仍至少为 $\delta$。因此
$$
\mathbb P_x(\tau^*>(k+1)m)
\le (1-\delta)\mathbb P_x(\tau^*>km)
\qquad(k\ge 0).
$$
迭代可得 $\mathbb P_x(\tau^*>km)\le (1-\delta)^k$ 对 $k\ge 1$ 成立。永不命中的概率不超过这里的任一个上界，而这些上界趋于零，所以 $\mathbb P_x(\tau^*<\infty)=1$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 首先，$M_\sigma$ 关于 $\mathcal F_\sigma$ 可测：对任一 Borel 集 $B$ 和 $u$，
$$
\{M_\sigma\in B\}\cap\{\sigma\le u\}
=\bigcup_{k=0}^u(\{\sigma=k\}\cap\{M_k\in B\})\in\mathcal F_u.
$$
它可积，因为其绝对值至多为 $\sum_{k=0}^T|M_k|$。取任意 $D\in\mathcal F_\sigma$，有
$$
\mathbf 1_D(M_\tau-M_\sigma)
=\sum_{u=0}^{T-1}\mathbf 1_{D\cap\{\sigma\le u\}\cap\{\tau>u\}}
(M_{u+1}-M_u).
$$
每个指示数的事件都在 $\mathcal F_u$ 中：前两部分的交集来自 $\mathcal F_\sigma$ 的定义，最后一部分来自 $\tau$ 是停时。对各项先条件于 $\mathcal F_u$ 再取总期望，鞅增量均值为零，故 $\mathbb E[\mathbf 1_D M_\tau]=\mathbb E[\mathbf 1_D M_\sigma]$。结合可测性，这正是条件期望等式。

反例取等概率为 $\pm1$ 的 $B$，初始无信息，时刻 $1$ 观察 $B$，时刻 $2$ 无新增信息。令 $Y_0=0,Y_1=B,Y_2=-B$。三个无条件期望都为零，但 $B=1$ 时在 $1$ 停，$B=-1$ 时在 $2$ 停，合法且 $Y_\tau\equiv1$。这里 $\mathbb E_1[Y_2]=-B$ 并不等于 $Y_1$，零均值不是鞅条件。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 时刻 $0$ 有 $\mathbb E_0[U_1]=1\le2$；时刻 $1$，由于 $C$ 独立于 $B$ 且均值为零，$\mathbb E_1[U_2]=1+B-\mathbf 1_{\{B=1\}}\le U_1$。由式 (3.3)，
$$
A_0=0,\quad A_1=1,\quad A_2=1+\mathbf 1_{\{B=1\}},\qquad
M_0=0,\quad M_1=B,\quad M_2=B+2C.
$$
$M$ 的两步增量分别为 $B,2C$，其条件均值确实都为零。题定停时只在 $B=-1$ 的分支经过第二步，而该分支的 $A_2-A_1=0$，因此 $A_\tau\equiv1$。用式 (3.1) 得 $\mathbb E[U_\tau]=2-\mathbb E[A_\tau]=1$。也可直接核对：$B=1$ 时 $U_\tau=2$，$B=-1$ 时 $U_\tau=2C$，后一支条件平均为零。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** $S_2=X_2$，且时刻 $1$ 已经知道 $X_2$，所以 $S_1=\max(X_1,X_2)$。在 $B=1$ 时，$(X_1,X_2)=(3,4)$、$S_1=4$；在 $B=-1$ 时，$(X_1,X_2)=(1,0)$、$S_1=1$。初始继续值得 $5/2$，优于立即停，所以 $S_0=5/2$、$A_1=0$，而 $A_2=S_1-X_2=\mathbf 1_{\{B=-1\}}$。最早最优规则先等到时刻 $1$，在正支继续到 $2$，在负支立刻停；两次停在的收益分别为 $4,1$。

固定在时刻 $1$ 时，$A_\tau-A_0=0$，但正支 $S_1-X_1=1$，故式 (3.5) 的第一项使平均少 $1/2$。固定在时刻 $2$ 时，$S_2-X_2=0$，但负支 $A_2-A_0=1$，故第二项使平均少 $1/2$。两条规则虽然都平均得 $2$，损失来自不同的分支和决策。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 令 $E_u=(\widehat M_u-\widehat M_s)-(M_u^*-M_s^*)$。沿任一路径，任一 $u\ge s$ 都有
$$
X_u-(\widehat M_u-\widehat M_s)
=X_u-(M_u^*-M_s^*)-E_u
\le S_s+\max_{s\le v\le T}|E_v|,
$$
其中用到了式 (3.7) 对每项的上界。取最大值再取 $\mathbb E_s$ 给出右侧估计；式 (3.6) 给出非负下界。又因 $E_s=0$，到 $u$ 的误差是第 $s$ 至第 $u-1$ 步的增量误差之和，故 $|E_u|\le\sum_{v=s}^{u-1}\varepsilon_v$。得到
$$
0\le D_s(\widehat M)-S_s\le\sum_{v=s}^{T-1}\varepsilon_v.
$$
$s=T$ 时两端相等，空和为零。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** $S_0=\max\{2,3/2\}=2$，而
$$
D_0(M)=\tfrac12\max\{2,a\}+\tfrac12\max\{2,3-a\}.
$$
这两项的平均为 $2$ 当且仅当 $a\le2$ 且 $3-a\le2$，即 $a\in[1,2]$。区间外至少有一项大于 $2$，另一项不低于 $2$，故不能取到最小值。Snell 包络的可预知增量是 $A_1=2-3/2=1/2$，于是
$$
M_1^*=S_1-S_0+A_1=(-3/2,3/2),
$$
对应 $a=3/2$。Doob 分解唯一，但对偶最小化的鞅可以不唯一。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 把位置从强到弱排列：第 $1$ 步是 $(1)$，第 $2$ 步把 $2$ 插到首位得 $(2,1)$，第 $3$ 步把 $3$ 插到底得 $(2,1,3)$，第 $4$ 步把 $4$ 插到第二位得 $(2,4,1,3)$。依次给这些位置分配标签 $4,3,2,1$，得到实际排列 $\pi=(2,4,1,3)$。

记 $G=\{(R_1,R_2,R_3)=(1,1,3)\}$。在 $G$ 上，位置 $2$ 是前三张中的最大者。由引理 4.2 的子集计数，全局最大标签已落在前三张的条件概率为 $3/4$，所以 $\mathbb P(\pi_2=4\mid G)=3/4$。由独立均匀性，$\mathbb P(R_4=2\mid G)=1/4$。第四张是全局最强恰当且仅当 $R_4=1$，所以 $\mathbb P(\pi_4=4\mid G)=\mathbb P(R_4=1\mid G)=1/4$。后二者数值相同，但不是同一事件。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 由式 (4.3)，
$$
\begin{aligned}
P_5(0)&=\frac15,\\
P_5(1)&=\frac15\left(1+\frac12+\frac13+\frac14\right)=\frac5{12},\\
P_5(2)&=\frac25\left(\frac12+\frac13+\frac14\right)=\frac{13}{30},\\
P_5(3)&=\frac35\left(\frac13+\frac14\right)=\frac7{20},\\
P_5(4)&=\frac45\cdot\frac14=\frac15.
\end{aligned}
$$
最大者为 $13/30$，在 $r=2$ 取得。$n=2$ 时，$r=0$ 选第一张，$r=1$ 选第二张；最大者等概率出现在两处，因此两条规则的胜率同为 $1/2$。在式 (4.5) 中，这个平手对应 $r=0$ 时和式只有一项 $1$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 若 $t\le r+1$，没有机会在 $t$ 之前停，所以 $\mathbb P(\tau\ge t)=1$。若 $r+1\le t\le n$，恰当且仅当前 $t-1$ 张中的最大者落在前 $r$ 张内，才没有在 $r+1,\ldots,t-1$ 遇到纪录。最大者位置在 $\{1,\ldots,t-1\}$ 中均匀，故 $\mathbb P(\tau\ge t)=r/(t-1)$；两条公式在 $t=r+1$ 一致。由于 $\tau=\sum_{t=1}^n\mathbf 1_{\{\tau\ge t\}}$，
$$
\mathbb E[\tau]
=r+r\sum_{j=r}^{n-1}\frac1j
=r+nP_n(r).
$$
当 $n=6,r=2$，$t=1,\ldots,6$ 的六个概率依次为 $1,1,1,2/3,1/2,2/5$，总和为 $137/30$。当 $r=r_n$ 且 $n$ 足够大时，$r_n\ge1$，由推论 4.6 得 $\mathbb E[\tau]/n=r_n/n+P_n(r_n)\to 2/e$。这个极限是观察张数的比例，不是胜率。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 设 $W=\{\pi_\tau=n\}$。对 $k=r+1,\ldots,n$，定理 4.4 的条件计数给出 $\mathbb P(W,\tau=k)=r/(n(k-1))$。当 $n$ 足够大时 $r\ge1$ 且 $P_n(r)>0$。对 $c<x<1$，记 $m=\lfloor nx\rfloor$，则最后有 $r<m<n$，故
$$
\mathbb P(\tau/n\le x\mid W)
=\frac{\sum_{j=r}^{m-1}1/j}{\sum_{j=r}^{n-1}1/j}
\ \longrightarrow\ \frac{\log(x/c)}{\log(1/c)}.
$$
确实，对 $b>r\ge2$，单调积分给出 $\log(b/r)\le\sum_{j=r}^{b-1}1/j\le\log((b-1)/(r-1))$，用 $b=m,n$ 分别夹住分子、分母。若 $x<c$，最终 $m\le r$，概率为零；在 $x=c$ 时，分子即使非零也至多为 $\max(0,m-r)/r\to0$。$x\ge1$ 时概率为一。得到连续的极限分布函数，在 $[c,1]$ 内按上述对数公式增长。令其等于 $1/2$，得 $\log(x/c)=\frac12\log(1/c)$，故中位数 $x=\sqrt c$。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 给定 $Y_1=x$，独立性使 $Y_2$ 仍均匀在 $[0,1]$。现在选的条件胜率是 $\mathbb P(Y_2<x\mid Y_1=x)=x$，等待的条件胜率是 $1-x$；相等的情形概率为零，取任一分支均可。于是 $x\ge1/2$ 时选第一个，$x<1/2$ 时等第二个，最优胜率为
$$
\int_0^{1/2}(1-x)\,dx+\int_{1/2}^1x\,dx=\frac38+\frac38=\frac34.
$$
这个最优性是对每个已见 $x$ 比较两种合法动作，不是对整个二元样本事后挑选。定义 4.1 不公布 $x$，第一张的相对名次恒为 $1$，没有任何信息可以据此在两种动作间切换；两种固定动作胜率都为 $1/2$。差别是信息，而非排列是否均匀。

</div>
