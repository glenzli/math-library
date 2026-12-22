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

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 记正面事件为 $A$。$t<3/4$ 时 $\{\tau\le t\}$ 为空；$3/4\le t<1$ 时它是已揭示的 $A$；$t\ge1$ 时它是全集。因此 $\tau$ 为停时。向下取整后送到 $1/2$ 的恰为 $A$，故 $\{\lfloor\tau\rfloor_D\le1/2\}=A$，而 $A$ 在 $1/2$ 尚不可测，不是停时。向上取整则在正面和反面都取 $1$，是停时。这并不是说向下取整总会失败，而是它没有像向上取整那样的一般可执行性保证。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 对 $s<t$ 展开 $B_t=B_s+(B_t-B_s)$，由增量条件均值为零、条件二阶矩为 $t-s$，
$$
\mathbb E(B_t^2-t\mid\mathcal F_s)=B_s^2+(t-s)-t=B_s^2-s,
$$
故这是连续鞅。同理 $B$ 本身是鞅。因为 $\mathbb E B_T^2=T$，引理 5.2 给 $\mathbb E\sup_{t\le T}B_t^2\le4T$；于是 $\sup_{t\le T}|B_t^2-t|\le\sup_{t\le T}B_t^2+T$ 可积，$\sup_{t\le T}|B_t|$ 也可积。对两个鞅分别使用定理 5.1，起点都为零，得到 $\mathbb E B_\tau=0$ 及 $\mathbb E(B_\tau^2-\tau)=0$。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 每条曲线最高为 $1$，在 $t=\Theta$ 达到。由于 $\Theta$ 在时刻零可测，选择 $\tau=\Theta$ 是合法停时，连续值为 $1$。网格策略在最接近 $\Theta$ 的网格点停，若有两个最近点固定选较早的；因为该选择在时刻零就能算出，也合法。任何网格时刻的收益都不会比这个选择更高，故
$$
v_n=1-\mathbb E[\operatorname{dist}(\Theta,D_n)^2],\qquad
0\le1-v_n\le\Delta_n^2/4.
$$
网格总包含两端，最远的内点是相邻两点的中点；取 $\Theta=\Delta_n/2$ 为常数即达上界。这显示通用连续模的误差界不必刻画某个光滑峰顶的真实收敛阶。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 对任何随机或确定时刻 $\tau$，都有 $R_\tau<1$，所以其期望严格小于 $1$；常时刻从左逼近 $1$ 又使收益逼近 $1$，故连续停止值恰为不可达的上确界 $1$。在 $D_n$ 上，$1$ 处收益为零，最大的前一个网格值为 $1-\Delta_n=1-2^{-n}$，故 $v_n=1-2^{-n}$（$n=0$ 时也是零）。定理 5.3 假定路径连续；这个例子的 $\omega_R(\Delta)$ 对任何 $\Delta>0$ 实际为 $1$，因可取 $s\uparrow1$、$t=1$。因此用连续性让连续模趋零的证明步骤失效，虽然此处可另外直接算出网格值的收敛。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 设 $M_t=e^{\lambda B_t-\lambda^2t/2}$。因 $B_t-B_s$ 独立于 $\mathcal F_s$ 且为 $N(0,t-s)$，有 $\mathbb E(e^{\lambda(B_t-B_s)}\mid\mathcal F_s)=e^{\lambda^2(t-s)/2}$，所以 $\mathbb E(M_t\mid\mathcal F_s)=M_s$。$M_T$ 有二阶矩，依据引理 5.2 可对 $H_b\wedge T$ 使用定理 5.1，其中 $H_b$ 是首次到达 $b$；它的停时性来自路径连续和可数稠密时刻的上确界。在 $H_b\le T$ 时首次到达处取值恰为 $b$，所以 $M_{H_b\wedge T}\ge e^{\lambda b-\lambda^2 T/2}$ 在该事件上成立。其余时候 $M$ 非负，故
$$
1=\mathbb E M_{H_b\wedge T}\ge e^{\lambda b-\lambda^2T/2}\mathbb P(H_b\le T).
$$
取 $\lambda=b/T$ 优化指数，并用 $\{H_b\le T\}=\{\sup_{t\le T}B_t\ge b\}$，得到所需上界。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 当 $b\ge\max\{x,0\}$ 时，(6.1) 给横线规则收益 $F_x(b)=b e^{-\alpha(b-x)}$；$x=b$ 时也包括立即停止。$F_x'(b)=e^{-\alpha(b-x)}(1-\alpha b)$，在 $b_*=1/\alpha$ 前为正、之后为负。若 $x<b_*$，允许区间包含 $b_*$，取 $b_*$ 得 $b_* e^{\alpha(x-b_*)}$；若 $x\ge b_*$，区间从 $x$ 开始，取 $b=x$ 得 $x$。这些恰是公式 (6.2) 的数值，但单凭此计算只是一个可达下界，全体停时可能按路径信息使用不同于确定横线的规则。排除更高收益要用正文的上鞅覆盖证明。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 令 $Y_t=X_t-k=(x-k)+\sigma B_t$。它使用相同的信息流，改后的收益恰等于 $(Y_t)_+$，折扣也未改变。所以值等于正文函数 $v$ 在 $x-k$ 的值：
$$
V_k(x)=
\begin{cases}
b_* e^{\alpha(x-k-b_*)},&x<k+b_*,\\
x-k,&x\ge k+b_* .
\end{cases}
$$
阈值在 $X$ 的坐标中是 $k+b_*$。从下面开始，首次到达它时停；从它上面或正好在它上面则立即停。平移初值不改变布朗增量、折扣及允许停时的集合，所以已经由定理 6.2 证明了上界，不必另证上鞅性质。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 在 $t>0$，$B_t$ 与 $\sqrt t Z$ 同分布，其中 $Z$ 标准实高斯。由积分 $\mathbb E Z_+=\int_0^\infty z e^{-z^2/2}\,dz/\sqrt{2\pi}=1/\sqrt{2\pi}$，确定时刻的折扣收益为 $\sigma e^{-rt}\sqrt{t/(2\pi)}$。它在 $t=0$ 为零，$t\to\infty$ 时趋零，在 $t>0$ 的对数导数为 $-r+1/(2t)$，故最大在 $t=1/(2r)$，值为 $\sigma e^{-1/2}/(2\sqrt{\pi r})$。定理 6.2 给可适应停止的值 $\sigma e^{-1}/\sqrt{2r}$，两值之比 $\sqrt{e/(2\pi)}<1$。可适应的优势来自观察到高读数时就收下，而不是把所有路径锁在同一时刻。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 高斯增量变换的指数率现在是 $\mu\alpha+\sigma^2\alpha^2/2$；令它等于 $r$ 得唯一正根
$$
\alpha=\frac{\sqrt{\mu^2+2r\sigma^2}-\mu}{\sigma^2}.
$$
对从 $x<b$ 出发的首达时刻，正文的停止证明仍成立：剩余项在未到达时至多 $e^{-rT}$，所以折扣变换仍是 $e^{-\alpha(b-x)}$，不必假定负漂移时总能到达。取 $b_*=1/\alpha$，同样候选 $v(x)=b_*e^{\alpha(x-b_*)}$（$x<b_*$）并在 $x\ge b_*$ 取 $x$，仍覆盖收益且在 $b_*$ 处 $C^1$。
将验证中的算子换成 $\mathcal L_\mu f=(\sigma^2/2)f''+\mu f'-rf$。在 $x<b_*$，根方程给 $\mathcal L_\mu v=0$；在 $x>b_*$，有
$$
\mathcal L_\mu v=\mu-rx\le\mu-r/\alpha=-\sigma^2\alpha/2<0 .
$$
卷积仍保留不等式，因为算子的系数都是常数。对 $e^{-rt}\mathbb E v_\epsilon(z+\mu t+\sigma B_t)$ 求导，在正文两项基础上增加 $\mu v_\epsilon'$，故同样得到覆盖所有折扣收益的上鞅；有限时间上确界仍由 $(1+|x|+|\mu|T+\sigma\sup_{t\le T}|B_t|)$ 的常数倍控制。先有界停止再用 Fatou，给全体停时的上界；首达折扣变换或立即停止达到它。因此新阈值确为 $1/\alpha$。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 令式 (6.1) 中 $r\downarrow0$。按无限时刻收益为零的约定，左边单调趋于 $\mathbb P(H_b<\infty)$，右侧趋 $1$，故几乎必到。现可用
$$
\frac{1-e^{-rH_b}}{r}=\int_0^{H_b}e^{-rs}\,ds
$$
随 $r\downarrow0$ 单调趋于 $H_b$。因此
$$
\mathbb E H_b=\lim_{r\downarrow0}\frac{1-e^{-c\sqrt r}}{r}=\infty,\qquad
c=\frac{\sqrt2(b-x)}{\sigma}>0,
$$
因 $1-e^{-c\sqrt r}$ 与 $c\sqrt r$ 的比趋 $1$。另一方面，若 $x=0$ 且没有折扣，任意确定时刻 $t$ 的平均收益是 $\sigma\sqrt{t/(2\pi)}$，随 $t$ 发散。因此没有折扣的优化问题已不具有有限的最优值，不能用简单去掉指数因子的方式继续套用 (6.2)。

</div>


## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 上界触及概率为 $(x-a)/(b-a)=3/5$，平均时间为 $(x-a)(b-x)/\sigma^2=3\cdot2/2=3$。下界概率相应为 $2/5$，且两端混合的均值为 $(3/5)3+(2/5)(-2)=1$，与起点一致。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 当 $g$ 凹时 $\mathbb E X_\tau=x$，Jensen 给 $\mathbb E g(X_\tau)\le g(x)$，立即停取得等号。若 $g$ 仿射，Jensen 对一切合法 $\tau$ 都取等，收益期望恒为 $g(x)$；所以没有两种规则可以仅按期望收益严格排序，尽管它们的时间或终点分布可以不同。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 凸函数位于由 $(a,g(a))$、$(b,g(b))$ 连接的弦之下。任意凹上界又必须位于这条弦之上，故这条弦恰为 $C_g$。等到外边界的首达规则由它取得最优值。若严格凸且 $a<x<b$，弦在 $x$ 处严格高于 $g(x)$，故立即停严格次优。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 包络在 $[-2,-1]$ 为 $x+2$，在 $[-1,1]$ 为 $1$，在 $[1,2]$ 为 $2-x$。三段斜率 $1,0,-1$ 递减，所以凹；它支配给定分段线，且只在中部可能严格大于 $g$。任意凹上界都须压住 $(-1,1)$ 与 $(1,1)$ 两点的水平弦，所以这的确最小。从 $x=1/2$ 起，值为 $1$，等到第一次碰 $-1$ 或 $1$ 即可；两个终点收益都为 $1$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 由 (7.1)，
$$
\mathbb E_x X_{\tau_2}^2-\mathbb E_x X_{\tau_1}^2
=\sigma^2\bigl(\mathbb E_x\tau_2-\mathbb E_x\tau_1\bigr)
=\sigma^2\mathbb E_x(\tau_2-\tau_1)\ge0.
$$
若二者有正概率严格不等，右边严格正。读数作为鞅，合法停止后的均值仍是 $x$；变化的是其二阶矩（也是方差），这就是二次收益能上升的原因。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解答。** $\kappa=1/2$，故 $b_*=\min(4,1)=1$。从 $x=1/4$ 起到 $\pm1$ 的平均时间为 $(1-1/16)/2=15/32$。两端毛收益都是 $1$，平均成本是 $1\cdot15/32=15/32$，所以净值为 $17/32$。也可按 (8.3) 得 $(1/2)(1/16)+1-1/2=17/32$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解答。** 对每个允许 $\tau$，
$$
\mathbb E[(X_\tau)_+-c\tau]
=\frac{x}{2}+\frac12\mathbb E[|X_\tau|-2c\tau],
$$
因为停止读数的均值仍为 $x$。右边第一项固定，故阈值为 $b=\min(B,\sigma^2/(4c))$，最优值为 $x/2+(1/2)v_{2c}^{|\cdot|}(x)$。详细地，在 $|x|\le b$ 时等于 $x/2+(c/\sigma^2)x^2+b/2-(c/\sigma^2)b^2$，而在外段等于 $x_+$。虽然原收益不对称，去掉均值固定的仿射部分后，停时的优化与对称的绝对值问题完全相同。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解答。** 由 (7.1) 和 Jensen，$\mathbb E g(X_\tau)\le g(x)$。扣去非负成本便得 $\mathbb E[g(X_\tau)-c\tau]\le g(x)$；$\tau=0$ 给 $g(x)$。若 $\mathbb E\tau>0$，因为 $c>0$，从同一个上界至少扣去一项严格正数，所以严格比立即停差，不必知道包络形状。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解答。** 令 $c_0=\sigma^2/(2B)$。当 $c\le c_0$，$b_*=B$，零点值 $v_c(0)=B-cB^2/\sigma^2$；当 $c\ge c_0$，$b_*=\sigma^2/(2c)$，零点值 $\sigma^2/(4c)$。在 $c_0$ 两式同为 $B/2$，左导数 $-B^2/\sigma^2$ 与右导数 $-\sigma^2/(4c_0^2)$ 相等，故可微。两段导数分别为 $-B^2/\sigma^2$ 和 $-\sigma^2/(4c^2)$，恰等于 $-b_*^2/\sigma^2$，是从零出发的最优平均观察时间的相反数。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解答。** 对任意允许时刻，(7.1) 给净值 $x^2+(\sigma^2-c)\mathbb E\tau$。若 $c<\sigma^2$，等待系数为正，$\tau=H$ 使期望时间最大，值为 $x^2+(1-c/\sigma^2)(x-a)(b-x)$。若 $c>\sigma^2$，立即停达到最大值 $x^2$。若 $c=\sigma^2$，等待时间系数正好为零，所以所有合法停时都给净值 $x^2$。初始在边界时只容许立即停，三个公式都适用。

</div>
