# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由命题 1.3，
$$
u_0=1,\qquad u_1=\tfrac13,\qquad u_2=\tfrac19,\qquad
u_3=\tfrac13u_2+\tfrac23u_0=\tfrac{19}{27}.
$$

第一段至多长 $3$，所以 $N_3\ge1$。每段至少长 $1$，所以 $N_3\le3$。按定义 1.1，$N_3=j$ 等价于 $S_j\le3<S_{j+1}$。逐一检查这三个取值：

- $N_3=1$：第一段长 $3$，或者第一段长 $1$、第二段长 $3$。两种情况互斥，概率之和为 $\tfrac23+\tfrac13\cdot\tfrac23=\tfrac89$。
- $N_3=2$：前两段都长 $1$，第三段长 $3$。若前两段有一段长 $3$，其总长会超过 $3$；若第三段长 $1$，第三次更换也会计入。因此概率为 $(\tfrac13)^2\cdot\tfrac23=\tfrac2{27}$。
- $N_3=3$：前三段都长 $1$，概率为 $(\tfrac13)^3=\tfrac1{27}$。

这里各段独立，所以指定连续几段的长度时可以相乘。由这个分布，
$$
\mathbb E N_3=1\cdot\tfrac89+2\cdot\tfrac2{27}+3\cdot\tfrac1{27}
=\tfrac{31}{27}.
$$
用命题 1.2 的期望公式，得到同一个结果：
$$
\mathbb E N_3=u_1+u_2+u_3=\tfrac13+\tfrac19+\tfrac{19}{27}
=\tfrac{31}{27}.
$$

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 时间表是 $S_j=jY$。若 $Y=1$，每个非负整数时刻都更新；若 $Y=2$，只有偶数时刻更新。因此对每个整数 $m\ge0$，
$$
u_{2m}=1,\qquad u_{2m+1}=\tfrac12.
$$

这里单段的分布仍给出 $p_1=p_2=\tfrac12$。命题 1.3 中的初值 $u_0=1$ 正确，在 $n=1$ 时也有 $u_1=p_1u_0$。但在 $n=2$ 时，递推右端是
$$
p_1u_1+p_2u_0=\tfrac14+\tfrac12=\tfrac34,
$$
而实际的 $u_2$ 是 $1$。所以最早在 $n=2$ 失效。

命题 1.3 的证明用到了后续间隔与第一段独立。这里一旦知道 $X_1=1$，就知道 $X_2=1$，因而 $\Pr(I_2=1\mid X_1=1)=1$，而不是重新起算时所用的 $u_1=\tfrac12$。正是这一步不能沿用。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 由定义 1.6，$A_n+R_n\le2$ 且 $R_n\ge1$，所以年龄只可能是 $0$ 或 $1$。对 $n\ge1$，命题 1.7 给出
$$
\Pr(A_n=0)=u_n,\qquad \Pr(A_n=1)=q u_{n-1}.
$$
两项相加为 $1$，所以 $u_n=1-q u_{n-1}$。由这个一阶关系得到
$$
u_n=\frac{1-(-q)^{n+1}}{1+q}\qquad(n\ge0).
$$
确实，公式在 $n=0$ 时给出 $u_0=1$；若它对 $n-1$ 成立，则
$$
u_n=1-q\frac{1-(-q)^n}{1+q}
=\frac{1-(-q)^{n+1}}{1+q},
$$
归纳即得所求公式。

当 $0\le q<1$ 时，$(-q)^{n+1}$ 趋于 $0$，所以极限为 $1/(1+q)$；其中 $q=0$ 时每个 $u_n$ 都等于 $1$。当 $q=1$ 时，偶数项为 $1$，奇数项为 $0$，没有极限。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 由命题 1.7，将联合概率对 $b\ge r+1$ 求和，得
$$
\Pr(A_n=a,\ R_n>r)=u_{n-a}\Pr(X_1>a+r).
$$
同一命题给出 $\Pr(A_n=a)=u_{n-a}\Pr(X_1>a)$。题设保证这个乘积为正，因此相除并约去 $u_{n-a}$，得到
$$
\Pr(R_n>r\mid A_n=a)=\frac{\Pr(X_1>a+r)}{\Pr(X_1>a)}.
$$

现在取 $p_1=p_3=\tfrac12$。对任意 $m\ge1$，前 $m$ 段都长 $1$ 就会在时刻 $m$ 更新，所以 $u_m\ge 2^{-m}>0$；另外 $u_0=1$。因而对 $n\ge2$，由命题 1.7，年龄为 $1$ 和年龄为 $2$ 都有正概率。取 $r=1$，上式给出
$$
\Pr(R_n>1\mid A_n=1)=1,\qquad
\Pr(R_n>1\mid A_n=2)=0.
$$
若 $A_n$ 与 $R_n$ 独立，这两个条件概率都应等于 $\Pr(R_n>1)$。它们却不相等，因此对每个 $n\ge2$，两种寿命都不独立。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 先设这样的模型存在。对 $1\le k\le m$，用命题 1.3 在时刻 $k$ 的递推，把末项 $p_k u_0=p_k$ 单独取出：
$$
p_k=w_k-\sum_{j=1}^{k-1}p_j w_{k-j}.
$$
当 $k=1$ 时，这给出 $p_1=w_1=c_1$。若前 $k-1$ 个 $p_j$ 已经等于相应的 $c_j$，上式就给出 $p_k=c_k$。由归纳，所有这 $m$ 个间隔概率都被唯一确定。概率非负，且这部分概率的总和不超过 $1$，所以题中的两个条件都是必要的。

反过来，设每个 $c_k\ge0$ 且 $\sum_{k=1}^m c_k\le1$。令
$$
p_k=c_k\quad(1\le k\le m),\qquad
p_{m+1}=1-\sum_{k=1}^m c_k,\qquad
p_k=0\quad(k\ge m+2).
$$
这是一份正整数上的概率分布。让各段间隔独立地按它取值。由命题 1.3，$u_0=1=w_0$。若 $u_i=w_i$ 对 $0\le i<k$ 成立，其中 $1\le k\le m$，则
$$
u_k=c_k+\sum_{j=1}^{k-1}c_j w_{k-j}=w_k,
$$
最后一步用的是 $c_k$ 的定义。归纳说明指定的前 $m+1$ 项确实能实现。

对于 $(1,\tfrac12,\tfrac18)$，有 $c_1=\tfrac12$，而
$$
c_2=\tfrac18-\tfrac12\cdot\tfrac12=-\tfrac18.
$$
这个值不能是间隔概率，因此这三个数不能是同一模型的前三个更新质量。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1。** 每轮的长度和收益组成独立同分布的对，两项都可积，且
$$
\mathbb E X_1=\frac{2+6}{2}=4,\qquad
\mathbb E R_1=\frac{6-6}{2}=0.
$$
由定理 2.4，$C_0(n)/n$ 几乎必然趋于零。

而 $R_i/X_i$ 等概率地取 $3$ 和 $-1$。这些比值是独立同分布的有界随机变量，由结果 2.2，
$$
\frac1j\sum_{i=1}^j\frac{R_i}{X_i}
\longrightarrow \frac{3+(-1)}2=1
\qquad\text{几乎必然}.
$$
两种极限不同：一张亏损订单占六天，不能只给它与两天订单相同的时间权重。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2。** 未到末日时，已经收入 $2k$ 元而尚未支付费用。到最后一天，两笔都计入。因此
$$
H_i(k)=
\begin{cases}
2k,&0\le k<X_i,\\
X_i-5,&k=X_i.
\end{cases}
$$
这个式子也适用于一天周期，此时只有初值和结清值。整个周期内，$2k\le 2X_i$，$|X_i-5|\le X_i+5$，所以 $B_i\le 2X_i+5$，右侧可积。

完整记录由 $X_i$ 决定，故独立同分布。记 $\mu=\mathbb E X_1$，由定理 2.7 的条件 2，
$$
\frac{C(n)}n\longrightarrow\frac{\mu-5}{\mu}
=1-\frac5\mu
\qquad\text{几乎必然}.
$$
末日的单日净额为 $2-(X_i+5)=-X_i-3$。若 $X_1$ 没有固定上界，$X_i+3$ 也没有，因此不存在统一的有限常数上界。这不妨碍每轮的累计净额有一个可积的随机上界。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3。** 在长 $x$ 天的周期内，日初剩余寿命依次为 $x,x-1,\ldots,1$。每遇到一个不超过 $h$ 的读数，就给随后的一天记 $1$ 分。整轮得分为 $\min(x,h)$。完整记录由周期长度决定，因而独立同分布；逐日得分非负，整轮得分不超过 $h$。由定理 2.7 的条件 1，
$$
\frac1n\sum_{t=0}^{n-1}\mathbf 1_{\{W(t)\le h\}}
\longrightarrow
\frac{\mathbb E\min(X_1,h)}{\mu}
=\frac1\mu\sum_{k=1}^h\mathbb P(X_1\ge k)
\qquad\text{几乎必然}.
$$
最后一个等号来自 $\min(X_1,h)=\sum_{k=1}^h\mathbf 1_{\{X_1\ge k\}}$。$h=0$ 时没有符合条件的日子，右边也是零。

当 $X_i=3$ 恒成立时，$t=3j,3j+1,3j+2$ 的读数分别为 $3,2,1$。所以 $\mathbb P(W(t)\le 1)$ 依次重复 $0,0,1$，没有极限；但前 $n$ 天中符合条件的天数比例仍趋于 $1/3$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4。** 正面时 $C_0(n)=9\lfloor n/3\rfloor$，所以日均极限为 $3$；反面时 $C_0(n)=5\lfloor n/5\rfloor$，所以日均极限为 $1$。这两个极限各以概率 $1/2$ 出现。相比之下，
$$
\frac{\mathbb E R_1}{\mathbb E X_1}
=\frac{(9+5)/2}{(3+5)/2}=\frac74,
$$
并不是任何一条路径上的日均极限。

问题在于所有周期共用同一次抛掷，周期之间不独立。例如，$\mathbb P(X_1=3,X_2=3)=1/2$，而两个边际概率的乘积为 $1/4$。各周期记录虽然同分布，却不满足定理 2.4 的独立性条件。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5。** 对每个正整数 $K$，$\min(X_i,K)$ 独立同分布且有界。由结果 2.2，它们的样本平均几乎必然趋于 $\mathbb E\min(X_1,K)$。对所有 $K$ 取可数交，在所得概率为一的事件上，每个 $K$ 都给出
$$
\liminf_{j\to\infty}\frac{S_j}{j}
\ge \mathbb E\min(X_1,K)
\ge \sum_{r=1}^K r\,\mathbb P(X_1=r).
$$
因为 $\mathbb E X_1=+\infty$，最右端随 $K$ 增大而趋于无穷，故 $S_j/j\to+\infty$。

每个 $S_j$ 仍是有限的，所以和引理 2.3 的证明一样，$N(n)\to\infty$。对充分大的 $n$，利用 $S_{N(n)}\le n$ 得
$$
0\le \frac{N(n)}n\le \frac{N(n)}{S_{N(n)}}\longrightarrow 0.
$$
另一方面，$R_i$ 独立同分布且可积。由结果 2.2，在其样本平均也收敛的路径上，
$$
\frac{C_0(n)}n
=\left(\frac1{N(n)}\sum_{i=1}^{N(n)}R_i\right)\frac{N(n)}n
\longrightarrow 0.
$$
第一个因子趋于有限的 $\mathbb E R_1$，第二个因子趋于零。这两个结论同时成立的事件仍有概率一。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解**

平均轮长为 $\mu=1\cdot(2/3)+4\cdot(1/3)=2$。由命题 3.2，
$$
\pi(0,1)=\frac13,\qquad
\pi(0,4)=\pi(1,3)=\pi(2,2)=\pi(3,1)=\frac16.
$$
其余寿命对的概率都为零。对应四天周期的四项合计为 $4/6=2/3$。

某轮开始的那天恰好满足 $A=0$。按天抽样时，这个事件的极限概率为 $1/3+1/6=1/2>0$，所以可用联合概率和边际概率的极限相除，得到
$$
\mathbb P_\pi(L=4\mid A=0)=\frac{\pi(0,4)}{\mathbb P_\pi(A=0)}
=\frac{1/6}{1/2}=\frac13.
$$
在整本日历里，四天周期每轮贡献四天；只在每轮开始时查看，则每轮只贡献一天。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解**

在更新日，$A_t=0$ 且 $W_t=0$；在非更新日，$A_t\ge1$，此时可以等到的第一次更新就是严格晚于 $t$ 的第一次更新，所以 $W_t=B_t$。由命题 3.2 和推论 3.3，零值的长期日比例为 $\mathbb P_\pi(A=0)=1/\mu$。对任意整数 $w\ge1$，取值 $w$ 的长期日比例为
$$
\mathbb P_\pi(A\ge1,B=w)
=\frac1\mu\sum_{a\ge1}p_{a+w}
=\frac{\mathbb P(X_1\ge w+1)}{\mu}.
$$
因为 $X_1\ge1$，最后一个表达式在 $w=0$ 时也给出正确的比例。这正是年龄在 $w$ 处的长期日比例，也是 $B-1$ 在 $w$ 处的平稳概率。

分布相同并不意味着逐日相等。特别地，$W_0=0$，而 $B_0-1=X_1-1$。若要求所有时刻的等式几乎必然成立，就必须有 $\mathbb P(X_1=1)=1$。反过来，在这种分布下，所有间隔同时等于一的概率为一。于是每一天都是更新日，$W_t=0$、$B_t=1$，所求等式成立。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解**

在同一条间隔序列上把所有更新时刻乘以 $d$。在第 $dk+r$ 天前已经发生的更新次数，和原过程第 $k$ 天前（含当天）的一样：$dS_n\le dk+r$ 当且仅当 $S_n\le k$。因此
$$
(A'_{dk+r},B'_{dk+r})=(dA_k+r,\ dB_k-r).
$$
例 1.8 已给出原过程的指定日极限，三个寿命对 $(0,1),(0,2),(1,1)$ 的极限概率各为 $1/3$。在固定剩余类 $r$ 上，新过程的三个极限寿命对是
$$
(r,d-r),\qquad(r,2d-r),\qquad(d+r,d-r),
$$
也各为 $1/3$，其余寿命对的概率为零。它们分别在各自的总寿命下穷尽 $a+b=d$ 或 $a+b=2d$ 的全部寿命对：年龄 $a$ 除以 $d$ 的余数唯一指定 $r$。因此各剩余类的极限等权混合，恰给这 $3d$ 个寿命对各 $1/(3d)$。新过程平均轮长为 $3d/2$，两种轮长各有概率 $1/2$；由命题 3.2，同一数值 $(1/2)/(3d/2)$ 正是按天观察的长期比例。

特别地，第 $dk$ 天出现 $(0,d)$ 的概率趋于 $1/3$，而在其余剩余类上恒为零。指定日没有统一的极限，但长日历上这个事件的比例趋于 $1/(3d)$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解**

记 $s_m=\mathbb P(X_1\ge m)$，其中 $m\ge1$，并令 $q=1/\mu\in(0,1]$。由推论 3.3，$\mathbb P_\pi(B=1)=1/\mu$，且 $\mathbb P_\pi(A=m-1)=s_m/\mu$。若 $A$、$B$ 独立，则命题 3.2 给出
$$
\frac{p_m}{\mu}
=\mathbb P_\pi(A=m-1,B=1)
=\frac{s_m}{\mu}\frac1\mu.
$$
所以 $p_m=q s_m$，从而 $s_{m+1}=s_m-p_m=(1-q)s_m$。由 $s_1=1$，当 $0<q<1$ 时，得到 $s_m=(1-q)^{m-1}$ 及 $p_m=q(1-q)^{m-1}$。当 $q=1$ 时，$p_1=1$，对应恒为一的间隔。

反过来，若间隔服从参数 $0<q<1$ 的几何分布，则 $s_m=(1-q)^{m-1}$。由 $X_1=\sum_{m\ge1}\mathbf{1}_{\{X_1\ge m\}}$，取期望并求几何级数，得到 $\mu=\sum_{m\ge1}s_m=1/q$。于是由命题 3.2 和推论 3.3，
$$
\pi(a,b)=q^2(1-q)^{a+b-1}
=\bigl[q(1-q)^a\bigr]\bigl[q(1-q)^{b-1}\bigr]
=\mathbb P_\pi(A=a)\mathbb P_\pi(B=b).
$$
这些等式对所有寿命对成立，故两个坐标独立。若 $q=1$，两个坐标分别恒为零和一，也独立。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解**

由定义 3.1，第 $i$ 轮的严格剩余寿命从 $X_i$ 逐日减到一。所以这一轮的等待天数总和是 $H_i=X_i(X_i+1)/2$。这些天数非负，窗末未结清的一段最多贡献所在轮的全部得分。于是
$$
\sum_{i=1}^{N(T)}H_i
\ \le\ \sum_{t=0}^{T-1}B_t
\ \le\ \sum_{i=1}^{N(T)+1}H_i.
$$

若 $\mathbb E[H_1]<\infty$，则 $H_i$ 独立同分布且可积，由强大数律，前 $n$ 轮平均得分几乎必然趋于 $\mathbb E[H_1]$。由于轮长独立同分布、取正整数值且均值 $\mu<\infty$，从零时刻更新起步时，第 2.1 节的完成轮数结论给出 $N(T)/T\to1/\mu$，几乎必然。因此 $N(T)$ 和 $N(T)+1$ 都趋于无穷，且它们除以 $T$ 都趋于 $1/\mu$。将两个界分别写成每轮平均得分乘以每单位时间的轮数，可知它们除以 $T$ 后都趋于 $\mathbb E[H_1]/\mu$。夹逼即得所求。

若 $\mathbb E[H_1]=+\infty$，对每个正整数 $K$，用 $\min(H_i,K)$ 代替下界里的 $H_i$，仍得到有效的下界。截断得分独立同分布且有界，沿用刚才对下界的强大数律和轮数结论，得
$$
\liminf_{T\to\infty}\frac1T\sum_{t=0}^{T-1}B_t
\ge \frac{\mathbb E[\min(H_1,K)]}{\mu}
\qquad\text{几乎必然}.
$$
正整数 $K$ 只有可数多个，可以在同一个概率为一的事件上使用全部这些不等式。由单调收敛，右边随 $K\to\infty$ 增至 $+\infty$，所以样本平均也趋于 $+\infty$。

最后，给定尾概率对应的概率质量是 $p_m=1/m^2-1/(m+1)^2$。各项非负且望远镜求和得到总和为一。用非负项求和，
$$
\mu=\sum_{m\ge1}\mathbb P(X_1\ge m)=\sum_{m\ge1}\frac1{m^2}<\infty.
$$
另一方面，$H_1=\sum_{m\ge1}m\,\mathbf{1}_{\{X_1\ge m\}}$，所以
$$
\mathbb E[H_1]=\sum_{m\ge1}m\,\mathbb P(X_1\ge m)=\sum_{m\ge1}\frac1m=+\infty.
$$
这确实给出了平均轮长有限、逐日记录的等待天数的样本平均却发散的过程。由推论 3.3，平稳分布下严格剩余寿命的期望也等于 $\sum_{m\ge1}m\,\mathbb P(X_1\ge m)/\mu$，在此例中同样为无穷。

</div>
