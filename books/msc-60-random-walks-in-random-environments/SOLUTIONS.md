# 习题解答

## 第一章

<div data-mb-solution="rwre-01-constant-bias-answer" data-mb-for="rwre-01-constant-bias">

**练习 1.1 解。** 右跳概率为 $3/4$，左跳概率为 $1/4$，故转移比 $\rho=1/3$。从 $x=1$ 到左端的距离为 2，整个区间宽度为 4。由几何和首达式，
$$
\mathsf P_\omega^1(\tau_3<\tau_{-1})
=\frac{1-(1/3)^2}{1-(1/3)^4}
=\frac{8/9}{80/81}=\frac9{10}.
$$
若改用公平硬币，则所有边权为一，首达概率为 $2/4=1/2$。

</div>

<div data-mb-solution="rwre-01-layer-order-answer" data-mb-for="rwre-01-layer-order">

**练习 1.2 解。** 第一组介质在 $-1,0,1$ 处的转移比分别为 $3,1/3,1$。从 $w_0=1$ 向右得到 $w_1=1$，向左得到 $w_{-1}=3,w_{-2}=1$。因此
$$
(w_{-2},w_{-1},w_0,w_1)=(1,3,1,1),\qquad
\mathsf P_\omega^0(\tau_2<\tau_{-2})=\frac{1+3}{1+3+1+1}=\frac23.
$$
对换以后，三个内部转移比为 $1,1/3,3$。这时 $w_1=3$，$w_{-1}=3$，再向左除以 $\rho_{-1}=1$ 得 $w_{-2}=3$。因此边权向量为 $(3,3,1,3)$，右端首达概率变为 $6/10=3/5$。两组介质用的是同一批右跳概率，位置变化改变了各边累积的转移比。

</div>

<div data-mb-solution="rwre-01-inverse-hitting-answer" data-mb-for="rwre-01-inverse-hitting">

**练习 1.3 解。** 首步方程要求在每个内部格点 $i$ 有
$$
h(i)=p_i h(i+1)+(1-p_i)h(i-1).
$$
由严格递增，$h(i+1)-h(i-1)>0$，这一线性方程唯一解为
$$
p_i=\frac{h(i)-h(i-1)}{h(i+1)-h(i-1)}\in(0,1).
$$
取这些概率后，$h$ 满足首步方程和指定边界值。定理 1.3 的差值递推说明这组边界方程的解唯一，所以 $h$ 就是所求首达函数。题设数值给出 $p_1=(1/4)/(3/4)=1/3$ 与 $p_2=(3/4-1/4)/(1-1/4)=2/3$。

</div>

<div data-mb-solution="rwre-01-two-step-survival-answer" data-mb-for="rwre-01-two-step-survival">

**练习 1.4 解。** 从 1 出发，存留两步要求先右到 2，再左回 1，概率为 $p_1q_2=(1/4)(1/2)=1/8$。从 2 出发则要求先左到 1，再右回 2，概率也是 $q_2p_1=1/8$。每两步后仍处于内部时都回到了原处，所以
$$
\mathsf P_\omega^i(\sigma>2k)=(1/8)^k\qquad(i=1,2).
$$
再多存留一步，从 1 只能向右，从 2 只能向左，故
$$
\mathsf P_\omega^1(\sigma>2k+1)=\tfrac14(1/8)^k,\qquad
\mathsf P_\omega^2(\sigma>2k+1)=\tfrac12(1/8)^k.
$$
逐样本有 $\sigma=\sum_{n\ge0}1_{\{\sigma>n\}}$，按单调收敛取期望并将奇偶项配成块。两个平均停止时间分别是
$$
\frac{1+1/4}{1-1/8}=\frac{10}{7},\qquad
\frac{1+1/2}{1-1/8}=\frac{12}{7}.
$$

</div>

<div data-mb-solution="rwre-01-annealed-hitting-answer" data-mb-for="rwre-01-annealed-hitting">

**练习 1.5 解。** 在三条边上，定理 1.3 的分子是 $w_0=1$，分母是 $1+\rho_1+\rho_1\rho_2$。转移比 $\rho_i$ 各以相同概率取 $3$ 或 $1/3$，故四种有序组合概率都是 $1/4$。

| $(\rho_1,\rho_2)$ | 给定环境先到 3 的概率 |
| --- | ---: |
| $(3,3)$ | $1/13$ |
| $(3,1/3)$ | $1/5$ |
| $(1/3,3)$ | $3/7$ |
| $(1/3,1/3)$ | $9/13$ |

对环境平均，得到
$$
\mathsf P^1(\tau_3<\tau_0)
=\frac14\left(\frac1{13}+\frac15+\frac37+\frac9{13}\right)=\frac{159}{455}.
$$
若各格点采用均值概率 $1/2$，先到右端的概率是 $(1-0)/(3-0)=1/3$。两结果之差为 $22/1365$。

</div>

## 第二章

<div data-mb-solution="rwre-02-return-biased-answer" data-mb-for="rwre-02-return-biased">

**练习 2.1 解。** 由 $\rho=1/2$ 得 $w_i=2^{-i}$，故 $s_+$ 有限而 $s_-=-\infty$。对任意整数 $x$，从边 $(x,x+1)$ 开始向右求和得 $s_+-s(x)=2^{1-x}$。由式（2.1），
$$
\mathsf P_\omega^0(\tau_{-k}<\infty)
=\frac{2}{2^{1+k}}=2^{-k}.
$$

从 $z$ 向左走一步后，因 $s_-=-\infty$，必然再到达 $z$。若先向右走到 $z+1$，再到达 $z$ 的概率为 $(s_+-s(z+1))/(s_+-s(z))=1/2$。所以永不返回的概率为 $(2/3)(1-1/2)=1/3$。记总访问数为 $N$，起点时刻算作第一次。每次回到 $z$ 后，强马尔可夫性质使再来一次的概率仍为 $2/3$，故 $\mathsf P_\omega^z(N\ge j)=(2/3)^{j-1}$ 对 $j\ge1$ 成立。求和得到 $\mathsf E_\omega^z N=3$。

</div>

<div data-mb-solution="rwre-02-outward-layers-answer" data-mb-for="rwre-02-outward-layers">

**练习 2.2 解。** 对 $i\ge1$，转移比为 $1/2$，故 $w_k=2^{-k}$ 对 $k\ge0$ 成立，总和 $s_+=2$。对 $i\le-1$，转移比为 $2$，而 $\rho_0=1/2$。由式（1.3），
$$
w_{-k}=2\,(1/2)^{k-1}\quad(k\ge1),
\qquad s_-=-\sum_{k=1}^\infty w_{-k}=-4.
$$
两侧尺度均有限。按命题 2.2，从原点向右无穷远的概率为 $(0-(-4))/(2-(-4))=2/3$。其余路径几乎必然向左无穷远，概率为 $1/3$。

</div>

<div data-mb-solution="rwre-02-log-bias-threshold-answer" data-mb-for="rwre-02-log-bias-threshold">

**练习 2.3 解。** 取 $p_i=3/4$ 时 $\rho_i=1/3$，取 $p_i=1/10$ 时 $\rho_i=9$。所以
$$
m=-\alpha\log3+2(1-\alpha)\log3=(2-3\alpha)\log3.
$$
介质在 $(0,1)$ 内有统一界。若 $\alpha<2/3$，$m>0$，向左无穷远。若 $\alpha=2/3$，$m=0$，常返。若 $\alpha>2/3$，$m<0$，向右无穷远。分类包括 $\alpha=0,1$ 的常环境。

当 $\alpha=5/8$，
$$
\mathbf E p_0=(5/8)(3/4)+(3/8)(1/10)=81/160>1/2.
$$
但这时 $m=(1/8)\log3>0$，路径几乎必然向左无穷远。

</div>

<div data-mb-solution="rwre-02-centered-stop-answer" data-mb-for="rwre-02-centered-stop">

**练习 2.4 解。** 引理 2.4 的独立块论证保证 $\sigma$ 几乎必然有限。增量为 $\pm1$ 且阈值为整数，退出时恰好取 $S_\sigma=a$ 或 $S_\sigma=-b$。与引理 2.4 的截断停时计算相同，$\mathbb E S_{\sigma\wedge n}=0$，并且这些变量有界，因此 $\mathbb E S_\sigma=0$。写 $u=\mathbb P(S_\sigma=a)$，有 $au-b(1-u)=0$，故 $u=b/(a+b)$。

对平方差，$S_j^2-S_{j-1}^2=2S_{j-1}\xi_j+1$。乘上 $1_{\{\sigma\ge j\}}$ 后，交叉项期望为零，因为 $S_{j-1}1_{\{\sigma\ge j\}}$ 由过去决定，且 $\mathbb E\xi_j=0$。于是
$$
\mathbb E S_{\sigma\wedge n}^2
=\sum_{j=1}^n \mathbb P(\sigma\ge j)=\mathbb E(\sigma\wedge n).
$$
左侧使用有界收敛，右侧使用单调收敛，得到
$$
\mathbb E\sigma=\mathbb E S_\sigma^2
=a^2\frac{b}{a+b}+b^2\frac{a}{a+b}=ab.
$$

</div>

<div data-mb-solution="rwre-02-finite-defects-answer" data-mb-for="rwre-02-finite-defects">

**练习 2.5 解。** 两个环境的边权分别记为 $w_i,w_i'$。式（1.2）给出
$$
\frac{w_i'}{w_i}=\frac{\rho_i'}{\rho_i}\frac{w_{i-1}'}{w_{i-1}}.
$$
在包含全部改动的有限区间之外，$\rho_i'/\rho_i=1$，因此边权之比在左、右两条尾部上分别固定为一个正数。有限多项的改变和尾部乘以正的常数都保持正项级数的敛散性。左右尺度各自是否有限因此保持不变。

在练习 2.2 的介质中，只改成 $p_0=u$，右侧边权 $2^{-k}$ 保持原值。左侧第一条边权变成 $w_{-1}=u/(1-u)$，其余左边权依次减半。所以 $s_+=2$、$s_-=-2u/(1-u)$。由命题 2.2，从 0 向右无穷远的概率为
$$
\frac{2u/(1-u)}{2+2u/(1-u)}=u.
$$
两侧尺度始终有限，路径仍分别可以趋向两侧无穷远，但两种方向的概率分配随 $u$ 改变。

</div>
