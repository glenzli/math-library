# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 按定义 1.1，细分割的两个正概率块 $\{a,b\}$ 和 $\{c,d\}$ 上的均值分别是
$$
\frac{5+2\cdot 2}{1+2}=3,\qquad
\frac{0+4\cdot 5}{1+4}=4.
$$
因此 $\mathbb E[Y\mid\mathcal Q]$ 在 $a,b,c,d,e$ 上依次为 $3,3,4,4,0$。粗分割的正概率块 $\{a,b,c,d\}$ 的概率为一，直接计算得其均值为
$$
\frac{5+2\cdot 2+0+4\cdot 5}{8}=\frac{29}{8}.
$$
因此 $\mathbb E[Y\mid\mathcal P]$ 在前四个点上均为 $29/8$，在 $e$ 上为零。若先取细块均值，再在粗块上平均，两个细块的权重分别是 $3/8$ 和 $5/8$，结果仍为
$$
\frac38\cdot 3+\frac58\cdot 4=\frac{29}{8}.
$$
在零概率块 $\{e\}$ 上两种算法都按约定给出零。这验证了命题 1.2 第 3 项。改动 $Y(e)$ 不会改变任何条件均值：它不影响正概率块上的计算，而零概率块的条件均值由约定给定。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 每个 $X_t$ 按定义 1.1 在 $\mathcal P_t$ 的各块上为常数，所以序列适应。对每个 $0\le t<N$，因为 $\mathcal P_{t+1}$ 加细了 $\mathcal P_t$，由命题 1.2 第 3 项，
$$
\mathbb E[X_{t+1}\mid\mathcal P_t]
=\mathbb E[\mathbb E[Y\mid\mathcal P_{t+1}]\mid\mathcal P_t]
=\mathbb E[Y\mid\mathcal P_t]=X_t
$$
几乎处处成立。故 $X$ 是鞅。又因 $Y$ 在每个末层块上取常值，在正概率块上取平均不会改变它，所以 $X_N=Y$ 几乎处处。

设 $Z$ 是同一信息序列下另一个满足 $Z_N=Y$ 几乎处处的鞅。固定 $0\le t\le N$。命题 1.5 的鞅等式给出 $Z_t=\mathbb E[Z_N\mid\mathcal P_t]$ 几乎处处。由于 $Z_N$ 与 $Y$ 在所有正概率点上相等，式（1.1）给出的正概率块均值相同，故 $Z_t=\mathbb E[Y\mid\mathcal P_t]=X_t$ 几乎处处。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** $X_t$ 由前 $t$ 次抛掷决定，且 $X_t\ge 3-t\ge0$。给定任一前缀，下一抛使当前值加一或减一，各有概率 $1/2$，因此下一期的条件均值等于当前值。按定义 1.3，这是非负鞅。

时刻零的值为三，故 $A_0=\varnothing$。第一抛若为正面就立刻到四，故 $A_1=\{HHH,HHT,HTH,HTT\}$。第一抛若为反面，时刻一的值是二，时刻二最多到三，故 $A_2=\varnothing$。要从第一抛反面的路径到达四，后两抛必须都是正面，所以 $A_3=\{THH\}$。每条路径的概率是 $1/8$，于是 $\mathbb P(A)=5/8$。

这五条越界路径的终值依次为 $6,4,4,2,4$，故
$$
\mathbb E[X_3\mathbf 1_A]=\frac{6+4+4+2+4}{8}=\frac52
=4\,\mathbb P(A).
$$
三次增量的期望都为零，因此 $\mathbb E X_3=3$。式（1.2）的第一步取等，第二步严格。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** $Z_t$ 在 $\mathcal P_t$ 的各块上为常数，$|Z_t|$ 也是如此。对每个 $0\le t<N$ 和每个正概率块 $C\in\mathcal P_t$，三角不等式给出
$$
\left|\frac{\sum_{\omega\in C}p_\omega Z_{t+1}(\omega)}{\mathbb P(C)}\right|
\le
\frac{\sum_{\omega\in C}p_\omega |Z_{t+1}(\omega)|}{\mathbb P(C)}.
$$
按式（1.1），左边是 $|\mathbb E[Z_{t+1}\mid\mathcal P_t]|$ 在该块上的值，右边是 $\mathbb E[|Z_{t+1}|\mid\mathcal P_t]$ 在该块上的值。由于 $Z$ 是鞅，左边等于 $|Z_t|$。所以 $|Z|$ 满足定义 1.3 的次鞅不等式，又因它非负，定理 1.6 应用于 $|Z|$ 就给出所求上界。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 记 $W_t=\mathbb E[X_N\mid\mathcal P_t]$。在定理 1.6 的证明中，$A_t$ 是 $\mathcal P_t$ 的整块的并。因此命题 1.2 第 1 项给出 $\mathbb E[X_N\mathbf 1_{A_t}]=\mathbb E[W_t\mathbf 1_{A_t}]$。把 $A$ 按 $A_t$ 分拆，并从每组减去 $\lambda\mathbb P(A_t)$，得到
$$
\begin{aligned}
\mathbb E X_N-\lambda\mathbb P(A)
&=\mathbb E[X_N\mathbf 1_{A^c}]
 +\sum_{t=0}^N\mathbb E[(W_t-X_t)\mathbf 1_{A_t}]\\
&\quad+\sum_{t=0}^N\mathbb E[(X_t-\lambda)\mathbf 1_{A_t}].
\end{aligned}
$$
第一项非负，因为 $X_N$ 非负；第二组的每一项非负，因为命题 1.5 给出 $W_t\ge X_t$；第三组的每一项非负，因为 $A_t$ 上有 $X_t\ge\lambda$。

有限个非负数的和为零，当且仅当每一项都为零。有限概率空间上，一个非负随机变量的期望为零，当且仅当它在所有正概率点上为零：任何正概率点上的正值都会给期望带来正贡献。因此上式右边为零，恰好对应题中三个条件，没有正概率点的事件不施加额外限制。由于 $\lambda>0$，左边为零恰好是概率上界取等。若 $X$ 是鞅，命题 1.5 直接给出 $W_t=X_t$ 几乎处处，所以条件 3 自动满足。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 两个时刻都只取 $1,2$，所以只需检查时刻 $1$ 的事件。其余时刻的「已经停下」事件不是空集就是全集。对 $R$，
$$
\{R\le1\}=\{Y_1=1\}\in\sigma(Y_1),
$$
故 $R$ 是有界停止时刻。对 $L$，
$$
\{L\le1\}=\{Y_1=1,\ Y_2=0\}.
$$
在时刻 $1$ 的信息块 $\{Y_1=1\}$ 中，$Y_2=0$ 和 $Y_2=1$ 都有正概率，而上述事件只取了其中一部分，故它不属于 $\sigma(Y_1)$。因此 $L$ 虽然取值不超过 $2$，却不是停止时刻。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 信息流为 $\mathcal F_0=\sigma(C)$、$\mathcal F_1=\sigma(C,X_1)$ 和 $\mathcal F_n=\sigma(C,X_1,X_2)$（$n\ge2$）。读数 $M_n$ 由当时信息确定，且有界，因而可积。对 $j=1,2$，由于 $X_j$ 与 $\mathcal F_{j-1}$ 独立且均值为 $0$，有 $\mathbb E(M_j\mid\mathcal F_{j-1})=M_{j-1}$。后续读数不变，鞅等式也成立。停止条件由
$$
\{T\le0\}=\{C=0\},\qquad
\{T\le1\}=\{C=0\}\cup\{C=1,\ X_1=1\}
$$
以及 $T\le2$ 得到。

当 $C=0$ 时，记录值为 $0$，概率为 $1/2$。当 $C=1,X_1=1$ 时，记录值为 $3$，概率为 $1/4$。剩下的情形 $C=1,X_1=-1$ 要等到第二步：若 $X_2=1$，记录值为 $2$；若 $X_2=-1$，记录值又是 $0$。后两种情形各有概率 $1/8$。因此
$$
\mathbb P(M_T=0)=\frac58,\qquad
\mathbb P(M_T=2)=\frac18,\qquad
\mathbb P(M_T=3)=\frac14.
$$
直接计算得 $\mathbb E M_T=2/8+3/4=1$，与定理 2.4 所给的 $\mathbb E M_0=2\mathbb E C=1$ 一致。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 对每个 $n\ge0$，
$$
Y_n=\sum_{j=0}^{n-1}\mathbf 1_{\{T=j\}}M_j
+\mathbf 1_{\{T\ge n\}}M_n.
$$
由命题 2.2，前面各项的指示事件属于 $\mathcal F_j\subseteq\mathcal F_n$，最后一个也属于 $\mathcal F_n$（$n=0$ 时是全集）。各项都 $\mathcal F_n$ 可测，且绝对值分别受对应的 $|M_j|$ 或 $|M_n|$ 控制，所以 $Y_n$ 可测且可积。

若 $T\le n$，从 $n$ 到 $n+1$ 不再改变 $Y$；若 $T\ge n+1$，则这一步的改变量是 $M_{n+1}-M_n$。于是
$$
Y_{n+1}-Y_n=\mathbf 1_{\{T\ge n+1\}}(M_{n+1}-M_n).
$$
对任意 $B\in\mathcal F_n$，事件 $B\cap\{T\ge n+1\}$ 属于 $\mathcal F_n$。对这个事件使用定理 2.4 证明中的条件期望检验式和 $M$ 的鞅等式，得到 $\mathbb E[\mathbf 1_B(Y_{n+1}-Y_n)]=0$。由于 $Y_n$ 已知是 $\mathcal F_n$ 可测且可积的，这正说明 $\mathbb E(Y_{n+1}\mid\mathcal F_n)=Y_n$ 几乎处处。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 由定理 2.4，$M_R$ 和 $M_T$ 都可积。在 $R\le T\le N$ 的路径上，从第 $R+1$ 步到第 $T$ 步逐项相加，得到
$$
\mathbf 1_A(M_T-M_R)
=\sum_{k=1}^N\mathbf 1_{A\cap\{R<k\}\cap\{T\ge k\}}(M_k-M_{k-1}).
$$
这个等式几乎处处成立，且 $R=T$ 时没有改变量被计入。对每个 $1\le k\le N$，事件
$$
A\cap\{R<k\}=\bigcup_{j=0}^{k-1}(A\cap\{R=j\})
$$
属于 $\mathcal F_{k-1}$，因为并中的每一项属于 $\mathcal F_j$。命题 2.2 又给出 $\{T\ge k\}\in\mathcal F_{k-1}$。所以每项的指示事件都在第 $k-1$ 步已知。用鞅等式和定理 2.4 证明中的事件检验式，每项期望都是 $0$。取期望后即得所求；$N=0$ 时和为空，等式同样成立。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 例 2.6 已证明 $\tau<\infty$ 几乎处处，因此几乎每条路径上的截断读数从时刻 $\tau$ 起保持不变，$H$ 几乎处处有限。对 $m\ge2$，由于截断读数不超过 $1$ 且都是整数，$H\ge m$ 当且仅当某个截断读数不超过 $-m$。步长为一格，所以这又等价于在到达 $1$ 之前先到达 $-m$。用例 2.6 中 $\sigma_m$ 的两端退出概率，得到
$$
\mathbb P(H\ge m)=\mathbb P(S_{\sigma_m}=-m)
=1-\frac{m}{m+1}=\frac1{m+1}.
$$
此外，$\tau<\infty$ 时最终读数为 $1$，故 $\mathbb P(H\ge1)=1$。

对每个整数 $N\ge2$，有 $H\wedge N=\sum_{m=1}^N\mathbf 1_{\{H\ge m\}}$，因为右边恰好数出了不超过 $H$ 的前 $N$ 个正整数。于是
$$
\mathbb E H\ \ge\ \mathbb E(H\wedge N)
=1+\sum_{m=2}^N\frac1{m+1}.
$$
右端随 $N$ 增大而无界，故 $\mathbb E H=+\infty$。又因为每步只走一格，从 $0$ 出发有 $|S_{\tau\wedge n}|\le\tau\wedge n\le\tau$，所以 $H\le\tau$，从而 $\mathbb E\tau=+\infty$。若有可积随机变量 $Z$ 对每个 $n$ 都满足 $|S_{\tau\wedge n}|\le Z$ 几乎处处，则去掉这可数多个零概率例外后可取上确界，得到 $H\le Z$ 几乎处处。这与 $\mathbb E H=+\infty$ 矛盾。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 时刻 $0$ 虽然已经在线上方的端点 $2$，但此前没有买入，不能算一次完成。按定义 3.1，第一对是 $(1,3)$，第二次买入在时刻 $4$。

当 $N=6$ 时，第二次买入还没有等到卖价，所以 $U_6=1$。由命题 3.4，
$$
G_6(x)=(x_3-x_1)+(x_6-x_4)=(2-0)+(0-(-1))=3.
$$
当 $N=7$ 时，第二对 $(4,7)$ 完成，且没有未完成的买入。因此 $U_7=2$，而
$$
G_7(x)=(x_3-x_1)+(x_7-x_4)=(2-0)+(2-(-1))=5.
$$
另一组合法配对是 $(1,3)$ 与 $(6,7)$，因为 $x_6=0$ 也符合买入条件。这一组同样达到两趟，由命题 3.2 知次数已是最大。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 过程适应且可积。因为 $\mathcal F_0$ 平凡，
$$
\mathbb E[X_1\mid\mathcal F_0]=7\cdot\tfrac14+3\cdot\tfrac34=4=X_0,
$$
故它是鞅。两条路径上都在时刻 $0$ 买入，所以 $H_1=1$。按原价的损益 $X_1-4$ 分别为 $3$ 和 $-1$，故 $\mathbb E G_1(X)=0$。仅当 $X_1=7$ 时完成一趟，所以 $\mathbb E U_1=1/4$。

命题 3.8 左边为 $3/4$。右边的初始正部是零，终点正部以概率 $1/4$ 为 $3$，其余时候为零，因此右边也是 $3/4$，不等式取等。

若把未完成的交易改记成从未买入，相当于使用 $\widetilde H_1=\mathbf 1_{\{X_1=7\}}$。这个事件的概率为 $1/4$，不属于平凡的 $\mathcal F_0$，所以该持仓不可预测。改记后得到的正平均值 $3/4$ 来自事后剔除了亏损，并不是从时刻 $0$ 就能执行的规则产生的期望损益。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** $X_s\ge b$、$X_t\le a$ 等价于 $-X_s\le-b$、$-X_t\ge-a$，且时序不变。最早配对规则因此给出 $D_N(a,b;X)=U_N(-b,-a;-X)$。因为 $X$ 是实值、适应、可积的鞅，把条件期望等式两边乘以 $-1$，就知道 $-X$ 在同一信息流下仍是鞅。对 $-X$ 使用命题 3.8，得到
$$
(b-a)\mathbb E D_N(a,b)
\le \mathbb E[(b-X_N)^+]-\mathbb E[(b-X_0)^+].
$$

对确定性路径，把不高于 $a$ 的时刻记为低，不低于 $b$ 的时刻记为高，略去中间价格。将连续相同的记号并成一组。按定义 3.1，从低组换到高组时，恰有一笔在低组开始的交易在高组的第一个时刻完成；在同一高组内不会再次完成，因为还没遇到新的低价。反过来，每次完成也必定发生在这样一次换组。下穿同理，对应从高组换到低组。两种换组交替出现，所以次数之差的绝对值至多为一。若没有换组，两种次数都是零。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** $X_n$ 由截至时刻 $n$ 的信息决定，并且
$$
|X_n|\le 2\sum_{j=1}^n 3^{-j}=1-3^{-n}\le1,
$$
所以它适应、可积，并有同一个确定界。由于 $\mathbb E\xi_n=(-2)/3+2/3=0$，且 $\xi_n$ 独立于过去，给定时刻 $n-1$ 的信息时，增量 $3^{-n}\xi_n$ 的条件期望为零。因此它满足定理 3.9 的鞅条件。每个增量都非零；所有步同时非零的事件也有概率一。

级数绝对收敛，极限为 $X_\infty=\sum_{j=1}^\infty 3^{-j}\xi_j$。对任意整数 $t\ge n$，
$$
|X_t-X_n|\le 2\sum_{j=n+1}^t3^{-j}\le 3^{-n}.
$$
这既给出了所求的上界，也给出了 $|X_\infty-X_n|\le 3^{-n}$。对固定的 $a<b$，选 $n$ 使 $3^{-n}<b-a$。若一趟上穿在 $s\ge n$ 时开始，在 $t>s$ 时完成，就要有 $X_t-X_s\ge b-a$；但同一尾项估计给出 $|X_t-X_s|\le3^{-s}\le3^{-n}$，矛盾。因此，不断变化并不意味着还能跨过具有固定宽度的区间。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 对整数 $N\ge m$，记 $U_{m,N}$ 为只用时刻 $m,\ldots,N$ 计算的上穿次数。把 $m$ 当作新的时刻零，过程仍相对于相应的信息流适应、可积，条件期望等式仍成立。因此命题 3.8 给出
$$
r(b-a)\mathbb P(U_{m,N}\ge r)
\le (b-a)\mathbb E U_{m,N}
\le \mathbb E[(X_N-a)^+]-\mathbb E[(X_m-a)^+].
$$
第一步用的是：在 $\{U_{m,N}\ge r\}$ 上次数至少为 $r$，其余地方也非负。

由命题 3.2，左边的事件随 $N$ 递增，它们的并正是 $A_{m,r}$：任何给定的 $r$ 趟完整上穿，都在某个有限的时刻以前完成。由概率对递增事件的连续性，左边趋于 $r(b-a)\mathbb P(A_{m,r})$。右边的第一项也收敛，因为 $(X_N-a)^+$ 几乎必然趋于 $(X_\infty-a)^+$，且都被同一个有限常数 $(M-a)^+$ 控制；有界收敛定理给出期望的收敛。这就证明了所求不等式。再用一次同样的有界收敛，$\mathbb E[(X_m-a)^+]$ 趋于 $\mathbb E[(X_\infty-a)^+]$，故右边趋于零。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 在 $|X_n|>K$ 上，$|X_n|\le |X_n|^p/K^{p-1}$，故阈值外的期望统一不超过 $\sup_n\mathbb E|X_n|^p/K^{p-1}$，趋于零。给定过去，$\epsilon_n/n$ 的期望零，所以题中的部分和是鞅。由独立性、零均值和 $\epsilon_j^2=1$，有 $\mathbb E X_n^2=\sum_{j=1}^n 1/j^2$，一致有界。取 $p=2$ 并用定理 4.5，即得几乎必然及 $L^1$ 收敛。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 因为第 $j$ 轮的成功概率为 $j(j+2)/(j+1)^2$，将两个分式分别连乘并消去中间因子，得到
$$
r_n=\mathbb P(A_n)=\prod_{j=1}^n\frac j{j+1}\frac{j+2}{j+1}
=\frac{n+2}{2(n+1)}\longrightarrow \tfrac12.
$$
条件于前 $n$ 轮，在 $A_n$ 上成功再乘 $\mathbb P(A_{n+1}\mid A_n)=r_{n+1}/r_n$，于是 $\mathbb E[X_{n+1}\mid\mathcal F_n]=X_n$；在补事件，两边均为零。由事件递减，$\mathbb P(A_\infty)=1/2$，其中 $A_\infty=\bigcap_n A_n$。所以 $X_\infty=2\mathbf1_{A_\infty}$，取 $0,2$ 各半。这里 $0\le X_n\le2$，所以还由支配收敛得 $L^1$ 收敛且极限均值仍为一。与例题 4.2 的区别是现在存活概率保持正限，不会把一整份均值集中到越来越罕见、越来越大的余额上。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** $-X_n$ 是次鞅，且 $(-X_n)^+=0$，故定理 4.1 说明 $-X_n$ 有可积有限的几乎必然极限。取相反数得所需的非负 $X_\infty$。Fatou 引理给出 $\mathbb E X_\infty\le\liminf_n\mathbb E X_n\le\mathbb E X_0$。反例可以取单点空间上的 $X_n=1/(n+1)$；它是超鞅，在 $L^1$ 中趋于零，但初值均值为一。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 写 $S=\tau\wedge n$、$D=\{|X_S|>K\}$。对 $0\le j\le n$，事件 $\{S=j\}\cap D=\{S=j\}\cap\{|X_j|>K\}$ 属于 $\mathcal F_j$。用定理 4.5 的 $X_j=\mathbb E[X_\infty\mid\mathcal F_j]$，分组后得 $\mathbb E[|X_S|\mathbf1_D]\le\mathbb E[|X_\infty|\mathbf1_D]$；同理取 $D=\Omega$ 得 $\mathbb E|X_S|\le\mathbb E|X_\infty|$。将右边按 $|X_\infty|$ 是否超过 $R$ 分割，用 $\mathbb P(D)\le\mathbb E|X_\infty|/K$，先取 $R$ 控制 $X_\infty$ 的尾部，再令 $K\to\infty$，尾界就一致于 $n$ 地趋零。故停住的变量族一致可积。又因 $\tau<\infty$ 几乎必然，几乎每条路径上 $X_{\tau\wedge n}$ 最终等于 $X_\tau$。命题 4.4 得 $L^1$ 收敛；[第二章](02_stopping_time_gambling_free.md)的有界停时保均值结论给出 $\mathbb E X_{\tau\wedge n}=\mathbb E X_0$，取极限即可。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** $X_0=\mathbb E Y=3/2$；对 $n\ge1$，由独立性 $\mathbb E[B\mid A]=1/2$，故 $X_n=2A+1/2$，这也是 $X_\infty$。实际的 $Y=2A+B$ 从未等于这个极限，因为 $B$ 只取 $0,1$。观察越来越久还不能知道 $B$，终值表示只承诺估计所使用信息下的条件均值。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 第一项均值为零；对后两项，系数 $1+\epsilon_1$ 与 $1+\epsilon_2$ 在相应的前一步已经知道，而新 $\epsilon_k$ 独立于已知信息且均值为零。所以三项都是鞅差。由于 $\epsilon_k^2=1$，各项平方在前一步已经确定：
$$
[M]_3=\langle M\rangle_3=1+(1+\epsilon_1)^2+(1+\epsilon_2)^2.
$$
每个后续的平方项以概率 $1/2$ 取零、以概率 $1/2$ 取四，期望为二。因此由命题 5.2，$\mathbb E M_3^2=1+2+2=5$。事件 $\{D_2=0\}$ 恰好是 $\{D_1=-1\}$，概率是 $1/2$；它们的交集概率也是 $1/2$ 而不是 $1/4$。所以 $D_1,D_2$ 虽然正交，仍然相互依赖。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 若 $H_k=\epsilon_k$，每项变换后的增量是 $\epsilon_k^2=1$，故从零起步的过程恒等于 $n$。条件平均每步增加一，所以它不是鞅；这里的权重用了本步才揭晓的信息。

若 $H_1=0$ 而 $H_k=\epsilon_{k-1}$（$k\ge2$），则权重对 $\mathcal F_{k-1}$ 可测。条件平方 $\mathbb E(D_k^2\mid\mathcal F_{k-1})=1$，故按命题 5.6，变换是零起点鞅，方差为 $\mathbb E\sum_{k=1}^n H_k^2=n-1$。这一步并不需要证明变换后的增量彼此独立，只用它们是平方可积鞅差。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 因为 $T$ 是停止时刻，$\{T\ge k\}$ 是 $\{T\le k-1\}$ 的补集，故 $H_k=\mathbf 1_{\{T\ge k\}}$ 对 $\mathcal F_{k-1}$ 可测。即使 $T=0$，都有
$$
M_T-M_0=\sum_{k=1}^n\mathbf 1_{\{T\ge k\}}D_k
$$
（若 $T=0$，所有指示量均为零）。$H_k$ 有界且 $H_k^2=H_k$，用命题 5.6 得
$$
\mathbb E(M_T-M_0)^2
=\mathbb E\sum_{k=1}^n\mathbf 1_{\{T\ge k\}}\mathbb E(D_k^2\mid\mathcal F_{k-1})
=\mathbb E\langle M\rangle_T.
$$
右边是可预测的条件平方记账，在每一步先取上一刻下的条件平均，然后只累计被停止规则保留的那些步；它并不把某一条路径上的实际平方和等同于这个预测值。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 展开乘积增量，
$$
M_kN_k-M_{k-1}N_{k-1}= M_{k-1}E_k+N_{k-1}D_k+D_kE_k.
$$
这些乘积可积，由 Cauchy–Schwarz 和鞅差条件（如有需要先截断前一时刻因子）可得前两项对 $\mathcal F_{k-1}$ 的条件均值为零。第三项的条件均值正是题设要减去的那一个增量，故扣除其累计和后所得过程是鞅。

对题中具体的两列增量，$(\epsilon_k,\eta_k)$ 独立于前一刻信息且坐标间独立。所以
$$
\mathbb E[\epsilon_k(a\epsilon_k+b\eta_k)\mid\mathcal F_{k-1}]=a.
$$
补偿量是 $na$。与另一个鞅共有的那部分增量贡献了 $a$，独立且中心化的一部分没有贡献。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 在顺次揭晓的信息下，$D_k$ 是鞅差，且 $\mathbb E D_k^2=1/k^2$。总和收敛，故由命题 5.7 得到平方可积的极限。对固定 $n$，令 $m\to\infty$ 用 $M_m$ 的 $L^2$ 收敛及命题 5.2，
$$
\mathbb E|M_\infty-M_n|^2
=\lim_{m\to\infty}\sum_{k=n+1}^m\frac1{k^2}
=\sum_{k>n}\frac1{k^2}\le\int_n^\infty x^{-2}\,dx=\frac1n.
$$
改成 $\epsilon_k/\sqrt k$ 后，$\mathbb E D_k^2=1/k$，调和级数发散，因而 $\sup_n\mathbb E M_n^2=+\infty$，按命题 5.7 不会有 $L^2$ 收敛。这一推理直接否定的是平方收敛，并没有单独判定路径是否收敛。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 两个符号相同的两种情况，终点为 $2$ 或 $-2$，沿途最大绝对值为 $2$。符号相反的两种情况，终点是零，最大绝对值为第一步的 $1$。每种符号对等概率，故
$$
\Pr(M_2^*=1)=1/2,\quad \Pr(M_2^*=2)=1/2,\quad
\mathbb E(M_2^*)^2=\frac{1+4}{2}=\frac52.
$$
两个增量方差各为 $1$，$B_{0,2}=2$。命题 6.4 的阈值概率上界等于 $2/2^2=1/2$，这次恰好等于真概率；二阶矩上界是 $4B_{0,2}=8$，大于真值 $5/2$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 若前面已有零，则之后一直是零；若前面全为一，下一项以概率 $q$ 变成旧值的 $1/q$ 倍，以概率 $1-q$ 变成零。条件平均为旧值，所以过程是非负鞅，$\mathbb E M_n=\mathbb E M_0=1$。若首次零出现在第 $j+1$ 步，$j<n$，最大值为 $q^{-j}$，概率为 $q^j(1-q)$；若一直为一，最大值为 $q^{-n}$，概率为 $q^n$。故
$$
\mathbb E M_n^*=\sum_{j=0}^{n-1}q^{-j}q^j(1-q)+q^{-n}q^n
=1+n(1-q).
$$
对任意固定的 $q<1$，这个数随 $n$ 无界，而终点的 $L^1$ 范数始终是 $1$。因此无法用独立于时域的常数控制两者之比。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 各项方差是 $4^{-k}$，所以 $B_m=\sum_{k>m}4^{-k}=4^{-m}/3$。推论 6.5 给出
$$
\Pr\!\left(\sup_{k\ge m}|M_k-M_m|>\epsilon\right)
\le\frac{4^{-m}}{3\epsilon^2},\qquad
\mathbb E\!\left[\sup_{k\ge m}|M_k-M_m|^2\right]\le\frac43\,4^{-m}.
$$
取 $\epsilon=1/8$，概率界变为 $64/(3\cdot4^m)$；要求它至多为 $1/100$，等价于 $4^m\ge6400/3$。由于 $4^5=1024$、$4^6=4096$，最小的 $m$ 为 $6$。这只是用这个概率界确定的时点，并非对实际路径的断言。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 条件 Jensen 应用于凸函数 $x\mapsto\|x\|_2$，给出
$$
\mathbb E(\|M_{k+1}\|_2\mid\mathcal F_k)
\ge\|\mathbb E(M_{k+1}\mid\mathcal F_k)\|_2=\|M_k\|_2.
$$
各分量可积，因而欧氏长度也可积。定理 6.2 取 $p=2$ 后提供
$$
\mathbb E\max_{k\le n}\|M_k\|_2^2\le4\mathbb E\|M_n\|_2^2.
$$
终点平方可积也确保每个先前分量平方可积，因为 $M_k$ 是 $M_n$ 的条件期望。逐分量应用命题 5.2，再对有限的分量求和，便得
$$
\mathbb E\|M_n\|_2^2
=\mathbb E\|M_0\|_2^2+\sum_{k=1}^n\mathbb E\|M_k-M_{k-1}\|_2^2.
$$
由此得到用增量平方量控制向量最大偏移的上界。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 在路径收敛的事件上，$|M_\infty-M_m|\le\sup_{j\ge m}|M_j-M_m|$，因为左边是右边所列数值的一个极限。因此对每个 $k\ge m$，
$$
|M_k-M_\infty|\le |M_k-M_m|+|M_\infty-M_m|
\le2\sup_{j\ge m}|M_j-M_m|.
$$
先取上确界，再平方和取期望，按推论 6.5 得到 $4\cdot4 B_m=16B_m$。$M_\infty$ 通常依赖时刻 $k$ 之后的信息，所以 $M_k-M_\infty$ 未必对 $\mathcal F_k$ 可测。例如 $M_0=0$，从时刻 $1$ 起恒为一个当时才揭晓的公平符号，那么 $M_0-M_\infty$ 对初始的平凡信息并不可测。没有适应性，就不能直接以该差值作原信息流下的鞅来套最大不等式。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 给定 $\mathcal F_{t-1}$ 后，$D_t$ 取 $-p_t$ 或 $1-p_t$，所以
$$
\mathbb E(e^{\lambda D_t}\mid\mathcal F_{t-1})
=(1-p_t)e^{-\lambda p_t}+p_t e^{\lambda(1-p_t)}.
$$
$p_t$ 在这次条件期望中已知，且条件均值为零；引理 7.1 正是逐个过去状态处理这种区间。自然区间 $[-p_t,1-p_t]$ 宽度是 $1$，不随 $p_t$ 改变，因此指数矩至多 $e^{\lambda^2/8}$。即使 $p_t=0$ 或 $1$，真增量恒为零，固定宽度为 $1$ 的界也仍有效。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 第一轮若为 $+1$，已经越界；第一轮若为 $-1$，第二轮最多回零。所以前两轮的越界概率为 $1/2$。两轮区间宽度皆为 $2$，总平方宽度 $8$，定理 7.3 给上界 $e^{-2/8}=e^{-1/4}$，约 $0.779$。最后一轮至少为 $1$ 要求两步都为 $+1$，概率只有 $1/4$。两事件的区别是中途达到后可以回落。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 到第 $100$ 轮前有 $W_t=t\le100$，双侧界给 $2e^{-2x^2/100}$。令此等于 $0.05$，得到 $x=\sqrt{50\log40}\approx13.58$。被控制的累计量是 $\sum_{s\le t}(Y_s-m_s)$，其每一步条件均值为零。若把 $m_s$ 换成固定 $c$，该和会另外加上一项 $\sum_{s\le t}(m_s-c)$；未经控制的漂移不是鞅误差，不能直接使用同一条界。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 在 $\mathcal F_t=\sigma(\varepsilon_0,\ldots,\varepsilon_t)$ 下，开关 $I_t=\mathbf1_{\{\varepsilon_{t-1}=1\}}$ 已知于 $\mathcal F_{t-1}$，新符号独立且均值零，故 $\mathbb E(D_t\mid\mathcal F_{t-1})=0$。增量落在 $[-I_t,I_t]$，区间宽为 $2I_t$，所以 $W_t=4\sum_{s\le t} I_s$。要求越界且截至该时刻启用轮数至多 $k$，即 $M_t\ge x$ 且 $W_t\le4k$，式（7.3）给 $e^{-x^2/(2k)}$。若 $D_t=1$，必有 $\varepsilon_t=1$，下一轮开关必打开，$D_{t+1}$ 不可能为零；而无条件下它取零的概率为 $1/2$，所以增量不独立。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 取常数 $\lambda=2$。式（7.2）成为 $Z_t=e^{2M_t-W_t/2}$。若某时刻满足 $M_t\ge W_t/4+d$，则 $Z_t\ge e^{2d}$。命题 7.2 给任意有限越界时刻存在的概率至多 $e^{-2d}$。这里的斜率对应已经固定的 $\lambda/8=1/4$，没有在路径出现后重新挑参数。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** $\mathbb ED=0$、$v=\mathbb ED^2=b^2$，且 $\lambda b=\log2$。精确指数矩是 $(2+1/2)/2=5/4$。引理的上界为 $e^{g_b(\lambda)b^2}=\exp(1-\log2)=e/2\approx1.359$，高于 $1.25$。该引理同时控制了 $D=b$ 与 $D=-b$ 的值，后一项不需要另行处理。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** $\Psi(2)=3\log3-2$，第一条上界是 $e^2/27\approx0.274$。第二条是 $\exp[-4/(2(1+2/3))]=e^{-6/5}\approx0.301$。在未优化的指数 $-\lambda x+g_b(\lambda)v$ 中，此例给 $-\!2\lambda+e^\lambda-1-\lambda=e^\lambda-1-3\lambda$，其导数在 $\lambda=\log3$ 为零、二阶导数为正，代回恰是 $-\Psi(2)$。简式只用了对 $g_b$ 的较松上界，不要求取到这个最优值。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** $M_t=\sum_{s\le t}(Y_s-p_s)$，$D_s\le1$，且 $V_t=\sum p_s(1-p_s)\le\sum p_s$。题给的任意时刻事件因此包含在 $\{M_t\ge3,V_t\le4\text{ 对某个 }t\}$ 中，简式给 $e^{-9/(2(4+1))}=e^{-0.9}$。对向下偏差取 $-D_s=p_s-Y_s$，也有上界 $1$，条件方差不变，故若两侧都关心，用并集界得 $2e^{-0.9}$。没有用到各 $Y_s$ 独立或具有共同成功率。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** $\mathbb ED=(20-20)/21=0$，方差 $(20+400)/21=20$，且 $D\le1$。真实向下事件 $D\le-20$ 的概率为 $1/21$。若对 $-D$ 错用 $b=1$，取 $x=v=20$，会声称概率至多 $e^{-400/[2(20+20/3)]}=e^{-7.5}$，明显小于 $1/21$，是错误的。问题在于 $-D$ 可以等于 $20$，应取 $b=20$ 或更大的有效上界；取 $20$ 得 $e^{-30/23}$，确实是较松的上界。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 由于 $\{v_s=0\}\in\mathcal F_{s-1}$，
$$
\mathbb E[\mathbf1_{\{v_s=0\}}D_s^2]
=\mathbb E[\mathbf1_{\{v_s=0\}}v_s]=0.
$$
非负性推出在 $\{v_s=0\}$ 上 $D_s=0$ 几乎处处。将这条结论的概率一事件对 $s=1,2,\ldots$ 取可数交，仍得一个概率一事件。其上若 $V_t=0$，所有 $s\le t$ 的非负 $v_s$ 都为零，于是所有对应增量也为零，故 $M_t=0$。先取可数交保证了结论在同一条路径上同时覆盖全部有限时刻。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** 令 $d_{n,k}=(B_k-p)/\sqrt n$，用前 $k$ 个读数生成过滤族，独立性使条件均值为零、条件方差为 $p(1-p)/n$。所以 $b_n=1/\sqrt n$ 可用，$V_n=p(1-p)$，由定理 9.2 得 $\sqrt n(\bar B_n-p)\Rightarrow N(0,p(1-p))$。因 $0<p<1$，再除以 $\sqrt{p(1-p)}$ 即得标准正态极限。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 以逐步揭示符号的过滤族工作，条件均值为零，前段方差为 $1/n$，后段为 $4/n$。总和
$$
V_n=\frac{\lfloor n/2\rfloor+4(n-\lfloor n/2\rfloor)}{n}\longrightarrow \frac52.
$$
最大跳幅 $2/\sqrt n$ 趋于零，因此和收敛到 $N(0,5/2)$。两段样本数近乎相等，不意味着两段为方差贡献相等的份额。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** $d_{n,k-1}$ 的符号直接揭示 $B_{n,k-1}$，且正、负两种结果都有正概率。给定它为正，下一步的可能取值是 $1/(4\sqrt n)$ 或 $-3/(4\sqrt n)$；给定它为负，下一步的可能取值是 $3/(4\sqrt n)$ 或 $-1/(4\sqrt n)$。这两个条件分布甚至支撑不同，故相邻差值并不独立。不过它们的条件方差仍都等于 $p_{n,k}(1-p_{n,k})/n=3/(16n)$，加总得到 $3/16$，最大绝对幅度不超过 $1/\sqrt n$，所以极限是 $N(0,3/16)$。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** 可预测方差在第一步为 $1$，以后为零，故 $V_n=1$。而 $S_n$ 每行只有同一个分布：在 $-1,1$ 各有 $1/2$ 质量，极限不是正态。第一步幅度一直为 $1$，不能用趋于零的 $b_n$ 统一控制。即使总条件方差有确定极限，也还需要排除某个大步承担主要波动；否则结论会错。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** 开局结果对初始信息可测，所以之后每个差值服从由这次开关决定的中心化规则。普通结果下 $V_n=n/n=1$；稀有结果下 $V_n=n^3/n=n^2$。因此 $V_n\to1$ 依概率，而
$$
\mathbb E V_n=(1-1/n)\cdot1+(1/n)n^2=1-1/n+n\to\infty.
$$
跳幅仍至多 $1/\sqrt n$，所以 $S_n\Rightarrow N(0,1)$。弱收敛控制的是分布而非无界函数的期望；这里罕见的大方差使二阶矩发散，正好说明总预算的依概率收敛不等于期望收敛。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解。** $V_n=C$，而最大跳幅为 $2/\sqrt n$；定理 10.1 的极限是 $(1/3)N(0,1)+(2/3)N(0,4)$，也可对开局两种结果分别用独立中心极限定理。该极限均值为零，二阶矩是 $\mathbb EC=3$，四阶矩是 $3\mathbb E C^2=3(1/3+32/3)=33$。方差为 $3$ 的单个中心正态的四阶矩为 $27$，所以不能仅凭方差将混合看成正态。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解。** 利用 $B_k^2=B_k$，有 $(B_k-p)^2=(1-2p)B_k+p^2$，于是 $V_n=p(1-p)$，
$$
\widehat V_n-V_n=(1-2p)(\bar B_n-p),\qquad
\operatorname{Var}(\widehat V_n-V_n)=\frac{(1-2p)^2p(1-p)}{n}.
$$
$p=1/2$ 时，对任一条路径二者都恰是 $1/4$，而不只是方差趋于零。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解。** 当 $C=0$，所有差值都为零，依约定标准化结果为零。当 $C=1$，$V_n=1$，普通中心极限定理给标准正态极限。两类开局各有一半概率，所以完整极限为 $\frac12\delta_0+\frac12 N(0,1)$，而非标准正态。随机尺度正值几乎必然这一要求，是为了让除法在极限有定义，不能用弱收敛掩盖零预算路径。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解。** $G_1\le0$ 时 $S\le0$；$G_1=x>0$ 时，第二段独立给 $\mathbb P(S>0\mid G_1=x)=\mathbb P(G_2>-x)=\Phi(x)$。因此
$$
\mathbb P(S>0)=\int_0^\infty\phi(x)\Phi(x)\,dx
=\frac{1-\Phi(0)^2}{2}=\frac38.
$$
因为 $V\in\{1,2\}$，除以 $\sqrt V$ 不改变正负，结果的正概率仍是 $3/8$，不是标准正态的 $1/2$。这甚至否定了仅谈边缘、忽略 $V$ 条件律时的正态性。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解。** 用命题 10.2 的界，取 $K=3$、$\eta=1/10$，则 $\mathbb P(V_n>K)=0$，剩下 $b_n^2K/\eta^2=(4/n)\cdot3\cdot100=1200/n$。也可取它与 $1$ 的较小者。这只需要平方差值去中心后形成鞅差，不需原差值独立。方差估计一致性不自行保证中心极限定理；例 10.3 的尺度甚至能精确读到，却没有标准化正态极限。

</div>

## 第十一章　允许偶尔跳得很大，还能不能得到正态

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解。** $d^2\mathbf1_{\{|d|>\varepsilon\}}\le |d|^4/\varepsilon^2$。对各步取条件期望、加总后再取期望，得到 $\mathbb E L_n(\varepsilon)\le\varepsilon^{-2}\sum_k\mathbb E|d_{n,k}|^4\to0$。因 $L_n(\varepsilon)\ge0$，Markov 不等式给出依概率收敛。对独立的指定高斯差值，每步四阶矩 $3/n^2$，总计 $3/n$；可预测方差总计为 $1$。定理给出 $N(0,1)$ 弱极限，独立高斯求和也说明每一行原本就恰为 $N(0,1)$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解。** 对无标记实验，$V_{n,n}=n(1/n)=1$；稀有标记下第一步的条件方差为 $n^2$，后面全为零，所以 $V_{n,n}=n^2$。稀有概率 $1/n$ 使其依概率收敛到 $1$。固定 $\varepsilon>0$，足够大时 $1/\sqrt n\le\varepsilon<n$，这样 $L_n(\varepsilon)$ 在常态为 $0$，在稀有标记下为 $n^2$。故它依概率趋零，期望却为 $n$，会发散。终点仍由定理 11.2 收敛到 $N(0,1)$；要求平均 Lindeberg 量趋零就会误将此例排除。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解。** $V_{n,n}=n(1/n)(1-1/n)=1-1/n$。终点为 $\sum_k B_{n,k}-1$；前者的特征函数是 $(1+(e^{iu}-1)/n)^n\to\exp(e^{iu}-1)$，对应参数 $1$ 的 Poisson 随机变量。于是终点弱极限是 Poisson$(1)$ 减一，而非正态。对 $n>2$，只有成功步的 $|d|=1-1/n$ 超过 $1/2$，故 $L_n(1/2)=n(1/n)(1-1/n)^2\to1$，条件 Lindeberg 正好失效。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解。** 令 $R=|Y|$。对 $x\ge1$，用尾积分有
$$
\mathbb E[R^2\mathbf1_{\{R>x\}}]=x^2\Pr(R>x)+\int_x^\infty 2r\Pr(R>r)\,dr=3/x.
$$
由 $x=1$（$R>1$ 几乎必然）得 $\mathbb E R^2=3$，对称性给 $\mathbb E Y=0$。当 $n$ 足够大、$\varepsilon\sqrt n\ge1$ 时，条件 Lindeberg 量恰为 $n\cdot\frac1n\mathbb E[R^2\mathbf1_{\{R>\varepsilon\sqrt n\}}]=3/(\varepsilon\sqrt n)\to0$。总方差为 $3$，终点弱收敛至 $N(0,3)$。原增量的可能范围无界，但大跳的平方贡献仍会消失。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解。** 截断后 $q=-1$ 或 $0$，分别以概率 $2/3$ 或 $1/3$，所以其均值为 $-2/3$；居中后为 $-1/3$ 或 $2/3$，方差等于 $(2/3)(1/9)+(1/3)(4/9)=2/9$。原差值方差 $v=(2/3)1+(1/3)4=2$，大跳贡献 $\ell=4/3$。两方差的差 $2-2/9=16/9$ 恰等于 $\ell+(\mathbb E q)^2=4/3+4/9$；只丢掉大跳却不重新居中，会留下不为零的漂移。

</div>

## 第十二章　不只看终点，整条累积曲线会怎样

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解。** 每步条件均值为零，$p_{n,k}(1-p_{n,k})=3/16$ 无论如何选择。乘上缩放因子平方 $16/(3n)$ 得每步条件方差 $1/n$。于是 $V_n(t)=\lfloor nt\rfloor/n$ 一致趋于 $t$。差值绝对值不超过 $\sqrt{3/n}$，任何固定门槛下的大跳量最终都为零。定理 12.1 给极限标准布朗运动，其在 $s,t$ 的协方差为 $\min(s,t)$。这说明反馈可改变每步取值的条件分布而不改变本例的极限过程。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解。** 前半段累计每步 $1/n$，后半段累计每步 $4/n$，所以 $v(t)=t$ 当 $t\le1/2$，$v(t)=4t-3/2$ 当 $t>1/2$。用地板函数计步只会产生统一的 $O(1/n)$ 误差。四阶矩之和至多 $n\cdot3(4/n)^2=48/n$，由练习 11.1 验证 Lindeberg。按定理，指定增量弱收敛到中心正态，方差为 $v(3/4)-v(1/4)=3/2-1/4=5/4$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解。** 对偶数 $n$，$V_n(t)=2\min(\lfloor nt\rfloor,n/2)/n$，一致趋于 $\min(2t,1)$。步长有统一界 $\sqrt{2/n}$，故由定理得到 $(B_{\min(2t,1)})$。当 $t=1/2,1$ 时，两个极限值均是同一个 $B_1$，协方差为 $1$；标准布朗运动同一对时刻的协方差是 $1/2$，且前者方差是 $1/2$ 而非 $1$。总方差只约束 $t=1$，不能给出整个时间表。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解。** 对任意固定 $t$，$X_n(t)$ 非零只可能在 $U_n\in[t-1/n,t]$ 时发生，这一事件的概率至多 $1/(n-1)$。对任意有限组时刻用并集界，所有读数同时为零的概率趋于 $1$。但每条曲线的尖峰顶与左端相距 $1/(2n)$，值却差 $1$，故每个固定 $\delta>0$ 都有 $\Pr(\omega(X_n,\delta)\ge1)=1$ 对充分大的 $n$。而在任一紧集上，Arzelà–Ascoli 要求模连续性一致趋零，不可能承载这些曲线的高概率。因此不紧。也可用恒为 $1$ 的上确界读数，排除把这些曲线弱收敛到零函数。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解。** 积分及终点都是一致范数连续映射，极限为 $\big(\int_0^1 B_t\,dt,B_1\big)$。积分的 Riemann 和与 $B_1$ 联合正态，且由于 $\mathbb E(B_t-B_s)^2=|t-s|$，积分的 Riemann 和在 $L^2$ 中收敛到积分，故极限仍联合正态、均值为零。方差与协方差分别为
$$
\int_0^1\!\!\int_0^1 \min(s,t)\,ds\,dt=\frac13,\qquad
\int_0^1\min(t,1)\,dt=\frac12,\qquad
\operatorname{Var}(B_1)=1.
$$
第一项可在 $s\le t$ 的三角区域积分 $s$ 再乘 $2$。所求协方差矩阵为 $\begin{pmatrix}1/3&1/2\\1/2&1\end{pmatrix}$。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**13.1 解。** 对 $u\ge0$，因为 $(\tanh u)'=1/\cosh^2u\le1$ 且 $\tanh0=0$，故 $\tanh u\le u$。从零开始积分，得 $\log\cosh u\le u^2/2$，偶性把结论推广到 $u<0$。单边停止上界是 $\exp(-\theta x+\theta^2 v^2/2)$；二次函数的最小点为 $\theta=x/v^2>0$，代入给 $\exp(-x^2/(2v^2))$。要同时管负向越界，再对 $-M$ 做一次同样的估计。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**13.2 解。** 按符号 $(+,+),(+,-),(-,+),(-,-)$ 的顺序，四条路径的 $(M_2,M^*,S_2^2)$ 分别是
$$
(2,2,2),\quad(0,1,2),\quad(-1,1,1),\quad(-1,1,1).
$$
因为等概率，$\mathbb E M_2^2=(4+0+1+1)/4=3/2$，$\mathbb E S_2^2=(2+2+1+1)/4=3/2$；而 $\mathbb E(M^*)^2=(4+1+1+1)/4=7/4$。两份终点二阶量相同是平方等距，途中最大量在第二条路径仍记录了那一步偏移，因而稍大。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**13.3 解。** 此时 $(\beta-1-\delta)^2/(2\delta^2)=(3/4)^2/(2/16)=9/2$，所以 $\eta=2e^{-9/2}$。代入 $p=4$ 有 $\beta^{-p}=1/16>\eta$，且 $\delta^{-p}=4^4$。对 (13.3) 取四次根，得到
$$
\frac{\|M^*\|_4}{\|S_N\|_4}\le
\frac{8}{(1-32e^{-9/2})^{1/4}} .
$$
这个常数只是指定参数给的一种上界，不是对 $p=4$ 最好的常数。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**13.4 解。** 四种可能值的平方为 $4,1,1,4$，在这一步揭晓前既可能是 $1$ 又可能是 $4$；条件方差 $5/2$ 虽可知，却不等于每条实际路径上的平方。若条件分布关于零对称，对给定历史取条件均值，得到
$$
\mathbb E\!\left[e^{\theta d_j-\theta^2d_j^2/2}\mid\mathcal F_{j-1}\right]
=\mathbb E\!\left[\cosh(\theta d_j)e^{-\theta^2d_j^2/2}\mid\mathcal F_{j-1}\right]\le1 .
$$
因此把实现平方加总，仍能得到一个非负超鞅；这里的论证用的是条件对称性对正负支取平均，不是把随机大小提到条件期望外面。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**13.5 解。** 前四个符号全为 $1$ 的概率为 $1/16$。只有这时 $S_5^2=16$ 且 $M^*=4$，其他路径上两者皆为零。因此 $\mathbb E S_5^2=16\cdot(1/16)=1$，而 $\mathbb P(M^*\ge4)=1/16$。若将均值 $1$ 直接作为每条路径的平方预算，错误的右侧会变为 $2e^{-8}<1/16$。真正在高幅度时发生的路径恰好没有满足 $S_5^2\le1$，所以并不违反 (13.1)。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**14.1 解。** $\eta'=16(1/64)/(4-1-4/64)=(1/4)/(47/16)=4/47$。取 $p=2$ 后，$\beta^{-2}-\eta'=1/4-4/47=31/188>0$，且 $\delta^{-2}=64$。积分界给
$$
\|S_N\|_2/\|M^*\|_2\le \sqrt{64\cdot188/31}=16\sqrt{47/31}
$$
（非零分母时）。例题 14.2 在二阶由平方等距就给常数一，明显更紧。良阈值证明的用途是同时照顾任意正的矩阶，不是改进这个二阶常数。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**14.2 解。** 若等 $|M_j|>1$ 才停，唯一一步仍会走到 $\pm H$，所以停止后的最大绝对值是 $H$，并非约为一。若步前检查振幅，只要 $H>2$ 就拒绝该步，整条过程留在零。因此只限制走完后的“继续与否”控制不了最后那个已经发生的跃迁；定理 14.1 先把这个跃迁的步幅限制为 $2\delta\lambda$，方能得到不超过 $3\delta\lambda$ 的终点范围。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**14.3 解。** 由可预测性，$v_jd_j$ 仍有条件均值零。平方等距给
$$
\|N_N\|_2^2=\sum_j\mathbb E(v_j^2d_j^2)\le\sum_j\mathbb E d_j^2=\|M_N\|_2^2,
$$
每个 $|v_j|=1$ 时等号成立。若允许看过符号后取 $v_j=r_j$，则 $v_jd_j=r_j^2=1$，所以 $N_k=k$、终点 $L^2$ 范数为 $N$；原鞅终点的范数是 $\sqrt N$。此时变换后增量不再是条件均值零，不能使用平方等距或推论 14.3。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**14.4 解。** 若前 $j$ 个符号已经出现负号，则下一轮继续是 $-1$；若还全为正，则下一步有一半机会达到 $2^{j+1}-1$，一半为 $-1$，条件平均为 $2^j-1$，即当前值。故它是鞅。终点两种取值给 $\mathbb E|M_N|=2(1-2^{-N})\le2$。在前 $k$ 步皆正、第 $k+1$ 步首次为负的事件上（概率 $2^{-(k+1)}$），最大值至少为 $2^k-1$。对 $k=0,\ldots,N-1$ 相加得
$$
\mathbb E M^*\ge N/2-(1-2^{-N}).
$$
所以只用 $\|M_N\|_1$ 乘一个不随 $N$ 增长的常数，不能控制 $\|M^*\|_1$。推论 14.3 的最大值之间比较仍适用，但其证明中把原最大值换成原终点的那一步，在 $p=1$ 不能照搬。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**14.5 解。** 路径按 $(+,+),(+,-),(-,+),(-,-)$ 排列。变换只是将 $r_1=1$ 分支的第二步翻号，故三元组 $(N_2,N^*,S_2^{\,N})$ 分别是
$$
(0,1,\sqrt2),\quad(2,2,\sqrt2),\quad(-1,1,1),\quad(-1,1,1).
$$
原路径的平方函数逐条都没变，因为每步只乘 $\pm1$。但例如 $(+,+)$ 的原终点是 $2$，变换后是 $0$，所以平方函数相等不控制单条路径的确切终点。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**15.1** $\mathcal G_1$ 看见两项，所以 $U_1=Y$；$\mathcal G_2$ 给出第二项，但 $X_1$ 独立且均值零，所以 $U_2=2X_2$；从第三项起两者都不可见且独立于信息，因此 $U_3=0$。平方范数依次为 $5,4,0$，且 $\|U_1-U_2\|_2^2=\mathbb E X_1^2=1=5-4$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**15.2** 级数因权重绝对可和而几乎处处绝对收敛，条件平均可逐项取。前 $n-1$ 项在该尾部之外独立且均值零，后面的项都可见，故 $U_n=\sum_{j\ge n}2^{-j}X_j$。由独立中心化，平方范数为 $\sum_{j\ge n}4^{-j}=4^{1-n}/3$。它趋于零，同时 $|U_n|\le\sum_{j\ge n}2^{-j}=2^{1-n}$，因此点态极限也是零。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**15.3** 对任一固定 $n$，从 $X_n$ 开始取越来越长的平均。噪声平均按强大数定律趋于零，所以读数平均趋于 $\Theta$。$n$ 可数，所有这些极限同时成立，且每个限值澄清它由相应尾部可测。这里 $X_i$ 共用同一个随机 $\Theta$，全体不独立；例如两条读数的协方差等于 $\operatorname{Var}(\Theta)=1$，所以不能套独立变量的尾部零一律。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**15.4** 后两位读到 $(1,0)$ 后，前两位必总共还有一个 $1$。交换其两个位置不影响已见信息，两个顺序 $(1,0),(0,1)$ 条件等可能，故 $P(X_1=1\mid\text{已见信息})=1/2$。但是 $P(X_1=X_2=1\mid\text{已见信息})=0$，不等于两边际 $1/2$ 的乘积，因此前两位条件不独立。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**15.5** 对 $j>n$，$D_j$ 关于 $\mathcal G_{n+1}$ 可测；而 $\mathbb E[D_n\mid\mathcal G_{n+1}]=0$，所以 $\mathbb E[D_nD_j]=0$。按投影恒等式 $\mathbb E D_n^2=\|U_n\|_2^2-\|U_{n+1}\|_2^2$。累加后望远镜消去，再用 $L^2$ 收敛，得到 $\sum_{n\ge1}\mathbb E D_n^2=\|U_1\|_2^2-\|U_\infty\|_2^2$，也就是 $\|U_1-U_\infty\|_2^2$。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1** 给定 $\Theta$ 时两次独立，故 $P(1,1)=\mathbb E\Theta^2=0.19$，$P(1,0)=P(0,1)=\mathbb E\Theta-\mathbb E\Theta^2=0.21$，余下 $P(0,0)=0.39$。两边际均值皆为 $0.4$，协方差为 $0.19-0.4^2=0.03$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2** 交换两个位置把两个结果互换，而它们等可能，所以有限可交换。两个边际都是成功率 $1/2$，但 $X_1X_2$ 恒为零，协方差 $-1/4$。如果它们是某个无限可交换序列的开头，定理 16.2 使协方差等于非负的混合方差，矛盾。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3** 给定数据，比例密度正比于 $\theta^2(1-\theta)^3$，即 Beta$(3,4)$。其一阶矩为 $3/7$，二阶矩为 $3\cdot4/(7\cdot8)=3/14$，可由二项幂的积分比求得。后两项同时成功须在给定同一个比例时把两个概率相乘，再对比例取平均；所以用的是二阶矩，而不是一阶矩平方 $9/49$。实际 $3/14>9/49$，差正是当前比例的后验方差。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4** 两个候选都赋给 $A$ 概率 $1/2$，第一次看到 $A$ 后，按同一个因子更新，两个权重仍各半。若先看到 $B$，只有第一份候选赋给它正概率，因此后验权重全在第一份比例向量；下一项为 $B$ 的概率是 $1/2$，为 $C$ 的概率是零。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5** 无限可交换性用于调用定理 16.2，使前两项的协方差等于 $\operatorname{Var}(\Theta)$。不相关故比例方差为零，即 $\Theta$ 几乎处处为同一常数。条件独立乘积便不再需要混合，整条序列是关于该常数的同分布独立伯努利序列。只知道有限两项时，既没有极限频率也不能用这一表示来推出未来结构。

</div>

## 第十七章　方差预算还会变，怎样画一条随它走的警戒线

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1** 区间依次是 $[0,1],(1,2],(2,4],\ldots$。所列各值的层号依次为 $0,0,1,1,2,6$。$64=2^6$ 在第六层的右端，权重 $w_6=1/(7\cdot8)=1/56$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2** $5\in(4,8]$，故 $k=3,v_k=8,w_k=1/(4\cdot5)=1/20$。因此 $L_k=\log(2/(0.1/20))=\log400$，双侧用同一阈值
$$
\frac{\log400}{3}+\sqrt{\left(\frac{\log400}{3}\right)^2+16\log400}.
$$
进入这一层后，即使实际 $V$ 只有五，计算仍先为整层的预算八留足额度。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3** 全程只需核算 $V_t\le v_0$ 这个已知条件，可给两边各 $\alpha/2$，从而在 (17.1) 中用 $v_0$ 与 $L=\log(2/\alpha)$。分层法的层零权重 $w_0=1/2$，它只能在该层用 $L_0=\log(4/\alpha)$，阈值更大。已知不会进入更高层，因此无需给其他可能的方差预算预留错误概率。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4** 此时 $L_k=\log(2/\alpha)+(k+1)\log2$。固定 $\eta$ 时，$k$ 随 $\log V$ 增长且 $v_k$ 和 $V$ 同阶，所以平方根主项为 $\sqrt{V\log V}$ 的阶，线性项至多为 $\log V$ 的阶。原分配只增加约 $2\log k$，平方根主项则为 $\sqrt{V\log\log V}$ 的阶。几何误报权重在远层衰减更快，使那里的阈值更宽。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5** 真为 $p=0$ 时，逐轮的条件成功概率为零，每一轮必为零；概率一事件可以取遍所有整数时刻。真为 $p=1$ 时同理，所有读数都是一。两种情形都使 $M_t(p)=0,V_t(p)=0$。可以在一旦观测到一时剔除 $p=0$，观测到零时剔除 $p=1$：若真参数是内部点，剔除端点不会排除它；若真参数是某端点，触发剔除的单轮事件始终以概率零发生，所以同时覆盖率不变。

</div>

## 第十八章　能不能用实际跳幅，给走过的路径配一根尺度

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1** $Q_t=\sum_{i\le t}a_i^2$，因为每个符号的平方为一。给定过去，指数的下一轮乘数的条件均值为 $e^{-\lambda^2a_t^2/2}\cosh(\lambda a_t)\le1$。$a_t$ 虽然可由之前结果改变，但在这次条件期望里已知，因此每个可能的过去下都能用同一个不等式。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2** 代入得
$$
\sqrt{10[2\log20+\log10]}\approx9.11.
$$
在这里测试的是 $|M_t|$ 是否至少这么大；而误报概率的保证给的是“曾经超过逐轮相应的边界”，不是只有这一轮。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3** $\mathbb ED=(3/4)-(3/4)=0$。正方向乘数的均值为 $c_+=(3/4)e^{3/8}+(1/4)e^{-21/8}>1$，负方向的均值为 $c_-=(3/4)e^{-5/8}+(1/4)e^{3/8}$。起步时等权平均的乘数确实逐点不超过一，因为 $e^{-\lambda^2 x^2/2}\cosh(\lambda x)\le1$；但两方向下一轮的有效权重会根据已有证据重分。在连续 $k$ 次 $D=1$ 的历史上，两个证据的比值为 $e^k$，正方向的归一权重为 $1/(1+e^{-k})\to1$。下一步的混合比值条件均值便趋于 $c_+>1$，对足够大的 $k$ 真的大于一。这段历史在独立重复时有正概率，所以等权起步不能挽救一般非对称情形的超鞅性质。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4** 改变量满足 $M_t'=cM_t,Q_t'=c^2Q_t$。用 $\rho'=c^2\rho$ 代入显式公式，平方根因子和指数的分子分母都同时约去 $c^2$，所以 $E_t'=E_t$。左边 $|M_t|$ 和右边整条警戒线都乘 $|c|$，越界事件不变。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5** 令 $M_t(\theta)=\sum_{s\le t}(Y_s-\theta w_s)$、$Q_t(\theta)=\sum_{s\le t}(Y_s-\theta w_s)^2$。保留所有到时刻 $t$ 尚未让相应 (18.1) 越界的 $\theta$，即将每一轮条件
$$
|M_s(\theta)|<
\sqrt{[\rho+Q_s(\theta)]
      [2\log(1/\alpha)+\log(1+Q_s(\theta)/\rho)]}
$$
对 $s\le t$ 取交集。对真实 $\theta_0$，残差为 $\xi_s$，由 (18.1) 得同时覆盖率至少 $1-\alpha$。候选值在两侧同时出现，集合未必是区间：例如 $w_s=1,Y_s=0,\rho=1,\alpha=0.05$ 且看二十轮。$\theta=0$ 始终保留；$\theta=\pm1$ 到第二十轮的证据为 $e^{400/42}/\sqrt{21}>20$，被剔除；但当 $|\theta|\to\infty$ 时各固定轮次的证据反而趋于零，所以足够远的候选全部保留。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1 解答。** 展开四次方，只有同一个指标出现四次、或两个不同指标各出现两次时，乘积的期望才不含奇数次独立符号。第一种贡献 $n$，第二种是 $6\binom n2$，所以答案是 $3n^2-2n$。每一步的条件方差和四阶矩都是一，故 $\|A_n^{1/2}\|_4=\sqrt n$、$J_4=n^{1/4}$。这里大 $n$ 时累计方差项更大。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2 解答。** 二阶矩为 $(1/m)m=1$，六阶矩为 $(1/m)m^3=m^2$。所以 $\|M_1\|_2=1$，$\|M_1\|_6=J_6=m^{1/3}$。只给出方差并未控制极端跳幅的贡献：概率 $1/m$ 足以抵消二次幂 $m$，却抵消不了六次幂 $m^3$。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3 解答。** 展开 $(M_{k-1}+d_k)^4-M_{k-1}^4$，有 $4M_{k-1}^3d_k+6M_{k-1}^2 d_k^2+4M_{k-1}d_k^3+d_k^4$。第一、第三项由条件一阶与三阶矩为零而消失；第二项把 $d_k^2$ 条件化，再求和即是所求公式。题中的 $M_1^2=1$，第二步条件方差为 $4\mathbf1_{\{\xi_1=1\}}$，故混合项贡献 $6\cdot2=12$；两步四阶矩分别为 $1,8$，加起来是 $21$。也可按终点分布核算：以概率 $1/4$ 取 $3$，以概率 $3/4$ 取 $-1$，四阶矩同为 $21$。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4 解答。** 将定理用于 $M_k-M_0$，它从零开始且差分、$A_n,J_p$ 都不变。逐路径 $M^*\le |M_0|+\max_k|M_k-M_0|$，故 $\|M^*\|_p\le\|M_0\|_p+C_p(\|A_n^{1/2}\|_p+J_p)$。若 $M_k$ 恒等于非零常数，两个差分预算都为零，但最大值为该常数的绝对值，初始项不可去掉。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5 解答。** 利用 $G$ 与符号独立，并用练习 19.1 得 $\|M_n\|_4=[q(3n^2-2n)]^{1/4}$。$A_n=nG$，因此 $\|A_n^{1/2}\|_4=(n^2q)^{1/4}$，而 $J_4=(nq)^{1/4}$。若 $q=1/n$，终点四阶范数是 $(3n-2)^{1/4}$，真方差项为 $n^{1/4}$，可 $(\sum_k\mathbb E d_k^2)^{1/2}$ 与 $J_4$ 同为一。即使乘上固定常数，错误的两项也无法上界终点。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解答。** $A_1=1$，而 $Q_1=m$ 的概率为 $1/m$，其余为零，故两个平方根的四阶范数分别是 $1,m^{1/4}$。这反驳 $\|Q_1^{1/2}\|_4\le C\|A_1^{1/2}\|_4$ 的普遍上界，不反驳引理的另一方向。定理 (20.2) 比较的是 $Q_1^{1/2}$ 和终点，而这里 $Q_1^{1/2}=|M_1|$ 逐路径相等，定理完全成立。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解答。** 非零情形有 $\|Y\|_2=1$、$\mathbb E(Y A_n)=\|A_n\|_2$。把前者按每步方差条件化，得 $\mathbb E(Y A_n)\le\mathbb E[Q_n\max_k\mathbb E(Y\mid\mathcal F_k)]$。Cauchy–Schwarz 和 $L^2$ Doob 给右端至多 $2\|Q_n\|_2$，开平方即为所求。若 $A_n=0$ 几乎必然，则 $\mathbb E Q_n=\mathbb E A_n=0$；因 $Q_n\ge0$，它也几乎必然为零。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解答。** 三个分支 $(d_1,d_2)=(1,-1),(1,2),(-1,0)$ 的概率是 $1/3,1/6,1/2$。原鞅终点为 $0,3,-1$，四阶矩 $0+81/6+1/2=14$。翻转第二步后终点为 $2,-1,-1$，四阶矩 $16/3+1/6+1/2=6$。逐路径两者的平方增量都是 $d_1^2+d_2^2$，三条分支分别为 $2,5,1$。平方和完全相同仍可有不同终点矩。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解答。** $N_2=d_1d_2$ 在三个分支为 $-1,2,0$。用 $M_2^2=(0,9,1)$ 逐项减去 $2N_2$，得到 $(2,5,1)=Q_2$。$N_2$ 的均值为 $-1/3+2/6=0$，故 $\mathbb E M_2^2=\mathbb E Q_2=2$。单条路径上第二步可能和第一步同向或反向，交叉项 $2d_1d_2$ 不必为零；在平均之后它才因鞅差性质消去。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解答。** 定理 20.2 给 $\|Q_n^{1/2}\|_p\le C_p\|M_n\|_p$。引理 20.1 给 $\|A_n^{1/2}\|_p+J_p\le(\sqrt{p/2}+1)\|Q_n^{1/2}\|_p$，合起来就是所求的反向估计。结合第十九章即可得到双向控制，但不能单独删除 $J_p$：练习 20.1 的 $A_1$ 固定而任意 $p>2$ 下 $\|M_1\|_p=m^{1/2-1/p}$ 无界。

</div>

## 第二十一章

[返回本章](21_finite_brownian_embeddings_by_interval_exits.md)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

均值零等价于 $P(Y=-a)=b/(a+b)$、$P(Y=b)=a/(a+b)$。从零开始用第一次离开 $(-a,b)$ 就得到此律。由（21.1）平均用时为 $ab$；终点二阶矩 $[a^2 b+b^2 a]/(a+b)$ 也等于 $ab$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

右组 $\{0,1\}$ 的条件均值是 $1/2$，左组均值为 $-2$。根区间 $(-2,1/2)$ 从零出发，右出口概率 $2/(2+1/2)=4/5$，根用时均值 $2\cdot(1/2)=1$。进入右组后从 $1/2$ 走到零或一，二者各半，用时期望 $1/4$。左组是叶子直接停止，故总平均为 $1+(4/5)(1/4)=6/5$，与终点方差 $4/5+2/5=6/5$ 一致。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

两组的条件均值均为零，当前值也为零。若将它们作为区间的两端，就只得到一个退化为单点的区间；出界不能提供一个把两分支区分开的有意义端点，式（21.1）的概率也无法用。连续按支撑位置切分保证左组的每个值都小于右组的每个值，所以两组均值严格有序、出界才兼具两个不同且可观察的结果。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

先停在第一次离开 $(-1,1)$，$\tau_1$ 末值等概率为负一或一，期望用时一。若到负一，$\tau_2=\tau_1$；若到一，再用从一开始第一次离开 $(0,2)$ 的时间，两个出口各半，额外平均用时一。故 $E\tau_2=1+(1/2)1=3/2$。总终点取 $-1,0,2$ 的概率为 $1/2,1/4,1/4$，均值零、方差 $1/2+4/4=3/2$。允许两个停止时刻相等，恰好表示离散鞅在负分支那步没有变化。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

在方案一中，第一层最高正出口仅 $3/2<7/4$，所以必须先到右组（概率 $1/2$），再从 $3/2$ 先到 $7/4$ 而非一（概率 $(3/2-1)/(7/4-1)=2/3$）。故越界概率 $1/3$。方案二先到 $2/3$ 的概率仍为 $3/4$；再在 $(0,2)$ 内先到 $7/4$ 而非零的概率是 $(2/3)/(7/4)=8/21$，总概率 $2/7$。若这个子分支先到零，后续最后支撑在 $[-1,1]$，不会补回该次越界。

</div>

## 第二十二章

[返回本章](22_call_maximal_bound_and_uniform_embedding.md)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

区间内右侧是 $r(a)=(1-a)^2/[4(z-a)]$。可直接配方：
$$
 r(a)-(1-z)=\frac{(a-(2z-1))^2}{4(z-a)}\ge0 .
$$
等号点 $a=2z-1$ 落在 $(-1,z)$。若 $a<-1$，由于 $Y-a$ 处处为正，右侧是 $(-a)/(z-a)$。它随 $-a>1$ 增大而增大，刚过边界时至少为 $1/(1+z)$，而 $1/(1+z)>1-z$ 对 $z>0$ 成立。因此再降低临界位移不会变好。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

$S_\tau$ 均匀于 $[0,1]$，均值 $1/2$，方差 $1/12$。截停终点 $B_\tau$ 均匀于 $[-1,1]$，均值零、二阶矩 $1/3$。对 $B_t^2-t$ 在 $\tau\wedge t$ 可选停止后取极限，因位置有界而时间单调增加，得 $E\tau=E B_\tau^2=1/3$。最高位置均值只计空间路径达到哪里；平均用时由平方鞅对应到终点的二阶矩，不应和最高位置作等同。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

在（22.1）取 $a=-u$，则 $E(Y+u)_+=EY+u=u$，给上界 $u/(u+z)$。布朗从零出发停在第一次离开 $(-u,v)$ 的时刻，终点即给定两点律。对 $z\le v$，停前或停时达到 $z$ 恰是先到 $z$ 而不是先到 $-u$；由区间出界概率，这一事件的概率等于 $u/(u+z)$。$z=v$ 时在上端的停止点也算“达到”，与事件中的非严格不等式相合。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

从 $B=S=s$ 开始，在到 $s+h$ 前障碍至少 $2s-1$、至多 $2(s+h)-1$。小步条件 $2h<1-s$ 保证两个下端都在 $s$ 以下。先于较高下端到上端的概率为 $(1-s-2h)/(1-s-h)$，它是足够条件；先于较低下端到上端的概率为 $(1-s)/(1-s+h)$，它是必要条件。实际最大值可能在两个高度之间逐渐增加，此时障碍已抬高，路径可能停在高于较低常数的位置。因此未碰较低常数时仍未必尚未停止，不能把必要条件当成精确事件。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

取 $\widehat B_t=B_{u^2t}/u$，按布朗尺度不变性它是标准布朗运动。若 $\widehat S$ 为其最大值，在缩放坐标中使用 $\widehat B_t\le2\widehat S_t-1$ 的停止规则。换回原坐标为 $\tau_u=\inf\{s:B_s\le2S_s-u\}$。因此空间长度乘 $u$，最大值 $S_{\tau_u}$ 均匀于 $[0,u]$、终点均匀于 $[-u,u]$；时间乘 $u^2$，所以 $E\tau_u=u^2/3$。

</div>


## 第二十三章

[返回本章](23_discrete_barycenter_maximal_embedding.md)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

尾质量为 $1,2/3,1/3$，重心为 $0,1,3$。两次晋级概率是 $(0+2)/(1+2)=2/3$ 与 $(1+1)/(3+1)=1/2$。高度 $1/2$ 在第一级，概率 $2/(2+1/2)=4/5$；高度二在第二级，概率 $(2/3)2/(2+1)=4/9$；高度三需要两次晋级，概率 $1/3$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

重心为 $0,6/5,8/3,4$，尾质量为 $1,5/7,3/7,1/7$，因此三次条件晋级概率分别为 $5/7,3/5,1/3$。由平方鞅，平均用时为 $(2\cdot9+2\cdot1+2\cdot4+16)/7=44/7$。这些时刻的计算只用终点二阶矩，晋级高度则要知道各个尾部的均值。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

从零到三积最大值尾概率，得 $\int_0^1 2/(z+2)\,dz+\int_1^3 4/[3(z+1)]\,dz=2\log(3/2)+(4/3)\log2$。不能另加原子贡献：取到三的那一份路径已经进入每个较低高度的尾概率，积分把这份路径的三单位全算进去了。将积分中的 $\ge$ 改成 $>$ 只改变端点等零长度处的值。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

第一次碰到三的概率为 $(3/2)/(3+3/2)=1/3$。到 $-3/2$ 的概率 $2/3$，后续到 $-2,-1$ 条件等概率，给出所需另两个 $1/3$。进入后一段后路径总在 $[-2,-1]$ 直到停止，不会去到高度二。故只需在第一段里先碰到二而不是 $-3/2$，概率为 $(3/2)/(2+3/2)=3/7<4/9$。两种规则的终点律相同，越界能力不同。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

当 $a\in[x_i,x_{i+1}]$，只有 $j\ge i+1$ 的项可能贡献正部，边界等号的项贡献零。因此 $\mathbb E(Y-a)_+=a_{i+1}(b_{i+1}-a)$，除以 $z-a$ 得 $a_{i+1}$，用本章的构造知道此值已经最优。这里 $x_{i+1}<b_{i+1}$，所以区间端点也是合法的阈值。

</div>

## 第二十四章

[返回本章](24_continuous_barycenter_and_drawdown.md)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

右尾质量是 $1-y^2$；右尾条件下 $X$ 的均值是 $(2/3)(1-y^3)/(1-y^2)$。减去 $2/3$，得到 $b(x)=(2/3)y^2/(1+y)$。当 $y=1/2$，这个高度为 $1/9$，所以其最大值尾概率是 $1-(1/2)^2=3/4$。平均用时为 $\operatorname{Var}(X)=1/2-(2/3)^2=1/18$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

在 $X\ge y=x+1/3$ 条件下，归一化后的剩余 $(X-y)/(1-y)$ 仍有密度 $2(1-x)$，其均值 $1/3$。所以 $b(x)=2y/3$，反函数为 $\psi(s)=3s/2-1/3$，尾概率为 $(1-3s/2)^2$ 对 $0\le s\le2/3$。最大值同分布于 $b(Y)=2X/3$，因此均值 $2/9$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

在 $\ell<a<z$，对比值求导得 $A(a)(b(a)-z)/(z-a)^2$。因为 $b$ 严格递增且 $b(\psi(z))=z$，该导数在 $\psi(z)$ 左方为负、右方为正；又 $\psi(z)<z$，故是内部唯一最小值。在 $a\le\ell$，分子是 $-a$，比值导数为 $-z/(z-a)^2<0$，不能在更左边取到同一最优值。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

在首次到达 $u$ 时，当前值与运行最高值都恰是 $u$，所以强 Markov 性使前史不再影响下一段的判定。重复引理 24.1 的逐层夹逼，或把它的两个尾概率相除，得 $\exp[-\int_u^v ds/d]=\exp(-(v-u)/d)$。在 $u$ 以下哪些路径被拦下，只影响走到 $u$ 的总概率，不影响已走到它的这一组。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

由连续性和正的端点密度，$A(x)\sim f(r)(r-x)$，而 $\int_x^r (r-y)f(y)\,dy\sim f(r)(r-x)^2/2$。相除有 $r-b(x)\sim(r-x)/2$；置 $x=\psi(z)$ 后就是 $r-\psi(z)\sim2(r-z)$。因此尾概率 $A(\psi(z))\sim2f(r)(r-z)$。这说的是接近端点时仍能达到的比例，不是在最右点有质量。

</div>


## 第二十五章

[返回本章](25_finite_convex_order_and_mean_preserving_couplings.md)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解 25.1。** 按这五个门槛排列，$C_\mu$ 的值为 $(2,1,1/2,0,0)$，$C_\nu$ 为 $(2,5/4,1/2,1/4,0)$。例如 $t=-1$ 时，第二律的零点贡献 $1/2$，两单位点贡献 $3/4$，其负端不贡献。各结点比较方向正确且均值同为零，故由引理 25.2 有 $\mu\preceq_{\rm cx}\nu$。这只查两张边缘表，不用假定之前已构造的耦合。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解 25.2。** 两者均值零，方差分别为 $1,9/5$；绝对值平均分别为 $1,3/5$。若 $\mu\preceq_{\rm cx}\nu$，凸函数 $|z|$ 的期望排序不符；若 $\nu\preceq_{\rm cx}\mu$，凸函数 $z^2$ 的期望排序不符。因此两方向都不成立。方差排序只能排除一种方向，不能独自证明另一种方向。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解 25.3。** 令 $X=x_0$ 恒定、$Y$ 按 $\nu$ 取值，唯一的一行联合表就是 $\nu$ 的质量列。其行条件均值为 $\int y\,\nu(dy)=x_0$。由于原变量恒定，在每个取值格没有再配到另一行的自由，所以耦合唯一。直接用 Jensen 得 $\varphi(x_0)=\varphi(\int y\,\nu(dy))\le\int\varphi\,d\nu$，也证凸序。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解 25.4。** 给定 $X=x$，令 $\Pr(Y=b\mid X=x)=(x-a)/(b-a)$，其余质量放在 $a$。因为 $x\in[a,b]$，是合法的概率，且条件均值恰为 $x$。取期望，$\Pr(Y=b)=(\mathbb EX-a)/(b-a)$，由均值相同，这正是给定两点律的质量。条件概率由均值和总和的两条等式唯一决定。若 $X$ 在区间外以正概率出现，则该处的条件均值不能等于它，故任何合法耦合都不可能。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解 25.5。** 由定理 25.3 取鞅耦合。因 $\mathbb E[XY]=\mathbb E[X\mathbb E(Y\mid X)]=\mathbb EX^2$，得到
$$
\mathbb E (Y-X)^2=\mathbb E Y^2-\mathbb E X^2=0.
$$
非负平方为零几乎必然，所以在这张耦合表里只会配到同一个数，边缘必相同。这个结论甚至给出了耦合在对角线上，而不是仅比较了两个期望。

</div>

## 第二十六章

[返回本章](26_multistep_martingale_couplings_and_linear_duality.md)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解 26.1。** 先以公平概率生成 $X_1$，故给定 $X_0=0$ 平均不变。在给定 $X_1=x$ 时，让 $X_2=2$ 的概率为 $(x+2)/4$，余概率给 $-2$。于是条件均值为 $x$，取两行平均得 $X_2=2$ 的边缘概率 $1/2$。所求联合概率是 $1/2$ 乘 $3/4$，即 $3/8$。由于 $|X_2|=2>|X_1|$，加和正当且仅当 $X_2=2$，所以第二个概率为 $1/2$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解 26.2。** 塔式律给 $\mathbb E[X_t\mid\mathcal F_s]=X_s$，因此 $\mathbb E[X_sX_t]=\mathbb EX_s^2$。展开平方得 $\mathbb E[(X_t-X_s)^2]=\mathbb EX_t^2-\mathbb EX_s^2$。这是一个特定的二次表达式由条件均值消去交叉项；其他路径事件不能用同一恒等式展开，例 26.2 就表明即使各相邻表也相同，读三个位置的事件期望仍可不同。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解 26.3。** 设 $f_2(x)=\mathbf1\{|x|=1\}$，其他 $f_t,h_t$ 恒零。对每条路径 $c\le f_2(x_2)$，故对偶目标为 $\mu_2(\{-1,1\})=1/4$，例中的非马尔可夫过程达到它。对于马尔可夫过程，给定 $X_1=0$，早期 $X_0$ 与后一步指标条件独立，而且由唯一的首对鞅表，$X_0=1$ 的条件概率为 $1/2$。于是 $\mathbb E c=(1/2)\Pr(X_1=0,|X_2|=1)\le (1/2)(1/4)=1/8$，严格较低。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解 26.4。** 取 $f_0(x)=-x^2$、$f_1(y)=y^2$、$h_0(x)=-2x$。左边是 $y^2-x^2-2x(y-x)=(y-x)^2$，对每条路径都等于成本，因此对偶值和任意合法路径的期望都是 $\int y^2d\mu_1-\int x^2d\mu_0$。换成 $(y-x)_+^2$ 后，此式依然逐点上界，给同样的上界；若过程有负增量且其平方期望正，则原证书相对于该过程严格偏大，不能由此断言仍达到上界。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解 26.5。** 抽 $X_0$ 为公平的 $\pm1$，再令 $X_1=-X_0$。两个边缘均值为零、严格反转概率一，但条件于 $X_0=1$ 的下一均值为 $-1$ 而非 $1$，在相应历史的线性均值条件上失败。若是真鞅，两边缘二阶矩相同，由练习 25.5 的平方差结论 $X_1=X_0$ 几乎必然，故变化概率只能为零。仅检查无条件均值会漏掉如此大的区别。

</div>


## 第二十七章

[返回本章](27_martingale_strong_laws_and_predictable_clock.md)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

因为条件平方预算 $v_i\le K^2$，取 $b_i=i$ 有 $\sum_i v_i/i^2\le K^2\sum_i i^{-2}<\infty$。由定理 27.3 得 $M_n/n\to0$ 几乎必然。所需的是零条件均值和条件平方预算的控制，并未使用不同鞅差之间的独立性；零条件均值本身已经使平方和中的交叉期望消失。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

若 $a>(1+\gamma)/2$，则 $\gamma-2a<-1$，故 $\sum_i v_i/i^{2a}\le C\sum_i i^{\gamma-2a}<\infty$。由定理 27.3 得 $M_n/n^a\to0$ 几乎必然。特别 $a=1>(1+\gamma)/2$，所以样本平均趋零。若 $a$ 恰等于边界，所给预算上界只变为调和级数型，不能凭同一充分条件得出结论，也不能因为它失效直接断言任何具体模型都不收敛。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

$v_i=i$，$V_n=n(n+1)/2$，故定理 27.4 给 $M_n/[1+n(n+1)/2]\to0$ 几乎必然。若试图取 $b_i=i$，条件预算变为 $\sum_i1/i=\infty$，定理 27.3 不提供该结论。事实上，对任意固定 $t$，$M_n/n$ 的特征函数为 $\prod_{i=1}^n\cos(t\sqrt i/n)$。利用 $\log\cos u=-u^2/2+O(u^4)$（对这里所有因子一致有效），平方项之和趋 $-t^2/4$，四次余项因 $\sum_{i\le n}i^2/n^4=O(n^{-1})$ 趋零。故 $M_n/n$ 依分布趋于方差 $1/2$ 的中心正态，甚至不依概率趋零。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

$v_i=i/\log i$，故 $\sum_{i\ge3}v_i/i^2=\sum_{i\ge3}1/(i\log i)=\infty$。另一方面，令 $k=\lfloor\sqrt n\rfloor$，则
$$
 \frac1{n^2}\sum_{i=3}^n\frac{i}{\log i}
 \le\frac1{n^2}\sum_{i=3}^k i+
       \frac2{n^2\log n}\sum_{i=k+1}^{n}i
 =O(n^{-1})+O((\log n)^{-1})\to0 .
$$
这说明均方趋零；它不意味着按各步加权后的整个条件平方预算是有限的。例题的无穷多次单位归一跳跃正是强律在这里失败的原因。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

由于 $L$ 已在初始信息中可见，第 $i$ 步的条件平方预算为 $v_i=1_{\{i\le L\}}$，所以 $V_n=\min(n,L)$ 且 $V_\infty=L<\infty$ 几乎必然。但 $\mathbb E V_\infty=\mathbb E L=\infty$。引理 27.1 的局部化结论仍给鞅收敛；实际这里从第 $L$ 步后就完全不再变化。它直观区分了「每条路径的预算有穷」与「所有路径的平均预算有穷」。

</div>

## 第二十八章

[返回本章](28_martingale_iterated_logarithm_upper_and_simple_walk_sharpness.md)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

有效幂指数趋于 $(1+\varepsilon)^2/\rho$。取 $\rho=2$ 时为 $121/200<1$，这份幂次上界不能给出对层号可求和的控制。可取 $\rho=11/10$，指数就为 $11/10>1$；待 $j$ 足够大，可以选一个仍大于一的稍小幂指数控制概率。层乘数必须同时兼顾宽度与越界指数，而不是只选最方便的时间刻度。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

若 $c>0$，则 $\log\log V_n/\log\log n\to1$，与 $V_n/n\to c$ 合并，得
$$
 \limsup_n \frac{|M_n|}{\sqrt{2n\log\log n}}\le\sqrt c .
$$
若 $c=0$ 但 $V_n\to\infty$，由于 $V_n\le b^2 n$，迭对数之比有界（上极限至多为一），而 $V_n/n\to0$，所以同一换尺给上界零。若 $V_n$ 有有限极限，引理 27.1 使 $M_n$ 有有限极限，也可直接除以趋于无穷的分母得到零。因此在 $c=0$ 的两种事件上结论都成立。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

块阈值的指数为 $(9/10)^2/(1-1/100)=9/11<1$，所以概率和发散，独立块越界无穷多次。旧路径的归一贡献上界为 $r^{-1/2}=1/10$。据此得到原游走归一上极限至少为 $9/10-1/10=4/5$。这里第二个选取条件刚好取等号，但不妨碍这一次下界。要把下界推进到一，需继续缩小 $\delta$ 并相应增大 $r$；$4/5$ 并不是定理报告的最终常数。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

此时窗口包含 $\sqrt m/(2\sqrt{\log m})+O(1)$ 个合法位置；同奇偶的位置间隔为二。因为 $e^{-z_m^2/2}=m^{-1/2}$，每个位置的质量由 Stirling 在该窗一致夹在两个正常数倍的 $m^{-1}$ 之间。相乘得到 $\mathbb P(S_m\ge\sqrt{m\log m})\ge C/\sqrt{m\log m}$。另一奇偶性的全部位置质量恒为零；如果把整数每点都当作能被取到，单格的归一常数和窗内计数就会不匹配。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

将正数系数改成固定 $0<c<1$ 时，本证明在方差层里的有效幂指数为 $c^2/\rho<1$，因为 $\rho>1$。它不能提供一个指数大于一的可求和幂次上界，第一 Borel–Cantelli 的这条证明便不能继续。更重要的是定理 28.4 已给独立对称随机游走的精确上极限为一；若把普遍上界降到任意小于一的常数，这个简单模型就构成反例。并非只缺少一种更好用的不等式。

</div>


## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

$e=(\sqrt3,-1/\sqrt3)$，根部均值为 $1$，孩子增量为 $(3,-1)$。局部系数 $\langle Z-1,e\rangle=(1/4)3\sqrt3+(3/4)/\sqrt3=\sqrt3$（根部概率一，该基也是全局基）。乘回 $e$ 得 $(3,-1)$，平方系数为三，也等于 $3^2/4+3/4=3$，与（29.2）一致。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

$M_0=2$，$M_1=\mathbb E(Z\mid X)=2+3X$，$M_2=Z$。两次驱动分别为 $X,Y$，系数为 $H_1=3,H_2=1+2X$，后者在第二步前已知。方差为 $\mathbb E(3X)^2+\mathbb E((1+2X)Y)^2=9+(1+4)=14$，也等于独立 Walsh 方向 $X,Y,XY$ 的系数平方和 $9+1+4$。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

叶子数 $2+1+4=7$，故终点空间维数七。第一步创新数为 $3-1=2$，第二步分别在三个父节点产生 $1,0,3$ 个创新方向，合计四。因此全局基为一常数加六创新。驱动向量只需在同一到达节点同时张成其局部方向，最大为三（有四个孩子的节点），故最少维数三，而非全局创新数六或叶子数七。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

局部标准创新孩子值为 $(1,-1)$，全局创新在两个孩子上的值为 $(\sqrt5,-\sqrt5)$，外部为零。系数为 $\mathbb E(Z\xi)=(1/5)(2\sqrt5)=2/\sqrt5$，平方 $4/5$，即终点方差 $\mathbb E Z^2=(1/5)4$。若用未归一化的局部基，条件系数是二，但其全局范数平方是 $1/5$；直接拿系数平方四当方差便将真实贡献夸大五倍。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

取另一标准方向 $Z=e_2=(1,1,-2)/\sqrt2$，均值零、平方均值一、与 $e_1$ 正交。根部可预测系数只能为常数 $h$，平方误差 $\mathbb E(e_2-he_1)^2=1+h^2$。最小误差一由 $h=0$ 达到，即没有任何可表示的非零分量。这给出标量驱动不能线性张成三分支零均值空间的直接反例。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

$G=I_2$，$b=(2,-3)^\top$（$UV$ 与 $U,V$ 都正交），$v=4+9+1=14$。最优系数 $(2,-3)$，拟合增量 $2U-3V$，残差 $UV$，均值零、方差一。交叉矩 $\mathbb E[U(UV)]=\mathbb E V=0$、$\mathbb E[V(UV)]=\mathbb E U=0$，正交性严格成立。式（30.1）也给 $14-(4+9)=1$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

在 $A$ 上，$\mathbb E(D^2\mid\mathcal F_{\mathrm{prev}})=0$，所以 $\mathbb E[\mathbf1_A D^2]=0$，驱动在该事件上几乎必然为零。由条件 Cauchy–Schwarz，交叉矩也为零。伪逆系数在 $A$ 上为零，在 $A^c$ 上是 $c/s^2$。在零方差事件上任意有限系数产生的拟合均为零，因而不存在通过任取巨大系数改善误差的可能。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

唯一正特征值为五，$b=(3,6)^\top$ 在对应方向上。$G+5I$ 在此方向的特征值为十，所以 $\theta^{(5)}=(3/10,6/10)$，拟合为 $(3/10+12/10)U=3U/2$。最优为 $3U$，故拟合平方差 $9/4$。谱式中 $b^\top G^+b=9$，$\lambda/(g+\lambda)=1/2$，恰得 $9/4$。正则化减小了系数，但在这个固定 $\lambda$ 下增加了目标平方误差。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

第一步条件法方程 $G_1=1,b_1=1$，得 $\theta_1=1,R_1=V_1$。第二步前 $V_1$ 已知，$G_2=1,b_2=V_1$，故 $\theta_2=V_1,R_2=2V_2$。拟合终点 $U_1+V_1U_2$ 的能量为 $1+1=2$，余项 $V_1+2V_2$ 的能量为 $1+4=5$；二者正交，目标终点能量为七。若错误地要求第二步系数为常数，将不能表示 $V_1U_2$，最佳误差增大一。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

初始信息平凡时，$G=1,b=\mathbb E(U^2V)=0$，最优系数零，残差 $UV$ 方差一。若前期已知 $V$，则 $U$ 仍独立公平，$\mathbb E(UV\mid V)=0$，$G=1,b=V$，故可预测系数为 $V$，拟合 $VU$ 完全等于目标，残差零。两个模型驱动及目标的无条件联合分布相同，但旧信息不同；可预测表示由条件关系决定。

</div>


## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

$H_1=(1/2)2\log2=\log2$。最大值以各半概率取一或二，因此 $m_1=3/2$。（31.2）的左边为 $3/2-\log(3/2)$，右边为 $1+\log2$，二者差（右减左）是 $\log3-1/2>0$，故满足不等式。虽然终点平均等于一，路径最大值期望仍严格大于一。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

最大值为一、四、十六、六十四，对应概率依次为 $3/4,3/16,3/64,1/64$；四项概率和为一。于是期望为 $3/4+4(3/16)+16(3/64)+64(1/64)=13/4$。终点只在概率 $1/64$ 的事件上为六十四，其余为零，故熵 $H_3=\log64=3\log4$。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

函数 $x/2-\log x$ 在 $x\ge1$ 上由导数 $1/2-1/x$ 可知最小值在 $x=2$，该值 $1-\log2>0$。因此 $\log m_n\le m_n/2$，从（31.2）第一式得 $m_n/2\le1+H_n$，即所求。由于 $e>2$，$e/(e-1)<2$，第二个常数更小。第一式隐式上界还可在具体 $H_n$ 下进一步收紧。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

在 $J=j$ 条件下终点熵为 $j^2\log2$，最大值期望为 $1+j^2/2$。利用题给级数在 $x=1/2$ 的取值，

$$
 \sum_{j\ge1}j^2 2^{-j}
 =\frac{(1/2)(3/2)}{(1/2)^3}=6 .
$$

因此 $\mathbb E[X\log X]=6\log2$，而 $\mathbb E\sup_k M_k=1+6/2=4$，二者均有限。这与原例条件长度增长太快导致最大值不可积形成对照。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

取平凡初始信息 $\mathcal F_0$，令 $\mathcal F_1=\sigma(X)$，之后不再变化，定义 $M_k=\mathbb E[X\mid\mathcal F_k]$。于是 $M_0=1$，$M_k=X$（$k\ge1$），这是非负鞅。路径上确界为 $\max(1,X)\le1+X$，故期望不超过二。命题 31.5 是有限熵推出可积上确界的充分条件，不是其任意信息流下的必要条件，因此并无矛盾。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

第一步 $-2\to3$ 的起点不大于零，线性项为零，余量为三。第二步 $3\to-1$ 的线性项为 $-4$，余量为一；第三步 $-1\to2$ 的线性项零，余量为二。故总余量六，总线性项负四。初始正部零，终点正部二，右边 $0-4+6=2$，与终点相符。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

终点平均 $(-1)/3+2(2/3)=1$，等于初值一，若初始信息平凡，则是一阶段鞅。起点正，在跳至负一时跨越余量为一，跳至二时余量零。因此 $R_1(0)$ 分别以 $1/3,2/3$ 的概率取一、零；初始补偿 $B_1(0)=1/3$。终点正部均值为 $2\cdot2/3=4/3$，减去初值正部一，恰为 $1/3$。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

从零到二的余量为 $2-a$（水平 $0\le a<2$），积分 $\int_0^2(2-a)\,da=2$。从二到负一的余量为 $a+1$（水平 $-1\le a<2$），积分 $\int_{-1}^2(a+1)\,da=9/2$。故合计 $13/2$，而平方变差为 $2^2+(-3)^2=13$，一半恰是 $13/2$。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

由（32.7），$\mathbb E L_4(0)=\mathbb E|S_4|$。$S_4$ 取正负四各 $1/16$、正负二各 $4/16$、零 $6/16$，故绝对值期望为 $8/16+16/16=3/2$。另一方面，（32.9）在 $n=4$ 只含时间零和二的访问：$1+\binom21/4=1+1/2=3/2$。两种计算一致，注意时间四自身的访问不在 $L_4$ 的定义内。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

对于每一个 $k=0,\ldots,n-1$，起点所在水平唯一，故 $\sum_{a\in\mathbb Z}\mathbf1_{\{S_k=a\}}=1$。对有限步数交换和的次序，得到总访问次数为 $n$。一般实值路径的正部跨越余量不再等于访问次数；定理 32.4 给 $\int_{\mathbb R}R_n(a)\,da=\frac12\sum_{k=1}^n(m_k-m_{k-1})^2$。在单位步长情形，后者为 $n/2$；这与绝对值访问局部时的计数定义不同，不应混为同一个密度。

</div>


## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

在扩大过滤的时刻零，$\xi$ 已可测，故 $a_1=\mathbb E(\xi|\mathcal G_0)=\xi$。补偿后鞅为 $\widetilde M_0=\widetilde M_1=0$。原始增量能量 $\mathbb E\xi^2=1$，扩大后的创新能量为零，漂移能量为一，恰核对（33.2）。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

由于 $\xi_1$ 与初始已知的 $\xi_2$ 独立，第一步漂移 $a_1=0$。第二步取值 $\xi_2$ 此时已经可测，所以 $a_2=\xi_2$。补偿后的鞅为 $(0,\xi_1,\xi_1)$，第二步创新恒为零。从终点总量中扣除已知的第二步之后，保留的才是无法从初始附加信息预测的第一步增量。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

设 $M$ 是任意可积原鞅，有 $M_t=\mathbb E(M_N|\mathcal F_t)$。令 $X_k=\max(-k,\min(k,M_N))$，这是终点过滤可测且有界的变量，并在 $L^1$ 中趋于 $M_N$。由推论 33.3，$\mathbb E(X_k|\mathcal G_t)=\mathbb E(X_k|\mathcal F_t)$。条件期望是 $L^1$ 收缩，取极限给相同等式对 $M_N$ 也成立。因此 $M_t=\mathbb E(M_N|\mathcal G_t)$，故仍是扩大过滤下的鞅。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

在原过滤时刻一，$p_1^1=P(\xi_1\xi_2=1|\xi_1)=1/2$，而 $p_2^1=\mathbf1_{\{\xi_2=\xi_1\}}$。所以给定 $\xi_1$，

$$
 \mathbb E(\xi_2p_2^1|\mathcal F_1)=\xi_1/2,
 \qquad a_2=\frac{\xi_1/2}{1/2}=\xi_1.
$$

这与在事件 $L=1$ 上 $\xi_2=\xi_1$ 的确定性完全相符。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

每项 $\mathbb E a_t^2\ge0$，有限和为零意味着每一项都为零。因而 $a_t=0$ 几乎必然对全部时刻成立（有限个零测集合可一起去掉）。由其定义 $\mathbb E(\Delta M_t|\mathcal G_{t-1})=0$，原过程已经是 $\mathcal G$ 适应且可积，所以满足扩大过滤的鞅定义。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

$N=6,t=2,z=0,s=2$，剩余四个增量的和为负二，正号数只有一个。因此（34.1）给第三步为正的概率 $1/4$，条件均值 $d_2=-1/2$。相应条件创新方差为 $1-d_2^2=3/4$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

$a=z/N=1/4$，$v=1-a^2=15/16$，不同增量对的协方差为 $-v/(N-1)=-15/112$。式（34.5）在 $s=t=4$ 时给

$$
 \operatorname{Var}_z(S_4)=\frac{(15/16)4(8-4)}7=\frac{15}7.
$$

减掉确定的线性插值不改变方差。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

$M_2=S_2/(6-2)=1/2$，下一步条件均值 $d_2=-1/2$。下一步正号的概率为 $1/4$，创新 $\xi_3-d_2=3/2$；负号概率 $3/4$，创新为 $-1/2$。根据（34.3），归一化鞅增量分别为 $1/2$ 与 $-1/6$。其条件均值为 $(1/4)(1/2)+(3/4)(-1/6)=0$。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

$N=10,z=0,v=1,m=5,u=1/2$。由（34.6），所求概率不超过

$$
 \frac{5}{9(10-5)(1/2)^2}=\frac49.
$$

这是对整个前五步的最大归一化偏移的概率界，不是仅对第五步的概率计算。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

当 $z=N$，合法序列唯有全部正号，故 $S_t=t$，每步漂移 $d_t=(N-t)/(N-t)=1$。补偿 $A_t=t$，补偿后鞅恒零；$a=z/N=1$，故归一化偏移 $M_t=(t-t)/(N-t)=0$ 对 $t<N$ 也恒定。每个创新条件平方均值 $1-d_t^2=0$，可预测平方变差为零，两鞅的实际二次变差也为零。这是无路径随机性的极端终点，自然发生退化。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

继续价值是 $\mathbb EY_1=(2/3)0+(1/3)6=2$，和立即收益打平，故 $V_0=2$。分别选择确定地在 0 停或在 1 停，都能达到 2。最早接触规则选择前者。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

后续收益全部不变，仍有 $V_1(H)=4,V_1(L)=1$，等一期的价值是 $5/2$。现在 $Y_0=3>5/2$，故 $V_0=3$，应立刻停止，而不是等到知道自己处于 $H$ 还是 $L$。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

$Y$ 自己就是支配自己的超鞅，由命题 35.1 最小性有 $V_t\le Y_t$；反向不等式来自包络定义，所以相等。若 $Y$ 更是一个鞅，则任意有界停止时刻的条件期望都等于当前值，立即停止绝非唯一。更一般地，只要在等待期间没有损失条件均值、最后按最优规则终止，就可能存在并列的选择。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

$V_\tau-Y_\tau$ 可积、非负、且在正概率事件上严格正，故期望严格大于零。由超鞅有界停止 $\mathbb EV_\tau\le\mathbb EV_0$，从而 $\mathbb EY_\tau<\mathbb EV_0$。但相等只是排除最后一刻的损失，之前的等待已可能有损。例如 35.3 节若总等到 2，终端必然满足 $V_2=Y_2$，但实际期望为 $(3+1)/2=2<5/2$。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

从末期往前，确定的 $V_{t+1}$ 的条件期望还是它自身。故递推只是 $V_t=\max(y_t,V_{t+1})$，等于从 $t$ 起确定收益的最大值。事先就知道一个取得最大值的日期，使用确定停止时刻即可达到它；事后上界与可行价值相同。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

按 $H$ 后为 2、$H$ 后为 4、$L$ 后为 0、$L$ 后为 2 的顺序，$M_2^*$ 分别为 $3/2+(2-3)=1/2$、$3/2+(4-3)=5/2$、$-3/2+(0-1)=-5/2$、$-3/2+(2-1)=-1/2$。$A_1=0$，第二次下降在 $H$ 是 $4-3=1$，在 $L$ 是 $1-1=0$，故 $A_2$ 依次为 $1,1,0,0$。逐项相减，$Y_2-M_2^*$ 为 $3/2,3/2,5/2,5/2$，与 $V_0-A_2$ 一致。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

所算值为 $\max(0,1-2)=0$，但等到时刻 1 可得到 1，故不是上界。缺少鞅条件：$\mathbb E[M_1\mid\mathcal F_0]=2\ne M_0$，这使扣除量在一个合法停止时刻的均值不是零。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

在（36.1）取 $t=\tau$ 后求期望，因 $\mathbb E M_\tau^*=0$，有 $\mathbb E V_\tau=v-\mathbb EA_\tau$。再加减 $\mathbb E V_\tau$，得到所求等式。两项都是非负随机变量的期望，故风险差为零当且仅当 $A_\tau=0$ 且 $V_\tau=Y_\tau$ 都几乎必然成立。后一个只要求停止时接触，前一个还要求此前没有积累包络下降。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

用（36.3）得 $0\le U(M)-v\le2\sqrt{0.01}=0.2$。若 $M$ 不是已证的真鞅，差过程不能套用鞅的最大不等式，也没有理由保证 $U(M)\ge v$；只比较终值的平方误差不够。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

$U(0)=\mathbb E\max_tY_t=23/8$，真值为 $5/2=20/8$，因此差 $3/8$。零过程是真鞅，从（36.2）保证这个上界有效；浪费来自它没有对事后预知作任何扣除。

</div>


## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

无放回按顺序的概率为 $(3/6)(3/5)(2/4)=3/20$，有放回为 $(1/2)^3=1/8$。颜色顺序已经指定，不能再乘上排列数。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

记第 $t$ 步后的剩余红签数为 $A_t$，其比例为 $q_t=A_t/(N-t)$。给定历史，下一步翻出红色的概率正好为 $q_t$。于是当 $t\le N-2$，$\mathbb E[A_{t+1}\mid\mathcal F_t]=A_t-q_t=(N-t-1)q_t$，除以 $N-t-1$ 即得 $\mathbb E[q_{t+1}\mid\mathcal F_t]=q_t$。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

颜色唯一时，颜色序列与身份序列一一对应。无放回律是有放回律给定没有重复的条件律；在有放回总律中，此条件事件的概率为 $(N)_m/N^m$，其补事件与无放回支撑不交。故总变差恰好是补事件的概率，并没有因忽略身份而降低。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

固定配额时，$\mathbb E I_1=\mathbb E I_2=p_1$，且 $\mathbb E I_1I_2=(c_1/N)((c_1-1)/(N-1))$。减去 $p_1^2$ 得 $-p_1(1-p_1)/(N-1)$。若给定随机成功率 $P$ 后两指示独立，则 $\mathbb E I_1I_2=\mathbb E P^2$，两个边际均值为 $\mathbb EP$；协方差为 $\operatorname{Var}(P)\ge0$。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

对任一事件 $A$，两种概率的差是 $\mathbb E_C[P_{C,m}(A)-Q_{C,m}(A)]$。绝对值不超过平均条件距离，而命题的上界对所有配额相同，直接得到 $1-(N)_m/N^m$。这一推导要求替代方案沿用原来的配额分布。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

无放回概率按（红红、红蓝、蓝红、蓝蓝）依次为 $(1/5,3/10,3/10,1/5)$；有放回概率都是 $1/4$。总变差为四项绝对差之和的一半，即 $1/10$。身份并合界为 $1/6$；固定字母表的界为 $\sqrt{2/(4\cdot5\cdot5)}=\sqrt2/10$。两界都合法，且本例后者更紧。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

$D(P\|Q)$ 的定义是用第一种分布 $P$ 对对数密度比平均，所以链式展开当然沿 $P$ 的历史积分。若改用有放回历史，某颜色甚至可能在一个前缀里已经出现多于配额的次数，这种历史在无放回模型下概率为零；其后 $q_t$ 并没有由无放回条件律指定，不能原样代入。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

两种前缀都必然是同一个颜色的重复，因此总变差为零。此时 $k_+-1=0$，熵界也正好给零。按身份耦合只看身份是否重抽，对于 $m>1$ 可给非零上界，无法识别颜色完全相同后看不出重复的事实。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

$m/N$ 量级为 $N^{-1/3}$，且 $N-m+1\sim N$；固定字母表的界因而是 $O(N^{-1/3})$。身份并合的数量界 $m(m-1)/(2N)$ 为 $O(N^{1/3})$，最终只能截成 1。它只表明这份证明不能在该尺度给趋零的界，并不表明真实总变差大；较细的信息粒度的另一估计已证明真实误差趋零。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

一种颜色时条件距离为零；四种颜色时至多为 $\min(1,\sqrt{3m(m-1)/(4(N-1)(N-m+1))})$。按两类等概率平均，整体上界是这个数的一半。同时对所有配额都用四种颜色的界，会为本应零误差的一半状态支付同样的上界，因而可能多估一倍。

</div>


## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

$r=3/5$，$u=(1/5)/(2/5)=1/2$，$Y_0=3-4/2=1$。新球为红色的概率 $1/5+(3/5)(3/4)=13/20$，所以 $\mathbb E P_1=(3+13/20)/5=73/100$。乘积 $A_1=1+(3/5)/4=23/20$，由均值式 $\mathbb E P_1=u+A_1Y_0/5=73/100$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

此时 $r=0$，每个新球为红色的条件概率恒为 $\eta$，条件于过去不改变其二点分布。按条件概率链式分解，所有添加指示独立同分布。$R_n=R_0+\operatorname{Bin}(n,\eta)$，因此 $\mathbb E P_n=(R_0+n\eta)/(T_0+n)$，$\operatorname{Var}(P_n)=n\eta(1-\eta)/(T_0+n)^2$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

$L_{n+1}/L_n=(T_n+1)/[T_n(1+r/T_n)]=(T_n+1)/(T_n+r)$。分母正且比子小，因 $r<1$，给严格递增。用 $A_n\sim C_r n^r$、$T_n\sim n$ 又得 $L_n\sim n^{1-r}/C_r$，指数正才能保证发散。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

端点处 $h_n=P_n$，故 $\mathbb E(P_{n+1}-P_n\mid\mathcal F_n)=0$，有界鞅收敛且为 $L^2$ 收敛。初始两色都在使 $0<P_0<1$，一步的方差是 $P_0(1-P_0)/(T_0+1)^2>0$。鞅差正交使之后的方差不减，极限方差也至少这个值，所以不是确定常数。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

$r=-3/5$，$u=(4/5)/(8/5)=1/2$；初始 $P_0=3/4$ 时，$h_0=4/5-9/20=7/20$。红球偏多反而降低添红的概率。式 (39.1) 此时偏移量为负，是反向调整而非正强化。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

三种 $u$ 均为 $1/2$，$v=1/4$。第一种 $r=1/5$，用 $\sqrt n$，方差 $(1/4)/(3/5)=5/12$。第二种 $r=1/2$，用 $\sqrt{n/\log n}$，方差 $1/4$。第三种 $r=4/5$，用 $n^{1/5}$，极限为 $C_rM_\infty$；此结论不指定其为正态。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

偏差 $\mathbb E(P_n-u)$ 是 $A_nY_0/T_n\sim C_rY_0 n^{r-1}$。临界时乘 $\sqrt{n/\log n}$ 后只剩 $C_rY_0/\sqrt{\log n}$，趋零。超临界时应乘 $n^{1-r}$，这会保留 $C_rY_0$，而且还保留零均值但非退化的鞅差累积部分。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

正交性给 $\operatorname{Var}(P_n)=(A_n/T_n)^2\sum_{j\le n}A_j^{-2}\mathbb E[h_{j-1}(1-h_{j-1})]$。条件方差在 $[0,1/4]$ 内且趋于 $v$，所以支配收敛给其均值也趋于 $v$。当 $r<1/2$，加权和渐近 $v C_r^{-2}n^{1-2r}/(1-2r)$，乘 $(A_n/T_n)^2\sim C_r^2n^{2r-2}$，再乘 $n$ 即得所求。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

$P_0=u$ 给 $Y_0=0$、$\mathbb E M_\infty=0$。第一项鞅差的方差是 $u(1-u)/A_1^2>0$，后续项与它正交，极限方差至少为该值。期望上的平衡只消掉初始化偏差，并不能把第一颗随机添加的新球的效应消去。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

两者的固定点都为 $1/2$、$v=1/4$。反向调整时 $r=-3/5$，所以极限方差为 $(1/4)/(11/5)=5/44$；独立添加时 $r=0$，极限方差 $1/4$。前一方差是后一的 $5/11$，固定点相同不意味着波动大小相同。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**解 41.1。** 集中于第二条的代价为 $\log3$。前两条各分一半时，第一项是零，第二项是 $(1/2)\log((1/2)/(1/3))=(1/2)\log(3/2)$。代价较小的是前两条平均的界；第一条与第二条的偏差可以互相抵消，不能把该界当成第二条的单独保证。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**解 41.2。** 未归一权重为 $(2,1/2)$，归一得到 $(4/5,1/5)$。此时目标是 $(4/5)\log4-[(4/5)\log(8/5)+(1/5)\log(2/5)]=\log(5/2)$，与指数平均的对数一致。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**解 41.3。** 用两种符号并记 $G=\sum_h\rho_h S_t(h)$，得 $\pm G-64/8\le0.2+\log(1/(0.05/2))$。因此 $|G|\le8.2+\log40$。两种符号和所有时刻同时在同一高概率事件内，故选时刻不改变式子。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**解 41.4。** 对每个固定 $h$，$\mathbb E M_1(h)=m(1/m)=1=M_0$，是非负鞅；均匀固定的混合始终等于一。若观察 $J$ 后才把全部「事前」权重放在 $h=J$ 上，则每次混合值都恰为 $m$。只要 $m\ge1/\alpha$，每次都达到阈值，而不是以概率至多 $\alpha$ 达到。原先每条鞅的成立没有问题，坏掉的是观察后才选的初始混合。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**解 41.5。** 记 $G=\sum_h\rho_h S_t(h)$。以正 $\lambda$ 除过界，得到 $G\le32\lambda+[K+\log(1/w_\lambda)]/\lambda$。两种上界依次为 $16+2(K+2\log2)$ 与 $8+4(K+3\log2)$。后者更小当且仅当 $K<4-4\log2$；等于时两者相同。调小 $\lambda$ 虽减少区间预算项，却放大相对熵、置信水平和参数选择的代价。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**解 42.1。** 计数 $s=1,r=3,t=4$。均匀分子为 $1/[5\binom41]=1/20$。Jeffreys 分子为 $\binom21\binom63/[4^4\binom41]=5/128$。这条路径在 $p_h=1/2$ 下的概率为 $1/16$，故两似然比分别为 $4/5$、$5/8$。这里计算的是一条固定路径的分子，不把二项式的 $\binom41$ 额外乘进来。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**解 42.2。** 令 $s=0$；以 $2^{-t}$ 除过分子 $\binom{2t}{t}/4^t$，得到 $M_t=\binom{2t}{t}/2^t$。第五轮是 $252/32=63/8<10$，第六轮是 $924/64=231/16>10$。这条全失败路径的相邻轮比值是 $(2t+1)/(t+1)$（从 $t$ 到 $t+1$），在 $t>0$ 时超过一，所以第一次达到阈值是第六轮。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**解 42.3。** $\mathrm{kl}(0\Vert1/4)=\log(4/3)$，$\mathrm{kl}(1\Vert3/4)=\log(4/3)$，所以平均仍为 $\log(4/3)$。两个聚合成功率都是 $1/2$，故聚合 KL 为零。若两条规则的偏差互相抵消，聚合后不再能看到各规则的偏差，故联合凸性可以很不紧。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**解 42.4。** 选中单条规则的代价为 $\log8$，置信代价为 $\log20$，时间代价为 $\log(3\sqrt{100})=\log30$。故 $B_{100}=\log4800$。因经验成功率为零，区间上端由 $-\log(1-u)=B_{100}/100$ 得 $u=1-4800^{-1/100}$，约为 $0.0813$。它不是针对某条事前固定规则偷换成事后规则的单条区间。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**解 42.5。** 下一次成功的 Beta 混合预测为 $(2+1/2)/(5+1)=5/12$，失败为 $7/12$，故乘数为 $5/6,7/6$，按真实 $1/2,1/2$ 加权平均为一。用已经看过的样本只为**下一步**预测，经验成功率是 $2/5$，乘数为 $4/5,6/5$，条件均值也为一，因为预测权重在新读数到来前已经确定。若每一步用整段样本重新拟合所有旧数据，一个样本时最佳分子已经总为一，比真实路径概率 $1/2$ 大一倍，鞅性质在第一步就不成立。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**解 43.1。** 开始时只知道两个符号都公平且独立，故 $\mathbb E Y=0$。看到 $A$ 后，$\mathbb E[A(1+B)\mid A]=A$。当 $B$ 也已揭晓，$Y$ 本身可知。因此三个时间段 $[0,1/3)$、$[1/3,2/3)$、$[2/3,1]$ 的读数分别是 $0,A,A(1+B)$，两个跳幅分别是 $A$ 和 $AB$。若 $B=-1$，最后一段回到零，但中段的绝对值为一，故全程最大绝对值为一；若 $B=1$，终值的绝对值为二，故最大绝对值为二。因为 $B$ 公平，这两个最大值各以概率 $1/2$ 出现。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**解 43.2。** 按 $m,m-1,\ldots,n$ 排序时，信息域递增，塔式性质使 $U_k-U_\infty$ 成为可积鞅，绝对值是非负次鞅。对 $\varepsilon>0$，第六章引理 6.1 给
$$
\mathbb P\!\left(\max_{n\le k\le m}|U_k-U_\infty|>\varepsilon\right)
\le \frac{\mathbb E|U_n-U_\infty|}{\varepsilon}.
$$
令 $m\to\infty$，左边的事件递增到 $\{\sup_{k\ge n}|U_k-U_\infty|>\varepsilon\}$。再令 $n\to\infty$，该尾事件递减，概率上界由引理 43.3 趋于零。对所有正有理 $\varepsilon$ 取共同的概率一事件，即证明几乎必然收敛。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**解 43.3。** $\mathcal F_{t+}$ 是子 $\sigma$-代数，并随 $t$ 递增；各旧信息域都含零集的子集，新滤过也含。对 $t<T$，若事件属于每个 $\mathcal F_{s+}$（$s>t$），则对任意 $u>t$ 可选 $s\in(t,u)$，事件属于 $\mathcal F_{s+}\subseteq\mathcal F_u$。因此它属于 $\mathcal F_{t+}$。反向包含由递增性得到，故新滤过右连续。由条件期望的塔式性质，$M'$ 对新滤过是真鞅，定理 43.4 给 càdlàg 修正。反例 43.6 在 $t_0$ 的右侧各信息域已经知道 $Y$，故 $\mathcal F_{t_0+}=\sigma(Y)$，新过程在 $t_0$ 为 $Y$，原过程在该刻为零。添入右侧信息改变了这次确定时刻的条件平均。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**解 43.4。** 在嵌套的 $D_n$ 上应用第六章定理 6.2。因为这些网格都以 $T$ 为终点，得到
$$
\mathbb E\!\left[\max_{s\in D_n}|\widetilde M_s|^p\right]
\le (p/(p-1))^p\,\mathbb E|M_T|^p.
$$
最大值逐网格递增。对每条右连续路径，任一 $t<T$ 的值可用 $t$ 右侧的网格值逼近，且 $T$ 已在网格中，因此网格上确界等于全时域上确界。用单调收敛，再取 $p$ 次根即得结论。若滤过直到 $T$ 才揭晓一个公平符号，鞅可在 $t<T$ 时恒为零、在 $T$ 跳到这个符号。只读 $T$ 左侧的稠密网格会错过这一次跳跃。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**解 43.5。** 写 $M^{[n]}$ 为 $[0,n]$ 上的修正。$M^{[n+1]}$ 的限制与 $M^{[n]}$ 都是 $[0,n]$ 上的 càdlàg 修正，定理 43.4 给二者在同一满概率事件上逐时相等。对所有正整数 $n$ 取交，得到一个满概率事件 $C$，其补集属于 $\mathcal F_0$。在 $C$ 上，从任意覆盖 $t$ 的有限窗口取 $M^{[n]}_t$，所得值与窗口无关；在补集上定为零。每个固定时刻使用一个预先选定的窗口，故新值适应且是原 $M_t$ 的修正。每个有限区间上的路径都有所需单侧性质，因而全时间也是 càdlàg。任意两个这样的修正在每个整数窗口内不可区分，再取可数交便给出全时间的不可区分性。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**解 44.1。** 当 $t<1/3$，$\{\tau\le t\}$ 为空；在 $[1/3,2/3)$，此事件为 $\{A=1\}$，此时 $A$ 已知；$t\ge2/3$ 时为全空间。故 $\tau$ 是停时。由（44.1），$C\in\mathcal F_\tau$ 等价于 $C\cap\{A=1\}\in\mathcal F_{1/3}$、$C\cap\{A=-1\}\in\mathcal F_{2/3}$。前一条恰好检查第一次可能停下时的事件，后一条与第一条合起来保证全部 $C$ 已在 $2/3$ 时可知。若 $A=1$，停下时 $M_\tau=1$；若 $A=-1$，停下时 $M_\tau=-(1+B)$。所以 $M_\tau$ 在 $1,0,-2$ 处分别有概率 $1/2,1/4,1/4$，均值为零。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**解 44.2。** 对 $B$ 与 $-B$ 分别应用第 44.1 节的严格越线法，得到两个截在 $T$ 的停时；它们的最小值就是 $\tau_T$，仍为停时。布朗增量独立于 $\mathcal F_s$，且均值零、方差 $t-s$，所以对 $s\le t$ 有 $\mathbb E[B_t\mid\mathcal F_s]=B_s$ 及 $\mathbb E[B_t^2-t\mid\mathcal F_s]=B_s^2-s$，后一式由展开 $B_t=B_s+(B_t-B_s)$ 得到。两个过程都连续且逐时可积，定理 44.2 给 $\mathbb EB_{\tau_T}=0$、$\mathbb EB_{\tau_T}^2=\mathbb E\tau_T$。

在 $\rho$ 以前路径一直留在 $[-b,a]$，连续性给 $B_{\tau_T}\in[-b,a]$。因此 $(a-B_{\tau_T})(B_{\tau_T}+b)\ge0$，展开、取期望并用均值零，得到 $\mathbb E\tau_T\le ab$。由单调收敛，$\mathbb E\rho\le ab$，所以 $\rho$ 几乎必然有限。严格越线的时刻可以从右方任意接近 $\rho$，再用连续性，得到 $B_\rho$ 只能是 $a$ 或 $-b$。在 $T\to\infty$ 时，$B_{\tau_T}$ 最终等于 $B_\rho$，它们都受确定的区间界支配，所以由两条取样式得到 $\mathbb EB_\rho=0$ 与 $\mathbb E\rho=\mathbb EB_\rho^2$。令 $p=\mathbb P(B_\rho=a)$，则 $ap-b(1-p)=0$，即 $p=b/(a+b)$；代入平方均值给 $\mathbb E\rho=a^2p+b^2(1-p)=ab$。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**解 44.3。** 右连续性与包含终点的可数网格使 $A$ 属于 $\mathcal F_T$。当 $t<T$ 时，$\{\tau\le t\}$ 表示严格越线时刻有有限下确界且不晚于 $t$，因而包含于 $A$。故 $A\cap\{\tau\le t\}=\{\tau\le t\}\in\mathcal F_t$；$t=T$ 时用 $A\in\mathcal F_T$，得到 $A\in\mathcal F_\tau$。在 $A$ 上，若下确界早于 $T$，取严格越线的时刻从右侧逼近该下确界，右连续性给 $M_\tau\ge\lambda$；若只有 $T$ 严格越线，$M_T>\lambda$。在 $A$ 上对（44.2）取期望得
$$
\mathbb E[M_T\mathbf 1_A]=\mathbb E[M_\tau\mathbf 1_A]\ge\lambda\mathbb P(A).
$$

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**解 44.4。** $\mathcal F_\tau\subseteq\bigcap_n\mathcal F_{\tau_n}$ 来自 $\tau\le\tau_n$。反过来，取 $A$ 在右边的交集中。对 $0<t\le T$，
$$
A\cap\{\tau<t\}=\bigcup_n\bigl(A\cap\{\tau_n<t\}\bigr)\in\mathcal F_t.
$$
每项的可测性可用有理 $r<t$ 的 $A\cap\{\tau_n\le r\}$ 取可数并验证。对 $t<T$，令 $t_k\downarrow t$ 且 $t_k>t$，在上述 $\{\tau<t_k\}$ 的等式上取交，由滤过右连续性得 $A\cap\{\tau\le t\}\in\mathcal F_t$；$T$ 处直接用 $A\in\mathcal F_T$。故两信息域相等。

对定理证明中的网格停时，已由有限值情形知 $M_{\tau_n}=\mathbb E[M_T\mid\mathcal F_{\tau_n}]$。各域递减到 $\mathcal F_\tau$，引理 43.3 因而直接给 $L^1$ 极限 $\mathbb E[M_T\mid\mathcal F_\tau]$。同时右连续性给逐点极限 $M_\tau$，故这就是 $L^1$ 极限。对一般递减停时列，可在定理已成立后同样使用这条推导。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**解 44.5。** 令 $\tau_n=\tau\wedge n$。定理 44.2 与塔式性质给 $M_{\tau_n}=\mathbb E[M_n\mid\mathcal F_{\tau_n}]=\mathbb E[Y\mid\mathcal F_{\tau_n}]$，因为 $\mathcal F_{\tau_n}\subseteq\mathcal F_n$。这些条件平均由共同的 $Y$ 保证一致可积。在 $\tau<\infty$ 的路径上 $M_{\tau_n}$ 最终等于 $M_\tau$，所以第四章命题 4.4 给 $M_\tau\in L^1$。在 $\tau=\infty$ 上把读数定为零。按引理 44.1 在每个有限窗口检查 $\{M_\tau\in C\}\cap\{\tau\le t\}$，得到 $\mathcal F_\tau$ 可测性。

若 $A\in\mathcal F_\tau$，则 $A_n=A\cap\{\tau\le n\}\in\mathcal F_{\tau_n}$：截至 $t<n$，$A_n\cap\{\tau_n\le t\}=A\cap\{\tau\le t\}$；截至 $t\ge n$，交集就是 $A_n\in\mathcal F_n$。所以 $\mathbb E[\mathbf 1_{A_n}M_\tau]=\mathbb E[\mathbf 1_{A_n}M_{\tau_n}]=\mathbb E[\mathbf 1_{A_n}Y]$。令 $n\to\infty$，用 $M_\tau,Y$ 的可积性及 $\mathbf 1_{A_n}\to\mathbf 1_A$ 几乎必然得到结论。

第二章反例中的随机游走 $S_k$ 可以写成连续时钟下的阶梯鞅 $M_t=S_{\lfloor t\rfloor}$，滤过取到 $\lfloor t\rfloor$ 为止的已完成信息并补齐零集。路径 càdlàg，滤过右连续。首次到 $1$ 的时刻几乎必然有限，而 $\mathbb E M_\tau=1$、$\mathbb E M_0=0$。这里每个确定时刻可积，但不可能有题设中的共同可积终值，否则刚证明的等式会保留均值。

</div>
