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
