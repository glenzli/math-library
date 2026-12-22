# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**解答 1.1（点概率与事件计数）**

由点概率之和为 $1$，$c(1+2+3+4+5+6)=21c=1$，所以 $c=\tfrac1{21}$。由 $A=\{2,4,6\}$、$B=\{4,5,6\}$ 和 $A\cap B=\{4,6\}$，得

$$
P(A)=\frac{12}{21}=\frac47,\qquad
P(B)=\frac{15}{21}=\frac57,\qquad
P(A\cap B)=\frac{10}{21}.
$$

由事件加法与补集的概率，

$$
P(A\cup B)=\frac{12+15-10}{21}=\frac{17}{21},
\qquad
P(A^c)=1-\frac47=\frac37.
$$

这里各点的点概率不相同，不能只数样本点。事实上，$|A|/|\Omega|=\tfrac12$，而 $P(A)=\tfrac47$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**解答 1.2（至少满足一项与恰好满足一项）**

记能被 $2,3,5$ 整除的事件分别为 $A,B,C$。同时满足几个整除条件，就是该整数为相应最小公倍数的倍数。于是

$$
\begin{aligned}
|A|&=30,\qquad |B|=20,\qquad |C|=12,\\
|A\cap B|&=10,\qquad |A\cap C|=6,\qquad |B\cap C|=4,\\
|A\cap B\cap C|&=2.
\end{aligned}
$$

由三事件的容斥公式，至少满足一项的概率为

$$
P(A\cup B\cup C)
=\frac{30+20+12-10-6-4+2}{60}
=\frac{11}{15}.
$$

要数恰好满足一项的整数，把三个单事件各计一次、三个两两交集各减两次，再把三重交集加三次。只满足一项的整数计一次；满足两项的整数净计 $2-2=0$ 次；满足三项的整数净计 $3-2\cdot3+3=0$ 次；一项也不满足的整数从未计入。因此，恰好满足一项的概率为

$$
\frac{30+20+12-2(10+6+4)+3\cdot2}{60}
=\frac{28}{60}=\frac7{15}.
$$

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**解答 1.3（不放回摸球与乘法公式）**

（1）用 $\mathrm{R}$、$\mathrm{B}$ 分别表示红、蓝，用 $\mathrm{RBR}$ 等记相应的颜色顺序事件。由乘法公式，每一步都按前面摸球之后的剩余球数计算：

$$
\begin{aligned}
P(\mathrm{RRR})&=\frac35\cdot\frac24\cdot\frac13=\frac1{10},\\
P(\mathrm{RBR})&=\frac35\cdot\frac24\cdot\frac23=\frac15.
\end{aligned}
$$

（2）记 $H$ 为恰好摸到两个红球的事件。它由 $\mathrm{RRB}$、$\mathrm{RBR}$、$\mathrm{BRR}$ 三个互斥的顺序事件组成。另两个顺序的概率为

$$
P(\mathrm{RRB})=\frac35\cdot\frac24\cdot\frac23=\frac15,\qquad
P(\mathrm{BRR})=\frac25\cdot\frac34\cdot\frac23=\frac15.
$$

因此 $P(H)=\tfrac35>0$。记 $B_2$ 为第二次摸到蓝球的事件。在 $H$ 中，只有 $\mathrm{RBR}$ 的第二次是蓝球，所以

$$
P(B_2\mid H)
=\frac{P(\mathrm{RBR})}{P(H)}
=\frac{1/5}{3/5}
=\frac13.
$$

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**解答 1.4（不合格品来自哪个车间）**

（1）记 $S_1,S_2,S_3$ 分别为产品来自甲、乙、丙车间的事件，$D$ 为抽到不合格品的事件。三个来源事件构成一个划分。由全概率公式，

$$
P(D)=\frac12\cdot\frac1{50}
+\frac13\cdot\frac1{25}
+\frac16\cdot\frac1{10}
=\frac{3+4+5}{300}
=\frac1{25}.
$$

（2）因为 $P(D)>0$，可用 Bayes 公式，把三个联合概率分别除以 $P(D)=\tfrac{12}{300}$，得到

$$
P(S_1\mid D)=\frac3{12}=\frac14,\qquad
P(S_2\mid D)=\frac4{12}=\frac13,\qquad
P(S_3\mid D)=\frac5{12}.
$$

已知抽到的是不合格品，最可能的来源是丙车间，虽然它的产品在总量中占比最小。

（3）若三个不合格率均为 $0$，全概率公式给出 $P(D)=0$。这时三个 $P(S_i\cap D)$ 也都是 $0$，但不能用 $0$ 作分母，所以三个 $P(S_i\mid D)$ 都无定义，而不是都等于 $0$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**解答 1.5（互斥、独立与零概率）**

（1）$A\cap B=A\cap N=\varnothing$，两对事件都互斥。但 $P(A)P(B)=\tfrac14\ne 0=P(A\cap B)$，所以 $A$ 与 $B$ 不独立；而 $P(A)P(N)=0=P(A\cap N)$，所以 $A$ 与 $N$ 独立。后者反驳了“互斥的事件一定不独立”。这里 $N=\{c\}$ 不是空集，但它的概率为零。

（2）因为 $P(A)=\tfrac12>0$，有 $P(N\mid A)=0/(\tfrac12)=0$。而 $P(N)=0$，所以 $P(A\mid N)$ 无定义。$A$ 与 $N$ 独立，并不能使这个条件概率有定义。

（3）$E$ 是 $E\cap F$ 与 $E\cap F^c$ 的不交并。若 $E$ 与 $F$ 独立，则

$$
P(E\cap F^c)
=P(E)-P(E\cap F)
=P(E)\bigl(1-P(F)\bigr)
=P(E)P(F^c).
$$

所以 $E$ 与 $F^c$ 独立。反过来，若 $E$ 与 $F^c$ 独立，对 $F^c$ 应用刚证得的结论，便知 $E$ 与 $(F^c)^c=F$ 独立。整个证明没有除以任何事件的概率，因此也适用于零概率的情形。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1　题解。** 函数的取值集合为 $D_X=\{-1,0,2,5\}$。结果 $b,c$ 都给出零，因此零的概率为 $3/8+1/4=5/8$。分布为

$$
\begin{array}{c|cccc}
x&-1&0&2&5\\ \hline
p_X(x)&1/8&5/8&1/4&0
\end{array}
$$

其余实数的概率也为零。由分布加权，

$$
\mathbb E X=-\frac18+2\cdot\frac14=\frac38,\qquad
\mathbb E(X^2)=\frac18+4\cdot\frac14=\frac98.
$$

所以 $\operatorname{Var}(X)=9/8-(3/8)^2=63/64$。指标 $Z$ 只在 $e$ 上取一，在其余结果上取零，因此它不是整个 $\Omega$ 上的常数。但 $e$ 的概率为零，故 $\mathbb P(Z=0)=1$，有 $\mathbb E Z=0$ 和 $\operatorname{Var}(Z)=0$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2　题解。** 以球的有序对为试验结果，共有 $5\cdot4=20$ 个等可能结果。两球都蓝有 $3\cdot2=6$ 个结果，一红一蓝有 $2\cdot3+3\cdot2=12$ 个结果，两球都红有 $2\cdot1=2$ 个结果。故

$$
\mathbb P(S=0)=\frac{3}{10},\qquad
\mathbb P(S=1)=\frac35,\qquad
\mathbb P(S=2)=\frac{1}{10}.
$$

指定一个位置是红球，有两种选法，另一个位置有四种选法。所以 $\mathbb E I_1=\mathbb E I_2=8/20=2/5$。乘积 $I_1I_2$ 是两球都红的指标，其期望为 $1/10$。因此

$$
\operatorname{Cov}(I_1,I_2)=\frac{1}{10}-\left(\frac25\right)^2
=-\frac{3}{50}.
$$

由 $I_i^2=I_i$，每个指标的方差为 $2/5-(2/5)^2=6/25$。总次数的方差为

$$
\operatorname{Var}(S)=\frac{6}{25}+\frac{6}{25}
   +2\left(-\frac{3}{50}\right)=\frac{9}{25}.
$$

有放回时，每次仍以概率 $2/5$ 抽到红球。此时任意一对指定球（包括同一只球出现两次）的概率都是 $1/25$，等于两个单次概率之积；按颜色合并后，两个颜色指标也独立。协方差变为零，所以总次数的方差增为 $12/25$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3　题解。** 记 $p=\mathbb P(U=1)$、$q=\mathbb P(V=1)$、$r=\mathbb P(U=1,V=1)$。因为 $UV$ 是两者同时为一的指标，

$$
\operatorname{Cov}(U,V)=r-pq.
$$

若协方差为零，则 $r=pq$。从边缘概率中减去 $r$，再用总概率为一，得到

$$
\begin{aligned}
\mathbb P(U=1,V=0)&=p-r=p(1-q),\\
\mathbb P(U=0,V=1)&=q-r=(1-p)q,\\
\mathbb P(U=0,V=0)&=1-p-q+r=(1-p)(1-q).
\end{aligned}
$$

连同 $\mathbb P(U=1,V=1)=pq$，四个取值对的概率都等于各自的边缘概率之积，所以 $U,V$ 独立。反过来，独立直接给出 $r=pq$，故协方差为零。整个论证没有除以 $p,q,1-p,1-q$ 中的任何一个，即使边缘概率为零或一，这些等式也成立。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4　题解。** 用一表示正面，零表示反面。令 $q(1)=p$、$q(0)=1-p$。由独立重复抛投的乘积模型，一条记录 $(b_1,\ldots,b_n)\in\{0,1\}^n$ 的概率是 $\prod_{i=1}^n q(b_i)$。这个写法在 $p=0$ 或 $p=1$ 时也适用。对全部记录求和，得到 $(q(0)+q(1))^n=1$。

记 $B_i$ 为第 $i$ 次的正面指标。将乘积概率对其余位置求和，得到 $\mathbb P(B_i=b)=q(b)$；对两个不同位置以外的位置求和，得到 $\mathbb P(B_i=b,B_j=c)=q(b)q(c)$。所以 $\mathbb E B_i=p$，且由 $B_i^2=B_i$ 得 $\operatorname{Var}(B_i)=p(1-p)$。不同位置的指标独立，协方差为零。由 $H=\sum_{i=1}^n B_i$，

$$
\mathbb E H=np,\qquad \operatorname{Var}(H)=np(1-p).
$$

事件 $\{|H/n-p|\ge\varepsilon\}$ 等于 $\{|H-np|\ge n\varepsilon\}$，门槛 $n\varepsilon$ 为正。Chebyshev 不等式给出

$$
\mathbb P(|H/n-p|\ge\varepsilon)
\le \frac{p(1-p)}{n\varepsilon^2}.
$$

由于 $p(1-p)=1/4-(p-1/2)^2\le 1/4$，取 $\varepsilon=1/10$ 时，对所有 $p$ 都适用的上界为 $25/n$。要使这个上界不超过 $1/20$，须 $n\ge 500$；而 $p=1/2$ 时，上式中的 $p(1-p)$ 正好取到 $1/4$，所以 $500$ 是按这个上界能够保证要求的最小次数。这并不判定实际概率所需的最小次数。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5　题解。** 令 $R=Z-t\mathbf 1_{\{Z\ge t\}}$。在正概率的结果上，$R$ 非负，而 Markov 不等式取等号恰好意味着 $\mathbb E R=0$。这是非负项的加权和，因此它为零当且仅当所有正概率的结果上都有 $R=0$。在 $\{Z\ge t\}$ 上，这要求 $Z=t$；在 $\{Z<t\}$ 上，这要求 $Z=0$。反过来，这两个取值也都使 $R=0$，所以等号条件正是 $\mathbb P(Z\in\{0,t\})=1$。

对 Chebyshev 不等式，应用上述结论时的非负变量为 $(X-m)^2$，门槛为 $t^2$。因此等号成立当且仅当

$$
\mathbb P(X\in\{m-t,m,m+t\})=1.
$$

设两端的概率分别为 $q_-,q_+$。均值为 $m$ 要求 $t(q_+-q_-)=0$，故 $q_+=q_-$。方差为 $v$ 又要求 $t^2(q_-+q_+)=v$，所以三个点的概率只能是

$$
\begin{array}{c|ccc}
x&m-t&m&m+t\\ \hline
p_X(x)&v/(2t^2)&1-v/t^2&v/(2t^2)
\end{array}
$$

这些概率非负当且仅当 $0\le v\le t^2$，且总和为一。对这个范围内的任意 $v$，取 $\Omega=\{m-t,m,m+t\}$，赋予表中的点概率，令 $X(\omega)=\omega$。两端权重相同保证均值为 $m$，两端的偏差平方均为 $t^2$，故方差为 $v$。尾事件恰好由两端组成，概率为 $v/t^2$，确实取到等号。$v=0$ 时概率全部在中点，$v=t^2$ 时概率全部在两端，两种退化情形都包含在内。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 将权重拆成两项：
$$
\frac1{k(k+1)(k+2)}
=\frac12\left(\frac1{k(k+1)}-\frac1{(k+1)(k+2)}\right).
$$
从 $k=m+1$ 加到 $M$，括号内只余首项 $1/[(m+1)(m+2)]$ 与末项 $-1/[(M+1)(M+2)]$。令 $M\to\infty$，得到
$$
\sum_{k=m+1}^\infty \frac{c}{k(k+1)(k+2)}
=\frac{c}{2(m+1)(m+2)}.
$$
取 $m=0$，总质量为 $c/4$，故 $c=4$。代回得到 $P(X>m)=2/[(m+1)(m+2)]$。变量非负，直接计算期望：
$$
\mathbb E X
=4\sum_{k=1}^\infty\frac1{(k+1)(k+2)}
=4\sum_{k=1}^\infty\left(\frac1{k+1}-\frac1{k+2}\right)
=2.
$$
末式的第 $M$ 个部分和为 $4(1/2-1/(M+2))$，所以期望有限。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 由独立性及共同的成功概率，$X\sim\mathrm{Bin}(6,p)$。题设等式为
$$
15p^2(1-p)^4=20p^3(1-p)^3.
$$
因 $0<p<1$，可以除以 $p^2(1-p)^3$，得到 $15(1-p)=20p$，所以 $p=3/7$。

事件 $\{X=2\}$ 的概率为正。每一对成功位置对应的无条件概率都等于 $p^2(1-p)^4$，所以给定 $X=2$，这 $\binom62=15$ 对位置等可能。前两次中恰有一次成功，要求从前两个位置选一个、从后四个位置再选一个，共 $2\cdot4=8$ 种。所求条件概率为 $8/15$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 令 $Y$ 为不放回时的成功总数。第一次取到标 $1$ 的概率为 $1/2$，在此条件下，剩余三枚球只有一枚标 $1$，故
$$
P(Y=2)=\frac12\cdot\frac13=\frac16.
$$
同理，先取到标 $0$ 再取到标 $0$ 的概率为 $P(Y=0)=1/6$，因此 $P(Y=1)=2/3$。于是
$$
\mathbb E Y=0\cdot\frac16+1\cdot\frac23+2\cdot\frac16=1,\qquad
\operatorname{Var}(Y)=1^2\cdot\frac16+0^2\cdot\frac23+1^2\cdot\frac16=\frac13.
$$
不放回时，第二次取到标 $1$ 的边缘概率仍为 $(1/2)(1/3)+(1/2)(2/3)=1/2$，但已知第一次取到标 $1$ 后，这一概率变成 $1/3$。失效的是独立性，而不是两次成功概率相同这一条件。

放回并独立均匀抽取时，总数服从 $\mathrm{Bin}(2,1/2)$，在 $0,1,2$ 处的点概率依次为 $1/4,1/2,1/4$。均值仍为 $1$，方差变为 $2(1/2)(1/2)=1/2$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 写 $q=1-p$。当 $1\le k<N$ 时，$K=k$ 要求前 $k-1$ 次失败而第 $k$ 次成功。要有 $K=N$，只需前 $N-1$ 次失败，最后一次的结果不影响实际次数。因此
$$
P(K=k)=q^{k-1}p\quad(1\le k<N),\qquad P(K=N)=q^{N-1}.
$$
对 $0\le m<N$，$K>m$ 当且仅当前 $m$ 次都失败，概率为 $q^m$；对 $m\ge N$，该概率为零。由正整数值变量的尾和公式，
$$
\mathbb E K=\sum_{m=0}^{N-1}q^m
=\begin{cases}
(1-q^N)/p,&0<p\le1,\\
N,&p=0.
\end{cases}
$$
整个过程没有成功，就是 $N$ 次全失败，概率为 $q^N$。这件事包含在 $\{K=N\}$ 中，所以只要 $q^{N-1}>0$，所求条件概率就是 $q^N/q^{N-1}=q$。

若 $p=0$，必做满 $N$ 次且全部失败。若 $p=1$，第一次就成功，$K=1$；此时只有 $N=1$ 才能对“做满 $N$ 次”取条件，条件失败概率为零。若 $N=1$，无论 $p$ 取何值，前零次都失败的条件总是满足，故 $K=1$ 且失败概率为 $q$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 令 $a_m=P(W>m)$，并记 $q=a_1$。因为 $W$ 几乎必然取正整数值，$a_0=1$。若 $a_m>0$，在题设中取 $r=1$，得到 $a_{m+1}/a_m=q$。若 $a_m=0$，由于 $\{W>m+1\}\subseteq\{W>m\}$，也有 $a_{m+1}=0$。所以不论尾概率是否为零，递推式 $a_{m+1}=q a_m$ 都成立，进而 $a_m=q^m$。

另一方面，$a_m=1-\sum_{k=1}^m P(W=k)$ 趋于零，因为这些正整数点的概率总和为 $1$。故 $q<1$。令 $p=1-q=P(W=1)$，则 $0<p\le1$，且对 $k\ge1$，
$$
P(W=k)=a_{k-1}-a_k=q^{k-1}(1-q)=q^{k-1}p.
$$
因此 $W\sim\mathrm{Geom}(p)$。其中 $q=0$ 对应 $p=1$，即 $W=1$ 的概率为 $1$；此时后续尾概率为零，并没有对零概率事件取条件。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 由命题 4.2，表中总质量为 $8a=1$，故 $a=1/8$。按行、列求和，得到
$$
(p_X(0),p_X(1))=(3/8,5/8),\qquad
(p_Y(0),p_Y(1),p_Y(2))=(1/2,1/2,0).
$$
按定义 4.4，把 $Y=1$ 列除以 $1/2$，得到 $X$ 在 $0,1$ 上的条件质量 $(1/2,1/2)$。把 $X=0$ 行除以 $3/8$，得到 $Y$ 在 $0,1,2$ 上的条件质量 $(1/3,2/3,0)$。

由于 $p_{X\mid Y}(0\mid 1)=1/2\ne 3/8=p_X(0)$，由命题 4.7，$X,Y$ 不独立。给定 $Y=2$ 的分母为零，由定义 4.4，不能从这张表得到该条件分布。注意这和 $p_{Y\mid X}(2\mid 0)=0$ 不同：后者的条件事件有正概率。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 由命题 4.2，$X=1$ 行的总质量是 $1/2$，所以 $p_{X,Y}(1,0)=1/2-t$。同理，$Y=1$ 列给出 $p_{X,Y}(0,1)=2/3-t$。总质量为 $1$，于是联合表为
$$
\begin{array}{c|cc}
 &Y=0&Y=1\\ \hline
X=0&t-1/6&2/3-t\\
X=1&1/2-t&t
\end{array}
$$
四项同时非负，恰好要求 $1/6\le t\le 1/2$。在此区间内，表的总和为 $1$，且行、列和符合题设，所以由命题 4.2，每个这样的 $t$ 都能实现。

若独立，由命题 4.7，必须有 $t=(1/2)(2/3)=1/3$。反过来，将 $t=1/3$ 代入，四格依次为 $1/6,1/3,1/6,1/3$，每格都是对应边缘质量的乘积，故独立。最后，$\mathbb P(X=Y)=2t-1/6$，随 $t$ 增大而增大，因此最小值为 $1/6$，最大值为 $5/6$，且都能取到。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 数表非负。固定 $i\ge1$，用几何级数求行和：
$$
\sum_{j=i}^{\infty}2^{-(j+1)}=2^{-i}.
$$
再对 $i$ 求和得到 $1$，故按命题 4.2，这是一张联合概率表，且 $p_X(i)=2^{-i}$。固定 $j\ge1$，该列恰有 $j$ 个相同的非零项，所以 $p_Y(j)=j2^{-(j+1)}$。

每个这样的 $j$ 都有正质量，故由定义 4.4，$X$ 在给定 $Y=j$ 时等可能取 $1,\ldots,j$，各有质量 $1/j$。其均值为 $(j+1)/2$，因为把 $i$ 换成 $j+1-i$ 不改变这个平均数，而两数之和恒为 $j+1$。为核对定义 4.8 的有限期望条件，用命题 4.2 证明中的非负项分组规则，有
$$
\mathbb E|X|=\sum_{i\ge1}i\,2^{-i}
=\sum_{k\ge1}\sum_{i\ge k}2^{-i}
=\sum_{k\ge1}2^{1-k}=2.
$$
因此 $\mathbb E[X\mid Y]=(Y+1)/2$。

令 $D=Y-X$。对 $i\ge1,d\ge0$，有
$$
\mathbb P(X=i,D=d)=p(i,i+d)=2^{-i}2^{-(d+1)}.
$$
对 $i$ 求和得 $p_D(d)=2^{-(d+1)}$。于是上式等于 $p_X(i)p_D(d)$，由命题 4.7，$X$ 与 $D$ 独立。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 在一个给定的组内，记每次出正面的概率为 $q$。由题设的组内独立性，零次、一次、两次正面的概率分别为 $(1-q)^2,2q(1-q),q^2$；恰好一次正面来自两个互斥的次序。按定义 4.8，组内均值为 $2q(1-q)+2q^2=2q$，平方的组内均值为 $2q(1-q)+4q^2$。在定理 4.11 的组内方差定义中展开平方，用条件质量和为 $1$，得到组内方差
$$
2q(1-q)+4q^2-(2q)^2=2q(1-q).
$$
所以 $m(0)=1/2,\ m(1)=3/2$，而 $v(0)=v(1)=3/8$。也就是说，$\mathbb E[X\mid Y]$ 在两组分别取 $1/2,3/2$，$\operatorname{Var}(X\mid Y)$ 恒为 $3/8$。两个组各有概率 $1/2$，由定理 4.10，$\mathbb E X=1$；由定理 4.11，
$$
\operatorname{Var}(X)=\frac38
+\frac12\left(\frac12-1\right)^2
+\frac12\left(\frac32-1\right)^2
=\frac58.
$$

不公布硬币时，对任一次投掷，分组相加得到正面概率 $\frac12\cdot\frac14+\frac12\cdot\frac34=1/2$。但由定义 4.4 乘回各组概率，再对两组相加，两次都为正面的概率是
$$
\frac12\left(\frac14\right)^2+\frac12\left(\frac34\right)^2
=\frac5{16}\ne\frac14.
$$
这不是两个边缘正面概率的乘积，故由命题 4.7，两次结果在不指定硬币时不独立。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 固定 $y\in B_+$，把 $x-a(y)$ 写成 $(x-m(y))+(m(y)-a(y))$，展开平方。由定义 4.8 和定义 4.4，$\sum_x (x-m(y))p_{X\mid Y}(x\mid y)=0$，所以交叉项在该组内的平均为零。剩下两项的组内平均是 $v(y)+(m(y)-a(y))^2$。把每组结果乘以 $p_Y(y)$ 再相加：由定义 4.4，这把组内各格权重恢复为联合质量；由命题 4.2 截去全为零的列不影响总和。于是
$$
\begin{aligned}
\mathbb E[(X-a(Y))^2]
&=\sum_{y\in B_+}p_Y(y)\bigl[v(y)+(m(y)-a(y))^2\bigr]\\
&=\mathbb E[v(Y)]+\mathbb E[(m(Y)-a(Y))^2],
\end{aligned}
$$
其中最后一步用了定理 4.10 证明中的有限取值函数求平均公式。

第二项是非负加权平方和，且每个列出的权重都为正。因此最小误差为 $\mathbb E[v(Y)]$，达到最小值的充要条件是 $a(y)=m(y)$ 对每个 $y\in B_+$ 成立。零概率处的 $a(y)$ 可以任意选取。

若只报常数 $c$，令 $\mu=\mathbb E X$。由定理 4.10，$\mathbb E[m(Y)]=\mu$，故展开平方得到
$$
\mathbb E[(m(Y)-c)^2]=\operatorname{Var}(m(Y))+(\mu-c)^2.
$$
所以最优常数是 $\mu$，最小误差是 $\mathbb E[v(Y)]+\operatorname{Var}(m(Y))=\operatorname{Var}(X)$，最后一步用的是定理 4.11。两种最小误差相同，当且仅当 $\operatorname{Var}(m(Y))=0$，也就是每个正概率组的均值都等于 $\mu$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 样本均值等于 $3/2$，当且仅当两个读数之和为 $3$。在给定的取值集合中，只有 $(0,3)$ 和 $(3,0)$ 符合。用定义 5.2 的乘积式求各向量的概率，再对两个互斥事件求和：
$$
\mathbb P_\theta(\overline X=3/2)=2(1-\theta)\frac{\theta}{2}=\theta(1-\theta).
$$

一次读数的均值为 $1\cdot\theta/2+3\cdot\theta/2=2\theta$。由命题 5.6，$\mathbb E_\theta[\overline X]=2\theta$，所以用它估计 $\theta$ 的偏差是 $\theta$。要使 $U=c\overline X$ 对每个 $\theta$ 都无偏，须有 $2c\theta=\theta$，故 $c=1/2$。

一次读数的二阶矩为 $1^2\cdot\theta/2+3^2\cdot\theta/2=5\theta$。展开方差定义中的平方，得 $\sigma_\theta^2=5\theta-4\theta^2$。由于 $U-\theta=(\overline X-2\theta)/2$，再用命题 5.6 中 $n=2$ 时的方差公式，
$$
\operatorname{MSE}_\theta(U)=\frac14\operatorname{Var}_\theta(\overline X)
=\frac{5\theta-4\theta^2}{8}.
$$
观测值为 $(0,3)$ 时，$\overline X=3/2$，所以 $U$ 报 $3/4$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 由同一有限概率空间上的期望线性性，
$$
\mathbb E_\theta[T_w]=\sum_i w_i\mu_\theta=\mu_\theta.
$$
这对每个 $\theta$ 都成立，故 $T_w$ 无偏。注意 $T_w-\mu_\theta=\sum_i w_i(X_i-\mu_\theta)$。平方后，命题 5.6 的证明已表明：在独立同分布条件下，不同坐标的中心化乘积的期望为零，每个中心化平方的期望为 $\sigma_\theta^2$。因而
$$
\operatorname{MSE}_\theta(T_w)=\mathbb E_\theta[(T_w-\mu_\theta)^2]
=\sigma_\theta^2\sum_{i=1}^n w_i^2.
$$
由 $\sum_i w_i=1$，
$$
\sum_{i=1}^n w_i^2=\frac1n+\sum_{i=1}^n\left(w_i-\frac1n\right)^2.
$$
若 $\sigma_\theta^2>0$，右边的平方和必须取到 $0$ 才能最小化均方误差。因此唯一的最优权重是每个 $w_i=1/n$，最小值为 $\sigma_\theta^2/n$。若 $\sigma_\theta^2=0$，所有满足和为 $1$ 的权重都给出均方误差 $0$。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 四项之和为 $1$。四项非负当且仅当 $r\ge0$、$r\ge 2p-1$ 且 $r\le p$，所以允许范围是
$$
\max\{0,2p-1\}\le r\le p.
$$
按有限联合分布的边缘求和规则，$\mathbb P(X_1=1)=\mathbb P(X_2=1)=p$。若两者独立，$(1,1)$ 格必须等于 $p^2$，故 $r=p^2$。反过来，代入 $r=p^2$，四格分别是 $(1-p)^2,p(1-p),p(1-p),p^2$，都等于相应的边缘概率之积，满足独立的定义。

$\overline X$ 取 $0,1/2,1$ 的概率分别是 $1-2p+r,2(p-r),r$。按有限期望公式，其均值为 $(p-r)+r=p$，所以在每个允许的 $(p,r)$ 下偏差都为零。二阶矩为 $\frac12(p-r)+r=(p+r)/2$。由命题 5.9，或直接展开定义 5.8 中的平方，
$$
\operatorname{MSE}_{(p,r)}(\overline X)=\frac{p+r}{2}-p^2.
$$
当 $p=1/2$ 时，$r\in[0,1/2]$，上式等于 $r/2$。两个端点分别给出 $0$ 和 $1/4$。相比之下，独立时 $r=1/4$，均方误差是 $1/8$。可见边缘分布相同，并不能决定样本均值的波动大小。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 将例题 5.10 中的两个均方误差相减，以平滑估计减去直接报比例，得
$$
\begin{aligned}
\operatorname{MSE}_p(\widetilde p)-\operatorname{MSE}_p(\widehat p)
&=\frac{n(1-2p)^2-(4n+4)p(1-p)}{n(n+2)^2}\\
&=\frac{(2n+1)(1-2p)^2-(n+1)}{n(n+2)^2}.
\end{aligned}
$$
第二步用了 $4p(1-p)=1-(1-2p)^2$。分母为正，故平滑估计严格较好当且仅当 $(1-2p)^2<(n+1)/(2n+1)$。令 $d=\sqrt{(n+1)/(2n+1)}$。由于 $n\ge1$，有 $0<d<1$，所以平滑估计严格较好的范围是
$$
\frac{1-d}{2}<p<\frac{1+d}{2}.
$$
在这一区间的两个端点，两个均方误差相等；在 $[0,1]$ 内其余的 $p$ 处，直接报比例的均方误差严格较小。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 例题 5.10 中，$n=4$ 时 $\widehat p$ 的均值为 $p$，方差为 $p(1-p)/4$。所以 $T_a$ 的偏差为 $(1-a)(1/2-p)$；由 $T_a-\mathbb E_p[T_a]=a(\widehat p-p)$，它的方差为 $a^2p(1-p)/4$。由命题 5.9，
$$
\operatorname{MSE}_p(T_a)=\frac{a^2}{4}p(1-p)+(1-a)^2(p-1/2)^2.
$$
用 $(p-1/2)^2=1/4-p(1-p)$ 改写，右边是关于 $p(1-p)$ 的一次式。$p(1-p)$ 的最小值 $0$ 在 $p=0,1$ 处取得，最大值 $1/4$ 在 $p=1/2$ 处取得。一次式在这两端必有一端达到最大值，故
$$
\max_{0\le p\le1}\operatorname{MSE}_p(T_a)
=\max\left\{\frac{(1-a)^2}{4},\,\frac{a^2}{16}\right\}.
$$
在 $a=2/3$ 时，两项都等于 $1/36$。若 $0\le a<2/3$，第一项严格大于 $1/36$；若 $2/3<a\le1$，第二项严格大于 $1/36$。因此唯一的最优选择是 $a=2/3$，最坏均方误差为 $1/36$。这个选择恰好给出例题 5.10 中 $n=4$ 时的平滑估计。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 由定义 6.2，$f$ 非负，且总积分为
$$
c\int_0^1 x\,dx+c\int_1^2(2-x)\,dx=\frac c2+\frac c2=c.
$$
故唯一可用的常数为 $c=1$。由命题 6.5，当 $0<t<1$ 时，从左累积得到 $F_X(t)=\int_0^t x\,dx=t^2/2$；当 $1\le t<2$ 时，从总概率扣去右边的面积较方便：
$F_X(t)=1-\int_t^2(2-x)\,dx=1-(2-t)^2/2$。完整写出即
$$
F_X(t)=
\begin{cases}
0,&t\le0,\\
t^2/2,&0<t<1,\\
1-(2-t)^2/2,&1\le t<2,\\
1,&t\ge2.
\end{cases}
$$
所以 $\mathbb P(1/2<X\le3/2)=F_X(3/2)-F_X(1/2)=7/8-1/8=3/4$。

原来的密度在 $1$ 连续，故由命题 6.5，$F_X'(1)=f(1)=1$。修改单点的密度值不改变任何积分，因此 $F_X$ 不变，导数仍为 $1$。改后的密度在 $1$ 不连续，不能把该处的新密度值 $7$ 当成导数。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** 由命题 6.5，单点概率等于该点分布函数的跳跃量。因此
$$
\mathbb P(X=0)=F_X(0)-F_X(0-)=\frac14,\qquad
\mathbb P(X=1)=F_X(1)-F_X(1-)=1-\frac34=\frac14.
$$
而 $\{X<1\}$ 是 $\{X\le0\}$ 和 $\{0<X<1\}$ 的不交并，所以
$$
\mathbb P(0<X<1)=F_X(1-)-F_X(0)=\frac34-\frac14=\frac12.
$$
在 $(0,1)$ 上，导数是 $1/2$；在 $(-\infty,0)$ 和 $(1,\infty)$ 上，导数是 $0$。无论给 $0,1$ 处指定什么有限非负值，这个函数的积分仍只有 $1/2$，不满足定义 6.2。事实上，$X$ 在两个端点都有正概率，由命题 6.3 可知它根本没有密度。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 非负性要求 $c\ge0$。由定义 6.1，
$$
\int_0^1 cx^{-1/2}\,dx
=\lim_{\varepsilon\downarrow0}2c(1-\sqrt{\varepsilon})=2c,
$$
故 $c=1/2$。由命题 6.5，对 $0<t<1$，从 $\varepsilon$ 积到 $t$ 再令 $\varepsilon\downarrow0$，得到 $F_X(t)=\sqrt t$。完整的分布函数是
$$
F_X(t)=
\begin{cases}
0,&t\le0,\\
\sqrt t,&0<t<1,\\
1,&t\ge1.
\end{cases}
$$
命题 6.8 给出
$$
\mathbb EX=\frac12\int_0^1 x^{1/2}\,dx=\frac13,\qquad
\mathbb E[X^2]=\frac12\int_0^1 x^{3/2}\,dx=\frac15,
$$
所以 $\operatorname{Var}(X)=1/5-1/9=4/45$。当 $t\downarrow0$ 时，$\sqrt t\to0$，与左侧的值和 $F_X(0)$ 一致，故 $F_X$ 在 $0$ 连续。但对 $0<h<1$，右差商为 $\sqrt h/h=1/\sqrt h$，趋于 $+\infty$，所以没有有限的右导数。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 由例题 6.10，$\mathbb P(X>s)=e^{-\lambda s}>0$。前文条件概率的比值公式要求条件事件 $B$ 满足 $\mathbb P(B)>0$，此时 $\mathbb P(A\mid B)=\mathbb P(A\cap B)/\mathbb P(B)$。这里 $t\ge0$，所以 $\{X>s+t\}\subseteq\{X>s\}$，从而
$$
\mathbb P(X>s+t\mid X>s)
=\frac{e^{-\lambda(s+t)}}{e^{-\lambda s}}
=e^{-\lambda t}.
$$
结果只和还需等待的时长 $t$ 有关，与已等的时长 $s$ 无关。

取 $s=2$、$t=4$，得到 $e^{-4\lambda}=1/4$，故 $\lambda=(\ln 4)/4$。由例题 6.10，$\mathbb EX=1/\lambda=4/\ln 4$。若改用条件 $X=s$，命题 6.3 给出 $\mathbb P(X=s)=0$，所以比值公式在这个条件下不能使用。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 因 $p>1$，$f_p$ 非负。对 $q=0,1,2$ 以及 $T>1$，普通定积分给出
$$
\int_1^T x^q f_p(x)\,dx
=\begin{cases}
(p-1)\dfrac{T^{q+1-p}-1}{q+1-p},&p\ne q+1,\\[6pt]
(p-1)\ln T,&p=q+1.
\end{cases}
$$
按定义 6.1 令 $T\to\infty$。若 $p>q+1$，极限为 $(p-1)/(p-q-1)$；若 $p<q+1$，正幂项趋于无穷；若 $p=q+1$，对数项趋于无穷。取 $q=0$，因 $p>1$，积分等于 $1$，故 $f_p$ 是密度。

由命题 6.8，取 $q=1$ 得均值在 $p>2$ 时有限，且 $\mu=(p-1)/(p-2)$。当 $1<p\le2$ 时，均值为 $+\infty$，其中 $p=2$ 是对数发散；按定义 6.7，此时没有以有限均值为中心的方差。

当 $2<p\le3$ 时，均值有限，但取 $q=2$ 得二阶矩为 $+\infty$，其中 $p=3$ 是对数发散。若此时方差有限，用 $x^2\le2(x-\mu)^2+2\mu^2$ 乘以 $f_p(x)$ 后积分，就会得到有限的二阶矩，矛盾。因此这一区间内的方差为 $+\infty$。

当 $p>3$ 时，二阶矩为 $(p-1)/(p-3)$。用命题 6.8 的方差公式可得
$$
\operatorname{Var}(X)
=\frac{p-1}{p-3}-\left(\frac{p-1}{p-2}\right)^2
=\frac{p-1}{(p-3)(p-2)^2}.
$$
所以方差有限恰好要求 $p>3$。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 因为 $X,Y$ 可积，积分线性给出
$$
\mathbb E T_a=a\theta+(1-a)\theta=\theta.
$$
写成 $T_a-\theta=a(X-\theta)+(1-a)(Y-\theta)$。由定义 7.1，平移后的两个变量仍独立；它们有有限二阶矩且均值为零。由引理 7.3，$\mathbb E[(X-\theta)(Y-\theta)]=0$。展开平方并取期望，得到
$$
\mathbb E[(T_a-\theta)^2]
=a^2+4(1-a)^2
=5\left(a-\frac45\right)^2+\frac45.
$$
因此唯一的最优权重是 $a=4/5$，最小均方误差为 $4/5$。方差较小的 $X$ 获得较大的权重。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 由命题 7.5 的 Chebyshev 不等式和概率不超过 $1$，所求最大值不超过 $\min\{1,v/a^2\}$。

若 $0\le v\le a^2$，取 $q=v/a^2$，令 $Z$ 在 $a$ 和 $-a$ 处各有概率 $q/2$，在零处有概率 $1-q$。对称性给出 $\mathbb E Z=0$，二阶矩为 $a^2q=v$，所以方差为 $v$。由于事件包括边界 $|Z|=a$，其概率恰好是 $q$。这一构造也包括 $v=0$ 和 $v=a^2$。

若 $v>a^2$，令 $Z$ 以相等概率取 $\sqrt v$ 和 $-\sqrt v$。均值为零，方差为 $v$，且每个取值的绝对值都大于 $a$，所求概率为 $1$。因此两种情形都能取到上界，最大值就是 $\min\{1,v/a^2\}$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 试验独立、成功概率相同，符合例题 7.8 的条件。取 $\varepsilon=0.03$，不依赖 $p$ 的上界为
$$
\frac{1}{4n(0.03)^2}=\frac{2500}{9n}.
$$
要求它不超过 $0.05=1/20$，等价于 $n\ge 50000/9$。因此该上界给出的最小整数门槛是 $n_0=5556$。对每个 $n\ge5556$ 和每个 $p\in[0,1]$，所要求的概率保证都成立。这不意味着实际误差概率一定需要这么多次试验才达到要求。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 对固定的 $k$，三元组 $(X_{3k-2},X_{3k-1},X_{3k})$ 的四个可能值是
$$
(0,0,0),\quad (0,1,1),\quad (1,0,1),\quad (1,1,0),
$$
各有概率 $1/4$。所以每一项都是成功概率为 $1/2$ 的伯努利变量。在同一组内，任选两个位置，四种二元取值各出现一次，联合概率等于边缘概率的乘积。由于每项只取 $0,1$，对单点取值的等式相加就得到定义 7.1 所需的 Borel 事件等式。

在不同组内，任取两个输入状态 $(U_k,V_k)=(u,v)$ 和 $(U_\ell,V_\ell)=(s,t)$，其中 $k\ne\ell$。原变量相互独立，故这两个状态同时出现的概率是 $1/16=(1/4)(1/4)$。对使各自所选的 $X$ 落入指定 Borel 集的输入状态求和，联合概率仍分解为两个边缘概率的乘积。因此不同组中任意两项也独立。另一方面，第一组同时为零的概率是 $1/4$，不是三个边缘概率的乘积 $1/8$，故整列不独立。

每项的均值为 $1/2$、方差为 $1/4$。两两独立已足够使用命题 7.4，得到 $\mathbb E\bar X_n=1/2$、$\operatorname{Var}(\bar X_n)=1/(4n)$。由命题 7.5，对每个 $\varepsilon>0$，
$$
\mathbb P(|\bar X_n-1/2|\ge\varepsilon)
\le\frac{1}{4n\varepsilon^2}\longrightarrow0.
$$
按定义 7.6，样本均值依概率收敛于 $1/2$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 因为 $Y_n^2=Y_n$，均匀分布的区间概率给出
$$
\mathbb E(Y_n^2)
=\mathbb P\bigl(j2^{-k}\le U<(j+1)2^{-k}\bigr)
=2^{-k}.
$$
当 $n$ 趋于无穷时，由 $2^k\le n<2^{k+1}$ 可知 $k$ 也趋于无穷。因此 $Y_n$ 按定义 7.10 均方收敛于零，再由命题 7.11 得到依概率收敛。

但是，对每个 $u\in[0,1)$，在每一级 $k$ 的 $2^k$ 个半开区间中，恰好有一个含 $u$。因此在对应的每一组下标中，恰好有一项取到 $1$；当 $k\ge1$ 时，还有项取到 $0$。在概率为 $1$ 的事件 $\{U\in[0,1)\}$ 上，$Y_n$ 取到 $1$ 和 $0$ 都有无穷多次，逐点极限不存在。所以 $Y_n$ 不几乎处处收敛于零。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解**

记 $B$ 为直接输出 $0$ 的事件。把 $\{X\le t\}$ 分成在 $B$ 内和在 $B$ 外的两部分。由于 $\mathbb P(B)=1/3$、$\mathbb P(B^{\mathrm c})=2/3$ 都为正，由条件概率的定义，
$$
F_X(t)=\frac13\,\mathbb P(X\le t\mid B)
       +\frac23\,\mathbb P(X\le t\mid B^{\mathrm c}).
$$
第一项中的条件概率在 $t<0$ 时为 $0$，在 $t\ge0$ 时为 $1$。第二项中的条件概率由均匀密度 $1/2$ 积分得到：在 $t<-1$ 时为 $0$，在 $-1\le t<1$ 时为 $(t+1)/2$，在 $t\ge1$ 时为 $1$。因此
$$
F_X(t)=
\begin{cases}
0,&t<-1,\\
(t+1)/3,&-1\le t<0,\\
(t+2)/3,&0\le t<1,\\
1,&t\ge1.
\end{cases}
$$
在 $-1$ 和 $1$ 处，相邻两段的极限与函数值相等。在 $0$ 处，$F_X(0-)=1/3$，而 $F_X(0)=2/3$，所以唯一的不连续点是 $0$，跳跃大小为 $1/3$。

把 $\{X\le-1/2\}$ 分别从 $\{X\le0\}$ 和 $\{X<0\}$ 中去掉，用命题 8.2 的差集公式及命题 8.4 的左极限公式，得到
$$
\begin{aligned}
\mathbb P(-1/2<X\le0)&=F_X(0)-F_X(-1/2)=\frac23-\frac16=\frac12,\\
\mathbb P(-1/2<X<0)&=F_X(0-)-F_X(-1/2)=\frac13-\frac16=\frac16.
\end{aligned}
$$

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解**

由命题 8.4，$F_X$ 的连续点恰好是 $-1,0,1$ 以外的实数。固定其中一个连续点 $t$，令
$$
\delta=\min\{|t+1|,|t|,|t-1|\}>0.
$$
只要 $1/n<\delta$，三个可能值中的任何一个加上 $(-1)^n/n$ 后，都仍在 $t$ 的原来那一侧。于是事件 $\{Y_n\le t\}$ 与 $\{X\le t\}$ 相同，故对这个 $t$，最终有 $F_{Y_n}(t)=F_X(t)$。按定义 8.5，$Y_n\xrightarrow{\mathrm d}X$。

在门槛 $0$ 处，当 $n\ge2$ 时，从 $-1$ 移动得到的值仍小于 $0$，从 $1$ 移动得到的值仍大于 $0$。从 $0$ 移动得到的值则在 $n$ 为奇数时小于 $0$，在 $n$ 为偶数时大于 $0$。所以 $F_{Y_n}(0)$ 在这些奇数项上是 $2/3$，在偶数项上是 $1/3$，不收敛。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解**

任取 $\varepsilon>0$。常量 $C$ 的分布函数只在 $c$ 处不连续，且在 $c-\varepsilon$ 处为 $0$，在 $c+\varepsilon$ 处为 $1$。由定义 8.5，
$$
F_{X_n}(c-\varepsilon)\longrightarrow 0,\qquad
F_{X_n}(c+\varepsilon)\longrightarrow 1.
$$
误差超过 $\varepsilon$ 的事件是不交的两部分：$\{X_n<c-\varepsilon\}$ 和 $\{X_n>c+\varepsilon\}$。第一部分包含于 $\{X_n\le c-\varepsilon\}$，第二部分是 $\{X_n\le c+\varepsilon\}$ 的补集。于是由可加性和单调性，
$$
0\le \mathbb P(|X_n-C|>\varepsilon)
\le F_{X_n}(c-\varepsilon)+1-F_{X_n}(c+\varepsilon)
\longrightarrow0.
$$
这里比较的是 $c$ 两侧的连续点，不需要知道 $F_{X_n}(c)$ 的极限。因为 $\varepsilon>0$ 任意，由定义 8.8 得 $X_n\xrightarrow{\mathbb P}C$。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解**

对 $k=1,\ldots,n$，$R_n=k/n$ 当且仅当 $(k-1)/n<U\le k/n$；而 $S_n=k/n$ 当且仅当
$$
1-k/n\le U<1-(k-1)/n.
$$
两段的长度都是 $1/n$，所以按 $U$ 的均匀密度计算，这两个事件的概率都为 $1/n$。由于 $0<U<1$，$R_n,S_n$ 不取网格以外的值。它们在每个门槛下计入的网格点及其概率都相同，故同分布。由例 8.7 对这组网格概率的计算，$S_n\xrightarrow{\mathrm d}U$。

由向上取整的定义，$0\le R_n-U<1/n$。对任意 $\varepsilon>0$，只要 $1/n\le\varepsilon$，事件 $\{|R_n-U|>\varepsilon\}$ 就为空。因此 $R_n\xrightarrow{\mathbb P}U$。

另一方面，$S_n\ge1-U$。只要 $U<1/4$，就有 $S_n-U\ge1-2U>1/2$。所以对每个 $n$，
$$
\mathbb P(|S_n-U|>1/2)\ge \mathbb P(U<1/4)=1/4.
$$
这不满足定义 8.8，故 $S_n$ 不依概率收敛到 $U$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解**

记 $F_n=F_{X_n}$、$F=F_X$。任取 $\eta>0$，选整数 $m\ge3$ 使 $2/m<\eta$。由命题 8.4 的无穷端点极限，可以选取实数 $a<b$，使 $F(a)<1/m$、$F(b)>(m-1)/m$。微积分中的介值定理说，闭区间上的连续函数取到介于两个端点函数值之间的每个值。把它用于 $F$ 在 $[a,b]$ 上的限制，可选出 $t_j$ 满足
$$
F(t_j)=j/m,\qquad j=1,\ldots,m-1.
$$
这些门槛严格递增：它们的函数值严格递增，而 $F$ 非降。由定义 8.5，在每个 $t_j$ 都有 $F_n(t_j)\to F(t_j)$。门槛只有有限多个，故存在同一个 $N$，使得当 $n\ge N$ 时，每个 $j$ 都满足 $|F_n(t_j)-F(t_j)|<1/m$。

固定 $n\ge N$。若 $t_j\le t\le t_{j+1}$，由命题 8.4，$F_n(t)$ 介于 $F_n(t_j)$ 和 $F_n(t_{j+1})$ 之间；$F(t)$ 也介于 $j/m$ 和 $(j+1)/m$ 之间。因此
$$
F(t)-2/m\le F_n(t_j)\le F_n(t)\le F_n(t_{j+1})\le F(t)+2/m.
$$
若 $t<t_1$，由非降性，$F(t)$ 和 $F_n(t)$ 都在 $[0,2/m]$ 内。若 $t>t_{m-1}$，两者都在 $[1-2/m,1]$ 内。于是对所有实数 $t$，$|F_n(t)-F(t)|\le2/m$，从而
$$
\sup_{t\in\mathbb R}|F_n(t)-F(t)|\le 2/m<\eta.
$$
因为 $\eta>0$ 任意，所求极限为 $0$。连续性条件不能删去：例 8.6 中，在门槛 $0$ 处两个分布函数值始终相差 $1$。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 设 $p_j=\mathbb P(X=j)$，只有有限多个 $p_j$ 非零。由定义 9.1，$\varphi_X(t)=\sum_j p_j e^{itj}$，所以可以逐项积分：
$$
\frac1{2\pi}\int_{-\pi}^{\pi}e^{-itk}\varphi_X(t)\,dt
=\sum_j p_j\frac1{2\pi}\int_{-\pi}^{\pi}e^{it(j-k)}\,dt.
$$
当 $j=k$ 时，归一化后的积分为 $1$。当整数 $m=j-k\ne 0$ 时，归一化后的积分为 $\sin(\pi m)/(\pi m)=0$。因此只剩下 $p_k$；若 $k$ 不在可能取值中，结果就是 $0$。

每枚骰子的特征函数为 $\frac16\sum_{a=1}^6 e^{ita}$。由于两枚骰子的点数独立，命题 9.5 给出总点数的特征函数
$$
\frac1{36}\sum_{a=1}^6\sum_{b=1}^6 e^{it(a+b)}.
$$
把它乘以 $e^{-7it}$ 并按上式积分，只留下满足 $a+b=7$ 的项。每个 $a\in\{1,\ldots,6\}$ 都恰有一个合适的 $b=7-a$，故所求概率为 $6/36=1/6$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 设 $t\ne 0$ 且 $|\varphi_X(t)|=1$，记 $c=\varphi_X(t)$。由定义 9.1 和 $|e^{itX}|=|c|=1$，
$$
\mathbb E[|e^{itX}-c|^2]
=2-2\operatorname{Re}\bigl(\overline c\,\varphi_X(t)\bigr)=0.
$$
非负随机变量若有正概率不为零，则有正概率超过某个正阈值，期望也就为正。因此 $e^{itX}=c$ 几乎处处。选取 $a\in\mathbb R$ 使 $e^{ita}=c$，可能的 $X$ 便满足 $t(X-a)\in 2\pi\mathbb Z$，即 $X\in a+(2\pi/|t|)\mathbb Z$ 几乎处处。

反过来，若 $X$ 几乎处处落在这样的集合中，则 $e^{itX}$ 几乎处处等于同一个单位复数 $e^{ita}$，所以其期望也有模 $1$。当 $t=0$ 时，不论 $X$ 如何分布，都有 $\varphi_X(0)=1$。

若 $0<p<1$，伯努利变量的两个取值 $0,1$ 都有正概率。达到上界要求这两点的指数相同，即 $e^{it}=1$，所以全部这样的 $t$ 是 $2\pi\mathbb Z$。若 $p=0$ 或 $p=1$，变量为常数，每个实数 $t$ 都达到上界。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 表中每行、每列之和都是 $6/18=1/3$，所以 $X$ 和 $Y$ 都在 $\{0,1,2\}$ 上均匀分布。但 $\mathbb P(X=0,Y=1)=3/18=1/6$，不等于 $\mathbb P(X=0)\mathbb P(Y=1)=1/9$，故两者不独立。

按 $x+y=0,1,2,3,4$ 分别将对应的格子相加，可得
$$
\bigl(\mathbb P(X+Y=k)\bigr)_{k=0}^4
=\frac1{18}(2,4,6,4,2)=\frac19(1,2,3,2,1).
$$
因此由定义 9.1，
$$
\begin{aligned}
\varphi_{X+Y}(t)
&=\frac{1+2e^{it}+3e^{2it}+2e^{3it}+e^{4it}}{9}\\
&=\left(\frac{1+e^{it}+e^{2it}}{3}\right)^2
=\varphi_X(t)\varphi_Y(t).
\end{aligned}
$$
等式对每个实数 $t$ 都成立。知道和的特征函数恰好等于边缘特征函数的乘积，还不足以推出独立。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 由于取负号是 Borel 可测变换，$X$ 与 $-X'$ 仍独立：检验 $-X'$ 是否落在 Borel 集中，等价于检验 $X'$ 是否落在该集在取负号下的原像中。由命题 9.5，
$$
\varphi_{X-X'}(t)=\varphi_X(t)\varphi_{X'}(-t)
=\varphi_X(t)\overline{\varphi_X(t)}
=|\varphi_X(t)|^2.
$$
第二个等号用到同分布，以及定义 9.1 中取 $-t$ 会保留余弦部分、改变正弦部分的符号。

$X-X'$ 的均值为零。因为 $X,-X'$ 独立且各有有限二阶矩，命题 7.4 给出
$$
\mathbb E[(X-X')^2]=\operatorname{Var}(X-X')
=\operatorname{Var}(X)+\operatorname{Var}(-X')
=2\operatorname{Var}(X).
$$
于是命题 9.8 给出 $|\varphi_X(t)|^2=1-t^2\operatorname{Var}(X)+o(t^2)$，移项并除以 $t^2$ 即得所求极限。极限为零当且仅当 $\mathbb E[(X-\mathbb E[X])^2]=0$，也就是 $X=\mathbb E[X]$ 几乎处处。此时分布集中在一个点上。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 若 $\lambda=0$，则 $T_n=0$ 几乎处处，特征函数恒为 $1$，正是集中在 $0$ 的分布的特征函数。以下设 $\lambda>0$。由例 9.6 和命题 9.5，对固定 $t\in\mathbb R$，
$$
\varphi_{T_n}(t)=\left(1+\frac zn\right)^n,\qquad z=\lambda(e^{it}-1).
$$
令 $a_n=1+z/n$，$b_n=e^{z/n}$。$a_n$ 是单个伯努利变量在 $t$ 处的特征函数，故由命题 9.3 有 $|a_n|\le 1$。又因 $\operatorname{Re}z=\lambda(\cos t-1)\le 0$，有 $|b_n|\le 1$。将命题 9.8 证明中的分部积分用于实参数函数 $s\mapsto e^{sz/n}$，得到
$$
b_n-a_n=\frac{z^2}{n^2}\int_0^1(1-s)e^{sz/n}\,ds,
\qquad
|b_n-a_n|\le \frac{|z|^2}{2n^2}.
$$
由命题 9.11 证明中的幂差估计，$|a_n^n-b_n^n|\le n|a_n-b_n|\to 0$。而 $b_n^n=e^z$，所以逐点极限为 $\exp(\lambda(e^{it}-1))$。

由指数函数的幂级数，$q_k\ge 0$ 且 $\sum_{k=0}^\infty q_k=e^{-\lambda}e^\lambda=1$。在整数 $k$ 处赋概率 $q_k$，所得分布的特征函数由绝对收敛的级数给出：
$$
\sum_{k=0}^{\infty}e^{itk}q_k
=e^{-\lambda}\sum_{k=0}^{\infty}\frac{(\lambda e^{it})^k}{k!}
=\exp\!\bigl(\lambda(e^{it}-1)\bigr).
$$
它恰好等于前面得到的逐点极限。这里只比较特征函数，不使用它们的连续性定理来推出依分布收敛。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 题解。** 令 $B_j$ 表示第 $j$ 次试验的正面指示变量，令 $X_j=2B_j-1$。各 $X_j$ 相互独立，并以相同的概率取 $-1$ 和 $1$，所以对实数 $s$，
$$
\varphi_{X_j}(s)=\frac{e^{-is}+e^{is}}2=\cos s.
$$
由于 $Z_n=n^{-1/2}\sum_{j=1}^n X_j$，用独立变量和的特征函数乘积公式得到
$$
\varphi_{Z_n}(t)=\left(\cos\frac{t}{\sqrt n}\right)^n.
$$
把引理 10.3 的二次展开分别用于 $s$ 和 $-s$，取平均后，一次项相消，得到
$$
\left|\cos s-1+\frac{s^2}{2}\right|\le\frac{|s|^3}{6}.
$$
取 $s=t/\sqrt n$，可知对每个固定的 $t$，
$$
\left|n\left(\cos\frac{t}{\sqrt n}-1\right)+\frac{t^2}{2}\right|
\le\frac{|t|^3}{6\sqrt n}\longrightarrow0.
$$
引理 10.5 给出 $\varphi_{Z_n}(t)\to e^{-t^2/2}$。这个极限在零处连续，且由命题 10.4 可知它是标准正态的特征函数。应用定理 10.2 的第二个方向即得结论。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 题解。** 由二项分布的概率公式，
$$
\Pr(S_n\ge k_n)=
\sum_{k=k_n}^n\binom nk\left(\frac14\right)^k
\left(\frac34\right)^{n-k}.
$$
记 $\sigma_n=\sqrt{3n}/4$，$Z_n=(S_n-n/4)/\sigma_n$。由于 $S_n$ 取整数，事件 $S_n\ge k_n$ 的补集是 $S_n\le k_n-1$，所以所求概率等于 $1-F_{Z_n}(b_n)$，其中
$$
b_n=\frac{k_n-1-n/4}{\sigma_n}.
$$
由上取整的定义，$1-1/\sigma_n\le b_n<1$，所以 $b_n\to1$。定理 10.6 直接给出的是固定阈值处的收敛。为处理移动阈值，取任意 $\varepsilon>0$。当 $n$ 足够大时，利用分布函数的单调性得到
$$
F_{Z_n}(1-\varepsilon)\le F_{Z_n}(b_n)\le F_{Z_n}(1+\varepsilon).
$$
左右两边由定理 10.6 分别趋于 $\Phi(1-\varepsilon)$ 和 $\Phi(1+\varepsilon)$。再令 $\varepsilon\downarrow0$，由 $\Phi$ 的连续性得 $F_{Z_n}(b_n)\to\Phi(1)$。故所求极限为 $1-\Phi(1)$。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 题解。** $U_n$ 的密度在 $[-n,n]$ 上等于 $1/(2n)$，在区间外等于零。对 $t\ne0$，
$$
\varphi_{U_n}(t)=\frac1{2n}\int_{-n}^{n}e^{itx}\,dx
=\frac{\sin(nt)}{nt}.
$$
在 $t=0$ 处，$\varphi_{U_n}(0)=1$。当 $t\ne0$ 固定时，$|\sin(nt)/(nt)|\le1/(n|t|)\to0$。所以逐点极限在零处等于 $1$，在其他各点等于 $0$，不在零处连续。

由第九章命题 9.3，任意实值随机变量的特征函数连续，不需要矩条件。若 $U_n\xrightarrow{d}Y$，定理 10.2 的第一个方向要求逐点极限等于 $\varphi_Y$，这与已经算出的不连续极限矛盾。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 题解。** 记 $q_n=1-p_n$，$\sigma_n=\sqrt{np_nq_n}$，并将题中的标准化变量记为 $Z_n$。对每个 $n$，可用 $n$ 个相互独立、成功概率为 $p_n$ 的 Bernoulli 变量之和来计算 $S_n$ 的分布。取这一组中的一个变量 $B_n$。它满足
$$
\mathbb E(B_n-p_n)=0,\qquad
\mathbb E[(B_n-p_n)^2]=p_nq_n,\qquad
\mathbb E|B_n-p_n|^3\le p_nq_n,
$$
最后一个不等式来自 $|B_n-p_n|\le1$。

固定 $t\in\mathbb R$，设 $s_n=t/\sigma_n$。由组内独立性，$\varphi_{Z_n}(t)=a_n(t)^n$，其中 $a_n(t)=\mathbb E[e^{is_n(B_n-p_n)}]$。按引理 10.3 展开，
$$
a_n(t)=1-\frac{s_n^2p_nq_n}{2}+r_n(t)
=1-\frac{t^2}{2n}+r_n(t),\qquad
n|r_n(t)|\le\frac{|t|^3}{6\sigma_n}.
$$
题设保证 $\sigma_n\to\infty$，所以 $n(a_n(t)-1)\to-t^2/2$。由引理 10.5，$\varphi_{Z_n}(t)\to e^{-t^2/2}$。极限在零处连续，由命题 10.4 和定理 10.2，得到标准正态极限。

当 $p_n=n^{-1/2}$ 时，虽然 $p_n\to0$，但 $np_n(1-p_n)=\sqrt n-1\to\infty$，所以结论仍然成立。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 题解。** 计数的均值为 $\mathbb E S_n=1/n$。由于 $S_n$ 非负且在 $\{S_n\ge1\}$ 上至少为 $1$，有 $\Pr(S_n\ge1)\le1/n$。在 $\{S_n=0\}$ 上，
$$
Z_n=-\frac{1}{\sqrt{n(1-n^{-2})}},
$$
这个值趋于零。故对任意 $\varepsilon>0$，当 $n$ 足够大时，
$$
\Pr(|Z_n|>\varepsilon)\le\Pr(S_n\ge1)\le\frac1n.
$$
这就证明了 $Z_n$ 依概率收敛到零。

由第八章命题 8.9，依概率收敛在同一概率空间上蕴含依分布收敛，所以 $Z_n$ 也依分布收敛到常数零。

依分布收敛不要求方差收敛。本题中，$\mathbb E Z_n=0$ 且 $\mathbb E Z_n^2=1$，但在概率趋于一的事件 $\{S_n=0\}$ 上，二阶矩的贡献只有
$$
\mathbb E\!\left[Z_n^2\mathbf 1_{\{S_n=0\}}\right]
=\frac{\Pr(S_n=0)}{n(1-n^{-2})}\longrightarrow0.
$$
几乎全部二阶矩来自越来越少见的事件 $\{S_n\ge1\}$。这些事件的概率趋于零，却仍能维持标准化变量的方差为一。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 题解。** 记 $(a)_j$ 为从 $a$ 件不同物品选出 $j$ 件并排序的方法数；$(a)_0=1$，$j>a$ 时取 $0$。对于含 $s$ 个 $1$ 的一个指定记录，要依次填满其中的 $s$ 个合格位置和 $n-s$ 个不合格位置，方法数为 $(K)_s(N-K)_{n-s}$。所有不同物品组成的有序样本共有 $(N)_n$ 个。因此该记录的质量恰为
$$
\frac{(K)_s(N-K)_{n-s}}{(N)_n}.
$$
它只依赖 $s$，所以定理 11.2 给出充分性。组概率为正恰在
$$
\max\{0,n-(N-K)\}\le s\le\min\{n,K\}
$$
时成立：组内有记录，且两个位置数都不超过可用物品数。其余计数不能在该 $K$ 下作条件化。

若对全部 $K$ 都有 $\mathbb E_K[b(S)]=0$，在 $K=0$ 时样本必全为零，所以 $b(0)=0$。归纳地，设 $b(0),\ldots,b(s-1)$ 都已为零，取 $K=s\le n$。此时 $S\le s$，而抽到全部 $s$ 件合格品是可能的，因为剩余 $N-s$ 件中至少有 $n-s$ 件。故 $\mathbb P_s(S=s)>0$。期望为零只剩 $b(s)\mathbb P_s(S=s)=0$，于是 $b(s)=0$。归纳覆盖全部 $0,\ldots,n$，得完备性。

等可能的有序抽取使任意固定位置的物品在全部 $N$ 件中均匀分布，故每项记录的期望是 $K/N$。相加可知 $NS/n$ 对 $K$ 无偏；它是充分且完备的 $S$ 的函数，由定理 11.7 得到最优性。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 题解。** $Q=1$ 当且仅当两次恰好成功一次，概率为 $q(p)=2p(1-p)$。若 $b(Q)$ 对全部 $p$ 的期望均为零，则
$$
b(0)+[b(1)-b(0)]q(p)=0.
$$
取 $p=1/2$ 和 $p=1/4$，得到不同的 $q(p)$。减去两式可知 $b(1)=b(0)$，代入任一式知二者都是零，故 $Q$ 完备。

但在 $Q=0$ 的组内，记录 $(1,1)$ 的条件概率为
$$
\mathbb P_p(X_1=X_2=1\mid Q=0)=\frac{p^2}{p^2+(1-p)^2},
$$
它在 $p=1/4$ 和 $p=3/4$ 时分别为 $1/10$ 和 $9/10$。所以 $Q$ 不充分。例如，若尝试把估计量 $\mathbf 1\{X_1=X_2=1\}$ 在 $Q=0$ 时换作它的条件平均，就要用到未知的 $p$。并非每个估计量都必有此障碍，但不能像充分情形那样为所有估计量使用同一套与参数无关的组内权重。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 题解。** 原估计量 $T(X)=\prod_{i=1}^kX_i$ 是前 $k$ 次全成功的指示变量，独立性给出 $\mathbb E_p[T(X)]=p^k$。当 $S=s$ 时，$s$ 个成功位置在所有 $\binom ns$ 种选法中均匀分布。若 $s\ge k$，符合条件的选法必须包含前 $k$ 个位置，其余位置有 $\binom{n-k}{s-k}$ 种选法；若 $s<k$，没有这样的选法。因此条件平均为
$$
T^*(X)=\frac{\binom Sk}{\binom nk},
$$
其中 $S<k$ 时分子为零；在 $s\ge k$ 时，上式由 $\binom{n-k}{s-k}/\binom ns$ 约去阶乘得到。例 11.3、命题 11.8 和定理 11.7 说明它是所求估计量。

当 $n=3,k=2$ 时，$T^*$ 在 $S=2$ 时取 $1/3$，在 $S=3$ 时取 $1$，否则取 $0$。原估计量的二阶矩是 $p^2$；新估计量的二阶矩为 $\tfrac19\cdot 3p^2(1-p)+p^3$。二者的均值都是 $p^2$，故
$$
\operatorname{Var}_p(T(X))=p^2(1-p^2),\qquad
\operatorname{Var}_p(T^*(X))=\frac{p^2(1-p)(1+3p)}{3}.
$$
新估计量的方差比原来少 $\tfrac23 p^2(1-p)$，在 $0<p<1$ 时严格减少。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 题解。** 例 11.3 的因子分解对所有 $0<p<1$ 成立，限制参数集合不改变该分解。用命题 11.8 的换元，$\mathbb E_p[b(S)]=0$ 等价于多项式
$$
P_b(z)=\sum_{s=0}^n b(s)\binom ns z^s
$$
在 $z=p/(1-p)$ 处为零。这个换元在 $(0,1)$ 上为一一映射。若 $\Theta$ 至少有 $n+1$ 个不同的点，$P_b$ 至少有 $n+1$ 个根，故只能是零多项式，每个 $b(s)=0$。

若 $\Theta=\{p_1,\ldots,p_m\}$ 且 $1\le m\le n$，取
$$
P(z)=\prod_{j=1}^m\left(z-\frac{p_j}{1-p_j}\right).
$$
这个非零多项式的次数不超过 $n$。把 $z^s$ 的系数除以 $\binom ns$ 得到 $b(s)$，缺少的系数取零。于是 $P_b=P$，故 $\mathbb E_p[b(S)]=0$ 对 $\Theta$ 中全部参数成立。然而至少一个 $b(s)$ 非零，而 $0<p<1$ 时任何 $0\le s\le n$ 都有正概率，所以完备性不成立。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 题解。** 记 $S=(S_1,S_2)$。给定一条记录，若 $S=(a,b)$，则结果 $3$ 出现 $n-a-b$ 次；整条记录的质量是 $p_1^a p_2^b p_3^{n-a-b}$，只依赖 $(a,b)$。所以定理 11.2 给出充分性，且固定计数组内的记录等可能。令
$$
M_{ab}=\frac{n!}{a!\,b!\,(n-a-b)!}\qquad (a,b\ge0,\ a+b\le n,\ a,b\text{ 为整数}),
$$
这是组选定后给三类结果安排位置的方式数。若函数 $d(S)$ 对所有允许的参数都均值为零，将期望展开后除以 $p_3^n$，得到
$$
\sum_{a+b\le n} d(a,b)M_{ab}u^a v^b=0,\qquad u=p_1/p_3,\quad v=p_2/p_3,
$$
其中指标仍取非负整数。任意 $u,v>0$ 都可由 $(p_1,p_2,p_3)=(u,v,1)/(1+u+v)$ 得到。固定 $v>0$，这是一个在全部正 $u$ 上为零的多项式，因此 $u$ 的每个系数都为零。每个系数又是一个在全部正 $v$ 上为零的多项式，故 $d(a,b)M_{ab}=0$ 对所有可行的 $(a,b)$ 成立。由于 $M_{ab}>0$，这证明了完备性。

从前两个结果恰为 $(1,2)$ 的指示变量出发。其均值是 $p_1p_2$。给定计数 $(a,b)$，第一项为 $1$ 的比例等于 $a/n$；在这个条件下，若 $a>0$，第二项为 $2$ 的比例等于 $b/(n-1)$，因为第一项用掉的不是结果 $2$。若 $a=0$，联合事件本来就不可能。故组内平均为
$$
\frac{S_1S_2}{n(n-1)}.
$$
式（11.3）保留无偏性，定理 11.7 则给出最小方差；不需要估计或代入未知的类别概率。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 对 $(1,0)$，似然为 $p(1-p^2)=p-p^3$，导数 $1-3p^2$ 在 $(0,1)$ 上先正后负，唯一最大点是 $1/\sqrt3$。对 $(0,1)$，似然为 $(1-p)p^2$，导数 $p(2-3p)$ 同样先正后负，唯一最大点是 $2/3$。

只知道成功总数为 $1$ 时，似然是这两个互斥记录的概率和 $p+p^2-2p^3$。其导数 $1+2p-6p^2$ 有一负一正两个根，正根为 $(1+\sqrt7)/6$，位于 $(0,1)$。导数在它左侧为正、右侧为负，因此该根是唯一最大点。它并不是把两份完整记录的最大点做算术平均；要先合并记录的**概率**，再最大化所得函数。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 三种结果的得分分别为 $1/\theta,-1/(1-\theta),0$，故
$$
I_X(\theta)=\frac1{2\theta}+\frac1{2(1-\theta)}
           =\frac1{2\theta(1-\theta)}.
$$
设估计量在三种结果上的值为 $t_0,t_1,t_2$。无偏性要求
$$
\theta(t_0-t_1)+t_1+t_2=2\theta
$$
在整个区间上成立。对比常数项和一次项，得到 $t_0-t_1=2$ 及 $t_1+t_2=0$。于是所有无偏规则都可写成 $(t_0,t_1,t_2)=(2-a,-a,a)$，其中 $a$ 是抽样之前选定的实数。

在某个固定参数 $\theta$ 下，式（12.5）要求三值恰为 $(2-\theta,-\theta,\theta)$；例如第三个结果的得分为零，必须在这个结果上报告 $\theta$。因此某条规则能在一个参数值取等，当且仅当 $a\in(0,1)$，取等点为 $\theta=a$。不同的参数点所需的 $a$ 不同，不存在处处取等的单一无偏规则。还可用式（12.1）验算差值：将 $T(X)-\theta-U_\theta(X)/I_X(\theta)$ 平方取期望，得到 $\operatorname{Var}_\theta(T(X))-1/I_X(\theta)$；这个括号在每种结果上的平方都为 $(a-\theta)^2$。因此实际方差等于 $2\theta(1-\theta)+(a-\theta)^2$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 三项相加为 $1$。第一项至少为 $1/4$，后两项都大于或等于 $1/4-1/8-1/16=1/16$；各项是可微多项式。因此定义 12.3 的条件满足。取 $\theta=0$，三项概率为 $(1/2,1/4,1/4)$，其导数为 $(1,-1/2,-1/2)$。逐项相除，得分为 $(2,-2,-2)$，所以 $I_X(0)=4$。这三个值已经只依赖 $S$，由式（12.3）可知 $I_S(0)=4$。

给定 $S=1$ 时，$X=1$ 的条件概率是
$$
\frac{1/4-\theta/2+\theta^2}{1/2-\theta}
=\frac12+\frac{\theta^2}{1/2-\theta}.
$$
该函数的导数为 $\theta(1-\theta)/(1/2-\theta)^2$，在给定区间只在 $\theta=0$ 时为零。因此组内条件质量不是常数，$S$ 不充分。对于 $\theta\ne0$，至少 $X=1$ 的组内对数条件概率导数非零，由定理 12.6 的证明，$U_\theta(1)\ne U^S_\theta(1)$；由于 $X=1$ 有正概率，式（12.3）中的平方平均严格为正。所以信息仅在 $\theta=0$ 相等。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 写 $p(\theta)=\theta/(1+\theta)$，有 $p'(\theta)=1/(1+\theta)^2$。同一份记录关于 $\theta$ 的得分，是关于 $p$ 的得分乘以 $p'(\theta)$。在固定 $\theta$ 下，这个因子不随抽样改变。由例题 12.8 的信息公式，
$$
I_X(\theta)= p'(\theta)^2\frac{n}{p(\theta)(1-p(\theta))}
=\frac{n}{\theta(1+\theta)^2}.
$$
对 $g(\theta)=p(\theta)$，将 $g'(\theta)=1/(1+\theta)^2$ 代入式（12.4），得到 $\theta/[n(1+\theta)^2]$ 的方差下界。样本比例的期望是 $p(\theta)$，其方差 $p(\theta)(1-p(\theta))/n$ 正等于该下界。换参数时信息的数值改变，但同一个目标也要用新参数求导，结果才可比较。

若要无偏估计 $\theta$ 本身，$\mathbb E_\theta[T(X)]$ 必须对全部正 $\theta$ 取到 $\theta$。但固定 $n$ 时只有有限个可能记录，估计量 $T$ 在它们上的值有有限最大值和最小值，任何参数下的期望都在这两个值之间。由于 $\theta$ 无上界，不存在这样的实值估计量。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 记 $A=X_{(1)}-\theta$，则对 $0<a<1$，事件 $\{A>a\}$ 要求所有 $n$ 个观测都超过 $\theta+a$。由独立性，
$$
\mathbb P_\theta(A>a)=(1-a)^n.
$$
因此 $A$ 的密度在 $(0,1)$ 上为 $n(1-a)^{n-1}$，其他位置为零。对该密度积分并分部积分得
$$
\begin{aligned}
\mathbb E_\theta[A]&=\int_0^1(1-a)^n\,\mathrm da=\frac1{n+1},\\
\mathbb E_\theta[A^2]&=2\int_0^1 a(1-a)^n\,\mathrm da=\frac2{(n+1)(n+2)}.
\end{aligned}
$$
取 $c_n=1/(n+1)$，则 $X_{(1)}-c_n$ 对 $\theta$ 无偏，方差为
$$
\frac2{(n+1)(n+2)}-\frac1{(n+1)^2}
=\frac{n}{(n+1)^2(n+2)}.
$$
每份位于支撑内部的样本，其联合密度在参数的一个小邻域中恒为 $1$，但联合支撑 $(\theta,\theta+1)^n$ 本身会移动。式（12.1）的有限正支撑假设不成立。事实上，这个无偏规则的期望为 $\theta$，对参数的导数是 $1$；如果直接代入区间内的零得分，就会错误地算成 $0$。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 以成功概率 $p$ 为参数时，伯努利观测的两个得分是 $1/p$ 和 $-1/(1-p)$，分别以概率 $p$ 和 $1-p$ 取到。其二阶矩为 $1/[p(1-p)]$。改用 $\theta$ 后，普通链式法则把得分乘上 $p'_\theta=2\theta$，因此
$$
I(\theta)=\frac{4\theta^2}{p_\theta(1-p_\theta)}.
$$
两个指定真值均非零且 $0<p_\theta<1$，故信息均正。可是 $p_{1/4}=p_{-1/4}=5/16$，所以在两个真值下，每一个样本量的联合分布都相同。取分别以 $\pm1/4$ 为中心、半径 $1/8$ 的两个邻域，它们互不相交。若同一估计量序列在两个真值处都相合，同一个样本分布下落入两个邻域的概率就都趋于 $1$，矛盾。

在这个模型中，似然仍对 $\theta$ 连续并在紧区间 $K$ 上取到最大值。存在最大点不等于这个最大点能识别真值；信息为正只说明在某个真值附近参数的微小改变会改变分布，不能排除远处还有相同分布。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 用定理 13.4 证明中的内区间 $J$。在 $\widehat\theta_n\in J$ 时，
$$
|\ell_n''(\widehat\theta_n)+I_0|
\le\sup_{\theta\in J}|\ell_n''(\theta)-H(\theta)|
     +|H(\widehat\theta_n)-H(\theta_0)|.
$$
右侧两项分别由式（13.3）、$H$ 的连续性与相合性依概率趋于零，而 $\widehat\theta_n$ 在 $J$ 的概率趋于 $1$。故实际的负曲率以概率趋于 $1$ 为正，按题意补零后仍有 $\widetilde I_n\xrightarrow{\mathbb P_{\theta_0}}I_0$。用定理 13.5 的证明将随机缩放因子改为 $\sqrt{\widetilde I_n/I_0}$，就得到相同的覆盖极限。

在例题 13.6 的样本里 $M_n>0$、估计值在内点，故 $R_n=M_n\widehat\theta_n$。直接二次求导得到
$$
\widetilde I_n=\frac1n\left(\frac{R_n}{\widehat\theta_n^2}
              +\frac{M_n-R_n}{(1-\widehat\theta_n)^2}\right)
      =\frac{M_n}{n\widehat\theta_n(1-\widehat\theta_n)}.
$$
两种区间的半宽之比等于 $\sqrt{\widehat I_n/\widetilde I_n}=\sqrt{n/(2M_n)}=\sqrt{5/4}$。这份样本的实际读数比例 $32/80$ 低于设计的 $1/2$，用观测信息的区间稍宽；按例题的 $c\approx1.96$，两条半宽都小于 $0.17$，从 $5/8$ 向两侧展开都不会碰到 $K$ 的边界。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 练习 13.1 题解开头计算的单次信息在真值处等于 $1/[p_0(1-p_0)]$，由定理 13.4，
$$
Z_n=\frac{\sqrt n(\widehat p_n-p_0)}{\sqrt{p_0(1-p_0)}}
   \xrightarrow{\mathrm d}N(0,1).
$$
对数胜算的导数是 $g'(p)=1/[p(1-p)]$。用微积分基本定理，
$$
g(\widehat p_n)-g(p_0)
=(\widehat p_n-p_0)\int_0^1 g'\bigl(p_0+t(\widehat p_n-p_0)\bigr)\,\mathrm dt.
$$
在紧区间 $K\subset(0,1)$ 上，$g'$ 连续；由相合性，线段落在 $p_0$ 任意小邻域内的概率趋于 $1$，所以积分依概率趋于 $g'(p_0)$。题目中的标准化误差，恰是 $Z_n$ 乘上该积分与 $p_0(1-p_0)$ 的乘积。这个因子依概率趋于 $1$，用引理 13.3 得到所求极限。因而可以用 $1/\sqrt{n\widehat p_n(1-\widehat p_n)}$ 作大样本标准误；分母始终为正，且按相同的连续性和随机缩放论证，代入不会改变极限。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 由第十二章例题 12.2 的斜率符号，$\widehat p_n=\min\{b,\max\{a,\overline X_n\}\}$。把题目的标准化误差记为 $W_n$，把 $\sqrt n(\overline X_n-a)/\sqrt{a(1-a)}$ 记为 $Z_n$。由于 $0<a<1$，第十章定理 10.6 给出 $Z_n\xrightarrow{\mathrm d}G\sim N(0,1)$。$W_n$ 不会小于零；对每个固定的 $y>0$，充分大的 $n$ 满足 $a+y\sqrt{a(1-a)/n}<b$，此时
$$
\{W_n\le y\}
 =\{\widehat p_n\le a+y\sqrt{a(1-a)/n}\}
 =\{Z_n\le y\}.
$$
第二个等号成立是因为判定门槛严格在 $a$ 与 $b$ 间，截断不改变比例在门槛的哪一侧。因此在 $y>0$ 处，分布函数趋于 $\Phi(y)$；在 $y<0$ 处，分布函数为零。这给出 $W_n\xrightarrow{\mathrm d}\max\{0,G\}$，因为已覆盖极限分布函数的全部连续点。

极限分布在零处有质量 $\mathbb P(G\le0)=1/2$。实际 $W_n$ 恰为零的概率是 $\mathbb P(Z_n\le0)\to1/2$。真值 $a$ 不是参数区间内点，最大点也可能落在边界；此时不能把最大点处导数等于零作为高概率事件。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** $\theta\mapsto p_\theta$ 严格递增，所以真值可识别；$0$ 是内点。关于 $\theta$ 的信息为 $(3\theta^2)^2/[p_\theta(1-p_\theta)]$，在零处为零。按 $\theta$ 最大化似然，可以先按 $p$ 在 $[3/8,5/8]$ 上最大化；把样本比例截在这个区间内得到 $\widehat p_n$，则 $\widehat\theta_n=\sqrt[3]{\widehat p_n-1/2}$。在 $\theta_0=0$ 下，样本比例以概率趋于 $1$ 落在 $(3/8,5/8)$，这时 $\widehat p_n=\overline X_n$。

由第十章定理 10.6，$2\sqrt n(\overline X_n-1/2)\xrightarrow{\mathrm d}G\sim N(0,1)$。对任意固定 $y\in\mathbb R$，在不截断的事件上，
$$
\{n^{1/6}\widehat\theta_n\le y\}
=\{2\sqrt n(\overline X_n-1/2)\le 2y^3\}.
$$
两事件的概率差至多是不截断条件不成立的概率，趋于零。所以分布函数在任意 $y$ 处趋于 $\Phi(2y^3)$，即 $n^{1/6}\widehat\theta_n\xrightarrow{\mathrm d}\sqrt[3]{G/2}$。

对任意固定 $M>0$，事件 $\{|\sqrt n\widehat\theta_n|\le M\}$ 等于 $\{|n^{1/6}\widehat\theta_n|\le M/n^{1/3}\}$。对任意 $\varepsilon>0$，充分大的 $n$ 使后一个事件包含在 $\{|n^{1/6}\widehat\theta_n|\le\varepsilon\}$ 内。取概率的上极限，再令 $\varepsilon\downarrow0$，由 $\sqrt[3]{G/2}$ 在零处没有原子可知原事件概率趋于零。所以根号样本量尺度在此没有有限的正态极限。这是本模型在零信息点的具体结论，不是所有零信息模型都有 $n^{1/6}$ 尺度。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 最大点 $\widehat p_n=1/2$ 在参数区间内部。于是
$$
\begin{aligned}
T_{\mathrm{LR},n}&=2[4\log(5/2)+4\log(5/8)]
                 =8\log(25/16)\approx3.5703,\\
T_{\mathrm{S},n}&=\frac{8(1/2-1/5)^2}{(1/5)(4/5)}=\frac92,\\
T_{\mathrm{W},n}&=\frac{8(1/2-1/5)^2}{(1/2)(1/2)}=\frac{72}{25}.
\end{aligned}
$$
只有得分统计量严格超过 $4$。似然比小于 $4$ 也可不靠近似值验证：$25/16<13/8=1+1/2+1/8<e^{1/2}$。对任意成功次数 $s$，得分统计量是 $(5s-8)^2/32$，所以拒绝恰在 $s\ge4$。在原假设下，实际误拒概率是
$$
\sum_{s=4}^{8}\binom8s(1/5)^s(4/5)^{8-s}
=\frac{21985}{390625}\approx0.05628.
$$
这个数大于名义水平 $2[1-\Phi(2)]\approx0.04550$，所以即便参数是正信息内点，按同一个大样本临界值做检验也可能在有限样本中超出名义水平。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 一一改变参数后，原假设位置对应同一分布，整个参数区间遍历的也仍是同一组分布。原假设似然与最大似然分别不变，故似然比严格不变。内点处的得分按链式法则乘上 $\mathrm d\theta/\mathrm d\eta=1/f'(\theta)$，信息则乘上这个因子的平方。在原假设点，得分统计量的分子与分母恰好乘上同一个正数，故也严格不变。

Wald 使用的是原假设值与估计值之间的有限差，而不是在同一点的微分。对伯努利模型，以 $p$ 为参数时，$I(p)=1/[p(1-p)]$。以 $\eta$ 为参数时，$\mathrm dp/\mathrm d\eta=p(1-p)$，所以信息为 $p(1-p)$。取题给的两点，$p$ 的距离为 $1/4$，$\eta$ 的距离为 $\log 3$。于是两个 Wald 统计量分别为 $n/4$ 和 $n(\log 3)^2/4$，不同。大样本同极限不要求这种有限样本的不变性。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 第十二章的信息分解在这个模型上的计算见练习 12.3：在 $\theta=0$，两个完整记录 $1,2$ 的得分均为 $-2$，摘要 $S=1$ 的得分也是 $-2$；完整与摘要的单次信息同为 $4$。因此这两份记录用完整数据或摘要，得分统计量都等于 $(-2)^2/4=1$。

但对完整记录 $1$，似然 $1/4-\theta/2+\theta^2$ 为凸函数，在紧区间上最大值是两端中较大的 $7/16$；对完整记录 $2$，似然 $1/4-\theta/2-\theta^2$ 在区间内不增，最大值为左端的 $5/16$。两份记录在原假设下的似然都是 $1/4$。因此两个似然比统计量分别为 $2\log(7/4)$ 和 $2\log(5/4)$。只知道 $S=1$ 时，这份摘要的概率为 $1/2-\theta$，在原假设下为 $1/2$，最大值为 $3/4$，似然比统计量只能是 $2\log(3/2)$。

第十二章的信息分解说的是在指定参数处，摘要是否保留了整份记录的得分；在这里恰好保留。整体似然比使用了其他参数值处的似然，仅凭原点的斜率无从确定这个最大高度。若摘要在整个参数模型上充分，才可以由第十一章的因子分解消去与参数无关的记录因子，严格保留似然比。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 记 $v_0=p_0(1-p_0)$、$v_n=p_n(1-p_n)$，并令 $S_n$ 是第 $n$ 组的成功数。每组是参数为 $p_n$ 的独立伯努利样本，$p_n\to p_0$，故 $nv_n\to\infty$。按第十章练习 10.4，$Y_n=(S_n-np_n)/\sqrt{nv_n}$ 有标准正态极限。具体使用的是对每一行都有效的余项界：对固定的特征函数变量 $t$，单项中心化特征函数 $a_n$ 满足 $|n(a_n-1)+t^2/2|\le|t|^3/(6\sqrt{nv_n})\to0$，所以第十章引理 10.5 和 Lévy 连续性定理适用；这不是把固定真值的中心极限定理直接用于变动的真值。于是
$$
Z_n=\frac{S_n-np_0}{\sqrt{nv_0}}
   =\sqrt{v_n/v_0}\,Y_n+h \xrightarrow{\mathrm d}G+h
$$
（用第十三章引理 13.3 与确定的平移）。得分统计量为 $Z_n^2$，所以趋于 $(G+h)^2$。

样本比例 $s_n=S_n/n$ 在第 $n$ 行的方差为 $v_n/n\le1/(4n)$，均值 $p_n\to p_0$，故依概率趋于 $p_0$。因此它以概率趋于 $1$ 落在 $(a,b)$，在这个事件上它等于最大点。Wald 统计量恰为 $Z_n^2 v_0/[s_n(1-s_n)]$，和 $Z_n^2$ 的差依概率趋于零：比例趋于 $1$，而 $Z_n^2$ 有概率界。似然比统计量在这一事件上是
$$
2n\left[s_n\log\frac{s_n}{p_0}
         +(1-s_n)\log\frac{1-s_n}{1-p_0}\right].
$$
这里用 $o_{\mathbb P}(1)$ 表示在各行分布下依概率趋于零的量。把括号看成 $s_n$ 的函数，它在 $p_0$ 处的函数值和一阶导数都是零，二阶导数为 $1/[s_n(1-s_n)]$，在 $p_0$ 处等于 $1/v_0$。故整个式子为 $n(s_n-p_0)^2(1/v_0+o_{\mathbb P}(1))$；由于 $n(s_n-p_0)^2=v_0 Z_n^2$ 有概率界，它也与 $Z_n^2$ 相差依概率趋于零。再计入最大点不在内点这一概率趋于零的事件，由 $(G+h)^2$ 的分布函数连续，和定理 14.3 一样作概率夹逼，得到三种极限。

$G+h$ 的分布连续，所以用 $c^2$ 时拒绝概率趋于
$$
\mathbb P(|G+h|>c)=1-\Phi(c-h)+\Phi(-c-h).
$$
$h=0$ 时回到原假设的校准；$h\ne0$ 时这是这列接近原假设的备择下的功效极限，不等于固定备择下功效趋于 $1$ 的结论。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 记 $d_n=\widehat p_n-a\ge0$、$v=a(1-a)$。第十三章练习 13.4 已证明 $\sqrt{n/v}\,d_n\xrightarrow{\mathrm d}\max\{0,G\}$。在样本比例 $s_n=\overline X_n$ 小于 $b$ 的事件上，$d_n=\max\{0,s_n-a\}$；由弱大数定律，这个事件的概率趋于 $1$。因为 $a$ 位于 $(0,1)$，伯努利对数似然在 $a$ 附近可微。平均对数似然在 $a$ 的导数是 $(s_n-a)/v$，所以在该事件上 $\ell_n'(a)d_n=d_n^2/v$，包括 $d_n=0$ 时。这里没有假定最大点处的导数等于零。

沿从 $a$ 到 $a+d_n$ 的线段，二阶导数为 $-s_n/p^2-(1-s_n)/(1-p)^2$，它在这条线段上一致依概率趋于 $-1/v$，因为 $s_n\to a$、$d_n\to0$ 且 $0<a<1$。积分展开后，
$$
T_{\mathrm{LR},n}
=2n\ell_n'(a)d_n+n d_n^2[-1/v+o_{\mathbb P}(1)]
=\frac{n d_n^2}{v}+o_{\mathbb P}(1).
$$
最后一步用的是 $nd_n^2$ 有概率界，异常事件概率趋于零。对正门槛 $t>0$，$(\max\{0,G\})^2$ 的分布函数是 $\Phi(\sqrt t)$，对负门槛为 $0$，而在零上有 $1/2$ 的质量。由同样的成平方与概率夹逼，似然比统计量收敛到这一分布，即一半集中在 $0$、一半为 $\chi^2_1$ 的混合。对 $c>0$，使用 $c^2$ 的误拒概率趋于 $1-\Phi(c)=\alpha/2$。计算针对这一维单边边界模型，不能由此断言所有边界问题都有相同的混合分布。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** 原假设计数为 $(30,20,10)$，故
$$
Q_n=\tfrac{36}{30}+\tfrac{36}{20}=3,\qquad
G_n=2\big(24\log(4/5)+26\log(13/10)\big).
$$
自由度为 $3-1=2$，不是三格的数量。两个独立标准正态的联合密度在极坐标下为 $(2\pi)^{-1}e^{-r^2/2}r$，所以 $\chi^2_2$ 的上尾为
$\int_{\sqrt t}^\infty e^{-r^2/2}r\,dr=e^{-t/2}$（$t\ge0$）。因此 Pearson 的近似上尾概率为 $e^{-3/2}\approx0.223$。这里的近似概率不是枚举六十次样本的精确离散概率。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** 若正面数为 $K$，原假设的两格期望均为 $2$，所以 $Q_4=(K-2)^2$。观察到 $K=4$，统计量为 $4$，同样或更极端的只有 $K=0,4$，每个的概率是 $2^{-4}$。精确尾概率为 $1/8$。由于这是最极端的可观察分数，对其余 $K$ 来说尾部还会加入一些概率，故最小可得的精确尾概率已经大于 $0.05$；这个不随机化检验不会拒绝任何样本。不能用离散统计量的连续近似来判定这里一定能实现恰好 $0.05$ 的拒绝率。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** 第三格在原假设下的期望为零，Pearson 公式的第三个分母因此为零；第十五章的投影也用到了 $D^{-1/2}$，不能在含零对角元时作同一计算。若第三格确实没有观测，该格在此原假设下本来就不可能出现，剔除这个结构零，按其余两个正概率格检验，渐近自由度为一。若第三格有正计数，整个样本在这个明确给定的原假设下概率为零，可以直接拒绝。不能加一个随意选的小正数到分母，再声称仍在检验原来那个含结构零的假设。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** $h$ 的坐标之和为零；依式（15.5）得
$$
\lambda=\frac1{1/2}+\frac{1/4}{1/3}+\frac{1/4}{1/6}
=2+\frac34+\frac32=\frac{17}4.
$$
自由度仍为二。将 $h$ 换成 $-h$，平移长度不变，且中心高斯 $G$ 在子空间中与 $-G$ 同分布，所以 $\|G+D^{-1/2}h\|^2$ 和 $\|G-D^{-1/2}h\|^2$ 同分布。平方距离不辨偏移的符号，但相对于原假设，非中心参数为正而非零；例如极限分布的均值增加了 $\lambda$，并没有回到中心卡方。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 记稀有格计数为 $K_n\sim\mathrm{Binomial}(n,1/n)$。对每个固定非负整数 $j$，$\binom nj n^{-j}(1-1/n)^{n-j}\to e^{-1}/j!$，这些极限之和为一，故 $K_n\Rightarrow K\sim\mathrm{Poisson}(1)$。稀有格的期望是 $1$，另一个格的期望为 $n-1$，两个残差分别为 $K_n-1$ 与 $1-K_n$，于是
$$
Q_n=(K_n-1)^2\left(1+\frac1{n-1}\right)\Rightarrow(K-1)^2.
$$
此分布在零点有质量 $e^{-1}$，而 $\chi^2_1$ 没有原子，所以不能用定理 15.1。这不是多项近似失效的矛盾，而是三角数组里原假设格概率趋零，且该格的期望计数始终没有增加。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 题解。** 行和均为 $18$，每一列的和为 $12$，总数 $36$，所以所有六格的拟合计数均为 $18\cdot12/36=6$。四格偏差为 $\pm3$，其余两格偏差为零，故 $Q_n=4\cdot9/6=6$。渐近自由度是 $(2-1)(3-1)=2$，上尾近似 $e^{-3}\approx0.0498$（用练习 15.1 的卡方公式）。零阶的拟合频率估计了行概率和列概率，改变了残差可动的方向；若事先给定了每一格的概率，才会使用 $6-1=5$ 个自由度。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 题解。** 直接乘得 $Hv=(4,-4)^\top/\sqrt2$，$H^\top u=(2,-2)^\top/\sqrt2$，于是
$$
H-(Hv)v^\top-u(H^\top u)^\top
=\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
$$
它的行和、列和均为零，处于交互方向上。其平方范数为 $4$；原矩阵的平方范数为 $16+0+4+4=24$。被扣去的平方范数属于只改变某一侧边际的方向，不能与交互偏差同时当作拒绝独立性的证据。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 题解。** $n=6,R=3,C=4$，左上格可能为 $1,2,3$。条件权重分别为 $\binom31\binom33=3$、$\binom32\binom32=9$、$\binom33\binom31=3$，总数 $\binom64=15$，所以概率依次为 $1/5,3/5,1/5$。观测值 $3$ 的向上尾是 $1/5$；按质量排序，$1$ 与 $3$ 同等极端，双侧值 $2/5$。拟合表为 $\begin{pmatrix}2&1\\2&1\end{pmatrix}$，四格残差绝对值均为一，故 Pearson 统计量为 $1/2+1+1/2+1=3$。统计量 $3$ 不是尾概率；通过卡方分布给的上尾是渐近近似，而 $1/5,2/5$ 是这两种条件排序下的精确值。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 题解。** 若总体独立，那么第 $(2,2)$ 格概率必为第二行概率与第二列概率之积，因两者严格为正，这个乘积严格为正。设计却规定这一格不可能发生，故该独立模型与观测机制矛盾，不能从满表的卡方自由度简单减一个数来解决。普通观测表的 $N_{22}=0$ 不意味着总体概率为零，例如真概率 $p>0$ 下恰没看到的概率是 $(1-p)^n$。只要拟合边际为正，该格仍有正期望，Pearson 偏差项有效，不应删去这条偏差信息。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 题解。** 写 $d_0=A-RC/n$，四格残差依次为 $d_0,-d_0,-d_0,d_0$。由式（16.1），四个拟合计数的倒数和为
$$
n\left(\frac1R+\frac1{n-R}\right)\left(\frac1C+\frac1{n-C}\right)
=\frac{n^3}{R(n-R)C(n-C)},
$$
所以得到题给的 $Q_n$。在固定边际下，令 $I_j$ 表示第一行的第 $j$ 个位置被选入第一列，则 $A=\sum_{j=1}^R I_j$，$\mathbb E I_j=C/n=:\theta$。不同位置的共同入选概率为 $C(C-1)/(n(n-1))$，协方差因此为 $-\theta(1-\theta)/(n-1)$。故
$$
\operatorname{Var}(A\mid R,C)
 =R\theta(1-\theta)\left(1-\frac{R-1}{n-1}\right)
 =\frac{R(n-R)C(n-C)}{n^2(n-1)} .
$$
条件均值为 $R\theta=RC/n$，因此条件标准化偏差平方等于 $(n-1)Q_n/n$。即使客观上两种标准化只差一个接近一的系数，小样本的条件分布仍然是离散的，不能据此说与连续的卡方尾概率完全一致。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 解。** 第一组占第 $3,5$ 名，所以 $W=8$、$U=W-2\cdot3/2=5$。在 $\binom52=10$ 个等概率名次对中，名次和至少 $8$ 的只有 $(3,5)$ 和 $(4,5)$，所以单侧 $p=2/10=1/5$。无并列方差是 $2\cdot3\cdot6/12=3$。比较尾部时把正好等于观测值的那一项也算进去了。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 解。** 合并槽的名次为 $(1,3,3,3)$；第一组占两个 $3$，所以 $W=6$、$U=3$。在 $\binom42=6$ 个分配中，选两个 $3$ 的有 $\binom32=3$ 个，均产生最大值 $U=3$；另三种各选 $1$ 和一个 $3$，得 $U=1$。因此右尾 $p=1/2$，条件方差是 $(3-2)^2/2+(1-2)^2/2=1$。用命题 17.3 合并名次的中心化平方和 $3$ 乘以 $4/(4\cdot3)$，也给出 $1$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 解。** 六个名次对依次为 $(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)$。名次和分别为 $3,4,5,5,6,7$，所以 $U=0,1,2,2,3,4$，每个名次对的概率都是 $1/6$，而 $U=2$ 的概率是 $2/6$。可交换性给的是分配等可能，不是统计量不同取值等可能。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 解。** $mn/2=3$，观测 $U=5$ 离中心 $2$，因此双侧事件为 $U\le1$ 或 $U\ge5$。前者由名次对 $(1,2),(1,3)$ 产生，后者由 $(3,5),(4,5)$ 产生，总概率为 $4/10=2/5$。如果在看到偏离方向后再报告较小的单侧 $p$，那个规则允诺了两个方向的拒绝机会，不能仍用原来固定单侧的校准来解释。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 解。** 两个总体都有正好一半概率落在零以下，且各自在零左右任意小邻域都有正质量，所以各自的中位数都是 $0$。若 $X>0>Y$，第一组必赢，取此组合的概率为 $1/4$；反过来必输。当两者同为正时，比较 $(0,3)$ 上均匀与 $(0,1)$ 上均匀，胜率为 $\int_0^1(1-y/3)\,dy=5/6$；同为负时，把两者取相反数并反转不等号，仍是 $5/6$。所以
$$
\mathbb P(X>Y)=\frac14+2\cdot\frac14\cdot\frac56=\frac23.
$$
两总体连续，平局概率为零；相同中位数没有让胜率变为一半。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**练习 18.1 解。** $16$ 个等概率符号向量中，只有全正时得到 $10$，只有全负时得到 $-10$。因此右尾 $p=1/16=0.0625$，按绝对值的双侧 $p=2/16=0.125$。两个值都超过 $0.05$，故不能拒绝；不是见到四次正向差便有“小于 $5\%$”的随机化尾概率。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**练习 18.2 解。** 对绝对差 $(2,1,3)$ 枚举符号，所有和为 $6,4,2,0,0,-2,-4,-6$，每个符号向量概率 $1/8$。观测和是 $4$，右尾包含 $4,6$，所以 $p=2/8=1/4$；双侧还包含 $-4,-6$，故 $p=4/8=1/2$。两个零是不同分配，不能只算一次。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**练习 18.3 解。** 非零绝对差是 $3,1$，四种符号和为 $4,2,-2,-4$。每种非零部分配置和另两对的四种零差符号搭配，在原 $16$ 个分配中占 $4$ 个。观测和为 $2$，故右尾概率 $8/16=1/2$；观察的绝对值为 $2$ 而四种和都满足绝对值至少 $2$，故双侧 $p=1$。零差不改变统计量，却没有改变原实验曾独立分配这两对的事实。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**练习 18.4 解。** $B=19$ 且零次达到时，公式为 $(1+0)/(19+1)=0.05$，正好达到通常以 $p_B\le\alpha$ 为拒绝条件的 $5\%$ 门槛。若只有 $B=9$，最小可能值为 $1/(9+1)=0.1$，所以不可能达到 $0.05$。这不是在两种情形下宣称完整枚举的真实尾概率分别等于 $0.05$ 或 $0.1$，只是抽样尾秩的分辨率。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**练习 18.5 解。** 每个差值的均值为 $(-1)0.9+9(0.1)=0$。五个值全为 $-1$ 的概率是 $0.9^5=0.59049$。在这一事件上固定五个绝对差为 $1$ 再翻号，观测和 $-5$ 是唯一最小值；冒用公平符号后会报左尾 $p=1/32<0.05$，所以真实拒绝概率至少 $0.59049$。均值约束允许许多负小值被少数正大值抵消，完全无法保证给定绝对差之后的符号公平。

</div>
