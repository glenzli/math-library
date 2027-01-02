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

由于各样本点的概率不完全相同，事件概率不能由样本点数之比确定。例如，$|A|/|\Omega|=\tfrac12$，而 $P(A)=\tfrac47$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**解答 1.2（至少满足一项与恰好满足一项）**

记能被 $2,3,5$ 整除的事件分别为 $A,B,C$。同时满足若干整除条件等价于被相应整数的最小公倍数整除。于是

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

计算恰好满足一项的事件基数时，取三个单事件基数之和，减去两倍的两两交集基数之和，再加上三倍的三重交集基数。只满足一项的整数计一次；满足两项的整数净计 $2-2=0$ 次；满足三项的整数净计 $3-2\cdot3+3=0$ 次；一项也不满足的整数从未计入。因此，恰好满足一项的概率为

$$
\frac{30+20+12-2(10+6+4)+3\cdot2}{60}
=\frac{28}{60}=\frac7{15}.
$$

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**解答 1.3（不放回抽样与乘法公式）**

（1）用 $\mathrm{R}$、$\mathrm{B}$ 分别表示红、蓝，用 $\mathrm{RBR}$ 等记相应的颜色顺序事件。由乘法公式，逐次根据前次抽取结果所确定的剩余球数计算条件概率：

$$
\begin{aligned}
P(\mathrm{RRR})&=\frac35\cdot\frac24\cdot\frac13=\frac1{10},\\
P(\mathrm{RBR})&=\frac35\cdot\frac24\cdot\frac23=\frac15.
\end{aligned}
$$

（2）记 $H$ 为恰好抽到两个红球的事件。它由 $\mathrm{RRB}$、$\mathrm{RBR}$、$\mathrm{BRR}$ 三个互斥的顺序事件组成。另两个顺序的概率为

$$
P(\mathrm{RRB})=\frac35\cdot\frac24\cdot\frac23=\frac15,\qquad
P(\mathrm{BRR})=\frac25\cdot\frac34\cdot\frac23=\frac15.
$$

因此 $P(H)=\tfrac35>0$。记 $B_2$ 为第二次抽到蓝球的事件。在 $H$ 中，只有 $\mathrm{RBR}$ 的第二次是蓝球，所以

$$
P(B_2\mid H)
=\frac{P(\mathrm{RBR})}{P(H)}
=\frac{1/5}{3/5}
=\frac13.
$$

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**解答 1.4（不合格品的来源条件概率）**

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

给定抽到不合格品的事件，丙车间具有最大的来源条件概率，尽管其产品所占总体比例最小。

（3）若三个不合格率均为 $0$，全概率公式给出 $P(D)=0$。这时三个 $P(S_i\cap D)$ 也都是 $0$，由于分母 $0$ 不允许作除法，因此三个 $P(S_i\mid D)$ 都无定义，而不是都等于 $0$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**解答 1.5（互斥、独立与零概率）**

（1）$A\cap B=A\cap N=\varnothing$，两对事件都互斥。但 $P(A)P(B)=\tfrac14\ne 0=P(A\cap B)$，所以 $A$ 与 $B$ 不独立；而 $P(A)P(N)=0=P(A\cap N)$，所以 $A$ 与 $N$ 独立。后者表明互斥事件未必不独立。 $N=\{c\}$ 不是空集，但它的概率为零。

（2）因为 $P(A)=\tfrac12>0$，有 $P(N\mid A)=0/(\tfrac12)=0$。而 $P(N)=0$，所以 $P(A\mid N)$ 无定义。$A$ 与 $N$ 独立，并不能使这个条件概率有定义。

（3）$E$ 是 $E\cap F$ 与 $E\cap F^c$ 的不交并。若 $E$ 与 $F$ 独立，则

$$
P(E\cap F^c)
=P(E)-P(E\cap F)
=P(E)\bigl(1-P(F)\bigr)
=P(E)P(F^c).
$$

所以 $E$ 与 $F^c$ 独立。反过来，若 $E$ 与 $F^c$ 独立，对 $F^c$ 应用刚证得的结论，便知 $E$ 与 $(F^c)^c=F$ 独立。上述推导未用事件概率作分母，故也适用于零概率事件。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 函数的取值集合为 $D_X=\{-1,0,2,5\}$。样本点 $b,c$ 的函数值均为零，故零点的概率质量为 $3/8+1/4=5/8$。分布为

$$
\begin{array}{c|cccc}
x&-1&0&2&5\\ \hline
p_X(x)&1/8&5/8&1/4&0
\end{array}
$$

在其余实数上的概率质量也为零。根据概率质量函数计算期望和二阶矩，

$$
\mathbb E X=-\frac18+2\cdot\frac14=\frac38,\qquad
\mathbb E(X^2)=\frac18+4\cdot\frac14=\frac98.
$$

所以 $\operatorname{Var}(X)=9/8-(3/8)^2=63/64$。指标 $Z$ 只在 $e$ 上取一，在其余结果上取零，因此它并非在整个 $\Omega$ 上恒为常数。但 $e$ 的概率为零，故 $\mathbb P(Z=0)=1$，有 $\mathbb E Z=0$ 和 $\operatorname{Var}(Z)=0$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 以所抽两球的有序对为样本点，共有 $5\cdot4=20$ 个等可能结果。两球都蓝有 $3\cdot2=6$ 个结果，一红一蓝有 $2\cdot3+3\cdot2=12$ 个结果，两球都红有 $2\cdot1=2$ 个结果。故

$$
\mathbb P(S=0)=\frac{3}{10},\qquad
\mathbb P(S=1)=\frac35,\qquad
\mathbb P(S=2)=\frac{1}{10}.
$$

对于任一指定位置，若该位置为红球，共有两种选择，其余位置有四种选择。所以 $\mathbb E I_1=\mathbb E I_2=8/20=2/5$。乘积 $I_1I_2$ 是两球都红的指标，其期望为 $1/10$。因此

$$
\operatorname{Cov}(I_1,I_2)=\frac{1}{10}-\left(\frac25\right)^2
=-\frac{3}{50}.
$$

由 $I_i^2=I_i$，每个指标的方差为 $2/5-(2/5)^2=6/25$。总次数的方差为

$$
\operatorname{Var}(S)=\frac{6}{25}+\frac{6}{25}
   +2\left(-\frac{3}{50}\right)=\frac{9}{25}.
$$

有放回时，每次仍以概率 $2/5$ 抽到红球。此时任意一对指定球（包括同一只球出现两次）的概率都是 $1/25$，等于两个单次概率之积；按颜色对联合概率求和，仍得到两个颜色指标独立。协方差变为零，所以总次数的方差增为 $12/25$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 记 $p=\mathbb P(U=1)$、$q=\mathbb P(V=1)$、$r=\mathbb P(U=1,V=1)$。因为 $UV$ 是两者同时为一的指标，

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

连同 $\mathbb P(U=1,V=1)=pq$，四个取值对的概率都等于各自的边缘概率之积，所以 $U,V$ 独立。反过来，独立直接给出 $r=pq$，故协方差为零。上述推导不以 $p,q,1-p,1-q$ 中的任一项作分母，因此也适用于边缘概率为零或一的退化情形。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 用一表示正面，零表示反面。令 $q(1)=p$、$q(0)=1-p$。由独立重复抛投的乘积模型，一条记录 $(b_1,\ldots,b_n)\in\{0,1\}^n$ 的概率是 $\prod_{i=1}^n q(b_i)$。该乘积概率公式在 $p=0$ 或 $p=1$ 的退化情形仍成立。对全部记录求和，得到 $(q(0)+q(1))^n=1$。

记 $B_i$ 为第 $i$ 次的正面指标。将乘积概率对其余位置求和，得到 $\mathbb P(B_i=b)=q(b)$；对两个不同位置以外的位置求和，得到 $\mathbb P(B_i=b,B_j=c)=q(b)q(c)$。所以 $\mathbb E B_i=p$，且由 $B_i^2=B_i$ 得 $\operatorname{Var}(B_i)=p(1-p)$。不同位置的指标独立，协方差为零。由 $H=\sum_{i=1}^n B_i$，

$$
\mathbb E H=np,\qquad \operatorname{Var}(H)=np(1-p).
$$

事件 $\{|H/n-p|\ge\varepsilon\}$ 等于 $\{|H-np|\ge n\varepsilon\}$，阈值 $n\varepsilon$ 为正。Chebyshev 不等式给出

$$
\mathbb P(|H/n-p|\ge\varepsilon)
\le \frac{p(1-p)}{n\varepsilon^2}.
$$

由于 $p(1-p)=1/4-(p-1/2)^2\le 1/4$，取 $\varepsilon=1/10$ 时，对所有 $p$ 都适用的上界为 $25/n$。要使这个上界不超过 $1/20$，须 $n\ge 500$；而 $p=1/2$ 时，上式中的 $p(1-p)$ 正好取到 $1/4$，所以 $500$ 是按这个上界能够保证要求的最小次数。该最小样本量仅针对所用概率上界，并非满足真实概率约束的最小样本量。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 令 $R=Z-t\mathbf 1_{\{Z\ge t\}}$。在正概率的结果上，$R$ 非负，而 Markov 不等式取等号恰好意味着 $\mathbb E R=0$。这是非负项的加权和，因此它为零当且仅当所有正概率样本点上均有 $R=0$。在 $\{Z\ge t\}$ 上，这要求 $Z=t$；在 $\{Z<t\}$ 上，这要求 $Z=0$。反过来，这两个取值也都使 $R=0$，所以等号条件正是 $\mathbb P(Z\in\{0,t\})=1$。

对 Chebyshev 不等式，应用上述结论时的非负变量为 $(X-m)^2$，阈值为 $t^2$。因此等号成立当且仅当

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

这些概率非负当且仅当 $0\le v\le t^2$，且总和为一。对这个范围内的任意 $v$，取 $\Omega=\{m-t,m,m+t\}$，按表赋予各样本点相应概率，令 $X(\omega)=\omega$。两端权重相同保证均值为 $m$，两端的偏差平方均为 $t^2$，故方差为 $v$。尾事件恰好由两端组成，概率为 $v/t^2$，确实取到等号。$v=0$ 时概率全部在中点，$v=t^2$ 时概率全部在两端，两种退化情形都包含在内。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 将权重项作部分分式分解：
$$
\frac1{k(k+1)(k+2)}
=\frac12\left(\frac1{k(k+1)}-\frac1{(k+1)(k+2)}\right).
$$
对 $k=m+1$ 至 $M$ 求和，中间各项相消，仅余首项 $1/[(m+1)(m+2)]$ 与末项 $-1/[(M+1)(M+2)]$。令 $M\to\infty$，得到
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
末式的第 $M$ 个部分和为 $4(1/2-1/(M+2))$，故该期望有限。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 由独立性及共同的成功概率，$X\sim\mathrm{Bin}(6,p)$。题设等式为
$$
15p^2(1-p)^4=20p^3(1-p)^3.
$$
因 $0<p<1$，可以除以 $p^2(1-p)^3$，得到 $15(1-p)=20p$，所以 $p=3/7$。

事件 $\{X=2\}$ 的概率为正。每一对成功位置对应的无条件概率都等于 $p^2(1-p)^4$，所以在条件事件 $X=2$ 下，这 $\binom62=15$ 个成功位置对等可能。前两次中恰有一次成功，要求从前两个位置选一个、从后四个位置再选一个，共 $2\cdot4=8$ 种。所求条件概率为 $8/15$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 令 $Y$ 为不放回时的成功总数。第一次取到标 $1$ 的概率为 $1/2$，在此条件下，剩余三枚球只有一枚标 $1$，故
$$
P(Y=2)=\frac12\cdot\frac13=\frac16.
$$
同理，先取到标 $0$ 再取到标 $0$ 的概率为 $P(Y=0)=1/6$，因此 $P(Y=1)=2/3$。于是
$$
\mathbb E Y=0\cdot\frac16+1\cdot\frac23+2\cdot\frac16=1,\qquad
\operatorname{Var}(Y)=1^2\cdot\frac16+0^2\cdot\frac23+1^2\cdot\frac16=\frac13.
$$
不放回时，第二次取到标 $1$ 的边缘概率仍为 $(1/2)(1/3)+(1/2)(2/3)=1/2$，但已知第一次取到标 $1$ 后，这一概率变成 $1/3$。因此，两次抽取具有相同的成功边缘概率，但不满足独立性。

放回并独立均匀抽取时，总数服从 $\mathrm{Bin}(2,1/2)$，在 $0,1,2$ 处的点概率依次为 $1/4,1/2,1/4$。均值仍为 $1$，方差变为 $2(1/2)(1/2)=1/2$。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 写 $q=1-p$。当 $1\le k<N$ 时，$K=k$ 要求前 $k-1$ 次失败而第 $k$ 次成功。要有 $K=N$，只需前 $N-1$ 次失败，最后一次的结果不影响停止时刻。因此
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
未出现成功的事件为 $N$ 次试验均失败，其概率为 $q^N$。该事件包含于 $\{K=N\}$ 中，所以只要 $q^{N-1}>0$，所求条件概率就是 $q^N/q^{N-1}=q$。

若 $p=0$，必做满 $N$ 次且全部失败。若 $p=1$，第一次就成功，$K=1$；此时只有 $N=1$ 才能对“做满 $N$ 次”取条件，条件失败概率为零。若 $N=1$，无论 $p$ 取何值，空的失败事件交集是全样本空间，故 $K=1$ 且失败概率为 $q$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 令 $a_m=P(W>m)$，并记 $q=a_1$。因为 $W$ 几乎必然取正整数值，$a_0=1$。若 $a_m>0$，在题设中取 $r=1$，得到 $a_{m+1}/a_m=q$。若 $a_m=0$，由于 $\{W>m+1\}\subseteq\{W>m\}$，也有 $a_{m+1}=0$。所以不论尾概率是否为零，递推式 $a_{m+1}=q a_m$ 都成立，进而 $a_m=q^m$。

另一方面，$a_m=1-\sum_{k=1}^m P(W=k)$ 趋于零，因为这些正整数点的概率总和为 $1$。故 $q<1$。令 $p=1-q=P(W=1)$，则 $0<p\le1$，且对 $k\ge1$，
$$
P(W=k)=a_{k-1}-a_k=q^{k-1}(1-q)=q^{k-1}p.
$$
因此 $W\sim\mathrm{Geom}(p)$。其中 $q=0$ 对应 $p=1$，即 $W=1$ 的概率为 $1$；此时所有后续尾概率为零，推导未对零概率事件作条件化。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答。** 由命题 4.2，表中总质量为 $8a=1$，故 $a=1/8$。按行、列求和，得到
$$
(p_X(0),p_X(1))=(3/8,5/8),\qquad
(p_Y(0),p_Y(1),p_Y(2))=(1/2,1/2,0).
$$
按定义 4.4，将 $Y=1$ 列的联合概率质量分别除以 $1/2$，得到 $X$ 在 $0,1$ 上的条件质量 $(1/2,1/2)$。将 $X=0$ 行的联合概率质量分别除以 $3/8$，得到 $Y$ 在 $0,1,2$ 上的条件质量 $(1/3,2/3,0)$。

由于 $p_{X\mid Y}(0\mid 1)=1/2\ne 3/8=p_X(0)$，由命题 4.7，$X,Y$ 不独立。给定 $Y=2$ 的分母为零，由定义 4.4，不能从这张表得到该条件分布。这与 $p_{Y\mid X}(2\mid 0)=0$ 不同：后者的条件事件有正概率。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答。** 由命题 4.2，$X=1$ 行的总质量是 $1/2$，所以 $p_{X,Y}(1,0)=1/2-t$。同理，$Y=1$ 列给出 $p_{X,Y}(0,1)=2/3-t$。总质量为 $1$，于是联合表为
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

**练习 4.3 解答。** 各联合概率质量候选项均非负。固定 $i\ge1$，用几何级数求行和：
$$
\sum_{j=i}^{\infty}2^{-(j+1)}=2^{-i}.
$$
再对 $i$ 求和得到 $1$，故按命题 4.2，该表确实定义联合概率质量函数，且 $p_X(i)=2^{-i}$。固定 $j\ge1$，该列恰有 $j$ 个相同的非零项，所以 $p_Y(j)=j2^{-(j+1)}$。

每个这样的 $j$ 都有正质量，故由定义 4.4，$X$ 在给定 $Y=j$ 时等可能取 $1,\ldots,j$，各有质量 $1/j$。其均值为 $(j+1)/2$，因为把 $i$ 换成 $j+1-i$ 不改变这个平均数，而两数之和恒为 $j+1$。为验证定义 4.8 的可积性条件，用命题 4.2 证明中的非负项分组规则，有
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

**练习 4.4 解答。** 给定条件分组，记每次试验出现正面的条件概率为 $q$。由题设的组内独立性，零次、一次、两次正面的概率分别为 $(1-q)^2,2q(1-q),q^2$；恰好一次正面来自两个互斥的次序。按定义 4.8，条件期望为 $2q(1-q)+2q^2=2q$，条件二阶矩为 $2q(1-q)+4q^2$。在定理 4.11 的条件方差定义中展开平方，用条件质量和为 $1$，得到条件方差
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

未指定硬币类型时，对任一次投掷应用全概率公式，得到正面概率 $\frac12\cdot\frac14+\frac12\cdot\frac34=1/2$。但由定义 4.4 乘回各组概率，再对两组相加，两次都为正面的概率是
$$
\frac12\left(\frac14\right)^2+\frac12\left(\frac34\right)^2
=\frac5{16}\ne\frac14.
$$
该联合概率不等于两个边缘正面概率的乘积，故由命题 4.7，两次结果在不指定硬币时不独立。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答。** 固定 $y\in B_+$，把 $x-a(y)$ 写成 $(x-m(y))+(m(y)-a(y))$，展开平方。由定义 4.8 和定义 4.4，$\sum_x (x-m(y))p_{X\mid Y}(x\mid y)=0$，所以交叉项在该组内的平均为零。剩下两项的组内平均是 $v(y)+(m(y)-a(y))^2$。按 $p_Y(y)$ 对各组条件均值加权求和。由定义 4.4，每项的权重恢复为联合概率质量；由命题 4.2 截去全为零的列不影响总和。于是
$$
\begin{aligned}
\mathbb E[(X-a(Y))^2]
&=\sum_{y\in B_+}p_Y(y)\bigl[v(y)+(m(y)-a(y))^2\bigr]\\
&=\mathbb E[v(Y)]+\mathbb E[(m(Y)-a(Y))^2],
\end{aligned}
$$
最后一个等号由定理 4.10 证明中的有限取值函数期望公式得到。

第二项是非负加权平方和，且每个列出的权重都为正。因此最小误差为 $\mathbb E[v(Y)]$，达到最小值的充要条件是 $a(y)=m(y)$ 对每个 $y\in B_+$ 成立。零概率处的 $a(y)$ 可以任意选取。

若估计量限制为常数 $c$，令 $\mu=\mathbb E X$。由定理 4.10，$\mathbb E[m(Y)]=\mu$，故展开平方得到
$$
\mathbb E[(m(Y)-c)^2]=\operatorname{Var}(m(Y))+(\mu-c)^2.
$$
所以最优常数是 $\mu$，最小误差是 $\mathbb E[v(Y)]+\operatorname{Var}(m(Y))=\operatorname{Var}(X)$，最后一步用的是定理 4.11。两种最小误差相同，当且仅当 $\operatorname{Var}(m(Y))=0$，也就是每个正概率组的均值都等于 $\mu$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 样本均值等于 $3/2$，当且仅当两个观测值之和为 $3$。在给定的取值集合中，只有 $(0,3)$ 和 $(3,0)$ 符合。用定义 5.2 的乘积式求各向量的概率，再对两个互斥事件求和：
$$
\mathbb P_\theta(\overline X=3/2)=2(1-\theta)\frac{\theta}{2}=\theta(1-\theta).
$$

单次观测的期望为 $1\cdot\theta/2+3\cdot\theta/2=2\theta$。由命题 5.6，$\mathbb E_\theta[\overline X]=2\theta$，所以用它估计 $\theta$ 的偏差是 $\theta$。要使 $U=c\overline X$ 对每个 $\theta$ 都无偏，须有 $2c\theta=\theta$，故 $c=1/2$。

单次观测的二阶矩为 $1^2\cdot\theta/2+3^2\cdot\theta/2=5\theta$。展开方差定义中的平方，得 $\sigma_\theta^2=5\theta-4\theta^2$。由于 $U-\theta=(\overline X-2\theta)/2$，再用命题 5.6 中 $n=2$ 时的方差公式，
$$
\operatorname{MSE}_\theta(U)=\frac14\operatorname{Var}_\theta(\overline X)
=\frac{5\theta-4\theta^2}{8}.
$$
观测值为 $(0,3)$ 时，$\overline X=3/2$，故估计量 $U$ 的观测值为 $3/4$。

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
当 $p=1/2$ 时，$r\in[0,1/2]$，上式等于 $r/2$。两个端点分别给出 $0$ 和 $1/4$。相比之下，独立时 $r=1/4$，均方误差是 $1/8$。因此，边缘分布相同不足以确定样本均值的均方误差。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 将例题 5.10 中的两个均方误差相减，用平滑估计的均方误差减去样本比例的均方误差，得
$$
\begin{aligned}
\operatorname{MSE}_p(\widetilde p)-\operatorname{MSE}_p(\widehat p)
&=\frac{n(1-2p)^2-(4n+4)p(1-p)}{n(n+2)^2}\\
&=\frac{(2n+1)(1-2p)^2-(n+1)}{n(n+2)^2}.
\end{aligned}
$$
第二步用了 $4p(1-p)=1-(1-2p)^2$。分母为正，故平滑估计的均方误差严格较小，当且仅当 $(1-2p)^2<(n+1)/(2n+1)$。令 $d=\sqrt{(n+1)/(2n+1)}$。由于 $n\ge1$，有 $0<d<1$，故平滑估计的均方误差严格较小的参数范围为
$$
\frac{1-d}{2}<p<\frac{1+d}{2}.
$$
在这一区间的两个端点，两个均方误差相等；在 $[0,1]$ 内其余的 $p$ 处，样本比例的均方误差严格较小。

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

**练习 6.1 解答。** 由定义 6.2，$f$ 非负，且总积分为
$$
c\int_0^1 x\,dx+c\int_1^2(2-x)\,dx=\frac c2+\frac c2=c.
$$
故满足密度归一化条件的唯一常数为 $c=1$。由命题 6.5，当 $0<t<1$ 时，由分布函数的积分表示得到 $F_X(t)=\int_0^t x\,dx=t^2/2$；当 $1\le t<2$ 时，使用右尾概率计算更为直接：
$F_X(t)=1-\int_t^2(2-x)\,dx=1-(2-t)^2/2$。因此分布函数为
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

原来的密度在 $1$ 连续，故由命题 6.5，$F_X'(1)=f(1)=1$。修改单点的密度值不改变任何积分，因此 $F_X$ 不变，导数仍为 $1$。改后的密度在 $1$ 不连续，不能据局部连续性条件下的导数公式将新密度值 $7$ 认作分布函数的导数。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 由命题 6.5，单点概率等于该点分布函数的跳跃量。因此
$$
\mathbb P(X=0)=F_X(0)-F_X(0-)=\frac14,\qquad
\mathbb P(X=1)=F_X(1)-F_X(1-)=1-\frac34=\frac14.
$$
而 $\{X<1\}$ 是 $\{X\le0\}$ 和 $\{0<X<1\}$ 的不交并，所以
$$
\mathbb P(0<X<1)=F_X(1-)-F_X(0)=\frac34-\frac14=\frac12.
$$
在 $(0,1)$ 上，导数是 $1/2$；在 $(-\infty,0)$ 和 $(1,\infty)$ 上，导数是 $0$。无论给 $0,1$ 处指定什么有限非负值，这个函数的积分仍只有 $1/2$，不满足定义 6.2。事实上，$X$ 在两个端点都有正概率，由命题 6.3 可知该分布不存在概率密度。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 非负性要求 $c\ge0$。由定义 6.1，
$$
\int_0^1 cx^{-1/2}\,dx
=\lim_{\varepsilon\downarrow0}2c(1-\sqrt{\varepsilon})=2c,
$$
故 $c=1/2$。由命题 6.5，对 $0<t<1$，在 $\varepsilon$ 至 $t$ 的区间上积分，再令 $\varepsilon\downarrow0$，得到 $F_X(t)=\sqrt t$。完整的分布函数是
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

**练习 6.4 解答。** 由例题 6.10，$\mathbb P(X>s)=e^{-\lambda s}>0$。前文条件概率的比值公式要求条件事件 $B$ 满足 $\mathbb P(B)>0$，此时 $\mathbb P(A\mid B)=\mathbb P(A\cap B)/\mathbb P(B)$。这里 $t\ge0$，所以 $\{X>s+t\}\subseteq\{X>s\}$，从而
$$
\mathbb P(X>s+t\mid X>s)
=\frac{e^{-\lambda(s+t)}}{e^{-\lambda s}}
=e^{-\lambda t}.
$$
上述条件尾概率仅依赖剩余等待阈值 $t$，不依赖已等待时间 $s$，即指数分布的无记忆性。

取 $s=2$、$t=4$，得到 $e^{-4\lambda}=1/4$，故 $\lambda=(\ln 4)/4$。由例题 6.10，$\mathbb EX=1/\lambda=4/\ln 4$。若改用条件 $X=s$，命题 6.3 给出 $\mathbb P(X=s)=0$，所以比值公式在这个条件下不能使用。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 因 $p>1$，$f_p$ 非负。对 $q=0,1,2$ 以及 $T>1$，由定积分计算得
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
要求它不超过 $0.05=1/20$，等价于 $n\ge 50000/9$。因此该上界给出的最小整数门槛是 $n_0=5556$。对每个 $n\ge5556$ 和每个 $p\in[0,1]$，所要求的概率保证都成立。这是由所用概率不等式导出的充分样本量界，并不一定等于满足真实概率约束的最小样本量。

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

在分布函数的间断点 $0$ 处，当 $n\ge2$ 时，从 $-1$ 移动得到的值仍小于 $0$，从 $1$ 移动得到的值仍大于 $0$。从 $0$ 移动得到的值则在 $n$ 为奇数时小于 $0$，在 $n$ 为偶数时大于 $0$。所以 $F_{Y_n}(0)$ 在这些奇数项上是 $2/3$，在偶数项上是 $1/3$，不收敛。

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
两段的长度都是 $1/n$，所以按 $U$ 的均匀密度计算，这两个事件的概率都为 $1/n$。由于 $0<U<1$，$R_n,S_n$ 不取网格以外的值。二者各个网格点的概率质量相同，故同分布。由例 8.7 对这组网格概率的计算，$S_n\xrightarrow{\mathrm d}U$。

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
这些分点严格递增：它们的函数值严格递增，而 $F$ 非降。由定义 8.5，在每个 $t_j$ 都有 $F_n(t_j)\to F(t_j)$。门槛只有有限多个，故存在同一个 $N$，使得当 $n\ge N$ 时，每个 $j$ 都满足 $|F_n(t_j)-F(t_j)|<1/m$。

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
等式对每个实数 $t$ 都成立。因此，和的特征函数等于各边缘特征函数的乘积并非独立性的充分条件。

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
二阶矩的主要贡献集中于概率趋于零的事件 $\{S_n\ge1\}$。这些事件的概率趋于零，却仍能维持标准化变量的方差为一。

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
它在 $p=1/4$ 和 $p=3/4$ 时分别为 $1/10$ 和 $9/10$。所以 $Q$ 不充分。例如，若尝试把估计量 $\mathbf 1\{X_1=X_2=1\}$ 在 $Q=0$ 时换作它的条件平均，就要用到未知的 $p$。这并不排除部分估计量的条件期望与参数无关，但不存在适用于任意估计量的统一、与参数无关的条件分布。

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
经条件化后，估计量的方差减少 $\tfrac23 p^2(1-p)$，在 $0<p<1$ 时严格减少。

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

只知道成功总数为 $1$ 时，似然是这两个互斥记录的概率和 $p+p^2-2p^3$。其导数 $1+2p-6p^2$ 有一负一正两个根，正根为 $(1+\sqrt7)/6$，位于 $(0,1)$。导数在它左侧为正、右侧为负，因此该根是唯一最大点。合并观测后的似然是相应记录概率之和；最大化该函数通常不同于对完整样本的极大似然估计值作平均。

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

在某个固定参数 $\theta$ 下，式（12.5）要求三值恰为 $(2-\theta,-\theta,\theta)$；例如第三个结果的得分为零，估计量在该结果上的取值应为 $\theta$。因此某条规则能在一个参数值取等，当且仅当 $a\in(0,1)$，取等点为 $\theta=a$。不同的参数点所需的 $a$ 不同，不存在处处取等的单一无偏规则。还可用式（12.1）验算差值：将 $T(X)-\theta-U_\theta(X)/I_X(\theta)$ 平方取期望，得到 $\operatorname{Var}_\theta(T(X))-1/I_X(\theta)$；这个括号在每种结果上的平方都为 $(a-\theta)^2$。因此实际方差等于 $2\theta(1-\theta)+(a-\theta)^2$。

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
对 $g(\theta)=p(\theta)$，将 $g'(\theta)=1/(1+\theta)^2$ 代入式（12.4），得到 $\theta/[n(1+\theta)^2]$ 的方差下界。样本比例的期望是 $p(\theta)$，其方差 $p(\theta)(1-p(\theta))/n$ 正等于该下界。在重参数化时，信息与估计目标的导数均按相应参数变换，所得目标的方差下界保持一致。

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
每份位于支撑内部的样本，其联合密度在参数的一个小邻域中恒为 $1$，但联合支撑 $(\theta,\theta+1)^n$ 本身会移动。式（12.1）的有限正支撑假设不成立。事实上，这个无偏规则的期望为 $\theta$，对参数的导数是 $1$；若不检验正则性条件而直接代入支撑内部的零得分，则会错误地得到 $0$。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 以成功概率 $p$ 为参数时，伯努利观测的两个得分是 $1/p$ 和 $-1/(1-p)$，分别以概率 $p$ 和 $1-p$ 取到。其二阶矩为 $1/[p(1-p)]$。改用 $\theta$ 后，普通链式法则把得分乘上 $p'_\theta=2\theta$，因此
$$
I(\theta)=\frac{4\theta^2}{p_\theta(1-p_\theta)}.
$$
两个指定真值均非零且 $0<p_\theta<1$，故信息均正。可是 $p_{1/4}=p_{-1/4}=5/16$，所以在两个真值下，每一个样本量的联合分布都相同。取分别以 $\pm1/4$ 为中心、半径 $1/8$ 的两个邻域，它们互不相交。若同一估计量序列在两个真值处都相合，同一个样本分布下落入两个邻域的概率就都趋于 $1$，矛盾。

在这个模型中，似然仍对 $\theta$ 连续并在紧区间 $K$ 上取到最大值。极大似然估计值存在并不保证参数可识别；信息为正只说明在某个真值附近参数的微小改变会改变分布，不能排除远处还有相同分布。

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
两种区间的半宽之比等于 $\sqrt{\widehat I_n/\widetilde I_n}=\sqrt{n/(2M_n)}=\sqrt{5/4}$。这份样本的实际读数比例 $32/80$ 低于设计的 $1/2$，基于观测信息的区间半宽较大；按例题的 $c\approx1.96$，两条半宽都小于 $0.17$，从 $5/8$ 向两侧展开都不会碰到 $K$ 的边界。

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
第二个等号成立是因为所比较的阈值严格位于 $a$ 与 $b$ 间，截断不改变比例在门槛的哪一侧。因此在 $y>0$ 处，分布函数趋于 $\Phi(y)$；在 $y<0$ 处，分布函数为零。这给出 $W_n\xrightarrow{\mathrm d}\max\{0,G\}$，因为已覆盖极限分布函数的全部连续点。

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

对任意固定 $M>0$，事件 $\{|\sqrt n\widehat\theta_n|\le M\}$ 等于 $\{|n^{1/6}\widehat\theta_n|\le M/n^{1/3}\}$。对任意 $\varepsilon>0$，充分大的 $n$ 使后一个事件包含在 $\{|n^{1/6}\widehat\theta_n|\le\varepsilon\}$ 内。取概率的上极限，再令 $\varepsilon\downarrow0$，由 $\sqrt[3]{G/2}$ 在零处没有原子可知原事件概率趋于零。故按样本量平方根标准化后的序列不具有有限的正态极限。这是本模型在零信息点的具体结论，不是所有零信息模型都有 $n^{1/6}$ 尺度。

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

**练习 14.2 题解。** 经一一的参数变换后，原假设位置对应同一分布，整个参数区间遍历的也仍是同一组分布。原假设似然与最大似然分别不变，故似然比严格不变。内点处的得分按链式法则乘上 $\mathrm d\theta/\mathrm d\eta=1/f'(\theta)$，信息则乘上这个因子的平方。在原假设点，得分统计量的分子与分母恰好乘上同一个正数，故也严格不变。

Wald 使用的是原假设值与估计值之间的有限差，而不是在同一点的微分。对伯努利模型，以 $p$ 为参数时，$I(p)=1/[p(1-p)]$。以 $\eta$ 为参数时，$\mathrm dp/\mathrm d\eta=p(1-p)$，所以信息为 $p(1-p)$。取题给的两点，$p$ 的距离为 $1/4$，$\eta$ 的距离为 $\log 3$。于是两个 Wald 统计量分别为 $n/4$ 和 $n(\log 3)^2/4$，不同。渐近等价不蕴含有限样本参数化不变性。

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
$h=0$ 时回到原假设的校准；$h\ne0$ 时这是局部备择下的极限功效，不等于固定备择下功效趋于 $1$ 的结论。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 记 $d_n=\widehat p_n-a\ge0$、$v=a(1-a)$。第十三章练习 13.4 已证明 $\sqrt{n/v}\,d_n\xrightarrow{\mathrm d}\max\{0,G\}$。在样本比例 $s_n=\overline X_n$ 小于 $b$ 的事件上，$d_n=\max\{0,s_n-a\}$；由弱大数定律，这个事件的概率趋于 $1$。因为 $a$ 位于 $(0,1)$，伯努利对数似然在 $a$ 附近可微。平均对数似然在 $a$ 的导数是 $(s_n-a)/v$，所以在该事件上 $\ell_n'(a)d_n=d_n^2/v$，包括 $d_n=0$ 时。这里没有假定最大点处的导数等于零。

沿从 $a$ 到 $a+d_n$ 的线段，二阶导数为 $-s_n/p^2-(1-s_n)/(1-p)^2$，它在这条线段上一致依概率趋于 $-1/v$，因为 $s_n\to a$、$d_n\to0$ 且 $0<a<1$。积分展开后，
$$
T_{\mathrm{LR},n}
=2n\ell_n'(a)d_n+n d_n^2[-1/v+o_{\mathbb P}(1)]
=\frac{n d_n^2}{v}+o_{\mathbb P}(1).
$$
最后一步用的是 $nd_n^2$ 有概率界，异常事件概率趋于零。对正门槛 $t>0$，$(\max\{0,G\})^2$ 的分布函数是 $\Phi(\sqrt t)$，对负门槛为 $0$，而在零上有 $1/2$ 的质量。由同样的成平方与概率夹逼，似然比统计量收敛到这一分布，即一半集中在 $0$、一半为 $\chi^2_1$ 的混合。对 $c>0$，使用 $c^2$ 的误拒概率趋于 $1-\Phi(c)=\alpha/2$。该混合极限针对本题的一维单边边界模型，不能直接推广至其他边界约束。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 题解。** 原假设计数为 $(30,20,10)$，故
$$
Q_n=\tfrac{36}{30}+\tfrac{36}{20}=3,\qquad
G_n=2\big(24\log(4/5)+26\log(13/10)\big).
$$
自由度为 $3-1=2$，不是三格的数量。两个独立标准正态的联合密度在极坐标下为 $(2\pi)^{-1}e^{-r^2/2}r$，所以 $\chi^2_2$ 的上尾为
$\int_{\sqrt t}^\infty e^{-r^2/2}r\,dr=e^{-t/2}$（$t\ge0$）。因此 Pearson 的近似上尾概率为 $e^{-3/2}\approx0.223$。该数值为卡方渐近尾概率，不是有限样本多项分布的精确尾概率。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 题解。** 若正面数为 $K$，原假设的两格期望均为 $2$，所以 $Q_4=(K-2)^2$。观察到 $K=4$，统计量为 $4$，同样或更极端的只有 $K=0,4$，每个的概率是 $2^{-4}$。精确尾概率为 $1/8$。由于这是统计量可能取得的最大值，对其余 $K$ 来说尾部还会加入一些概率，故最小可得的精确尾概率已经大于 $0.05$；这个不随机化检验不会拒绝任何样本。不能用离散统计量的连续近似来判定这里一定能实现恰好 $0.05$ 的拒绝率。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 题解。** 第三格在原假设下的期望为零，Pearson 公式的第三个分母因此为零；第十五章的投影也用到了 $D^{-1/2}$，不能在含零对角元时作同一计算。若第三格确实没有观测，该格在此原假设下本来就不可能出现，剔除这个结构零，按其余两个正概率格检验，渐近自由度为一。若第三格有正计数，整个样本在这个明确给定的原假设下概率为零，可以直接拒绝。对零概率添加任意正的修正项会改变原假设，不能保持原假设下的检验解释。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 题解。** $h$ 的坐标之和为零；依式（15.5）得
$$
\lambda=\frac1{1/2}+\frac{1/4}{1/3}+\frac{1/4}{1/6}
=2+\frac34+\frac32=\frac{17}4.
$$
自由度仍为二。将 $h$ 换成 $-h$，平移长度不变，且中心高斯 $G$ 在子空间中与 $-G$ 同分布，所以 $\|G+D^{-1/2}h\|^2$ 和 $\|G-D^{-1/2}h\|^2$ 同分布。平方范数的分布不依赖于平移向量的符号，但相对于原假设，非中心参数为正而非零；例如极限分布的均值增加了 $\lambda$，并没有回到中心卡方。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 题解。** 记稀有格计数为 $K_n\sim\mathrm{Binomial}(n,1/n)$。对每个固定非负整数 $j$，$\binom nj n^{-j}(1-1/n)^{n-j}\to e^{-1}/j!$，这些极限之和为一，故 $K_n\Rightarrow K\sim\mathrm{Poisson}(1)$。稀有格的期望是 $1$，另一个格的期望为 $n-1$，两个残差分别为 $K_n-1$ 与 $1-K_n$，于是
$$
Q_n=(K_n-1)^2\left(1+\frac1{n-1}\right)\Rightarrow(K-1)^2.
$$
此分布在零点有质量 $e^{-1}$，而 $\chi^2_1$ 没有原子，所以不能用定理 15.1。本题不满足定理 15.1 的固定正概率假设：三角阵列的原假设格概率趋零，且该格的期望计数始终没有增加。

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
它的行和、列和均为零，处于交互方向上。其平方范数为 $4$；原矩阵的平方范数为 $16+0+4+4=24$。被消去的平方范数来自行、列边际拟合方向，不计入检验独立性的交互残差。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 题解。** $n=6,R=3,C=4$，左上格可能为 $1,2,3$。条件权重分别为 $\binom31\binom33=3$、$\binom32\binom32=9$、$\binom33\binom31=3$，总数 $\binom64=15$，所以概率依次为 $1/5,3/5,1/5$。观测值 $3$ 的向上尾是 $1/5$；按质量排序，$1$ 与 $3$ 同等极端，双侧值 $2/5$。拟合表为 $\begin{pmatrix}2&1\\2&1\end{pmatrix}$，四格残差绝对值均为一，故 Pearson 统计量为 $1/2+1+1/2+1=3$。统计量的取值 $3$ 应与尾概率区分；通过卡方分布给的上尾是渐近近似，而 $1/5,2/5$ 是这两种条件排序下的精确值。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 题解。** 若总体独立，那么第 $(2,2)$ 格概率必为第二行概率与第二列概率之积，因两者严格为正，这个乘积严格为正。设计却规定这一格不可能发生，故该独立模型与观测机制矛盾，不能从满表的卡方自由度简单减一个数来解决。普通观测表的 $N_{22}=0$ 不意味着总体概率为零，例如真概率 $p>0$ 下恰没看到的概率是 $(1-p)^n$。只要拟合边际为正，该格仍有正期望，Pearson 偏差项有效，故不能直接删除该格的残差平方项。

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
条件均值为 $R\theta=RC/n$，因此条件标准化偏差平方等于 $(n-1)Q_n/n$。虽然两种标准化仅相差一个趋于一的系数，小样本的条件分布仍然是离散的，不能据此说与连续的卡方尾概率完全一致。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 解。** 第一组占第 $3,5$ 名，所以 $W=8$、$U=W-2\cdot3/2=5$。在 $\binom52=10$ 个等概率名次对中，名次和至少 $8$ 的只有 $(3,5)$ 和 $(4,5)$，所以单侧 $p=2/10=1/5$。无并列方差是 $2\cdot3\cdot6/12=3$。尾概率包含统计量等于观测值的全部分配。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 解。** 合并槽的名次为 $(1,3,3,3)$；第一组占两个 $3$，所以 $W=6$、$U=3$。在 $\binom42=6$ 个分配中，选两个 $3$ 的有 $\binom32=3$ 个，均产生最大值 $U=3$；另三种各选 $1$ 和一个 $3$，得 $U=1$。因此右尾 $p=1/2$，条件方差是 $(3-2)^2/2+(1-2)^2/2=1$。用命题 17.3 合并名次的中心化平方和 $3$ 乘以 $4/(4\cdot3)$，也给出 $1$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 解。** 六个名次对依次为 $(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)$。名次和分别为 $3,4,5,5,6,7$，所以 $U=0,1,2,2,3,4$，每个名次对的概率都是 $1/6$，而 $U=2$ 的概率是 $2/6$。可交换性保证组标签分配等可能，并不保证统计量的不同取值等可能。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 解。** $mn/2=3$，观测 $U=5$ 离中心 $2$，因此双侧事件为 $U\le1$ 或 $U\ge5$。前者由名次对 $(1,2),(1,3)$ 产生，后者由 $(3,5),(4,5)$ 产生，总概率为 $4/10=2/5$。如果在看到偏离方向后再报告较小的单侧 $p$，则实际拒绝域包含两个方向的拒绝事件，不能继续沿用预先固定的单侧检验水平。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 解。** 两个总体都有正好一半概率落在零以下，且各自在零左右任意小邻域都有正质量，所以各自的中位数都是 $0$。若 $X>0>Y$，比较结果必为第一组取值较大，该符号组合的概率为 $1/4$；符号组合相反时，第一组取值一定较小。当两者同为正时，比较 $(0,3)$ 上均匀与 $(0,1)$ 上均匀，胜率为 $\int_0^1(1-y/3)\,dy=5/6$；同为负时，把两者取相反数并反转不等号，仍是 $5/6$。所以
$$
\mathbb P(X>Y)=\frac14+2\cdot\frac14\cdot\frac56=\frac23.
$$
两总体连续，平局概率为零；因此中位数相同不蕴含成对比较概率等于一半。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**练习 18.1 解。** $16$ 个等概率符号向量中，只有全正时得到 $10$，只有全负时得到 $-10$。因此右尾 $p=1/16=0.0625$，按绝对值的双侧 $p=2/16=0.125$。两个值都超过 $0.05$，故不能拒绝；四个正向差不足以使该设计的精确随机化尾概率小于 $5\%$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**练习 18.2 解。** 对绝对差 $(2,1,3)$ 枚举符号，所有和为 $6,4,2,0,0,-2,-4,-6$，每个符号向量概率 $1/8$。观测和是 $4$，右尾包含 $4,6$，所以 $p=2/8=1/4$；双侧还包含 $-4,-6$，故 $p=4/8=1/2$。统计量取零的两种符号分配应分别纳入参考分布。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**练习 18.3 解。** 非零绝对差是 $3,1$，四种符号和为 $4,2,-2,-4$。每种非零部分配置和另两对的四种零差符号搭配，在原 $16$ 个分配中占 $4$ 个。观测和为 $2$，故右尾概率 $8/16=1/2$；观察的绝对值为 $2$ 而四种和都满足绝对值至少 $2$，故双侧 $p=1$。零差不改变统计量，但相应实验对的两个分配仍须分别计入完整参考空间。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**练习 18.4 解。** $B=19$ 且零次达到时，公式为 $(1+0)/(19+1)=0.05$，正好达到通常以 $p_B\le\alpha$ 为拒绝条件的 $5\%$ 门槛。若只有 $B=9$，最小可能值为 $1/(9+1)=0.1$，所以不可能达到 $0.05$。两种情形不能解释为完整枚举的精确尾概率分别等于 $0.05$ 或 $0.1$，只是抽样尾秩的分辨率。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**练习 18.5 解。** 每个差值的均值为 $(-1)0.9+9(0.1)=0$。五个值全为 $-1$ 的概率是 $0.9^5=0.59049$。在这一事件上固定五个绝对差为 $1$ 再翻号，观测和 $-5$ 是唯一最小值；错误采用公平符号参考分布将得到左尾 $p=1/32<0.05$，所以真实拒绝概率至少 $0.59049$。均值约束允许许多负小值被少数正大值抵消，完全无法保证给定绝对差之后的符号公平。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1 解答。** 新读数标准误为 $s\sqrt{1+1/n}=\sqrt{(5/2)(6/5)}=\sqrt3$，故预测区间是 $4\pm2.776\sqrt3\approx[-0.81,8.81]$。估计均值时标准误为 $s/\sqrt n=1/\sqrt2$，半宽约为 $1.96$。两半宽的比为 $\sqrt{n+1}=\sqrt6$，因为预测误差多了一份新观测自身的方差，而不是自由度变少了。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2 解答。** $\nu S^2=45$，故区间为 $[45/12.833,45/0.831]\approx[3.51,54.15]$。两个端点均为正，分别取正平方根即得 $\sigma$ 的区间，约为 $[1.87,7.36]$。平方根严格递增，所以包含 $\sigma^2$ 的事件与变换后包含 $\sigma$ 的事件相同。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3 解答。** 四个差值的平均是 $1$；偏差为 $-2,-1,1,2$，平方和为 $10$，故 $s_D^2=10/3$。区间为 $1\pm3.182\sqrt{5/6}\approx[-1.90,3.90]$。独立观测单位为对象，每个对象提供一个配对差值；估计差值均值占用一个自由度，故样本方差的自由度为三。同一对象的两个原始观测不能视为两组独立样本。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4 解答。** 独立性与非负性给 $\mathbb ET_\nu^2=\nu\mathbb EZ^2\,\mathbb E(1/Q)=\nu\mathbb E(1/Q)$。用 $\chi_\nu^2$ 密度积分：
$$
\mathbb E(1/Q)
=\frac{1}{2^{\nu/2}\Gamma(\nu/2)}
\int_0^\infty q^{\nu/2-2}e^{-q/2}\,dq .
$$
当 $\nu>2$，代 $r=q/2$ 得 $\Gamma(\nu/2-1)/(2\Gamma(\nu/2))=1/(\nu-2)$，所以二阶矩为 $\nu/(\nu-2)$。当 $0<\nu\le2$，积分在零端发散，二阶矩无限。该二阶矩的计算不要求均值存在。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5 解答。** 方差估计为零当且仅当所有观察取相同值，即全为 $+1$ 或全为 $-1$，因此概率为 $2(1/2)^n=2^{1-n}$。总体均值零、方差一，在上述事件上，原枢轴分子非零而分母为零，故无法得到有限的 $t_{n-1}$ 随机变量值。相反，正态样本的非退化卡方统计量几乎必然为正，因此该枢轴分布不适用于此离散模型。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解答。** 自由度为 $5,3$，合并方差 $(5\cdot4+3\cdot9)/8=47/8$。标准误为 $\sqrt{(47/8)(1/6+1/4)}=\sqrt{235/96}$，约为 $1.565$。估计差为 $3$，95% 区间是 $3\pm2.306\sqrt{235/96}\approx[-0.61,6.61]$。该置信区间在两组正态样本相互独立且总体方差相等的模型下具有精确覆盖率。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解答。** 两参数相等的 $F_{5,5}$ 与其倒数同分布，因此下分位数约为 $1/7.146$。方差比区间约为 $[4/7.146,4\cdot7.146]=[0.560,28.584]$。区间包含 $1$ 表示未由该区间排除等方差假设，但区间同时包含多种不等于一的方差比，不能据此证明等方差。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解答。** $\widehat a_1=4/6=2/3$、$\widehat a_2=9/4$，所以 $\widehat V=35/12$。分母为 $(2/3)^2/5+(9/4)^2/3=1279/720$，故 $\widehat\nu=6125/1279\approx4.79$。一般记 $\nu_{\min}=\min(\nu_1,\nu_2)$，则 $\sum_i\widehat a_i^2/\nu_i\le(\sum_i\widehat a_i)^2/\nu_{\min}$，给下界。对 $\sum_i(\widehat a_i/\sqrt{\nu_i})\sqrt{\nu_i}$ 应用柯西–施瓦茨不等式得上界。上界恰当 $\widehat a_i/\nu_i$ 两组相等时取到，亦即两项分别与其自由度成比例。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解答。** 令 $\widehat\sigma_1^2=(\nu_1 S_1^2+\nu_2 S_2^2/c)/(\nu_1+\nu_2)$。它除以 $\sigma_1^2$ 后是 $(Q_1+Q_2)/(\nu_1+\nu_2)$，因为 $S_2^2/c$ 的总体尺度正是 $\sigma_1^2$。差值分子 $\bar D-d$ 的方差为 $\sigma_1^2(1/n_1+c/n_2)$，并独立于合并方差估计量。因此
$$
\frac{\bar D-d}{\sqrt{\widehat\sigma_1^2(1/n_1+c/n_2)}}\sim t_{\nu_1+\nu_2}.
$$
取 $c=1$ 即为定理 20.1；$c$ 若由数据估出再代入，不能保证该枢轴统计量仍具有上述精确分布。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解答。** 最小差是第一组下端减第二组上端 $8-5=3$，最大差是 $10-2=8$，得到 $[3,8]$。组间独立时两个真均值同时被包含的概率为 $0.975^2=0.950625$，所以差值区间覆盖率至少为此数。若不独立但边缘覆盖仍各为 $0.975$，用失败事件的并集界，交事件概率仍至少 $1-2(0.025)=0.95$。两种结果均为相应区间规则在重复抽样下的覆盖率下界，并非给定观测区间 $[3,8]$ 后真参数的条件概率。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解答。** 高斯指数积分配平方给 $\psi(\theta)=\mu\theta+\sigma^2\theta^2/2$。所以 $\psi'(\theta)=\mu+\sigma^2\theta$，使倾斜均值等于 $a$ 时应取 $\theta=(a-\mu)/\sigma^2>0$。代回给 $I(a)=(a-\mu)^2/(2\sigma^2)$。倾斜后的密度配平方仍为正态，均值变为 $a$，方差不变；也可从 $\psi''(\theta)=\sigma^2$ 看出。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解答。** 新概率 $q$ 按法比改变为 $q/(1-q)=e^\theta p/(1-p)$，故 $e^\theta=4$。代入二元相对熵式，$I(2/3)=(2/3)\log2+(1/3)\log(1/2)=\log2/3$。若 $n$ 不是 $3$ 的倍数，精确比例 $2/3$ 不可能出现，点事件的概率为零；但右尾仍包含实际格点，例如不少于 $\lceil2n/3\rceil$ 次成功，定理 21.1 给整个右尾的有限指数。这两种事件不是同一个估计目标。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解答。** 两总体都在 $[0,1]$ 内，所以 $\bar X_n\ge1$ 当且仅当各项都是一。均匀律没有端点原子，概率为零；Bernoulli 概率为 $p^n$。均匀律对 $\theta>0$ 有 $\theta-\psi(\theta)=\log\theta-\log(1-e^{-\theta})$，趋于无穷；Bernoulli 有 $\theta-\psi(\theta)=-\log(p+(1-p)e^{-\theta})$，递增到 $-\log p$。因此，即使本质上确界相同，其端点事件的指数衰减率也可能不同，具体取决于端点是否具有正概率质量。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解答。** 方差为 $1/4$，$n t_n^2=c^2\sqrt n$，故 $\log\Pr(\bar X_n-1/2\ge c n^{-1/4})=-2c^2\sqrt n+o(\sqrt n)$。当 $t_n=c n^{-1/2}$，$\sqrt n\,t_n=c$ 不发散；中心极限定理表明标准化变量 $2\sqrt n(\bar X_n-1/2)$ 趋于标准正态，因此尾概率趋于 $1-\Phi(2c)$，是固定正数。这里 $\Phi$ 为标准正态分布函数。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解答。** 对 $\varepsilon>0$，有 $c=\Pr(X\ge b-\varepsilon/2)>0$。倾斜分母至少是 $c\,e^{\theta(b-\varepsilon/2)}$，而 $X\le b-\varepsilon$ 部分的分子不超过 $e^{\theta(b-\varepsilon)}$，因此这一部分在倾斜律下概率至多 $c^{-1}e^{-\theta\varepsilon/2}$。其余部分的 $b-X$ 不超过 $\varepsilon$；因 $X$ 有界，先令 $\theta\to\infty$，再令 $\varepsilon\downarrow0$，即得 $\mathbb E_\theta(b-X)\to0$。故目标倾斜均值接近上端点时，相应正倾斜参数趋于无穷。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**练习 22.1 解答。** 四次计数为 $(1,2,1)$，共有 $4!/(1!2!1!)=12$ 种排列，每种排列的概率为 $(1/2)(1/4)^3$，故总概率为 $3/32$。相对熵为 $(1/4)\log(1/2)+(1/2)\log2+(1/4)\log1=(\log2)/4$。于是 $e^{-4D}=1/2$，由命题 22.1 得到双侧界 $1/50\le3/32\le1/2$。本例的有限样本精确概率不同于其指数主项，因为还存在多项式因子的影响。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**练习 22.2 解答。** 取 $f=\mathbf1_A$，指数倾斜在 $A$ 内对各类别施加同一乘数，保持组内相对概率不变。为使组总概率为 $1/2$，将 $A$ 内各类别的概率乘以 $(1/2)/(1/5)=5/2$，补集内各类别的概率乘以 $(1/2)/(4/5)=5/8$。大偏差速率为 $\frac12\log(5/2)+\frac12\log(5/8)=\log(5/4)$。在组总概率相同的约束下，改变组内相对概率的其他经验分布均具有严格较大的相对熵。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**练习 22.3 解答。** 每个观测避开第三类的概率为 $1-p_3$，所以事件概率是 $(1-p_3)^n$。设 $r=(p_1/(1-p_3),p_2/(1-p_3))$；在 $q_3=0$ 时，展开得到 $D(q\|p)=D((q_1,q_2)\|r)-\log(1-p_3)$。第一项非负，且仅在组内按 $r$ 分配时为零，所以最小值 $-\log(1-p_3)$、达点 $(r_1,r_2,0)$。此处指数与直接概率完全吻合。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**练习 22.4 解答。** 单独要求第一类至少为 $2/3$，由类别分组的倾斜，达点为 $(2/3,1/6,1/6)$；第二个事件的达点为 $(1/6,2/3,1/6)$。两事件不相交，因为两个类别不可能同时各占 $2/3$，并且对称性使两支概率相同（交换第一、第二类即可）。因此条件于并事件，每个事件的条件概率恰为二分之一；由命题 22.3，各自条件经验分布集中于其相对熵最小点。给定并事件的极限分布为这两个点质量的等权混合，并不集中于一点。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**练习 22.5 解答。** 奇数 $n$ 时不可能使两个类别的计数均为一半，故概率为零。偶数 $n$ 时该类型等于总体分布，$D=0$，由命题 22.1 得 $1/(n+1)\le\Pr(\widehat p_n=(1/2,1/2))\le1$，故归一化对数概率沿偶数子列趋于零，整列的上极限为零、下极限为负无穷。定理的闭集上界适用于该单点集；该单点集在概率单纯形中不是相对开集，不满足开集下界的条件。

</div>

## 第二十三章　样本均值的经验自助法（Bootstrap）

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1** 经验均值为四，经验方差为 $(4+0+4)/3=8/3$。重抽均值为三个条件独立观测的算术平均，方差为 $(8/3)/3=8/9$。协方差为
$\operatorname{Cov}^*(X_1^*,\bar X_3^*)=\operatorname{Var}^*(X_1^*)/3=8/9$，因为 $X_1^*$ 与另外两次重抽条件独立。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2** 三次重抽中取到 $3$ 的个数 $K\sim\operatorname{Bin}(3,1/3)$，均值 $\bar X_3^*=K$。取 $0,1,2,3$ 的概率依次为 $8/27,12/27,6/27,1/27$。原均值为一，故 $T_3^*=\sqrt3(K-1)$。由 $\mathbb E^*K=1$、$\operatorname{Var}^*(K)=2/3$ 得 $T_3^*$ 的条件均值为零、方差为二，等于原样本经验方差 $(1+1+4)/3$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3** 原表均值为 $1/\sqrt n$，二阶经验矩为一，故经验方差为 $1-1/n$。重抽到那条大记录的次数 $K_n\sim\operatorname{Bin}(n,1/n)$，所以 $T_n^*=K_n-1\Rightarrow\operatorname{Pois}(1)-1$，不趋于正态。这些确定性数据构成三角阵列，并非同一有限方差总体下独立同分布样本序列的前缀。这里最大中心化值除以 $\sqrt n$ 恰为 $1-1/n$，不满足 (23.1) 的小增量性质。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4** 同样的重抽下标给 $\bar Y_n^*=c+d\bar X_n^*$，原表均值也按同样的仿射式变换，所以 $T_{Y,n}^*=dT_{X,n}^*$。重抽标准差满足 $s_{Y,n}^*=|d|s_{X,n}^*$，在非零时标准化量乘 $d/|d|$。因此正比例因子保持标准化量不变，负比例因子使其条件分布关于零反射。若任一重抽标准差为零，则两组重抽标准差均为零，需另行定义标准化比值。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5** 除以 $\sqrt n=10$，下端为 $10-1.7/10=9.83$，上端为 $10-(-1.3)/10=10.13$。这两个分位点描述的是固定数据后的重抽分布；置信区间的覆盖率需按原样本的抽样分布计算。正文只证明基本区间的渐近覆盖率为 $90\%$，并未从该数值证明 $n=100$ 时恰好覆盖 $90\%$。

</div>

## 第二十四章　端点估计与 m-out-of-n 自助法

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1** 对 $0\le x\le n$，上尾是 $(1-x/n)^n$，因此 $95\%$ 分位点解 $(1-x/n)^n=0.05$，即 $n(1-0.05^{1/n})$。当 $n=50$ 时约为 $2.90775$；指数极限分布的相应分位数为 $-\log0.05\approx2.99573$。前者较小，因为有限 $n$ 时 $(1-x/n)^n<e^{-x}$ 对 $0<x<n$ 成立。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2** 一次抽中最大值的概率是 $r/n$；$k$ 次中至少抽中一次的概率为 $1-(1-r/n)^k$，即零处的概率质量。若固定 $r$ 且 $k=n$，它趋于 $1-e^{-r}$；若 $k=m=o(n)$，由并集上界 $1-(1-r/n)^m\le mr/n\to0$。重复最大值会改变有限样本的原子大小，但不足以在固定 $r$ 时恢复普通重抽的正确极限。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3** 当 $0<a<1$ 时，$n^a\to\infty$ 且 $n^{a-1}\to0$；$a=1$ 的重抽保留了零原子。当 $a=0$，$m=1$，只有一次重抽，$T_{1,n}^*=1-X_1^*/M_n$。由 $M_n\to\theta$ 与经验分布向均匀分布收敛，对每个固定 $0<x<1$，对随机阈值 $M_n(1-x)$ 作固定阈值夹逼即得 $\Pr^*(T_{1,n}^*>x)\to 1-x$（也可用固定阈值附近的经验频数大数律）。于是极限是 $[0,1]$ 上均匀分布，和指数分布不同。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4** 对 $y>0$，$(1-\Pr(X>\theta-y n^{-1/\beta}))^n\to e^{-c y^\beta}$，所以这就是真实归一误差的极限尾。照正文，对确定阈值 $\theta-zm^{-1/\beta}$ 数右尾频数 $C(z)$。其均值为 $n$ 乘上 $\Pr(X>\theta-zm^{-1/\beta})\sim cz^\beta/m$；$\operatorname{Var}((m/n)C(z))\le (m^2/n)\Pr(X>\theta-zm^{-1/\beta})\to0$。连续性保证用严格还是非严格比较不影响这个固定阈值的计数几乎处处性质，因此 $(m/n)C(z)\to cz^\beta$ 依概率。随机阈值 $M_n-y m^{-1/\beta}$ 等于 $\theta-[y+m^{1/\beta}(\theta-M_n)]m^{-1/\beta}$。括号内趋于 $y$，因为真实误差 $n^{1/\beta}(\theta-M_n)$ 紧而 $(m/n)^{1/\beta}\to0$。利用相邻的固定 $z$ 对计数作单调夹逼，再令其趋于 $y$，再取全体 $m$ 次都低于阈值的条件概率 $(1-C/n)^m$，其极限为 $e^{-c y^\beta}$。计算归一误差的严格上尾事件时，重抽观测必须全部严格低于阈值，故尾频数应计入达到或超过阈值的观测；上述夹逼同样适用。极限从正侧连续地趋于一，给出零处的分布函数收敛；负侧归一误差不会出现。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5** 上端为 $2/(1-3/100)=200/97\approx2.06186$。较小重抽用 $m$ 归一是为了估计一个与极限尺度对应的分位点；真实归一误差为 $n(1-M_n/\theta)$，故反演求 $\theta$ 的置信上限时应将估计分位数除以 $n$。除以 $m$ 会在 $m/n\to0$ 时把真实端点的修正尺度放大成另一种量。

</div>


## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

三个概率之和为 $\lambda=0.20$，Poisson$(0.20)$ 变量至少为二的概率为 $1-(1+0.20)e^{-0.20}\approx0.01752$。平方和误差界为 $0.04^2+0.07^2+0.09^2=0.0146$。三个“两次均成功”事件的示性函数之和在恰好两个试验成功时为一，在三个试验均成功时为三。因此，从各事件的概率之和减去两倍三个试验均成功的概率，即得精确概率
$$
0.04(0.07)+0.04(0.09)+0.07(0.09)-2(0.04)(0.07)(0.09)
=0.012196 .
$$
实际误差约 $0.00533$，不超过平方和界；该界控制绝对概率误差，并非真实小概率事件的相对误差界。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

总均值为 $c$，平方和界是 $n(c/n)^2=c^2/n$。无成功的精确概率为 $(1-c/n)^n$，且 $n\log(1-c/n)=-c-c^2/(2n)+O(n^{-2})$，所以
$$
e^{-c}-(1-c/n)^n=e^{-c}\frac{c^2}{2n}+O(n^{-2}).
$$
总变差距离不小于该事件的绝对概率差，故一般不能把 $1/n$ 的阶改成 $o(1/n)$。这里并没有证明平方和上界中的常数最小。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

先将实际 Bernoulli 和的分布近似为 $\operatorname{Pois}(0.72)$，由 (25.2) 总误差不超过 $0.018$。再用一个独立的 $\operatorname{Pois}(0.12)$ 配对两个 Poisson 变量，使它们不一致的机会为 $1-e^{-0.12}$。三角不等式给总误差上界
$$
0.018+1-e^{-0.12}\approx0.1311.
$$
只比较均值能看到第二步的 $0.12$，但不能控制第一步由 Bernoulli 分布近似为 Poisson 分布所产生的平方和误差。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

总数为零的概率是 $(1/2)(1-1/n)^n\to(1/2)e^{-1}$，而 $\operatorname{Pois}(3/2)$ 在零的概率是 $e^{-3/2}$，二者不同。后 $n$ 个变量之和由定理 25.2 在总变差下趋向 $\operatorname{Pois}(1)$；将同一个独立的 Bernoulli$(1/2)$ 分别加在原来的和、以及配好的 Poisson 上，不会增大不一致概率。因此总数趋向独立的 Bernoulli$(1/2)$ 与 $\operatorname{Pois}(1)$ 之和，不能把不稀有的这一项也吸收进 Poisson 参数。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

按定理 25.2 对各指标独立构造耦合 $(X_i,Z_i)$，再同时取每组内的两套和。因为两组没有共享索引，各组 Poisson 和相互独立，参数为各自的 $p_i$ 之和。所有配对都匹配时，两边的联合向量逐坐标相同，故不一致概率至多 $\sum_i p_i(1-e^{-p_i})\le\sum_i p_i^2$。引理 25.1 可直接用于可数的向量空间，所以给出了联合分布的总变差，而不仅是对每组分别算误差。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

六个位置共有 $m=5$ 个相邻窗口；各指标的期望为 $p^2=0.01$，故 $\lambda=0.05$。有序邻域指标对（含指标本身）共有 $3m-2=13$ 个，$b_1=13(0.1)^4=0.0013$；相异的相邻窗口构成 $2(m-1)=8$ 个有序指标对，其联合成功概率均为 $p^3$，故 $b_2=0.008$。至少一对成功事件的 Poisson 近似概率为 $1-e^{-0.05}\approx0.04877$，绝对概率误差不超过 $b_1+b_2=0.0093$。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

共有 $m=n-2$ 个长度为三的窗口，各窗口的成功概率为 $p^3$。$B_i$ 取与 $i$ 相距至多二且处于有效范围内的指标。由于邻域外窗口均不共享基础随机变量，$X_i$ 独立于整个邻域外指标向量。有序距离为零、一、二的指标对数量分别为 $m,2(m-1),2(m-2)$。因此
$$
\lambda=mp^3,\quad b_1=(5m-6)p^6,\quad
b_2=2(m-1)p^4+2(m-2)p^5.
$$
两个起点相距一的窗口同时成功等价于四个连续基础试验均成功，相距二则要求五个基础试验均成功。代入 $p=c n^{-1/3}$，$\lambda\to c^3$，$b_1=O(n^{-1})$，$b_2=O(n^{-1/3})$；再控制 Poisson 均值的变化，即得总变差趋零。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

每个位置的入选概率为 $2q/n=1/(n-1)$。两个不同位置同时入选的概率是 $q/\binom n2=1/(n-1)^2$，恰等于边际概率乘积，所以任意两个 Bernoulli 变量独立。但是若 $X_i=1$，其他位置中恰有一个入选；不作条件时，其他位置中恰一个入选的概率仅为 $q(2/n)=1/(n-1)$，因此 $X_i$ 不独立于所有其他位置的整个向量。误用 $B_i=\{i\}$ 会让 $b_2=0$ 且 $b_1=n/(n-1)^2\to0$、$\lambda=n/(n-1)\to1$，由此将错误地导出 $\operatorname{Pois}(1)$ 极限。实际上总数只能为零或二，从不等于一，而 $\operatorname{Pois}(1)$ 的一点质量是 $e^{-1}$。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

每个指标的概率 $p=1/(2n)$，总指标数 $2n$，故 $\lambda=1$。每个指标的邻域有两个成员，$b_1=4np^2=1/n$；除去指标自己，每个只剩同组另一位，两者同时成功的概率仍是 $p$，所以 $b_2=2np=1$。总数只取偶数，不可能出现奇数。对 $Z\sim\operatorname{Pois}(1)$，当 $s=-1$ 时生成函数为 $\mathbb E[(-1)^Z]=e^{-2}$；解奇偶概率的和差得 $\mathbb P(Z\text{ 为奇数})=(1-e^{-2})/2$。比较这一事件即给总变差的固定正下界。各指标的边际成功概率趋于零，并不能消除同组两个指标的完全依赖性。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

相互独立时，每个 $X_i$ 独立于全部其他指标的向量，取 $B_i=\{i\}$ 合法；于是 $b_1=\sum_i p_i^2$，$b_2=0$。这与定理 25.2 的平方和界相同。逐项配对还利用了单个 Bernoulli 与同均值 Poisson 的精确总变差 $p_i(1-e^{-p_i})$，因此得到较小的和 $\sum_i p_i(1-e^{-p_i})$，而没有对 $1-e^{-p_i}$ 进一步用 $p_i$ 代替。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

在 $X=1$ 时 $R_1=2$，在 $X=0$ 时 $R_1=(2/5)/(7/10)=4/7$，故 $\chi^2=(3/10)(2-1)^2+(7/10)(4/7-1)^2=3/7$。目标差是 $3/10$，下界为 $(3/10)^2/(3/7)=21/100$。估计量 $X$ 在两个参数下都无偏，在基准下方差 $p_0(1-p_0)=21/100$，故这个下界恰好取等。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

令 $v=2/9,\ d=1/6$。两个正交方向 $(A_1+A_2)/v$、$A_1A_2/v^2$ 的平方范数分别为 $2/v=9$、$1/v^2=81/4$，故
$$
G=\frac1{64}\begin{pmatrix}17&-15\\-15&17\end{pmatrix},\qquad
b=\begin{pmatrix}5/36\\-1/12\end{pmatrix}.
$$
$G$ 在两条单位对角方向上的特征值分别为 $1/32,1/2$。将 $b$ 在这两个特征方向的投影系数平方，分别除以相应特征值后求和，所得二次型值为 $4/81+4/81=8/81$，等于两个试验均成功的示性变量的方差。Cramér–Rao 下界仅为 $2p_0^2v=4/81$，未包含二阶交互方向的方差 $v^2=4/81$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

因 $P_1=P_2$，相对同一基准的两个似然比差相同，$a=(1,-1)^\top$ 一定满足 $Ga=0$。但 $a^\top b=(g_1-g_0)-(g_2-g_0)=g_1-g_2=-1$，非零，违反 $b$ 必与核正交的条件。就算换一个支配基准，两个似然比相同这一点也不会变。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

在 $[0,\theta_0]$ 上有 $P(M\le x)=(x/\theta_0)^n$，所以 $\mathbb E M^r=n\theta_0^r/(n+r)$（$r>0$）。取 $r=1,2$ 给 $(n+1)M/n$ 无偏及方差 $\theta_0^2/[n(n+2)]$。若 $\theta_1>\theta_0$，事件 $\{M>\theta_0\}$ 在基准分布下概率为零，而在另一分布下的概率为 $1-(\theta_0/\theta_1)^n>0$，因此 $P_{\theta_1}$ 不被 $P_{\theta_0}$ 支配，不能用原来的换测度式。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

对每个样本点有 $(R_d(x)-1)/d\to p_{\theta_0}'(x)/p_{\theta_0}(x)$，即得分。有限求和给 $\chi^2(P_{\theta_0+d}\Vert P_{\theta_0})/d^2\to I(\theta_0)$；目标差除以 $d$ 趋于 $g'(\theta_0)$。在 (27.2) 分子分母同除以 $d^2$ 后取极限，得到 $g'(\theta_0)^2/I(\theta_0)$。这个论证明确用到所有分布共用正支撑，正是端点例子不具备的条件。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

在 $xyz=\prod_{i=1}^3[p+(x_i-p)]$ 的展开式中，每个含 $s$ 个中心化变量的 Hoeffding 分量为 $\psi_s(x_{1:s})=p^{3-s}\prod_{i=1}^s(x_i-p)$；对未指定变量积分时，其中心化因子均值为零，这也核对了 (28.1)。令 $v=p(1-p)$，其平方期望为 $p^{6-2s}v^s$，故
$$
\operatorname{Var}U_n=\frac{9p^4v}{n}+\frac{9p^2v^2}{\binom n2}+\frac{v^3}{\binom n3}.
$$

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

每个 $X_i^2=1$，所以 $U_n=\sum_i(X_i-\overline X)^2/(n-1)=n(1-\overline X^2)/(n-1)$。于是 $n(U_n-1)=n[1-(\sqrt n\,\overline X)^2]/(n-1)\Rightarrow1-Z^2$。也可用 $\psi_1=0,\psi_2(x,y)=-xy$，其平方均值为一；由 (28.3)，方差正是 $1/\binom n2=2/[n(n-1)]$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

记 $a=\mathbb E q(X)$，则 $h_s=a+m^{-1}\sum_{j=1}^s(q(x_j)-a)$。该表达式仅由常数项和一阶 Hoeffding 分量构成；在 (28.1) 中，对 $s\ge2$，常数系数为 $(1-1)^s$，含某个点的线性系数为 $(1-1)^{s-1}$，都为零。$\psi_1=(q-a)/m$，故 (28.3) 直接化为 $U_n=n^{-1}\sum_i q(X_i)$。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

$\theta=0$，给定一份观测后，核对另一份的条件均值也是零，故 $\psi_1=0$。两坐标都是中心化、平方均值一的函数，交叉矩因独立为零，所以 (28.4) 给 $nU_n\Rightarrow (Z_1^2-1)-(Z_2^2-1)=Z_1^2-Z_2^2$。两个卡方项独立，方差各为二，故差的方差为四。交换 $Z_1,Z_2$ 联合分布不变却使差反号，所以它关于零对称。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

不交叠者独立，协方差为零；共享一个下标时，例如 $X_1X_2$ 与 $X_1X_3$ 的乘积期望为 $(\mu^2+\sigma^2)\mu^2$，减 $\mu^4$ 得 $\mu^2\sigma^2$。同一配对核值的方差为 $(\mu^2+\sigma^2)^2-\mu^4=2\mu^2\sigma^2+\sigma^4$。记 $C=\binom n2$；展开方差的双和共有 $C$ 个同一对和 $n(n-1)(n-2)$ 个有序、只共享一个下标的对（先选共享点，再顺序选另外两点），剩余 $C^2-C-n(n-1)(n-2)$ 个为不交叠。故精确方差为 $4\mu^2\sigma^2/n+\sigma^4/C$。正交分解给 $\psi_1(x)=\mu(x-\mu)$、$\psi_2(x,y)=(x-\mu)(y-\mu)$，代入 (28.3) 同值。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

对三点上的函数，$A_h f(x)=f(x)-\mathbb Ef(X)$，即投影到二维的零均值子空间。两个非零特征值均为一，因此极限是 $\chi^2_2-2$。核平方范数为 $2$（也可利用两个观测取值相同的概率 $1/3$ 直接算 $4/3+2/3$），所以 $\operatorname{Var}(nU_n(h))=4n/(n-1)$。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

这组余弦函数的单积分为零，正交且单位范数，所以张量各项仍标准正交。$\sum_{\ell\ge1}\ell^{-2}<\infty$，级数在乘积空间 $L^2$ 中有极限；坐标积分是连续线性算子，故截断核的零积分性质在均方极限下保持。尾平方和至多 $\int_J^\infty x^{-2}\,dx=1/J$，因而 $\mathbb E|nU_n(h-h_J)|^2\le4/J$、$\mathbb E|L-L_J|^2\le2/J$。$\sum_\ell 1/\ell$ 发散并不破坏两条界。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

极限为 $2Z_1^2-Z_2^2-1$，方差为 $2(2^2+(-1)^2)=10$。限制 $Z_2^2\le1$ 再让 $Z_1^2$ 足够大能超过任意右阈值且概率为正；限制 $Z_1^2\le1$ 再让 $Z_2^2$ 足够大能低于任意左阈值且概率为正。二者均用到独立性，分布的支撑在两个方向均无界。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

无原子时，不同下标的观测几乎必不重合，所以两份 U 统计量相同。V 统计量中有 $n$ 个自配对，各多 $c$，故 $n(V_n(\widetilde h)-V_n(h))=c$ 几乎处处。若两个点各占一半，不同下标也会重合；例如所有 $n$ 个观测相同有正概率，且此时两份 U 统计量差为 $c$。因此非原子概率模型中忽略对角集的结论不能推广至含原子的概率模型。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

线性部分平均后正好是 $2n^{-1}\sum_i q(X_i)$，用中心极限定理得其 $\sqrt n$ 倍趋于 $N(0,4)$。交互部分是秩一的典范核，乘 $n$ 后趋于 $a(Z^2-1)$，乘 $\sqrt n$ 则由 (29.2) 在均方中趋零。故两问的极限分别为 $N(0,4)$ 和 $a(Z^2-1)$。对完整核固定 $x$ 并对另一坐标积分，所得函数为 $q(x)$，不是零。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

乘子统计量是 $2a\xi_1\xi_2$，由乘子相互独立得条件方差 $4a^2$。矩阵为对角零、非对角 $a$，两个特征值为 $a,-a$，故分布为 $a(Z_1^2-Z_2^2)$，它的方差也是 $2a^2+2a^2=4a^2$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

各配对同时乘 $\xi^2$，得到 $\xi^2 nU_n(h)$，其条件期望是 $nU_n(h)$，一般不为零。它的条件方差为 $2(nU_n(h))^2$，由所有配对项之和的平方决定，而非配对项的平方和；不同配对的乘子不再正交。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

重抽中心化均值满足 $\mathbb E_*(W_n^*)=0$、$\mathbb E_*[(W_n^*)^2]=1-\overline X^2$。因此 (30.4) 的条件均值为 $n(1-\overline X^2)/(n-1)$，趋于一，而目标均值为零。但弱收敛只控制有界连续测试函数，小概率的大取值仍可能对均值产生不可忽略的贡献；若没有一致可积性，只比均值不能推出不收敛。正文改用有界函数检测目标支撑以下的条件质量。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

三次幂尾使 $\mathbb E g^2$ 有限而 $\mathbb E g^4$ 无穷。正态乘子证明只用 $g^2$ 的样本平均与 $\max_i g(X_i)^2/n$，后一量由 $g^2$ 可积已能控制。核的平方期望是 $(\mathbb Eg^2)^2=1$，且单边积分为零，它唯一的非零谱权重是一。因此原统计量极限与乘子的条件极限均为 $Z^2-1$。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

将样本写成向量 $x=(1,1,-1)^\top$，则 $H/(n-1)=(xx^\top-I_3)/2$。$xx^\top$ 的三个特征值为 $3,0,0$，因此二次型权重为 $1,-1/2,-1/2$。条件方差为 $2(1+1/4+1/4)=3$。由三项相互独立，给定后两项高斯平方后，第一项高斯平方的分布仍无原子，故条件二次型的分布没有原子。

</div>


## 第三十一章

[返回本章](31_berry_esseen_smoothing_and_uniform_normal_error.md)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** 记 $q=1-p$。两个取值为 $q/\sqrt{pq}$ 与 $-p/\sqrt{pq}$，故第三绝对矩等于
$$
\frac{p q^3+q p^3}{(pq)^{3/2}}=\frac{q^2+p^2}{\sqrt{pq}}.
$$
当 $p$ 接近零时，标准化 Bernoulli 变量以较大概率取较小绝对值的负数，以较小概率取较大的正数。因此对于有限样本，成功次数仍可能很少，标准化计数分布未必已接近正态分布。第三绝对矩随成功概率减小而增大，Berry–Esseen 界反映了上述稀有事件情形。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** 用 $(X_i-\mu)/\sigma$ 标准化，式 (31.2) 即给
$$
\sup_x\left|\Pr\!\left(\sqrt n\,(\bar X_n-\mu)/\sigma\le x\right)-\Phi(x)\right|
\le \frac{C\,\mathbb E|X_1-\mu|^3}{\sigma^3\sqrt n}.
$$
正比例因子同时作用于中心化观测及总体标准差，分子分母中的三次幂相消；整体平移只改 $\mu$ 而不改中心读数，所以这个标准化上界不变。若第三绝对中心矩不有限，这一证明不能直接给定量率。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** 对 $a\le b$，$F$ 的闭区间概率是 $F(b)-F(a-)$，$G$ 的是 $G(b)-G(a)$，后者因连续不必区分左极限。$|F(b)-G(b)|\le\delta$，而让 $x\uparrow a$ 得 $|F(a-)-G(a)|\le\delta$。由三角不等式得绝对概率差不超过 $2\delta$，也可与一取小值。若错误使用 $F(a)$，会漏掉左端的跳幅。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** 对称性给 $F(0)=\Pr(S_n=0)+\Pr(S_n<0)=[1+\Pr(S_n=0)]/2$。当 $n=2m$，所以 $F(0)-1/2=\frac12\binom{2m}{m}4^{-m}\sim1/(2\sqrt{\pi m})=1/\sqrt{2\pi n}$。参考正态在零的值恰为 $1/2$，所以这已经是实际在零的误差，而非仅由某个未确定位置得到的误差下界。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** 对第 $n$ 行直接用统一常数的式 (31.2)，误差上界为 $C[p_n^2+(1-p_n)^2]/\sqrt{np_n(1-p_n)}$。故 $np_n(1-p_n)\to\infty$ 足以让误差趋零。若 $np_n\to\lambda\in(0,\infty)$，分母趋于 $\sqrt\lambda$，上界不趋零；此时成功次数具有 Poisson 极限，不能用上述误差界保证一致正态近似。

</div>

## 第三十二章

[返回本章](32_binomial_moderate_deviations_and_relative_tail_error.md)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** 直接把两个参数的二项质量相除，得 $(p/u)^{k+j}(q/(1-u))^{n-k-j}$。取对数，$j$ 的系数是 $\log[p(1-u)/(uq)]=-h$，其余部分为 $-nD(u\Vert p)$，因为 $k=nu$。在 $j=0$ 比值是 $e^{-nD}$，把 $j$ 加到一就额外乘一次 $p(1-u)/(uq)=e^{-h}$。两参数下相同的二项式系数在比值中约去。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** $r_1=(n-k)u/[(k+1)(1-u)]=k/(k+1)$。一般 $r_j$ 由相邻概率质量比值相乘得到；取对数后，各因子的对数绝对值在该范围内至多为常数乘以 $\ell/n$，故总绝对值不超过 $Cj^2/n$。当 $j\le A/h$，该界为 $O(1/(nh^2))\to0$。若 $j$ 为 $\sqrt n$ 量级，则该界只能给出有界性，不能推出趋零。事实上，当 $j/\sqrt n\to c>0$ 时，对各对数作一阶展开，二阶余项之和为 $O(j^3/n^2)\to0$，主项趋于 $-c^2/(2pq)$，因此 $r_j$ 的极限严格小于一。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** 此时 $q=3/4$，$\sqrt{pq}=\sqrt3/4$，三次系数 $(1-2p)/(6\sqrt{pq})=1/(3\sqrt3)$。又有 $x_n^3/\sqrt n\to c^3$，故实际尾概率与正态尾的比值趋于 $\exp(c^3/(3\sqrt3))>1$，在该阈值尺度上，二项右尾概率大于相应的正态右尾概率。该判断比较的是两个都趋零的量，并不是说实际尾概率接近某个大于零的常数。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 当 $x_n=n^{1/5}$，$x_n^4/n=n^{-1/5}\to0$，所以比值趋一。若 $x_n=c n^{1/4}$，$x_n^4/n\to c^4$，所以比值趋于 $\exp(-c^4/12)$，严格小于一。两个阈值均趋于无穷，对应的正态尾概率均趋于零，而二项尾由式 (32.5) 也趋零，因此绝对差的极限都为零；后一种的误差与尾概率是同量级的。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 用式 (32.1) 在 $j=0$ 的表达及 Stirling，单点质量等价于 $e^{-nD}/\sqrt{2\pi n u_n(1-u_n)}$。除以式 (32.2) 得单点占比与 $1-e^{-h_n}$ 等价，并且该占比趋零（$h_n\to0$）。因此 $\Pr_p(K_n>k_n)/\Pr_p(K_n\ge k_n)=1-\Pr_p(K_n=k_n)/\Pr_p(K_n\ge k_n)\to1$。因此去除单个边界格点不改变该尾概率的渐近等价式。

</div>


## 第三十三章

[返回本章](33_lattice_local_limit_and_exact_count_probabilities.md)

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

可取 $a=1,h=2$，中心平移并除以格距后，支撑为 $\{0,1,2\}$，支撑差生成整数，故最大格距是二。均值为三，方差 $[(1-3)^2+(3-3)^2+(5-3)^2]/3=8/3$。$3n$ 是允许格点，标准化坐标为零，因此
$$
 \Pr(S_n=3n)\sim\frac{2\phi(0)}{\sqrt{(8/3)n}}
                  =\sqrt{\frac{3}{2n}}\,\phi(0).
$$
$3n+1$ 与 $n$ 奇偶性不同，始终不是格点，概率恒为零。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

若特征函数模为一，$e^{itY}$ 几乎必取同一个值。由于零有正质量，这个值必须为一，于是 $e^{6it}=e^{10it}=e^{15it}=1$。用整数关系 $6+10-15=1$，相应相位相乘得到 $e^{it}=1$，即 $t\in2\pi\mathbb Z$。在这些 $t$ 所有整数位置确也有相位一。因此该周期条件只依赖支撑差生成的整数子群，不要求支撑中含相邻整数。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

Poisson 分布在每个非负整数有正质量，尤其在零和一点均具有正质量，所以最大格距是一。$S_n\sim\operatorname{Poisson}(n\lambda)$，且单项均值与方差均为 $\lambda$，于是
$$
 \sup_{k\in\mathbb Z}\left|\sqrt{n\lambda}\Pr(S_n=k)-
 \phi\!\left(\frac{k-n\lambda}{\sqrt{n\lambda}}\right)\right|\to0 .
$$
取 $k=\lfloor n\lambda\rfloor$，标准化位置趋零，给 $\Pr(S_n=k)\sim\phi(0)/\sqrt{n\lambda}=(2\pi n\lambda)^{-1/2}$。不必要求 $n\lambda$ 恰为整数。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

新窗口宽度 $n^{1/4}$ 比 $\sqrt n$ 小却趋于无穷，合法位置个数为 $n^{1/4}/3+O(1)$。每个位置的首项为 $3\phi(0)/(4\sqrt n)$，一致相加得 $\tfrac14\phi(0)n^{-1/4}$。若宽度仅为一，窗口有时不包含任何合法位置，有时包含恰好一个；这时概率分别为零或约 $3\phi(0)/(4\sqrt n)$。「三分之一点」对具体一次窗口不提供正确首项。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

由前后两部分样本和的独立性，条件概率为
$$
 \frac{\Pr(S_{n/2}=k_n)\Pr(S_n-S_{n/2}=np-k_n)}
      {\Pr(S_n=np)} .
$$
两个半段的标准化位置分别趋 $\sqrt2 x$、$-\sqrt2 x$，在各自的尺度 $1/(\sigma\sqrt{n/2})$ 上应用（33.2）。分母相当于 $\phi(0)/(\sigma\sqrt n)$，故题定条件极限是 $2\phi(\sqrt2 x)^2/\phi(0)=2\phi(2x)$。这是方差 $1/4$ 的密度；若不固定总数，半段在以 $\sigma\sqrt n$ 归一时方差为 $1/2$。固定总和后两部分的和受到同一线性约束，因而条件极限分布具有更小的方差。

</div>

## 第三十四章

[返回本章](34_binomial_lattice_edgeworth_and_continuity_correction.md)

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

偶数 $n$ 时，关于 $n/2$ 的对称给 $\Pr(K_n\le n/2)=\tfrac12+\tfrac12\Pr(K_n=n/2)$。中心质量首项为 $\Delta\phi(0)$，恰对应（34.2）的 $\Delta\phi(0)/2$；格点小数部分为零。奇数 $n$ 时对称中心并非格点，左右两侧概率均为二分之一；$\{np\}=1/2$，与半格项相抵。两种情形偏度都为零。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

两种 $p$ 都有 $\sigma=2/5$，整数均值处 $z_k=0$。以 $\Delta\phi(0)$ 为单位，连续性修正均为 $1/2$。偏斜修正分别是 $(1-2/5)/6=1/10$ 和 $(1-8/5)/6=-1/10$，所以总系数分别为 $3/5$、$2/5$。两种分布在中心门槛上的累计概率不互为「一减」，因为该门槛上的整格质量在两边的累计里都被计入。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

两个格点的标准化 $z$ 坐标为 $z,-z$，相应的 $\phi$ 取值相等，且 $H_3(z)=z^3-3z$ 为奇函数。由于 $z$ 有界，将（34.1）的两个修正因子相除，
$$
 \frac{\Pr(K_n=k_+)}{\Pr(K_n=k_-)}
 =1+\frac{1-2p}{3}\Delta(z^3-3z)+O(n^{-1}).
$$
因此所求极限是 $(1-2p)(c^3-3c)/(3\sigma)$；该系数的符号可随 $c$ 改变，故分布的右偏性不蕴含所有均值右侧等距格点的质量均大于左侧对应格点。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

半权累计概率等于普通累计概率减去一半边界点的概率质量。对整数 $k$，普通累计由（34.2）有 $+\Delta\phi(z_k)/2$，而（34.1）给半份质量 $\Delta\phi(z_k)/2+O(n^{-1})$（在（34.1）的增长中心窗上由有界的多项式乘高斯密度给出；窗外两者都可用前述尾界控制）。于是
$$
 \Pr(K_n<k)+\tfrac12\Pr(K_n=k)
  =\Phi(z_k)+\tfrac{1-2p}{6}\Delta(1-z_k^2)\phi(z_k)+O(n^{-1}).
$$
半权处理消除末端格点引起的连续性修正项，而不消除由分布偏度产生的修正项。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

真实零点概率是 $(1-1/n)^n\to e^{-1}$。若使用局部正态逼近的首项，$\sigma_n^2=(1/n)(1-1/n)$，则 $\Delta_n\to1$ 且 $z_0=-np_n\Delta_n\to-1$，会给 $\Delta_n\phi(z_0)\to\phi(1)$。$e^{-1}$ 不等于 $(2\pi)^{-1/2}e^{-1/2}$。该序列的 $p_n$ 离端点越来越近，不在固定紧内区；$\Delta_n$ 不趋零，二项也在 Poisson 尺度上而非许多细格累加的正态尺度。

</div>


## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

均值约束给 $w_2=1/4$，故 $w_1=3/4$；归一化与均值约束唯一确定两个权重。最大乘积为 $(2w_1)(2w_2)=3/4$。中心化样本为 $g_1=-1/2,g_2=3/2$，取 $\lambda=2/3$，分母分别为 $2/3,2$，故 $g_1/(2/3)+g_2/2=-3/4+3/4=0$，所得乘子权重与上面一致。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

令第三条样本的权重为 $w_3$，归一与均值约束给 $1+3w_3=2$，所以 $w_3=1/3$，前两条权重和为 $2/3$。在该权重和固定时，两个相同取值观测的权重乘积于等权时达到最大，于是 $w_1=w_2=1/3$，$R_n(2)=1$。事实上二就是样本均值。候选均值为四时，权重必须全部放在第三条，前两项为零，故 $R_n(4)=0$。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

候选均值等于 $\overline X$ 时，$\sum_i g_i=0$。故 $\lambda=0$ 满足（35.2），且全分母为一，由唯一性即为所求乘子。所得权重均为 $1/n$，乘积为一。由算术几何平均不等式亦知，任何可行权重的归一化乘积均不超过一。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

每个取值为一的观测分得总质量 $p=1/2$ 的四分之一，故权重为 $1/8$；每个取值为零的观测分得 $1/2$ 的六分之一，故权重为 $1/12$。于是
$$
 R_n(1/2)=(5/4)^4(5/6)^6,\qquad
 -2\log R_n(1/2)=8\log(4/5)+12\log(6/5).
$$
后一数为正，因为候选均值 $1/2$ 与样本均值 $0.4$ 不同。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

令 $g_{i,n}=X_i-\mu_0-h/\sqrt n$。有界性仍保持在一个共同上界内，样本以趋一的概率在该候选均值两侧都有记录，因为分别存在与真均值具有严格正距离且概率为正的左、右侧事件。故定理 35.3 中的根定位与 Taylor 余项证明仍成立，$s_n^2=n^{-1}\sum_i g_{i,n}^2\to\sigma^2$。而 $\sqrt n\bar g_n=\sqrt n(\overline X-\mu_0)-h\Longrightarrow N(-h,\sigma^2)$，所以 $-2\log R_n(\mu_0+h/\sqrt n)$ 依分布趋于 $(G-h/\sigma)^2$，其中 $G$ 为标准正态，即非中心参数为 $h^2/\sigma^2$ 的一维非中心卡方。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

设三个分量样本均值为 $\overline Y_1,\overline Y_2,\overline Y_3$，二次目标函数为 $n\sum_{j=1}^3(\overline Y_j-\theta)^2/\sigma^2$，最小点为 $\widetilde\theta=(\overline Y_1+\overline Y_2+\overline Y_3)/3$。剩余项为 $n\sum_j(\overline Y_j-\widetilde\theta)^2/\sigma^2$，在真共同均值下渐近服从两自由度卡方。真参数相对最优值的差则是 $3n(\widetilde\theta-\theta_0)^2/\sigma^2$ 的首阶近似，具有一自由度卡方极限。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

$A$ 为可逆方阵时，取 $\widehat\theta=A^{-1}\overline Y$，对应候选均值就是样本均值。等权重满足全部矩约束并使乘积为一，而任何权重乘积都不超过一，所以最优 $R_n=1$、最小 $\ell_n=0$。这里的结论是精确有限样本事实，不需要正态近似；因此在恰好识别模型中，不存在非平凡的过识别约束统计量。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

采用逆方差加权，拟合均值为 $(2+3/4)/(1+1/4)=11/5=2.2$。二次主项的剩余为 $n(\overline Y_1-\overline Y_2)^2/(\sigma_1^2+\sigma_2^2)=n/5$。这是二次型的精确计算，不是一般经验似然在有限样本下的精确数值。只有在定理 36.2 的局部条件下，该主项才以 $o_{\mathbb P}(1)$ 误差近似真实最小经验似然比。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

定理将两个极限表示为互补正交投影后的平方范数 $\|P U\|^2$ 和 $\|(I-P)U\|^2$，其中极限 $U\sim N_q(0,I)$。正交投影后两部分交叉协方差为 $P(I-P)=0$，联合高斯的零交叉协方差意味着独立，因此平方和也独立。有限样本均值未必高斯，零协方差便不推出独立；经验似然还另含 Taylor 余项。因此极限独立不能读成两个有限样本原统计量的严格独立性。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

此时两维数据完全一样，协方差矩阵秩为一，并非严格正定。要求其加权均值为 $(\mu_0,\mu_0)^\top$，恰好只是要求 $\sum_iw_i U_i=\mu_0$；重复的第二条约束没有新增任何限制。因此经验似然问题与上一章的标量均值完全一致，由定理 35.3 得一自由度卡方极限。本例的有效矩约束秩为一，故极限自由度为一，而非形式上的约束条数。

</div>


## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

左组的总权重 $1/2$ 由四个观测值等分，故各权重为 $1/8$；右组的总权重 $1/2$ 由六个观测值等分，故各权重为 $1/12$。由（37.2）得

$$
 \ell_n=20[(2/5)\log(4/5)+(3/5)\log(6/5)]
       =8\log(4/5)+12\log(6/5).
$$

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

该区间对应计数条件 $1\le K\le4$，真实计数服从 $\operatorname{Binomial}(5,1/2)$，故覆盖概率为 $1-2/32=15/16$。两种极端计数的合计概率为 $1/16$，在这两个事件上经验似然约束不可行。任意有限阈值均只能接受部分或全部非极端计数，因此覆盖概率至多为 $15/16<0.99$。若要求更高的有限样本覆盖概率，则需使用能纳入相应极端计数的秩区间规则，不能通过有限经验似然比阈值实现。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

候选小于最小观测，左组为空，无法分配目标概率 $1/4$，故 $R_n=0$，对数经验似然比 $\ell_n=+\infty$。在独立二项参数模型下，观察到零成功仍可在候选概率 $1/4$ 下以概率 $(3/4)^n$ 发生，自由最大似然点为零成功概率；所以其负二倍对数似然比为 $-2n\log(3/4)=2n\log(4/3)$。两者不同，因为前者只允许重新分配已观察点上的质量，而后者保留对未观察类别的总体概率参数。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

$\theta_0=1/4$、$f_0=1$，$p(1-p)=3/16$。由（37.5），对任意有界的 $h$ 有下列一致二次展开：

$$
 \ell_n(1/4+h/\sqrt n)=\frac{16}{3}(Z_n+h)^2+o_{\mathbb P}(1),
 \qquad Z_n\Longrightarrow N(0,3/16).
$$

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

该区间对应计数条件 $3\le K\le5$，故覆盖概率为

$$
 2^{-8}\left[\binom83+\binom84+\binom85\right]
 =\frac{56+70+56}{256}
 =\frac{91}{128}.
$$

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

三个单元的目标概率均为 $1/3$。由定理 38.1，三个单元中单个观测值的最优权重分别为 $(1/3)/2=1/6$、$(1/3)/3=1/9$、$(1/3)/5=1/15$。负二倍对数经验似然比为

$$
 2[2\log(3/5)+3\log(9/10)+5\log(3/2)].
$$

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

各单元均非空时，计数向量必为 $(2,1,1)$ 的三个不同排列。每个排列的多项概率为 $4!/(2!1!1!)\cdot(1/3)^4=12/81$，故总概率为 $36/81=4/9$。有限经验似然比阈值只能接受各单元均非空的候选向量。满足此条件的计数向量共有三种，且各自的似然比统计量均为有限值，故存在充分大的有限阈值接受全部此类向量，最大真实覆盖概率恰为 $4/9$。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

各单元概率为 $(1/4,1/4,1/2)$，因此

$$
 C^{-1}=\begin{pmatrix}8&-4\\-4&6\end{pmatrix},\qquad
 C=\begin{pmatrix}3/16&1/8\\1/8&1/4\end{pmatrix}.
$$

矩阵相乘所得的 $(1,1)$ 元素 $8(3/16)-4(1/8)=1$，$(1,2)$ 元素 $8(1/8)-4(1/4)=0$，$(2,1)$ 元素 $-4(3/16)+6(1/8)=0$，$(2,2)$ 元素 $-4(1/8)+6(1/4)=1$。因此确实互逆。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

局部二次型为 $6u_1^2-4u_1u_2+6u_2^2$。取同向偏差 $(1,1)$，其值为 $6-4+6=8$；取反向偏差 $(1,-1)$，其值为 $6+4+6=16$。虽两向量的欧氏范数相同，后者的局部二次型取值是前者的两倍。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

两个累积计数均为二。由（38.3），两个候选分位点均位于 $[X_{(2)},X_{(3)})$，且满足严格顺序关系 $\theta_1<\theta_2$。由样本分布的连续性，该区间的长度几乎必然为正，故存在满足秩反演条件的候选向量。由于两个分位点之间无观测（第二单元为空），而该单元的目标概率 $\pi_2=p_2-p_1$ 严格为正，因此经验权重约束不可行，$\ell_n=+\infty$，任何有限经验似然比阈值均不能接受该计数向量。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

不能。设 $S\sim{\rm Bernoulli}(\theta)$，$\theta\in(0,1)$。若某函数在所有参数下均值为零，则多项式 $g(0)(1-\theta)+g(1)\theta$ 的常数项及一次项均为零，故该统计量 $S$ 完备。但 $S-1/2$ 仅在 $\theta_0=1/2$ 时均值为零，并非几乎必然为零。Basu 定理的证明要求同一个条件概率函数在所有参数下均具有相同的边缘概率这一期望值。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

$S=(X,U)$ 为全部原始观测，给定 $S$ 时，原始观测的条件分布为相应的点质量，故其充分。$A=U$ 的 Bernoulli 分布不依赖于参数，故其辅助。$U-1/2$ 在各参数下均值均为零，却不几乎必然为零，故 $S$ 不完备。又事件 $A=1$ 可由 $S$ 确定；若二者独立，则该事件须与自身独立，这与 $1/2=(1/2)^2$ 矛盾。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

$\operatorname{Cov}(\bar X,X_i)=\sigma^2/n=\operatorname{Var}(\bar X)$，故样本均值与残差的协方差为零。二者联合服从正态分布，据此亦可直接推出独立性。若 $\sigma^2$ 亦未知，则单个残差的方差为 $\sigma^2(1-1/n)$，在 $n\ge2$ 时依赖于 $\sigma^2$，故未归一化的残差向量不再是整个参数族的辅助统计量。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

由两个 Gamma 分布密度之比，得
$$
 0=\mathbb E_\lambda g(S)=\lambda^n\mathbb E_1[g(S)e^{-(\lambda-1)S}].
$$
令 $t=1-\lambda$，则符号测度 $g(s)P_1(S\in ds)$ 的变换在 $t<1$ 时为零，且在零点的邻域内具有绝对指数矩。由变换唯一性，该符号测度为零，故 $g(S)=0$ 几乎必然成立；由于各速率参数下的密度在正半轴均为正，该零集性质可推广至所有参数。由此得到均值恒为零的函数的唯一性，即完备性。充分性则来自原始联合密度关于参数的依赖仅通过 $S$ 体现，二者是不同的性质。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

由 Basu 定理，$A$ 与 $S$ 独立。又 $A$ 为 $S$ 的函数，故任意事件 $\{A\le r\}$ 与自身独立，其概率 $p$ 只能为 0 或 1。令 $r$ 遍历有理数集，利用分布函数的单调性、两端极限分别为 0 和 1 及其右连续性，知该分布函数仅在某个确定点由 0 跳变为 1。由于 $A$ 是辅助统计量，其分布在各参数下相同，故该确定点也不依赖于参数。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

当 $1/2\le m\le1$ 时，不可能有两个坐标同时严格大于 $m$，故（40.3）化简为 $1-2(1-m)=2m-1$。当自变量小于 $1/2$ 时，分布函数为零；大于 1 时为一。因此 $M\sim{\rm Uniform}(1/2,1)$。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

由（40.2），$\mathbb EU_1=1/3$，$\mathbb EU_1^2=2/12=1/6$，$\mathbb E(U_1U_2)=1/12$，故协方差为 $1/12-1/9=-1/36$。这里的均匀分布是指比例向量在分量和为一的单纯形上服从均匀分布，而非各分量分别独立均匀分布。非零协方差已经排除了独立性。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

单个坐标超过 $1/2$ 的概率为 $(1-1/2)^2=1/4$；由于不可能有两个或更多坐标同时严格超过此值，故 $\mathbb P(M\le1/2)=1-3/4=1/4$。又 $H_3=1+1/2+1/3=11/6$，故 $\mathbb E M=11/18$。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

各坐标超过 $0.6=3/5$ 的事件两两不交，故尾概率为 $5(2/5)^4=16/125$。比例向量 $U$ 与样本总和 $S$ 独立，给定样本总和后仍服从原来的比例分布；该分布不依赖于 $\lambda$。因此样本总和的变动不改变该检验在原假设下的 $0.05$ 显著性水平。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

$\mathbb E X_{(n)}=\mathbb E(SM)=(\mathbb E S)(\mathbb E M)=(n/\lambda)(H_n/n)=H_n/\lambda$。$n/\lambda$ 是样本总和的期望；当 $n\ge2$ 时 $H_n<n$，故最大观测值的期望严格小于样本总和的期望。

</div>


## 第四十一章　测量误差与斜率衰减

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

可靠性系数为 $3/(3+1)=3/4$，故基于观测变量的总体斜率为 $2(3/4)=3/2$。若仍以相同的含误差变量 $W$ 作最优线性预测，其斜率应为 $3/2$；取斜率 2 仅适用于潜在解释变量的响应模型，而当前预测并未观测到潜在解释变量。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

校准后的解释变量值为 $4+(1/2)(6-4)=5$，故响应变量的条件均值为 $1+2\cdot5=11$。若将观测值直接代入潜在解释变量的响应模型，得到 $1+2\cdot6=13$，高于该条件均值。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

当 $t=3/4$ 时，$(\beta,s_U^2,\operatorname{Var}\varepsilon)=(4/3,5/4,2/3)$；当 $t=3/2$ 时，对应参数为 $(2/3,1/2,4/3)$。两模型均满足 $t+s_U^2=2$、$\beta t=1$、$\beta^2t+\operatorname{Var}\varepsilon=2$。故观测变量的协方差矩阵相同，但潜在响应系数的比值为二。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

条件均值为 $\alpha+3W$，斜率是 3。残差为 $3U+\varepsilon$，因两误差独立，条件方差为 $3^2\cdot2+1=19$。这项误差扩大的是围绕设定值回归线的散布，不是平坦化回归线。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

代入公式，分别得到 $6/(5-2)=2$ 与 $6/(5-5/2)=12/5$。记假定的误差方差为 $u$，斜率的导数为 $6/(5-u)^2$，在 $u=2$ 时为 $2/3$。当 $u$ 从下方趋于 5 时，分母趋于零，导数按分母平方的倒数增长，故同等大小的测量误差方差校准误差将造成更大的斜率变化。

</div>

## 第四十二章　重复测量与交叉协方差比

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

$\operatorname{Cov}(W_j,Y)=\beta t=8$。单次测量时的分母为 $t+u_j$，故两种回归斜率的极限分别为 $8/5$、$8/9$；第二次测量误差方差较大，因而衰减更强。重复测量时以交叉协方差 $\operatorname{Cov}(W_1,W_2)=4$ 为分母，比率估计的极限为 $8/4=2$。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

以 $W_2$ 为工具变量时，极限方差为 $(2+3)(1+2^2\cdot1)/2^2=25/4$。以 $W_1$ 为工具变量时，极限方差为 $(2+1)(1+2^2\cdot3)/2^2=39/4$。故本例以误差方差较小的 $W_1$ 为解释变量时，所得估计量的渐近方差较小。两种估计量的相对渐近效率不能仅由工具变量自身的测量误差方差判断。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

分子为 $\beta t=3$，分母为 $t+s_B^2=2$，故比率估计收敛于 $3/2$，而非真实斜率 3。增加样本量使样本交叉协方差更接近相应的总体协方差，却不能消除总体分母中的共享随机误差方差。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

$\operatorname{Cov}(W_2,Y)=\beta t$ 不变，而 $\operatorname{Cov}(W_1,W_2)=t+\gamma$，故校正后的斜率公式为
$$
 \beta=\operatorname{Cov}(W_2,Y)/[\operatorname{Cov}(W_1,W_2)-\gamma].
$$
对任一观测变量加确定性常数不改变协方差，因此中心化矩公式不变。若附加误差在不同样本之间随机变化，则不能依据协方差对常数平移的不变性忽略该项。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

极限方差为 $(t+u_2)(e+\beta^2u_1)/t^2$，当 $t\downarrow0$ 时，其前导项为 $u_2(e+\beta^2u_1)/t^2$，故发散。对每个固定 $t>0$ 成立的一阶展开，不蕴含该展开对趋于零的 $t$ 一致成立。当分母与其抽样误差具有相同量级时，不能再将分母近似为远离零的常数，须另行分析该比率估计的分布。

</div>


## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

单个类别为空的概率为 $p=(2/3)^2=4/9$，两个给定类别同时为空的概率为 $q=(1/3)^2=1/9$，故协方差为 $q-p^2=9/81-16/81=-7/81$。空类数的期望为 $3p=4/3$，方差为 $3(4/9)(5/9)+6(-7/81)=60/81-42/81=2/9$。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

完全覆盖当且仅当四次抽样的结果两两不同，故概率为 $4!/4^4=3/32$。将容斥公式通分至共同分母 $4^4$，所得分子为 $4^4-4\cdot3^4+6\cdot2^4-4\cdot1^4+0^4=24$，两种计算结果相同。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

由 $n/m\to\log4$，得 $\mathbb EV_n/m=(1-1/m)^n\to1/4$。由 $\operatorname{Var}(V_n/m)\le1/m$ 及 Chebyshev 不等式，所求概率至多为 $\min(1,100/m)$。对任一固定正偏差阈值，相应概率上界亦趋于零，故随机比例依概率收敛于上述常数。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

Poisson 化后各类别计数相互独立，单个类别为空的概率为 $e^{-t/m}=1/2$，故 $V_L\sim\mathrm{Bin}(m,1/2)$，期望为 $m/2$，方差为 $m/4$。给定 $L=n$ 后，总计数固定。若 $n\ge1$，各不同空类示性变量具有非正协方差，应使用命题 43.1 的固定样本量方差公式，而不能继续采用 $m/4$；若 $n=0$，则 $V_L=m$ 恒成立，条件方差为零。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

样本量固定为二时，第一类为空的概率为 $(9/10)^2$，第二类为空的概率为 $(1/10)^2$，相加得空类数的期望 $41/50$。Poisson 化后的样本量期望同样为 2，但实际样本量随机；两个类别的计数相互独立，均值分别为 $1/5,9/5$。故完全覆盖概率为 $(1-e^{-1/5})(1-e^{-9/5})$。固定样本量模型中，两个类别的计数之和恒等于 2，二者不具有上述独立性。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

三个阶段的成功概率依次为 $1,2/3,1/3$。总等待时间的期望为 $1+3/2+3=11/2$，方差为 $0+(1/3)/(2/3)^2+(2/3)/(1/3)^2=0+3/4+6=27/4$。第一次抽样必然观测到一个类别，故第一阶段等待次数恒为一，方差为零。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

极限分布 $\mathrm{Pois}(e^{-x})$ 在一点的概率质量为 $e^{-x}\exp(-e^{-x})$。当 $x=0$ 时，其参数为 1，至多一个空类的概率为 $e^{-1}+e^{-1}=2/e$。第一问由 $k=1$ 与 $k=0$ 的两个累积概率之差得到；第二问直接取 $k=1$ 的累积概率。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

当 $m$ 充分大时，两个均值与 $n_m$ 的距离均不小于 $\varepsilon m/2$。Poisson 方差为 $m\log m+(x\pm\varepsilon)m=O(m\log m)$，故由 Chebyshev 不等式，两项概率之和为 $O((\log m)/(\varepsilon^2 m))$。固定 $\varepsilon$ 时，均值偏移量与标准差之比的量级为 $\varepsilon \sqrt{m/\log m}\to\infty$，故去 Poisson 化中越过相应样本量阈值的概率趋于零。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

由 $H_m=\log m+O(1)$，得 $\mathbb E T_m/(m\log m)\to1$。方差不超过 $m^2\sum_{j\ge1}j^{-2}=O(m^2)$，除以 $(m\log m)^2$ 后为 $O((\log m)^{-2})$。由 Chebyshev 不等式，随机比值与其期望之差依概率趋于零。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

完全覆盖要求该类别至少出现一次，故覆盖概率不超过 $1-(99/100)^n$。若覆盖概率至少达到 $0.95$，则必须满足 $(99/100)^n\le0.05$，即 $n\ge\lceil\log(0.05)/\log(0.99)\rceil=299$。该结果仅为必要条件，因为其他类别也可能未被观测，故达到这一样本量并不能保证所要求的完全覆盖概率。

</div>


## 第四十五章　Borel–Cantelli 引理与二阶矩法

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

由并集概率不等式与积分估计，$\Pr(\bigcup_{n\ge k}A_n)\le\sum_{n\ge k}n^{-2}\le\int_{k-1}^\infty t^{-2}dt=1/(k-1)$。令 $k\to\infty$，得 $\Pr(A_\infty)=0$，无须独立性假设。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

相邻事件共同依赖 $X_{n+1}$，其交概率等于三个成功概率的乘积，而两个边缘概率的乘积还多一个小于一的因子 $\Pr(X_{n+1}=1)$，故相邻事件不独立。另一方面，偶数下标的子序列 $A_{2j}$ 由互不相交的随机变量组决定，因此这些事件相互独立，且边缘概率为 $1/\sqrt{2j(2j+1)}$，其级数发散。对该子序列应用第二 Borel–Cantelli 引理，得原事件列无穷多次发生的概率为一。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

交概率为 $1/\max(i,j)$。最大下标等于 $k$ 的有序对有 $2k-1$ 个，故 $\mathbb EV_n^2=\sum_{k=1}^n(2k-1)/k=2n-H_n$，其中 $H_n=\sum_{k\le n}1/k$。分子 $H_n^2$ 远小于 $n$，所得下界为零；实际只有 $U=0$ 有可能出现无穷多次，这是概率零事件，故下界在此恰合真实值。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

分母不超过 $S_n+K(S_n^2-\sum_i\Pr(A_i)^2)\le S_n+K S_n^2$，故 Kochen–Stone 不等式给出的概率下界至少为 $1/K$。取所有 $A_i$ 为同一个概率恰等于 $1/K$ 的事件，则任意不同两事件的交概率为 $1/K=K(1/K)^2$，边缘概率级数发散，且 $A_\infty$ 即为该事件，故下界可达。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

同组三个事件的边缘概率均为 $1/2$，任意一对事件的交概率为 $1/4$；不同组的事件由于各组独立而独立。然而同组前两个事件同时发生时，两随机变量均取一，第三个事件不可能发生，故三重交概率为零而非 $1/8$，这说明事件列不相互独立。由两两独立性，计数方差至多为 $n/2$，期望为 $n/2$，故由二阶矩判据，事件列几乎必然无穷多次发生。

</div>

## 第四十六章　可积独立同分布变量的强大数定律

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

定义 $E_k=\{|S_1|<x,\ldots,|S_{k-1}|<x,\ |S_k|\ge x\}$。这些首次达到阈值的事件两两不交，且仅由 $U_1,\ldots,U_k$ 决定。因此
$\mathbb E[S_k(S_N-S_k)\mathbf1_{E_k}]=\mathbb E[S_k\mathbf1_{E_k}\mathbb E(S_N-S_k\mid U_1,\ldots,U_k)]=0$。
将 $S_N^2$ 展开，交叉项期望为零，后续增量的平方非负，而 $S_k^2$ 在事件上不小于 $x^2$，故 $\mathbb E S_N^2\mathbf1_{E_k}\ge x^2\Pr(E_k)$。对这些不交事件求和即得所需不等式。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

由尾积分公式，期望为 $\int_0^\infty\Pr(X>x)dx=1+\int_1^\infty x^{-\alpha}dx=\alpha/(\alpha-1)$。二阶矩的尾积分含 $2\int_1^\infty x^{1-\alpha}dx$，该积分在 $\alpha<2$ 时发散。尽管随机变量不满足有限方差的假设，仍可应用本章针对可积独立同分布变量的强大数定律，得到样本均值几乎必然收敛于上述有限期望。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

对每个正整数 $M$，由强大数定律，$n^{-1}\sum_{j\le n}(X_j\wedge M)\to\mathbb E(X_1\wedge M)$ 几乎必然成立。取所有整数 $M$ 对应的满概率事件的交，则在该事件上，原样本均值的下极限不小于每个截断期望 $\mathbb E(X_1\wedge M)$。由单调收敛定理，后者随 $M$ 递增至无穷，故原样本均值几乎必然趋于正无穷。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

令 $m=\max(1,\lceil r\rceil)$，由积分估计得 $\sum_{n\ge m}n^{-2}\le 1/m^2+\int_m^\infty t^{-2}dt\le2/m$。当 $r>0$ 时，因 $m\ge r$，乘以相应平方得 $2r^2/m\le2r$；当 $r=0$ 时结论亦成立。取 $r=|X_1|$ 后，对上述界取期望仅要求 $\mathbb E|X_1|$ 有限，而无须 $\mathbb EX_1^2<\infty$。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

记 $s_n=\sum_{j\le n}z_j/a_j\to s$。由 Abel 分部求和公式得
$$
\frac1{a_n}\sum_{j\le n}z_j
=s_n-\frac1{a_n}\sum_{j<n}(a_{j+1}-a_j)s_j .
$$
各非负权重之和除以 $a_n$ 等于 $(a_n-a_1)/a_n\to1$。任意有限前缀的权重和除以 $a_n$ 后趋于零；对于其余尾项，利用 $s_j$ 与 $s$ 的差可任意小来控制加权误差。因此右端第二项收敛于 $s$，故相减后趋于零。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

$\log\log t_k=\log(k\log q)=\log k+\log\log q$，对充分大的 $k$ 有效。将阈值代入正态尾概率后，主指数形如 $-c\log\log t_k$，相应指数项为 $(k\log q)^{-c}$。该级数在 $c>1$ 时收敛；在 $c<1$ 时，即使各项再除以 $\sqrt{\log k}$，所得级数仍然发散。因而重对数归一化可将概率级数的敛散性归结为网格序号的幂次项级数判别。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

上界要求 $q<(5/4)^2=25/16$，可取 $q=3/2$。下界要求增量指数满足 $ (7/8)^2/(1-1/q)<1$，同时满足 $2q^{-1/2}<1/8$。例如 $q=400$ 满足二者，因为 $2/\sqrt{400}=1/10<1/8$，且分母 $399/400$ 大于 $49/64$。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

当 $c>1$ 时，$|B_t|/b(t)$ 的上极限为一，故几乎必然最终不再超过 $c$。当 $0<c<1$ 时，由归一化过程的上极限为一知，几乎必然在任意晚的时刻超过 $c$；由下极限还可得到负侧对应的结论。$c=1$ 为临界值，仅凭上极限等于一不能判定恰等于阈值或严格超过阈值的事件是否在任意晚的时刻发生。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

单位时间区间内以 $B_n$ 为起点的增量过程与单位区间上的标准布朗运动同分布。由反射原理与并集概率不等式，最大绝对偏差超过 $\sqrt{6\log n}$ 的概率不超过 $4e^{-3\log n}=4n^{-3}$，这些概率构成收敛级数，故几乎必然最终不再超过阈值；除以 $b(t)$ 后趋于零。若阈值为固定有限常数，则各单位区间上的相应越界概率相同且为正，且各区间增量过程相互独立。由第二 Borel–Cantelli 引理，该固定阈值几乎必然被无穷多个区间的增量过程超过，故不能用作所述最终上界。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

$Y_t/b(t)=a [B_{ct}/b(ct)] [b(ct)/b(t)]$，其中第二个比值趋于 $\sqrt c$，因为 $\log\log(ct)/\log\log t\to1$。当 $a<0$ 时，上、下极限相互交换。故归一化过程的上极限为 $|a|\sqrt c$，下极限为 $-|a|\sqrt c$。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

$\psi(\lambda)=\log\cosh\lambda=\lambda^2/2+O(\lambda^4)$，对应方差为一。取 $\lambda=x/m$，则当 $x=o(m)$ 时，指数上界为
$-x^2/m+m[x^2/(2m^2)+O(x^4/m^4)]=-x^2/(2m)+O(x^4/m^3)$；
余项与主项之比趋于零。上述结果是最大部分和的指数概率上界，而非任意阈值下的尾概率渐近等式，也不蕴含相反方向的下界。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

在指数倾斜分布下，$ES_m$ 等于 $m\psi'(\lambda_m)=x_m+C\sqrt m$，方差为 $m\psi''(\lambda_m)$，与 $m$ 同阶。区间 $[x_m,x_m+2C\sqrt m]$ 以倾斜后的均值为中心，两端各相距 $C\sqrt m$。由 Chebyshev 不等式，区间外的概率上界渐近为 $\sigma^2/C^2$，可取充分大的固定 $C$ 使该上界不超过 $1/2$。由于 $x_m/\sqrt m\to\infty$，这一偏移量低于偏差阈值的增长阶，且 $\lambda_m\sqrt m=o(x_m^2/m)$，故还原至原分布后，对数概率的渐近主项不变。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

由向下取整的误差有界，得 $n_{k-1}/n_k\to1/q$，故 $m_k/n_k\to1-1/q$。将 $x_k=(1-\delta/2)\sigma\sqrt{2n_k\log\log n_k}$ 代入 $x_k^2/(2m_k\sigma^2)$，得到系数为 $(1-\delta/2)^2/(1-1/q)$ 的 $\log\log n_k$ 项。块增量的长度小于完整前缀长度，因而具有较小的方差及较低的对应尾概率；若错误使用 $n_k$，便会忽略对公比 $q>1$ 的进一步限制，即块长占比必须充分大，以保证概率级数发散。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

当 $0<c<1$ 时，样本均值几乎必然无穷多次超过上边界，且无穷多次低于下边界。当 $c>1$ 时，几乎必然存在一个依赖样本路径的随机整数 $N$，此后所有样本均值均位于界内。未确定随机时刻 $N$ 的尾部分布，故不能仅由这一最终包络结论计算从任意确定样本量 $n_0$ 起的同时覆盖概率。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

将 $s_n^2$ 表示为 $n^{-1}\sum_i(Y_i-\mu)^2-(\overline Y_n-\mu)^2$。由强大数定律，两项分别收敛于 $\sigma^2,0$，故 $s_n\to\sigma>0$ 几乎必然成立。因此 $s_n$ 最终严格为正；此前取零的有限步可任意定义归一化值，不影响渐近结果。在原归一化序列中再乘 $\sigma/s_n\to1$；由于该序列最终有界，且上、下极限分别为 $\pm1$，故乘以该因子后极限保持不变。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

指定有序前缀 $101$ 的概率为 $(2)_2(3)_1/(5)_3=6/60=1/10$。满足前三项恰有两个一的排列共有 $\binom32=3$ 个，故其概率为 $3/10$。在有放回模型下，指定前缀的概率为 $(2/5)^2(3/5)=12/125$。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

四次抽样颜色两两不同的概率为 $(10)_4/10^4=5040/10000=0.504$，故总变差上界为 $0.496$。至少有两次抽得同色的事件，在不放回模型下概率为零，在均匀有放回模型下概率为 $0.496$。据总变差距离的定义，其距离至少为该值，而耦合给出相同的上界。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

由于前两项同时成功的概率为零，任一可交换延拓的总成功数至多为一。单项成功概率为 $a_1=(2/3)/2=1/3$，因此 $N/3$ 为总成功数的期望，且不超过一，故 $N\le3$。构造长度为三、恰有一个一且其位置均匀分布的序列，其前两项恰有一个一的概率为 $2/3$，因而可达到延拓长度三。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

对同色有序对 $(a,a)$，不放回概率为 $p_a(M_a-1)/(N-1)$，有放回概率为 $p_a^2$，二者之差（后者减前者）为 $p_a(1-p_a)/(N-1)$；当 $p_a=0$ 时，两概率均为零。对异色有序对 $(a,b)$，不放回概率为 $p_a M_b/(N-1)=p_a p_b N/(N-1)$，不小于有放回概率。由于概率质量差的总和为零，故总变差距离等于同色有序对的正差之和，即 $(1-\sum_a p_a^2)/(N-1)$。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

不放回抽样的相应概率为 $(10)_3/(20)_3=2/19$，有放回抽样的相应概率为 $1/8$，二者绝对差为 $3/152$。精确的标签碰撞上界为 $1-(20)_3/20^3=29/200=0.145$，位置对的并集概率上界为 $3/20$，两者均大于所求事件的概率差。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

两个矩阵分别为 $\left(\begin{smallmatrix}1&a_1\\ a_1&a_2\end{smallmatrix}\right)$ 和 $(a_1-a_2)$，其半正定条件等价于 $a_1^2\le a_2\le a_1$（同时蕴含 $0\le a_1\le1$）。若两矩均严格为正，则在点 $a_2/a_1\in(0,1]$ 处赋予概率质量 $a_1^2/a_2\le1$，其余质量集中于零。直接计算知该测度的一阶矩和二阶矩分别为 $a_1,a_2$。边界情形 $a_1=0$ 则要求全部质量集中于零。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

该多项式在单位区间上非负，但其线性泛函值为 $L(t(t-1/2)^2)=a_3-a_2+a_1/4=0-1/6+1/12=-1/12$。对非负多项式取概率测度积分不能得到负值，故不存在混合测度表示，也不存在无限可交换延拓。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

均匀分布的一阶矩、二阶矩分别为 $1/2,1/3$。另取等概率集中于两点 $1/2-1/(2\sqrt3)$、$1/2+1/(2\sqrt3)$ 的测度。其均值为 $1/2$、方差为 $1/12$，故二阶矩也是 $1/3$。两概率测度不同，但其前两阶矩相同，由前缀概率的容斥公式得到相同的长度为二的排列概率。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

第一个矩阵等于列向量 $(1,1/2,1/4)^\top$ 与其自身的外积。第二个矩阵的元素为 $a_{i+j+1}-a_{i+j+2}=(1/4)2^{-(i+j)}$，等于 $(1,1/2)^\top$ 与其自身的外积乘以 $1/4$。因此两个矩阵均半正定。任何表示测度的方差均为 $a_2-a_1^2=0$，故该测度只能集中于其均值 $1/2$。此例中有限阶矩已唯一确定该点质量测度。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

由下降阶乘公式得 $a_1=1/2,a_2=1/3,a_3=1/4,a_4=1/4$。前三阶矩恰等于单位区间均匀分布的前三阶矩，故长度为三的前缀可无限延拓。对于原四项序列，偶数情形的第二个矩阵为
$$
\begin{pmatrix}1/6&1/12\\1/12&0\end{pmatrix},
$$
其行列式为 $-1/144<0$，故四项序列不存在无限可交换延拓。这说明更短前缀的无限可延拓性不能保证较长前缀具有相同性质。

</div>

## 第五十一章

[返回第五十一章习题](51_conditional_expectation_and_observed_information.md#习题)

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

分组 $\{a,b\}$ 的概率为 $1/2$，该组上的 $X$ 的积分为 $(1/8)0+(3/8)4=3/2$，故其条件均值为 $3$。分组 $\{c\}$ 的条件均值为 $2$。分组 $\{d\}$ 的概率为零，其上任意实数取值均满足式（51.1）。因此所有版本的取值依次为 $(3,3,2,r)$，其中 $r\in\mathbb R$。由命题 51.4，最小均方误差为
$$
\tfrac18(0-3)^2+\tfrac38(4-3)^2+\tfrac12(2-2)^2=\tfrac32.
$$

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

当 $0<y<1$ 时，条件分布为 $(0,y)$ 上的均匀分布。若 $y\le1/3$，条件尾概率为零；若 $y>1/3$，则条件尾概率为长度比 $(y-1/3)/y$。关于 $Y$ 的密度 $2y$ 积分，得到
$$
\mathbb P(X\ge1/3)=\int_{1/3}^1\frac{y-1/3}{y}\,2y\,\mathrm dy
=(1-1/3)^2=\frac49.
$$

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

由于 $U$ 独立于 $\sigma(Y)$，其条件均值等于 $\mathbb E U=0$。又 $1+Y$ 为有界的可测因子，由命题 51.3 得 $\mathbb E[X\mid\sigma(Y)]=(1+Y)0=0$。因为 $U^2=1$，故 $X^2=(1+Y)^2$ 关于 $\sigma(Y)$ 可测。其条件期望在 $Y=0,1$ 时分别取值 $1,4$。由 $\{|X|=2\}=\{Y=1\}$，知两事件的概率均为 $1/2$，且交事件的概率仍为 $1/2$，故 $X$ 与 $Y$ 不独立。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

令 $\mathcal G=\sigma(\mathbf1_{\{Y>1/2\}})$，$M=Y/2$ 为基于完整观测信息的最优预测。由塔式法则，分组信息下的最优预测为 $V=\mathbb E[M\mid\mathcal G]$。事件 $Y\le1/2$ 的概率为 $1/4$，该事件上 $M$ 的积分为 $\int_0^{1/2}(y/2)2y\,\mathrm dy=1/24$，故 $V=1/6$。另一组的概率为 $3/4$，该组上 $M$ 的积分为 $1/3-1/24=7/24$，故 $V=7/18$。由式（51.3），增加的均方误差为 $\mathbb E[(M-V)^2]$。由于 $V$ 亦为 $M$ 关于子 σ-代数 $\mathcal G$ 的最优预测，由命题 51.4 得 $\mathbb E[(M-V)^2]=\mathbb E[M^2]-\mathbb E[V^2]$。代入各分组的取值及概率，得到
$$
\frac18-\left(\frac14\cdot\frac1{36}+\frac34\cdot\frac{49}{324}\right)
=\frac1{216}.
$$

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

对任意 Borel 集 $A$，$K(y,A)=\mathbf1_A(y^2)$ 为 Borel 函数，且 $K(Y,A)=\mathbf1_{\{X\in A\}}$，故在每个事件 $\{Y\in B\}$ 上均满足式（51.1）。$K'(Y,A)$ 仅可能在事件 $\{Y=0\}$ 上与原函数不同；该事件概率为零，故所有积分检验式仍成立。联合分布集中在闭集 $\{(x,y):x=y^2\}$ 上。对每个 $y$，该闭集的 $x$ 截面仅含一个点，由 Tonelli 定理知该图形的平面 Lebesgue 测度为零。故联合分布不存在相对于平面 Lebesgue 测度的密度，式（51.5）的假设不成立。

</div>

## 第五十二章

[返回第五十二章习题](52_vector_limits_and_delta_method.md#习题)

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

令 $v=(1,2,0)^\top$，则 $\mathbb EZ_1=(0,0,3)^\top$，$Z_i-\mathbb EZ_1=vY_i$，且 $Y_i$ 的均值为零、方差为一。应用一维中心极限定理与连续映射定理，得 $\sqrt n(\bar Z_n-\mathbb EZ_1)\Rightarrow vG$，其中 $G\sim N(0,1)$。协方差矩阵 $vv^\top$ 的秩为一。在方向 $u=(u_1,u_2,u_3)^\top$ 上的极限投影方差为 $(u^\top v)^2$，当且仅当 $u_1+2u_2=0$ 时该方差为零。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

记 $p_n=\lambda/n$。行总方差满足 $np_n(1-p_n)\to\lambda$，故式（52.3）成立。取 $\varepsilon=1/2$，对充分大的 $n$ 有 $p_n<1/2$。此时仅当 $B_{nj}=1$ 才满足 $|X_{nj}|>\varepsilon$，因而式（52.4）的左端为 $np_n(1-p_n)^2\to\lambda>0$，Lindeberg 条件不成立。直接计算行和的特征函数，得到
$$
\varphi_{\sum_j X_{nj}}(t)
=e^{-it\lambda}\big(1+(\lambda/n)(e^{it}-1)\big)^n
\longrightarrow \exp\big(\lambda(e^{it}-1-it)\big).
$$
上述幂的极限由第十章引理 10.5 给出。将 Poisson$(\lambda)$ 分布的概率质量 $e^{-\lambda}\lambda^k/k!$ 代入特征函数的定义并对级数求和，知上述极限为 $P_\lambda-\lambda$ 的特征函数，其中 $P_\lambda\sim\operatorname{Poisson}(\lambda)$。故由一维 Lévy 连续性定理，行和依分布收敛于 $P_\lambda-\lambda$；该极限分布具有原子。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

将 $s_n^2$ 表示为 $n^{-1}\sum_i Z_i^2-\bar Z_n^2$。由第四十六章的有限绝对一阶矩强大数定律，第一项几乎必然收敛于 $\mathbb E Z_1^2$，因为此处的观测变量为 $Z_i^2$，其可积性仅要求 $Z_1$ 具有有限二阶矩。同理 $\bar Z_n\to\mu$ 几乎必然成立，故 $s_n\xrightarrow{\mathbb P}\sigma>0$。分子 $\sqrt n(\bar Z_n-\mu)$ 依分布收敛于 $N(0,\sigma^2)$。由命题 52.5，分子与分母的联合极限为 $(G,\sigma)$，其中 $G\sim N(0,\sigma^2)$。在正分母处应用连续比值映射，所得 $G/\sigma$ 服从标准正态分布。由于 $s_n=0$ 的概率趋于零，题设的取值约定不影响该极限。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

在 $x,y>0$ 上定义 $g(x,y)=\log x-\log y$，其在 $(a,b)$ 处的导数为 $J=(1/a,-1/b)$。任一计数为零时样本频率位于该开集之外，因此题设的取值约定符合定理 52.6。由例题 52.7 的向量中心极限定理，中心化常数为 $\log(a/b)$。利用该例的协方差矩阵，由 $J(a,b)^\top=0$，得极限方差为 $J\operatorname{diag}(a,b)J^\top=1/a+1/b$，故所求极限分布为 $N(0,1/a+1/b)$。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

由于 $g'(1/2)=0$，定理 52.6 给出根号样本量归一化误差的极限为集中于零点的点质量分布。直接展开二次多项式，得到
$$
g(\hat p_n)-1/4=-(\hat p_n-1/2)^2.
$$
由一维中心极限定理，$\sqrt n(\hat p_n-1/2)\Rightarrow G/2$，其中 $G\sim N(0,1)$。应用连续映射 $u\mapsto-u^2$，得 $n(g(\hat p_n)-1/4)\Rightarrow-G^2/4$，即 $-\frac14\chi_1^2$。由于导数在目标值处为零，一阶项消失，故误差的首个非零项具有频率误差平方的量级。

</div>
