# 第二章　随机变量、期望与方差

有两种发放积分的方案。甲直接给一分；乙抛两次公平硬币，每次出现正面就记一分。按两次独立抛投的模型，正正、正反、反正、反反四种记录等可能。正反与反正是两份不同的记录，但如果只关心总分，就应当把它们合在一起。于是，乙方案中零分和两分各以四分之一的概率出现，一分则以二分之一的概率出现。把分数按概率加权，两个方案的平均分都是一分。可是甲每次都给一分，乙有一半的机会偏离一分。只报平均分，显然没有说完这两个方案的区别。怎样从试验记录得到一张分数的概率表？平均分能不能拆成两次抛投分别计算？如果手头没有完整的概率表，又能对偏离平均分的机会说些什么？

## 2.1　从试验记录到取值概率

本章的有限概率空间记为 $(\Omega,\mathbb P)$，其中 $\Omega$ 是非空有限集合，事件是它的子集。记 $p_\omega=\mathbb P(\{\omega\})$，则各 $p_\omega$ 非负，且总和为一。任意事件 $A$ 都是其中单点事件的不交并，因而 $\mathbb P(A)=\sum_{\omega\in A}p_\omega$。允许某些 $p_\omega$ 为零：一个事件的概率为一，意味着它包含所有正概率的结果，不一定包含整个 $\Omega$。

**定义 2.1（随机变量与推送分布）。** 有限概率空间 $(\Omega,\mathbb P)$ 上的实值随机变量是一个函数 $X:\Omega\to\mathbb R$。记它的取值集合为 $D_X=X(\Omega)$，并对每个 $x\in\mathbb R$ 记
$$
p_X(x)=\mathbb P(X=x),\qquad
\{X=x\}=\{\omega\in\Omega:X(\omega)=x\}.
$$
$X$ 的推送分布是把原空间的概率按 $X$ 的取值重新归组后得到的分布。对任意 $B\subseteq\mathbb R$，它给出
$$
\mathbb P_X(B)=\mathbb P(X^{-1}(B))
=\sum_{x\in D_X\cap B}p_X(x),
$$
其中 $X^{-1}(B)=\{\omega\in\Omega:X(\omega)\in B\}$。

最后一个等号来自不交求和：每条记录只落入一个取值组。取 $B=\mathbb R$，便知这些组的概率总和为一。即使 $B$ 是无限集合，求和也只涉及有限个取值。还要区分函数取到的值与正概率出现的值：如果某个值只由零概率的结果产生，它属于 $D_X$，却可以不列在概率表里。

随机变量与它的分布不是同一件事。用同一份两次抛投的记录，既可以记总分，也可以只记第一次的分数。两次单独的分数有相同的分布，但在正反这条记录上，一个为一，另一个为零。分布保留了各个值出现的概率，没有保留产生这些值的具体记录。

## 2.2　期望：按概率加权

算乙方案的平均分，可以在四条记录上逐条算，也可以先合并相同分数再算。合并以后，三个取值不能一律等权：中间的一分对应两条记录，它的权重是两端各自权重的两倍。

**定义 2.2（期望）。** 有限概率空间上的实值随机变量 $X$ 的期望为
$$
\mathbb E X=\sum_{\omega\in\Omega}X(\omega)p_\omega
=\sum_{x\in D_X}x\,p_X(x).
$$
第二个等号是将第一项求和中所有满足 $X(\omega)=x$ 的结果归到一起。同样，给定函数 $g:D_X\to\mathbb R$，记 $g(X)(\omega)=g(X(\omega))$，按 $X$ 的取值分组便得
$$
\mathbb E[g(X)]=\sum_{x\in D_X}g(x)p_X(x).
$$

期望不一定是一次试验可能出现的值。一次公平抛投的分数只能是零或一，期望却是 $1/2$。对常数 $c$，各点概率之和为一，所以 $\mathbb E c=c$。

**命题 2.1（期望的线性）。** 设 $m\ge 1$ 是整数，$X_1,\ldots,X_m$ 是同一有限概率空间上的实值随机变量，$a_1,\ldots,a_m$ 是实数。则
$$
\mathbb E\!\left(\sum_{i=1}^m a_iX_i\right)
=\sum_{i=1}^m a_i\mathbb E X_i.
$$

**证明。** 变量之和在每个结果上逐点计算。把它代入期望，再交换两个有限求和的次序，得到
$$
\begin{aligned}
\mathbb E\!\left(\sum_{i=1}^m a_iX_i\right)
&=\sum_{\omega\in\Omega}p_\omega
  \sum_{i=1}^m a_iX_i(\omega)\\
&=\sum_{i=1}^m a_i\sum_{\omega\in\Omega}p_\omega X_i(\omega)
=\sum_{i=1}^m a_i\mathbb E X_i.
\end{aligned}
$$

对任意事件 $A$，它的指标变量 $\mathbf 1_A$ 在 $A$ 上取一，在其余结果上取零。因此 $\mathbb E\mathbf 1_A=\mathbb P(A)$。要数若干次试验中某种结果出现了几次，可以把每次对应的指标相加。求平均次数时，只需把各次出现的概率相加，无须知道这些试验是否独立，也无须先列出总次数的分布。

## 2.3　方差：离平均值有多远

如果把各个结果与均值的差直接加权平均，正负偏差会抵消。事实上，取 $\mu=\mathbb E X$，由线性立刻得到 $\mathbb E(X-\mu)=0$，无论分数集中还是分散。先平方再平均，可以避免这种抵消；而且在研究几个变量的和时，平方展开会告诉我们波动来自哪里。

**定义 2.3（方差）。** 设 $X$ 是有限概率空间上的实值随机变量，$\mu=\mathbb E X$。$X$ 的方差定义为
$$
\operatorname{Var}(X)=\mathbb E[(X-\mu)^2].
$$

**命题 2.2（方差的计算与零方差）。** 对有限概率空间上的任意实值随机变量 $X$，
$$
\operatorname{Var}(X)=\mathbb E(X^2)-(\mathbb E X)^2\ge 0.
$$
方差为零当且仅当 $\mathbb P(X=\mathbb E X)=1$。

**证明。** 展开平方并用期望的线性，有
$$
\mathbb E[(X-\mu)^2]
=\mathbb E(X^2)-2\mu\,\mathbb E X+\mu^2
=\mathbb E(X^2)-\mu^2.
$$
从定义看，方差是各项 $p_\omega(X(\omega)-\mu)^2$ 的和，每项都非负。和为零恰好意味着每个正概率的结果都满足 $X(\omega)=\mu$，这又恰好意味着 $\mathbb P(X=\mu)=1$。

方差的非负平方根 $\sigma=\sqrt{\operatorname{Var}(X)}$ 称为标准差，它与 $X$ 使用相同的单位。零方差表示在概率意义下没有波动；在零概率的结果上改动变量的值，既不改变均值，也不改变方差。

## 2.4　协方差：波动怎样一起发生

把公平硬币抛两次，与只抛一次、把分数抄到两栏，得到的每一栏都有相同的分布。但抄写方案不可能得到一分：两栏要么同为零，要么同为一。可见，两栏各自的方差还不足以决定总分的方差；还要看它们的偏差如何配对。

**定义 2.4（协方差）。** 设 $X,Y$ 是同一有限概率空间上的实值随机变量，$\mu=\mathbb E X$、$\nu=\mathbb E Y$。定义
$$
\operatorname{Cov}(X,Y)=\mathbb E[(X-\mu)(Y-\nu)].
$$
两者同时高于各自均值、或同时低于各自均值，乘积为正；一高一低时，乘积为负。协方差是把这些贡献按概率合在一起的结果。

**命题 2.3（协方差公式与和的方差）。** 设 $X,Y$ 是同一有限概率空间上的实值随机变量，$a,b\in\mathbb R$。则
$$
\operatorname{Cov}(X,Y)=\mathbb E(XY)-\mathbb E X\,\mathbb E Y,
$$
$$
\operatorname{Var}(aX+bY)
=a^2\operatorname{Var}(X)+b^2\operatorname{Var}(Y)
 +2ab\operatorname{Cov}(X,Y).
$$

**证明。** 展开定义中的偏差乘积，取期望得到
$$
\operatorname{Cov}(X,Y)
=\mathbb E(XY)-\nu\,\mathbb E X-\mu\,\mathbb E Y+\mu\nu
=\mathbb E(XY)-\mu\nu.
$$
由线性，$aX+bY$ 与其均值的差是 $a(X-\mu)+b(Y-\nu)$。将它平方，两个平方项取期望分别给出 $a^2\operatorname{Var}(X)$ 和 $b^2\operatorname{Var}(Y)$，交叉项取期望给出 $2ab\operatorname{Cov}(X,Y)$。

对于同一空间上的有限列实值随机变量，也可以把各变量的偏差相加再平方。每个偏差的平方出现一次，每一对不同编号的偏差乘积出现两次。因此，若这些变量两两协方差为零，和的方差就是各方差之和。

**定义 2.5（随机变量的独立）。** 同一有限概率空间上的实值随机变量 $X,Y$ 称为独立的，如果对每个 $x\in D_X$、$y\in D_Y$，都有
$$
\mathbb P(X=x,Y=y)=p_X(x)p_Y(y).
$$
这里左边是两个取值事件的交概率。事件独立指交概率等于各自概率之积，不要求两个事件有正概率。将上式对 $x\in D_X\cap B$、$y\in D_Y\cap C$ 求和，由各取值对的事件互不相交，可得 $\mathbb P(X\in B,Y\in C)=\mathbb P(X\in B)\mathbb P(Y\in C)$。反过来，只须在后一等式中取单点集，就得到定义中的条件。

**命题 2.4（独立推出零协方差）。** 若 $X,Y$ 是同一有限概率空间上相互独立的实值随机变量，则 $\operatorname{Cov}(X,Y)=0$。

**证明。** 按取值对 $(x,y)$ 分组，再用独立条件，
$$
\begin{aligned}
\mathbb E(XY)
&=\sum_{x\in D_X}\sum_{y\in D_Y}xy\,\mathbb P(X=x,Y=y)\\
&=\sum_{x\in D_X}\sum_{y\in D_Y}xy\,p_X(x)p_Y(y)\\
&=\left(\sum_{x\in D_X}x\,p_X(x)\right)
  \left(\sum_{y\in D_Y}y\,p_Y(y)\right).
\end{aligned}
$$
最后一行是 $\mathbb E X\,\mathbb E Y$，代入协方差公式即得结论。

**反例（零协方差不推出独立）。** 在 $\Omega=\{-1,0,1\}$ 上赋予三个结果各 $1/3$ 的概率，令 $X(\omega)=\omega$、$Y(\omega)=\omega^2$。有 $\mathbb E X=0$、$\mathbb E Y=2/3$，而 $XY$ 的三个值依次为 $-1,0,1$，所以 $\mathbb E(XY)=0$，协方差为零。但是
$$
\mathbb P(X=0,Y=0)=\frac13,\qquad
\mathbb P(X=0)\mathbb P(Y=0)=\frac19.
$$
因此二者不独立。事实上，知道 $X$ 就知道 $Y$；协方差为零，只是因为偏差乘积的正负贡献抵消了。

**例题 2.1　两次抛投与抄写一次。** 设 $I_1,I_2$ 为两次公平抛投的正面指标。四条记录各有概率 $1/4$，两个指标各以概率 $1/2$ 取一；每个取值对的概率都是两个边缘概率之积，所以 $I_1,I_2$ 独立。由 $I_i^2=I_i$ 得 $\operatorname{Var}(I_i)=1/2-(1/2)^2=1/4$。于是乙方案的总分 $S=I_1+I_2$ 满足
$$
\mathbb E S=1,\qquad \operatorname{Var}(S)=\frac14+\frac14=\frac12.
$$
也可从分布核对：$S$ 取 $0,1,2$ 的概率分别为 $1/4,1/2,1/4$，偏差平方在两端为一，在中间为零。如果把第一次的分数抄到第二栏，总分就变成 $2I_1$。它仍有均值一，却每次都偏离一分，方差为一。固定给一分的甲方案则没有波动，方差为零。

## 2.5　没有完整分布表，怎样估计概率

如果只知道均值与方差，通常不能精确求出大幅偏离均值的概率。不过，对一个非负变量来说，每个达到门槛的取值都至少贡献“门槛乘以该结果的概率”那么多的期望。把这些贡献加起来，就能反过来限制达到门槛的机会。

**命题 2.5（Markov 不等式）。** 设 $Z$ 是有限概率空间上的实值随机变量，满足 $\mathbb P(Z\ge 0)=1$。对任意实数 $t>0$，
$$
\mathbb P(Z\ge t)\le \frac{\mathbb E Z}{t}.
$$

**证明。** 记 $A=\{Z\ge t\}$。在 $A$ 上，$Z\ge t$；在 $A$ 之外的正概率结果上，$Z\ge 0$。所以在所有正概率的结果上，$Z\ge t\mathbf 1_A$。把各点不等式乘以相应的概率后求和，得到 $\mathbb E Z\ge t\mathbb E\mathbf 1_A=t\mathbb P(A)$。由于 $t>0$，除以 $t$ 即得所需不等式。

非负条件不能删除。例如，令 $Z$ 以相同概率取 $-1$ 和 $1$。虽然 $\mathbb E Z=0$，但 $\mathbb P(Z\ge 1)=1/2$。取负值的结果抵消了取正值的结果对均值的贡献。要用 Markov 不等式估计偏离均值的概率，可以先把偏差平方。

**命题 2.6（Chebyshev 不等式）。** 设 $X$ 是有限概率空间上的实值随机变量，$\mu=\mathbb E X$、$\sigma^2=\operatorname{Var}(X)$。对任意实数 $t>0$，
$$
\mathbb P(|X-\mu|\ge t)\le\frac{\sigma^2}{t^2}.
$$

**证明。** 取 $Z=(X-\mu)^2$，它在每个结果上都非负，且 $\mathbb E Z=\sigma^2$。因为 $t>0$，事件 $\{|X-\mu|\ge t\}$ 等于 $\{Z\ge t^2\}$，而 $t^2$ 是正门槛。对 $Z$ 应用 Markov 不等式即得结论。

Chebyshev 不等式也可以读成：$X$ 落在开区间 $(\mu-t,\mu+t)$ 内的概率至少是 $1-\sigma^2/t^2$。两条不等式都允许把左边的 $\ge$ 换成 $>$，因为事件变小了；上界大于一时，可改用一。门槛 $t=0$ 时，两式原来的左边都等于一，右边却不能相除。若 $\sigma=0$，对每个正门槛，偏离概率都是零；但不能照搬以标准差为单位的写法：例如 $X$ 为常数时，$\mathbb P(|X-\mu|\ge 2\sigma)=1$，并不小于等于 $1/4$。用 $t=k\sigma$ 代入须有 $\sigma>0$、$k>0$。

**例题 2.2　恰好踩在门槛上。** 仍用例题 2.1 的总分 $S$。若只用均值，Markov 不等式给出 $\mathbb P(S\ge 2)\le 1/2$；而从记录可知，只有正正达到两分，实际概率是 $1/4$。若问总分偏离均值至少一分的机会，Chebyshev 不等式给出
$$
\mathbb P(|S-1|\ge 1)\le \frac{1/2}{1^2}=\frac12.
$$
这里恰好达到上界，因为 $S=0$ 和 $S=2$ 都正好偏离一分，两种情况的概率相加为 $1/2$。如果问的是偏离**超过**一分，概率则为零。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1　合并取值。** 给定有限概率空间与变量 $X$：

$$
\begin{array}{c|ccccc}
\omega&a&b&c&d&e\\ \hline
p_\omega&1/8&3/8&1/4&1/4&0\\
X(\omega)&-1&0&0&2&5
\end{array}
$$

写出 $D_X$ 和 $X$ 的分布，求 $\mathbb E X$ 与 $\operatorname{Var}(X)$。令 $Z=\mathbf 1_{\{X=5\}}$，判断 $Z$ 是否在整个 $\Omega$ 上为常数，并求 $\operatorname{Var}(Z)$。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2　无放回抽样。** 袋中有两只红球和三只蓝球，球可以逐只区分。依次均匀抽出两球，不放回，即每个由不同球组成的有序对等可能。设 $I_1,I_2$ 是两次抽到红球的指标，$S=I_1+I_2$。求 $S$ 的分布、$\operatorname{Cov}(I_1,I_2)$ 及 $\operatorname{Var}(S)$。若改为每次均匀抽取且抽后放回，$S$ 的方差怎样变化？

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3　两个二值变量。** 设 $U,V$ 是同一有限概率空间上的随机变量，均只取 $0$ 或 $1$。证明：$\operatorname{Cov}(U,V)=0$ 当且仅当 $U,V$ 独立。论证须包括其中一个变量为常数的情形。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4　用频率估计正面概率。** 独立抛投同一枚正面概率为 $p\in[0,1]$ 的硬币 $n$ 次，其中 $n\ge 1$。设 $H$ 是正面总次数。写出任一条抛投记录的概率，求 $\mathbb E H$ 与 $\operatorname{Var}(H)$，并对任意 $\varepsilon>0$ 给出 $\mathbb P(|H/n-p|\ge\varepsilon)$ 的 Chebyshev 上界。如果不知道 $p$，按这个上界至少要取多大的 $n$，才能保证频率与 $p$ 相差至少 $1/10$ 的概率不超过 $1/20$？

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5　何时达到上界？** 在命题 2.5 的条件下，证明 Markov 不等式取等号当且仅当 $\mathbb P(Z\in\{0,t\})=1$。利用这个结论，找出 Chebyshev 不等式取等号时的所有分布：给定均值 $m\in\mathbb R$ 和门槛 $t>0$，哪些方差 $v\ge 0$ 可以取到等号？对每个可行的 $v$ 给出一个有限模型。

</div>
