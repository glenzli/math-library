# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由定义 1.3，$f(s)=\frac14+\frac34s$。命题 1.5 给出 $q_0=0$ 和
$$
1-q_{n+1}=1-f(q_n)=\frac34(1-q_n).
$$
从 $1-q_0=1$ 出发，归纳得 $1-q_n=(3/4)^n$，即 $q_n=1-(3/4)^n$。由定理 1.6 证明中的极限关系，$q=\lim_{n\to\infty}q_n=1$。

由于空代之后仍是空代，$\{T=n\}=A_n\setminus A_{n-1}$。所以对每个 $n\ge1$，
$$
\mathbb P(T=n)=q_n-q_{n-1}
=\left(\frac34\right)^{n-1}-\left(\frac34\right)^n
=\frac14\left(\frac34\right)^{n-1}.
$$

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 由命题 1.5 和命题 1.4，$q_1=f(0)=p_0$。由于 $A_1\subseteq A$，若 $q=0$，则 $p_0=q_1\le q=0$。反过来，若 $p_0=0$，则 $f(0)=0$，故定理 1.6 给出 $q=0$。

若 $p_0=0$，已有 $q=q_1=0$；若 $p_0=1$，第一代以概率一为空，故 $q=q_1=1$。若 $0<p_0<1$，则至少有一个 $k\ge1$ 满足 $p_k>0$，从而
$$
q_2=f(p_0)=p_0+\sum_{k=1}^{\infty}p_kp_0^k>p_0.
$$
由 $A_2\subseteq A$ 得 $q\ge q_2>q_1$。因此，满足 $q=q_1$ 的恰是 $p_0=0$ 或 $p_0=1$ 的分布。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 由命题 1.5，$q_0=0\le a$。若 $q_n\le a$，则由命题 1.4 的单调性，
$$
q_{n+1}=f(q_n)\le f(a)\le a.
$$
故 $q_n\le a$ 对所有 $n\ge0$ 成立。由定理 1.6 证明中的 $q_n\to q$，取极限得 $q\le a$。

给定分布的生成函数为 $f(s)=\frac15+\frac45s^3$。取 $a=1/4$，则
$$
f(1/4)=\frac15+\frac45\left(\frac14\right)^3
=\frac{17}{80}<\frac14.
$$
由第一问得 $q\le1/4$，再由定理 1.6 的不动点等式与命题 1.4 的单调性，$q=f(q)\le f(1/4)<1/4$。另一方面，命题 1.5 给出
$$
q_2=f(1/5)=\frac15+\frac{4}{625}>\frac15.
$$
由于 $q\ge q_2$，得到严格下界 $q>1/5$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 生成函数为 $f(s)=(1+s^2)/2$。方程 $f(s)=s$ 等价于 $(s-1)^2=0$，所以 $1$ 是唯一的不动点。由定理 1.6，$q=1$。这里的平均子代数是 $2\cdot(1/2)=1$，与例题 1.8 相同，但例题 1.8 的灭绝概率是 $0$。

由命题 1.5 及 $q_n=1-u_n$，
$$
u_0=1,\qquad u_{n+1}=1-\frac{1+(1-u_n)^2}{2}
=u_n\left(1-\frac{u_n}{2}\right).
$$
若 $0<u_n\le1$，则右端为正且不超过 $u_n$。由归纳法，所有 $u_n$ 都在 $(0,1]$ 内，可以取倒数：
$$
\frac1{u_{n+1}}-\frac1{u_n}
=\frac1{2-u_n}.
$$
右端介于 $1/2$ 与 $1$ 之间。从第 $0$ 项到第 $n-1$ 项相加，利用 $u_0=1$，得到
$$
1+\frac n2\le\frac1{u_n}\le1+n.
$$
$n=0$ 时两边也成立。对正数取倒数并反转不等号，即得所求的两个界。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 若 $p_k=0$ 对所有 $k\ge2$ 成立，则 $p_0=1-p_1>0$。对 $0\le s<1$，
$$
f(s)-s=(1-p_1)(1-s)>0,
$$
故 $[0,1)$ 内没有不动点。

否则，取一个满足 $p_k>0$ 的 $k\ge2$。当 $0\le s<t<1$ 时，命题 1.9 证明中的每个内层和 $\sum_{j=0}^{\ell-1}s^j$ 都随 $s$ 不减。其中 $\ell=k$ 的和含有一次项，故从 $s$ 到 $t$ 至少增加 $t-s$。各项权重非负，因而 $D(t)-D(s)\ge p_k(t-s)>0$。所以 $D$ 在 $[0,1)$ 上严格递增，而该区间里的不动点方程等价于 $D(s)=1$，至多有一个解。

由命题 1.4，$1$ 总是不动点。因此，恰有两个不同不动点，等价于在 $[0,1)$ 内还有一个不动点。由定理 1.6，这又等价于 $q<1$。在题设 $p_1\ne1$ 下，命题 1.9 给出其充要条件为 $m>1$，包括 $m=+\infty$ 的情形。此时两个不动点就是 $q$ 和 $1$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** $m=(1+3)/2=2$，$\mathbb E X^2=(1+9)/2=5$，所以 $\sigma^2=1$。每个个体至少有一个子代，从一位祖先出发不可能出现空代，故定理 2.4 给出 $\mathbb P(W=0)=0$。但是式（2.3）给出 $\operatorname{Var}(W)=1/2$，极限虽几乎处处正，却不是常数。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 生成函数为 $(1/4+3s/4)^2$，不动点方程等价于 $9s^2-10s+1=(s-1)(9s-1)=0$。取较小根得 $q=1/9$。这里 $m=3/2$、$\sigma^2=3/8$，故 $\sigma^2/[m(m-1)]=1/2$。由式（2.2）与 $W_0=1$，有 $\operatorname{Var}(W_n)=\tfrac12(1-(2/3)^n)$；由式（2.3），均方误差为 $\tfrac12(2/3)^n$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 把总人数按祖先分开，归一化变量是 $k$ 个单祖先归一化变量之和。各自几乎必然及在 $L^2$ 收敛，可数性问题这里仅涉及有限个祖先，且 $L^2$ 的三角不等式保证总和也在 $L^2$ 收敛。极限为 $k$ 个独立的 $W$ 之和，所以均值为 $k$，方差为 $k\sigma^2/[m(m-1)]$。因没有负项，和为零恰当各项皆零，概率为 $q^k$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** $W_n=W_j+\sum_{i=j+1}^n D_i$，每个后续增量在给定 $\mathcal F_{i-1}$ 时均值为零，而 $W_j$ 已经可测。因此协方差为 $\operatorname{Var}(W_j)=\sigma^2(1-m^{-j})/[m(m-1)]$。令 $n\to\infty$，由柯西–施瓦茨与 $L^2$ 收敛，$\mathbb E[W_jW_n]\to\mathbb E[W_jW]$，均值也收敛，故 $\operatorname{Cov}(W_j,W)$ 同样等于 $\operatorname{Var}(W_j)$。当 $j\ge1$ 且 $\sigma^2>0$ 时，这个共同部分的方差严格为正。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 给定祖先有 $k$ 个子代，终极灭绝当且仅当这 $k$ 棵子树均灭绝，所以联合概率为 $p_kq^k$，除以 $q$ 即得公式（$k=0$ 时用 $q^0=1$）。对满足 $p_k>0$ 的 $k\ge1$，在给定祖先有 $k$ 个子代的条件下，设 $B_i$ 是第 $i$ 棵子树的任意事件，$A_i$ 是该树灭绝。独立性给出
$$
\mathbb P\Bigl(\bigcap_{i=1}^k B_i\,\Bigm|\,X_\varnothing=k,A\Bigr)
=\frac{\prod_{i=1}^k\mathbb P(B_i\cap A_i)}{q^k}
=\prod_{i=1}^k\mathbb P(B_i\mid A_i).
$$
当 $k=0$ 无子树需要比较。例题 2.5 中 $\widetilde p_0=2/3,\ \widetilde p_2=1/3$，条件平均为 $2/3$。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 对等比级数求和得 $f(s)=1/(2-s)$，故 $g(u)=u/(1+u)$，即 $1/g(u)=1/u+1$（$u>0$）。于是 $u_n=1/(n+1)$，更一般地 $1-F_n(s)=(1-s)/(1+n(1-s))$；$s=1$ 时也成立，因为两边均为零。条件生成函数为
$$
\frac{F_n(s)-F_n(0)}{u_n}=\frac{s}{1+n(1-s)}.
$$
展开等比级数可见，条件下取 $j\ge1$ 的概率是 $\frac1{n+1}(\frac n{n+1})^{j-1}$（$n=0$ 时集中在 $1$）。由 $f'(1)=1,f''(1)=2$ 或逐项计算，原子代分布的方差为 $2$。所以 $n u_n=n/(n+1)\to1=2/\sigma^2$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** $\mathbb E X=1$、$\mathbb E X^2=3$，故 $\sigma^2=2$、$a=1$。由式（3.1）有 $n\mathbb P(Z_n>0)\to1$。由式（3.2）在 $x=2$ 取补事件，得 $\mathbb P(Z_n>2n\mid Z_n>0)\to e^{-2}$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 至少一支活到第 $n$ 代的概率是 $1-(1-u_n)^k\sim k u_n$，所以乘 $n$ 后趋于 $k/a$。给定至少一支活着，至少两支活着的条件概率不超过 $\binom{k}{2}u_n^2/[1-(1-u_n)^k]\to0$。条件于恰一支存活，按其编号分组；由各支独立性，这一支人数的分布恰与单祖先人数条件于存活相同，其余支皆为空。因此总人数除以 $n$ 的条件分布函数，与单支条件分布函数最多相差「至少两支存活」的条件概率。由式（3.2）得结论。$k=1$ 时这项差本来就是零。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 由第一章的临界灭绝结论，$T<\infty$ 几乎必然。因 $Z_n$ 一旦为空就再无后代，有 $\mathbb P(T>n)=u_n$。把 $T^r$ 写成差分和，并对非负项用单调收敛，
$$
\mathbb E T^r
=\sum_{n=0}^\infty\bigl((n+1)^r-n^r\bigr)\,u_n.
$$
对 $r>0$，差分由均值定理渐近于 $r n^{r-1}$，而 $u_n\sim1/(an)$。故尾项与 $(r/a)n^{r-2}$ 同阶。级数在 $r<1$ 时收敛，在 $r\ge1$ 时发散，特别地 $\mathbb E T=+\infty$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 当每人都恰有一个子代，$Z_n=1$、$u_n=1$，所以给定存活的 $Z_n/n=1/n$ 趋于零。此时 $f(s)=s$、$g(u)=u$，引理中的代数展开仍以 $a=0$ 成立；但 $u_n$ 不趋零，而且倒数差恒为零，不能再从 $1/(nu_n)\to0$ 取倒数得到一个有限常数。确定性例外必须从有限正方差的临界结论中排除。

</div>
