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

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** $f(y)=1-p+py$，所以式（4.2）给 $H(z)=(1-p)z/(1-pz)$。展开几何级数得到 $\mathbb P(V=n)=(1-p)p^{n-1}$（$n\ge1$）。由幂级数在 $z=1$ 附近收敛，可求导得 $\mathbb EV=1/(1-p)$、$\mathbb E[V(V-1)]=2p/(1-p)^2$，所以 $\operatorname{Var}V=p/(1-p)^2$。这也等于式（4.1）中 $\sigma^2=p(1-p)$ 除以 $(1-p)^3$。逐人登记时，产生一个子代使队列长度保持一，无子代才变成零；总人数就是第一次无子代前的连续传递次数再加一。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** $n$ 个独立的 Poisson$(\lambda)$ 之和服从 Poisson$(n\lambda)$，例如将它们的概率生成函数相乘就能看出。因此式（4.3）给
$$
\mathbb P(V=n)=\frac1n\,e^{-n\lambda}\frac{(n\lambda)^{n-1}}{(n-1)!}
  =e^{-n\lambda}\frac{(n\lambda)^{n-1}}{n!}.
$$
$n=1$ 给 $e^{-\lambda}$，即祖先不生子代；$n=2$ 得 $\lambda e^{-2\lambda}$，即祖先生一个子代、这一个子代不再生。由命题 4.1，均值为 $1/(1-\lambda)$，无需对上面的完整级数重新求和。有限总人数概率和为一，因为 $\lambda<1$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 队列公式要求子代数的总和等于 $n-1$，而每个子代数都是偶数，所以 $n$ 必为奇数。对 $n=2k+1$，独立和恰为 $2k$ 当且仅当有 $k$ 位取 $2$、$k+1$ 位取 $0$，故
$$
\mathbb P(V=2k+1)=\frac1{2k+1}\binom{2k+1}{k}p^k(1-p)^{k+1}
=\frac1{k+1}\binom{2k}{k}p^k(1-p)^{k+1}.
$$
后面的组合系数是第 $k$ 个 Catalan 数。$k=2$ 时，祖先分出两支后，恰一支继续分出两个子代，另一支和末端两个子代都断。哪一支继续有两种选择，故系数为二，与公式一致。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** $m=3/8+3/8=3/4$，$\mathbb E\xi^2=3/8+9/8=3/2$，故 $\sigma^2=15/16$。从 $V_0=1$ 出发，$a_1=7/4$、$v_1=15/16$；再代入递推，
$$
a_2=1+\tfrac34\cdot\tfrac74=\tfrac{37}{16},\qquad
v_2=\tfrac34\cdot\tfrac{15}{16}+\tfrac{15}{16}\left(\tfrac74\right)^2
=\tfrac{915}{256}.
$$
命题 4.1 给 $\mathbb EV=4$，$\operatorname{Var}V=(15/16)/(1/4)^3=60$。即使随机变量每次都取有限值，其尾部也可能让二阶矩无穷；这里用有限深度的统一二阶界及单调收敛，才可把方差递推送到完整家系上。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** $q=H(1)$ 是 $q=1-p+pq^2$ 的较小根，即 $q=(1-p)/p\in(0,1)$。若祖先生了 $k$ 个子代，整棵家系最终灭绝的条件概率为 $q^k$。所以给定灭绝，祖先子代数概率变为 $\widetilde p_k=p_k q^k/q$；在本题中 $\widetilde p_0=p$，$\widetilde p_2=1-p$。给定 $k$ 及灭绝，原来独立的各子树分别被限制在自己的灭绝事件上，这些限制仍按乘积条件概率分解，因而各支独立并同样按这个变换递归。新过程均值 $2(1-p)<1$，由命题 4.1 得
$\mathbb E[V\mid V<\infty]=1/(2p-1)$。未条件化时有概率 $1-q>0$ 使 $V=\infty$，因此 $\mathbb EV=\infty$。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 题解。** 据亲代定子代，有
$$
F_A(s)=\tfrac13+\tfrac23s_As_B,\qquad
F_B(s)=\tfrac12+\tfrac12s_A^2,\qquad
M=\begin{pmatrix}2/3&2/3\\1&0\end{pmatrix}.
$$
虽然 $A$ 的两类子代数同时为零或同时为一，并不独立，给定类型计数以后两支子家系才是独立的。由 $F(0)$ 得 $q^{(1)}=(1/3,1/2)^\top$，再代入 $F$ 得 $q^{(2)}=(4/9,5/9)^\top$。三位祖先独立开始，第 $2$ 代为空要求三支家系相应代都为空，概率为 $(4/9)^2(5/9)=80/729$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 题解。** 两条跨类型边都存在，故不可约；$M$ 的特征值为 $1/4\pm\sqrt{(1/4)(1/2)}=(1\pm\sqrt2)/4$，所以谱半径为 $(1+\sqrt2)/4<1$。再由
$$
I-M=\begin{pmatrix}3/4&-1/4\\-1/2&3/4\end{pmatrix},\qquad
(I-M)^{-1}=\begin{pmatrix}12/7&4/7\\8/7&12/7\end{pmatrix},
$$
得到从第一种类型出发的均值向量为 $(12/7,4/7)$，从第二种出发为 $(8/7,12/7)$。各自的总人数均值是行和 $16/7,20/7$；每个都已经计入那位起始祖先。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 题解。** 矩阵 $M=\begin{pmatrix}0&2\\3/4&0\end{pmatrix}$，因此 $\rho=\sqrt{3/2}>1$。两类灭绝概率满足 $q_A=q_B^2$、$q_B=1/4+(3/4)q_A$，联立得到 $3q_B^2-4q_B+1=0$，两个解为 $1/3,1$。逐坐标较小的解是 $(q_A,q_B)=(1/9,1/3)$，按命题 5.1 应取它。开始于 $A$，会立即得到两支独立的 $B$ 家系，需同时灭绝，概率平方；开始于 $B$ 则有首代直接为空的机会，故不能把两类概率统一成一个数。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 题解。** 两种模型都有零的同类子代均值，互相转类的均值均为一，故都是 $M=\begin{pmatrix}0&1\\1&0\end{pmatrix}$，谱半径为一。第一种各自恰生一个子代，单祖先家系永远人数一、类型交替，故 $q=(0,0)^\top$。第二种的 $F$ 分别为 $(1+s_B^2)/2$ 与 $s_A$。固定点要求 $q_B=q_A$，以及 $q_A=(1+q_A^2)/2$；唯一解 $q_A=q_B=1$，故几乎必然灭绝。差别不在平均下一代的类型数，而是第一种始终单链、第二种允许一支断掉或一分为二。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 题解。** 按 $A,B$ 排列，$M=\begin{pmatrix}0&r\\0&2p\end{pmatrix}$，所以谱半径是 $2p>1$。从 $B$ 起步只出现 $B$，其灭绝概率是 $1-p+ps^2=s$ 的较小根 $q_B=(1-p)/p<1$。从 $A$ 出发，无子代先发生的概率是 $1-r$，否则得到正好一支 $B$ 家系，所以 $q_A=1-r+r q_B$。当且仅当 $r=0$ 时 $q_A=1$，此时 $A$ 根本到不了超临界的 $B$。即使 $r>0$ 图仍可约，因为 $B$ 永远不能产生 $A$，只是从所问初始类型已经能够走到持续生长的那一类。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**解 6.1。** 记 $\rho=x/(at)$，$Y$ 为均值 $at$ 的指数变量，故 $\operatorname{Var}Y=(at)^2$。条件于 $J$，$W_t(x)$ 的均值为 $atJ$、方差为 $(at)^2J$。Poisson 变量的均值和方差都为 $\rho$，故
$$
\mathbb E W_t(x)=at\rho=x,\qquad
\operatorname{Var}W_t(x)=(at)^2\rho+(at)^2\rho=2atx.
$$
有限 $n$ 的人数来自 $k_n$ 棵独立的树，每棵 $\mathbb E Z_{m_n}=1$、$\operatorname{Var}Z_{m_n}=m_n\sigma^2$（第三章的条件方差递推）。因此总人数除以 $n$ 后的均值为 $k_n/n\to x$，方差为 $k_n m_n\sigma^2/n^2\to xt\sigma^2=2atx$，与极限分布的两阶矩吻合。这里吻合是独立计算出来的，不是仅由弱收敛推出的。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**解 6.2。** 写 $j_n=\lfloor nt\rfloor$、$m_n=\lfloor ns\rfloor$，并令 $r_n=m_n-j_n$。给定第 $j_n$ 代人数为 $z$，后续 $r_n$ 代来自 $z$ 棵独立树，故后一项的条件 Laplace 变换为 $f_{r_n}(e^{-\mu/n})^z$。乘上前一项再对第 $j_n$ 代积分，得到总体变换
$$
\left[f_{j_n}\bigl(e^{-w_n/n}\bigr)\right]^{k_n},
\qquad
w_n=\lambda-n\log f_{r_n}(e^{-\mu/n}).
$$
由 $r_n/n\to s-t$ 和式（6.4），$w_n\to\lambda+v_{s-t}(\mu)$。再用式（6.4）的可变参数版本，且 $k_n/n\to x$，便得极限
$$
\exp\!\left[-xv_t\bigl(\lambda+v_{s-t}(\mu)\bigr)\right].
$$
若 $\lambda=0$，半群关系将其化为第二时刻的单点公式；若 $\mu=0$，则化为第一时刻的单点公式。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**解 6.3。** 由式（6.2），要对 $e^{-x\lambda/(1+at\lambda)}$ 在 $t=0$ 取右导。链式法则给 $ax\lambda^2e^{-x\lambda}=ax\,\phi_\lambda''(x)$。这也适用于 $\lambda=0$（常数测试函数）或 $x=0$（吸收状态），两边均为零。它只是对指数测试函数计算转移算子的初始导数；没有构造路径，也没有控制相邻时刻的随机振荡，因而不能单独推出路径连续性。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**解 6.4。** 利用独立性，和的 Laplace 变换为 $e^{-xv_t(\lambda)}e^{-yv_t(\lambda)}=e^{-(x+y)v_t(\lambda)}$，按命题 6.4 证明中的唯一性论证，等于 $W_t(x+y)$ 的分布。由于两项均非负，和正的概率为 $1-e^{-(x+y)/(at)}$。两项均正已保证和为正，所以所求条件概率为
$$
\frac{(1-e^{-x/(at)})(1-e^{-y/(at)})}{1-e^{-(x+y)/(at)}} .
$$
分子里的乘法仍来自独立性；加上和为正的条件以后，不能再把两个条件概率随意相乘。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**解 6.5。** $J=0$ 不贡献所求概率。$J=1$ 的贡献为 $e^{-\rho}\rho(1-e^{-\epsilon/(at)})$。若 $J\ge2$，总规模小于等于 $\epsilon$ 必要求前两个独立指数变量各小于等于 $\epsilon$，故这一部分的概率至多为 $(1-e^{-\epsilon/(at)})^2=O(\epsilon^2)$。因此除以 $\epsilon$ 后极限为 $e^{-\rho}\rho/(at)$。零点本身还有质量 $e^{-\rho}$，这与所求的零点右侧小区间的增长率是两个不同的数据。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**解 7.1。** 原分布下，根没有子代的概率为 $1/2$；有两个子代时，分别独立地有零或两个子代，所以 $Z_2=0,2,4$ 的概率为 $1/2+(1/2)(1/4)=5/8,\ (1/2)(1/2)=1/4,\ (1/2)(1/4)=1/8$。按 $Z_2$ 加权后，$0$ 的质量为零，$2$ 与 $4$ 的概率各为 $1/2$，均值 $3$。另按脊柱构造，$\widehat p_2=1$。第 1 代中标记的顶点必给出两个第 2 代顶点，另一个非标记顶点仍按原分布给出 $0$ 或 $2$ 个，故同样得到 $2$ 与 $4$ 各半。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**解 7.2。** 记 $u=u_{n-1}$。根有一个子代时存活概率为 $u$，有两个子代时为 $2u-u^2$，没有子代时为零。故 $u_n=\frac12u+\frac14(2u-u^2)=u-u^2/4>0$，给定存活后的三个概率依次为
$$
0,\qquad\frac{2}{4-u},\qquad\frac{2-u}{4-u}.
$$
由于 $u_{n-1}\to0$，极限为 $(0,1/2,1/2)$，恰是 $(0\cdot p_0,1\cdot p_1,2\cdot p_2)$。在 $n=1$ 时，$u_0=1$，这个公式也给出正常的条件概率 $2/3$ 与 $1/3$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**解 7.3。** 给定前缀后，定理 7.3 说明每个第 $\ell$ 代顶点都同样可能是标记端点。端点使第一条边通过第 $j$ 个子代，当且仅当它在该子代的后裔中，故条件概率为 $d_j/\sum_i d_i$。分母是正的，因为脊柱分布下所有代都非空。刚生成根的子代数时还没有看到后续形状，此时按构造是均匀选子代；额外条件于已完成的前缀后，会按各分支在所看的这一代的大小重新加权。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**解 7.4。** 在原分布下给定 $\mathcal F_r$，第 $n$ 代人数由 $Z_r$ 棵独立的单根树经过 $n-r$ 代所得，故
$$
\mathbb E[Z_n^2\mid\mathcal F_r]=Z_r^2+Z_r(n-r)\sigma^2.
$$
对任意 $A\in\mathcal F_r$，按第 $n$ 代人数加权，
$$
\widehat{\mathbb E}[\mathbf 1_A Z_n]
=\mathbb E[\mathbf 1_A Z_n^2]
=\mathbb E[\mathbf 1_A Z_r\{Z_r+(n-r)\sigma^2\}]
=\widehat{\mathbb E}[\mathbf 1_A\{Z_r+(n-r)\sigma^2\}].
$$
第一、末等号在各自有限深度用（7.1），非有界量借截断扩张。取条件期望即得结论。因此 $M_r=Z_r-r\sigma^2$ 在 $\widehat{\mathbb P}$ 下是关于 $\mathcal F_r$ 的可积鞅，$M_0=1$。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**解 7.5。** 对 $x\ge0$，分部积分给出尾概率 $e^{-x/a}(1+x/a)$。若 $Y_1,Y_2$ 是独立的均值为 $a$ 的指数变量，它们的卷积密度在 $x>0$ 处为
$$
\int_0^x a^{-1}e^{-y/a}\,a^{-1}e^{-(x-y)/a}\,dy
=\frac{x}{a^2}e^{-x/a},
$$
在 $x\le0$ 处为零，恰为（7.3）。因此 $\lambda\ge0$ 时的 Laplace 变换是 $(1+a\lambda)^{-2}$，均值是 $2a=\sigma^2$。命题 7.4 给 $\widehat{\mathbb E}Z_n/n=1/n+\sigma^2$，确实有相同极限。

</div>
