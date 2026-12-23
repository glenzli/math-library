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

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** $f(s)=s+\frac12(1-s)^{3/2}$ 的常数、一次、二次项依次为 $1/2,1/4,3/16$。定理 8.1 给 $u_n\sim (n/4)^{-2}=16/n^2$。二阶导数是 $(3/8)(1-s)^{-1/2}$，在 $s\uparrow1$ 时发散；均值仍为 $1$，所以方差为无穷。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 子节点数为 $0,1,2$ 的概率分别是 $2/5,1/5,2/5$，均值为 $1$、方差 $4/5$。第三章给 $u_n\sim 2/(\sigma^2 n)=5/(2n)$，与本章 $\alpha=1$ 的结论一致。给定存活，$Z_n/n$ 的极限为均值 $\sigma^2/2=2/5$ 的指数分布；因为 $nu_n\to5/2$，$u_n Z_n$ 的极限为均值 $1$ 的指数分布，和本章变换 $(1+t)^{-1}$ 相同。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 当 $\alpha=1/2,t=4$，$\mathbb E e^{-4W_{1/2}}=1-(1+1/2)^{-2}=5/9$。而
$$
1-\mathbb E e^{-tW_{1/2}}=t(1+\sqrt t)^{-2}=t-2t^{3/2}+O(t^2).
$$
将其除以 $t$ 后趋于 $1$。用非负变量的公式 $\lim_{t\downarrow0}\mathbb E[(1-e^{-tW})/t]=\mathbb E W$，即得均值 $1$。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** $n=1$ 时已经有 $\mathbb E Z_1^2=\infty$。若 $n\ge2$，给定 $Z_1$ 后，每个现存节点的期望后代数都为 $1$，所以 $\mathbb E[Z_n\mid Z_1]=Z_1$。由条件 Jensen 不等式（允许二阶矩为无穷），$\mathbb E Z_n^2\ge\mathbb E[Z_1^2]=\infty$。由于 $Z_n=0$ 时对平方无贡献，除以正的 $\mathbb P(Z_n>0)$ 得存活条件下二阶矩也无穷。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 各棵树独立、每棵的存活概率是 $u_n$，所以树数服从 $\operatorname{Bin}(k_n,u_n)$，收敛到 $\operatorname{Poisson}(\lambda)$。记单棵树在存活条件下的变换为 $L_n(t)=\mathbb E[e^{-tu_nZ_n}\mid Z_n>0]$。总节点数按 $u_n$ 标准化的变换为
$$
[1-u_n(1-L_n(t))]^{k_n}\longrightarrow
\exp[-\lambda(1-L_\alpha(t))].
$$
这是以 $\operatorname{Poisson}(\lambda)$ 为个数、以 $W_\alpha$ 为独立标记的和的变换。每棵存活树的尺度是 $1/u_n\asymp n^{1/\alpha}$；在 $\alpha<1$ 时超出有限方差临界情形的线性尺度。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解。** 算术均值为 $(3/4)(1/2)+(1/4)4=11/8$，所以 $\mathbb EZ_n=(11/8)^n$。对数均值为
$$
\gamma=(3/4)(-\log2)+(1/4)(2\log2)=-(1/4)\log2<0.
$$
因此对几乎每个共同环境，给定环境后的期望 $M_n$ 指数衰减，存活概率至多 $M_n$，所以几乎必然灭绝。算术均值描述的是先对所有环境平均的节点数，不是给定共同环境的存活判据。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解。** 等概率环境给 $\gamma=(-\log2+2\log2)/2=(\log2)/2>0$，条件二阶矩在两个环境都有限，所以永存条件概率几乎处处为正，从而无条件永存概率也正。恒定均值 $2$ 的 Poisson 模型中，$\sigma^2=2,M_k=2^k$，故
$$
\sup_n\mathbb E W_n^2=1+\sum_{k=0}^\infty\frac{2}{4\cdot2^k}=2.
$$
命题证明中的 Cauchy–Schwarz 于是给永存概率至少 $1/2$；这是可验证的下界，不是精确灭绝概率。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解。** 两个对数是 $\pm\log2$ 且等概率，故 $\gamma=0$；算术均值是 $5/4$，所以 $\mathbb E Z_n=(5/4)^n$。$\log M_n$ 是步长为 $\log2$ 的对称随机游走，由定理 9.2 的下探论证，几乎必然掉到任何给定的负阈值以下，故 $\liminf M_n=0$。存活概率是递减的，因而即使后面的环境回暖，也不能在先前已经灭绝的轨迹上补回存活概率。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解。** 确定环境的 $f(s)=s$，所以 $g(u)=u$；非退化环境对应 $g(u)=u-u^2/2$。前面三次层间转移中若仅有一次非退化环境，三个 $g$ 的复合就等于对 $1$ 应用一次 $g(u)=u-u^2/2$，第三层存活概率为 $1/2$，与它出现的次序无关。长时间内非退化环境出现次数趋于无穷，迭代 $g$ 的次数也趋于无穷，所以存活概率趋零，几乎必然灭绝。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解。** 每个节点独立重抽环境时，所有节点的子节点规律是独立同分布的混合生成分布，单节点均值为 $(3/4)(1/2)+(1/4)4=11/8>1$。根据第一章的普通超临界分枝结论，以一个根开始也有正概率永存。练习 9.1 虽然算术均值相同，却是层内所有节点共用同一环境，零下界受几乎每条环境路径上的乘积控制，因而几乎必然灭绝。重抽的层级是两者的决定性区别。

</div>

## 第十章　给不同类别合适的权重，才能看清增长

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解。** 总子代均值为 $3/2$，方差为 $3-9/4=3/4$。两行皆为 $\big(3p/2,3(1-p)/2\big)$，所以 $\rho=3/2$，可取 $v=(1,1)^{\mathsf T}$。此时 $c=(3/4,3/4)^{\mathsf T}$ 是 $v$ 的倍数，从单祖先代入式（10.2）给 $\operatorname{Var}(W)=(3/4)/((3/2)(3/2-1))=1$。忽略颜色时子代律不变，最小不动点满足 $q=1/4+(3/4)q^2$；两根为 $1/3,1$，故两种起点的灭绝概率均为 $1/3$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解。** 均值矩阵为 $\begin{pmatrix}1&1\\2&2\end{pmatrix}$，且 $Mv=3v$，其特征值为 $3,0$，所以 $\rho=3$。每个个体的下一代加权和恒等于自己的 $3$ 倍权重，故 $Z_{n+1}v=3Z_nv$ 没有随机差值，$W_n=Z_0v=2$ 每代都相同。于是 $W=2$，方差为零。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解。** 类型 $A$ 的均值仍为 $(1,1)$，类型 $B$ 保持 $(2,2)$，所以 $\rho=3$ 不变。$A$ 的加权和为 $0$ 或 $6$，各以一半概率，方差 $9$；$B$ 的加权和恒为 $6$，方差 $0$。因此 $c=(9,0)^{\mathsf T}$。$M^2=3M$ 给 $(I-M/9)^{-1}=I+M/6$，而 $Mc=(9,18)^{\mathsf T}$。式（10.2）给
$$
\begin{pmatrix}\operatorname{Var}_A(W)\\\operatorname{Var}_B(W)\end{pmatrix}
=\tfrac19\,(I+M/6)c
=\begin{pmatrix}7/6\\1/3\end{pmatrix}.
$$
从 $B$ 出发，第一代确定，但后续有随机分枝的 $A$ 出现，所以其极限方差也不为零。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解。** 因每个 $A$ 都至少留下一个 $A$，从 $A$ 起步灭绝概率为零。从 $B$ 起步，第一代无后代恰以概率 $1/2$ 发生，一旦生出 $A$ 则永不灭绝，故 $q_B=1/2$。均值矩阵为 $\begin{pmatrix}1&1\\1/2&0\end{pmatrix}$，特征方程 $\lambda^2-\lambda-1/2=0$，谱半径为 $(1+\sqrt3)/2>1$。本章使用的是每个 $r_i=\Pr_i(W=0)<1$，其来源是极限均值正；乘积概率只须在非空时小于 $1$，不要求其有正下界，所以 $q_A=0$ 完全合法。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解。** 三棵树独立，故 $\mathbb EW=2v_A+v_B=4$，$\operatorname{Var}(W)=2(7/6)+1/3=8/3$。由 $\mathbb EW=\mathbb E[W\mathbf1_{\{W>0\}}]$ 和 Cauchy–Schwarz，
$$
\Pr(W>0)\ge\frac{(\mathbb EW)^2}{\mathbb E W^2}
=\frac{16}{16+8/3}=\frac67.
$$
事实上，此模型的一个 $B$ 恒有两个 $B$ 子代，故只要起点含 $B$ 就不会灭绝。由定理 10.3，精确的 $\Pr(W>0)$ 为 $1$，二阶矩界没有取到等号。

</div>

## 第十一章　分枝越长越大，各颜色会稳定在什么比例

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解。** 此例 $M^2=3M$，所以对 $n\ge1$，$\rho^{-n}Z_n=zM/3$。从一个 $A$ 起步得到 $(1/3,1/3)$，从一个 $B$ 起步得到 $(2/3,2/3)$。取 $w=(1/3,1/3)^{\mathsf T}$ 有 $w^{\mathsf T}v=1$；两个起点的 $W$ 分别为 $1,2$，正与式（11.2）相符。两类在第 $1$ 代之后始终各占一半；相同极限比例没有排除总体规模差一倍。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解。** $M=\begin{pmatrix}0&1\\2&0\end{pmatrix}$，$M^2=2I$，$\rho=\sqrt2$。从 $A$ 起步，$Z_{2k}=(2^k,0)$，$Z_{2k+1}=(0,2^k)$。归一化向量在偶数代为 $(1,0)$，奇数代为 $(0,1/\sqrt2)$。乘所给 $v$，两者都得到 $W_n=1$。失效的是类型向量与比例的逐代极限，不是 Perron 加权的鞅极限。这里没有任何幂的所有元素都严格正。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解。** $M=\begin{pmatrix}2&1\\1&2\end{pmatrix}$，$\rho=3$，$v=(1,1)^{\mathsf T}$，可取 $w=(1/2,1/2)^{\mathsf T}$。$P=M/3$ 的最小条目为 $1/3$，$\pi$ 各项为 $1/2$，所以 $\epsilon=(1/3)/(1/2)=2/3$，每步零和收缩上界 $1-\epsilon=1/3$。分解起始行 $(1,0)=\frac12(1,1)+\frac12(1,-1)$，$M$ 在这两方向的特征值为 $3,1$，故
$$
Z_n=\left((3^n+1)/2,\ (3^n-1)/2\right).
$$
除以 $3^n$ 后，偏离 $(1/2,1/2)$ 的一范数恰为 $3^{-n}$，因此在此例中该衰减底数是紧的。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解。** 各类型的总子代律完全一样，产生总枝数的随机选择与为子代赋色的选择独立。因此给定第 $n$ 代总数 $N$，其中 $A$ 的计数服从 $\mathrm{Bin}(N,p)$；比例的均值是 $p$，方差为 $p(1-p)/N$。均值矩阵两行都正，且取 $v=(1,1)^{\mathsf T}$ 时 $w=(p,1-p)^{\mathsf T}$，所以定理 11.2 在未灭绝时给几乎必然极限 $p$。上一章又保证未灭绝时总数几乎必然指数增长，于是条件方差也越来越小。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解。** 令 $a=\rho^{-1}$、$b=\eta^2$，则所求为 $\sum_{k=1}^n a^k b^{n-k}$。若 $a=b$，每项都是 $a^n$，和为 $na^n$。若 $a\ne b$，乘上 $a-b$ 后各相邻项相消，得到 $a(a^n-b^n)/(a-b)$。当 $b<a$（类型混合比 $\rho^{-n/2}$ 更快），这个和仍以 $\rho^{-n}$ 的量级衰减，所以式（11.4）的均方上界可能仍受分枝增量贡献控制，平方根尺度为 $\rho^{-n/2}$；并非所有模型都必然有这个误差的下界。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**12.1** $m=1/4+3/2=7/4$。尺寸偏置后，$\widehat p_1=(1/4)/(7/4)=1/7$，$\widehat p_3=(3/2)/(7/4)=6/7$，没有零子代的可能。见到三个孩子时使第二位承接标记的概率是 $1/3$，故题中联合概率为 $(6/7)(1/3)=2/7$，也等于 $p_3/m$。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**12.2** 原树概率为 $p_2p_0p_3$。实际到第 $2$ 代只有右边家系的三个孩子，指定其中一位作为标记终点，乘积概率为 $m^{-2}p_2p_0p_3$。加上三个可能终点，忘记标记后的概率为 $3m^{-2}p_2p_0p_3$。分别除以这棵树的新概率，三个条件终点概率都是 $1/3$。第一代的左孩子在这棵树中不可能是脊柱的一部分。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**12.3** 尾函数 $g(t)=\Pr(U>t)$ 单调不增，所以对每个 $k\ge1$，有 $a\,g(ak)\le\int_{a(k-1)}^{ak}g(t)\,dt\le a\,g(a(k-1))$。对区间求和得到
$$
a\sum_{k\ge1}g(ak)\ \le\ \mathbb EU\ \le\ a\left(1+\sum_{k\ge1}g(ak)\right).
$$
故有限性等价。定理 12.2 取 $U=\log\xi_0$，将有限对数矩变成 $\sum_{k\ge1}\widehat{\Pr}(\log\xi_k>ak)<\infty$，才能用 Borel–Cantelli 控制旁枝的增长。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**12.4** $m=d$，尺寸偏置的子代数仍恒为 $d$，因而
$$
d^{-n}+(d-1)\sum_{k=0}^{n-1}d^{-k-1}=d^{-n}+1-d^{-n}=1.
$$
原树和忘掉标记后的树都是同一棵确定的满 $d$ 叉树，差别只在于偏置构造附加了一条随机脊柱。到第 $n$ 代，每条长度为 $n$ 的孩子选择序列的概率均为 $d^{-n}$。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**12.5** 当 $x\ge1$，$\log x=\int_1^x t^{-1}\,dt\le\int_1^x t^{\eta-1}\,dt=(x^\eta-1)/\eta$。因此 $X\log^+X\le X^{1+\eta}/\eta$，在 $X=0$ 也成立。有限的 $1+\eta$ 次矩就足以保证对数矩有限。若 $0<\eta<1$ 可确有无限二阶矩：例如令 $\Pr(X=k)$ 正比于 $k^{-\alpha}$（$k\ge2$），取 $2+\eta<\alpha\le3$，则 $1+\eta$ 次矩有限、二阶矩发散，且 $m>1$。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**13.1** 平均子代数与 $\sum_{k\ge3}1/[k(\log k)^a]$ 的敛散相同，代 $u=\log x$ 后两个取值都收敛。二阶矩为 $c_a\sum_{k\ge3}(\log k)^{-a}$，两个取值都发散，因为对大 $k$，$(\log k)^a<k$，项不少于 $1/k$。对数矩则与 $\sum_{k\ge3}1/[k(\log k)^{a-1}]$ 同敛散，只有 $a>2$ 才有限。故 $a=3/2$ 时 $W=0$ 几乎必然，虽所有家系都不灭绝；$a=3$ 时 $W>0$ 几乎必然且 $\mathbb EW=1$。两个过程均没有有限方差。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**13.2** 给定可见树，只有所有 $Z_n$ 位个体都无子代时，下一代为空，概率为 $p_0^{Z_n}$。倒数条件下降量因此为 $p_0^{Z_n}/W_n$，在标记树上分母始终正。若 $p_0=0$，倒数在标记测度下是鞅，逐代期望等于 $\widehat{\mathbb E}(1/W_0)=1$。当对数矩无限，定理 13.2 又给 $W_n\to\infty$（在标记测度下），所以倒数几乎必然趋零。此时倒数没有在 $L^1$ 中收敛，不能把逐代期望传给极限。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**13.3** 截断分布在 $0,1,2$ 的概率依次为 $1/4,1/4,1/2$，均值是 $5/4$。灭绝固定点满足 $q=1/4+q/4+q^2/2$，根为 $1/2,1$，灭绝率是较小的 $1/2$。第 $n$ 代原树有 $z$ 位时，分别从这些根开始的截断子树在给定 $\mathcal F_n$ 后独立，所以至少一棵永存的概率等于 $1-2^{-z}$；$z=0$ 时结果也是零。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**13.4** 对每个 $n\ge1$，Markov 不等式给 $\Pr(Z_n>m^n n^2)\le1/n^2$。级数收敛，故只有有限多代违反界。除以 $m^n$ 后仅得 $W_n\le n^2$，既没有逼它趋零，也没有让它保持正数。比如 $X\equiv2$ 时 $W_n\equiv1$；练习 13.1 的 $a=3/2$ 分布即使必不灭绝，仍有 $W_n\to0$。两类例子都满足上界。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**13.5** 用 $W^{(i)}$ 表示每位祖先的归一化极限，有限和 $\sum_{i=1}^k W^{(i)}$ 就是总极限。对数矩有限时各分量独立、期望为一且取零概率 $q$，故总期望 $k$、取零概率 $q^k$，恰是全部家系灭绝的概率。对数矩无限时每个极限都为零，总期望零、取零概率一，实际灭绝概率仍为 $q^k$。两种情形下，至少一棵不灭绝时，对该子树用定理 13.3 给总人数的指数率下界 $\log m$；总人数至多为 $k$ 乘各子树人数的最大值，有限个不灭绝子树都具有同一个指数率，灭绝子树最终为零，所以总指数率也恰为 $\log m$。

</div>


## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** $\mathbb E\xi_n=2\Pr(\xi_n=2)=1+a/n$，而 $\mathbb E[\xi_n(\xi_n-1)]$ 等于同一个值，三阶阶乘矩恒为零，故 $b=1/2$，线性系数就是给定的 $a$。在指定的临界参数下，$c_2=bt=1$，$u_2(2)=2/(1+2)=2/3$，初值尺度 $x=1$，因此拉普拉斯变换趋于 $e^{-2/3}$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 复合 Poisson 的项数均值为 $\nu=xe^{at}/c_t$，一项的均值为 $c_t$、二阶矩为 $2c_t^2$。给定项数取条件均值与方差，可得总和均值 $\nu c_t=xe^{at}$，方差 $\nu(2c_t^2)=2xe^{at}c_t$。在有限模型中，$m_n=\mathbb E\xi_n$，条件均值给 $\mathbb E Z_k^{(n)}=z_n m_n^k$。利用 $n\log m_n\to a$ 与 $k=\lfloor nt\rfloor$，归一化的均值确实趋于 $xe^{at}$；无需从弱收敛直接交换期望。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 按积分定义 $c_{t+s}=c_s+e^{as}c_t$，所以
$$
u_t(u_s(\theta))
=\frac{\theta e^{a(t+s)}}{1+(c_s+e^{as}c_t)\theta}
=u_{t+s}(\theta).
$$
若先依时间 $t$ 的极限转移从 $x$ 得到 $Y$，再依时间 $s$ 的极限转移作用在 $Y$，最终变换是 $\mathbb E e^{-Y u_s(\theta)}=e^{-x u_t(u_s(\theta))}$。它正是单步时间 $t+s$ 的变换。这验证了这些极限分布作为转移核时可正确复合，而不自动证明离散随机轨迹已经收敛。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** $\xi_n=1$ 恒成立，故 $Z_k^{(n)}=z_n$ 对所有 $k$，缩放后恒趋于 $x$。虽然此时 $a=0$，但是 $\frac12\mathbb E[\xi_n(\xi_n-1)]=0$，违反 $b>0$。没有随机后代数就不产生家族规模波动；不能把复合 Poisson 表示中用于除法的 $c_t$ 强行代为零。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 对每个 $\theta>0$，$\mathbf1_{\{Z^{(n)}_k=0\}}\le e^{-\theta Z_k^{(n)}/n}$。取上极限、代（14.3），再让 $\theta\uparrow\infty$，得
$$
\limsup_{n\to\infty}\Pr(Z^{(n)}_{\lfloor nt\rfloor}=0)
\le \exp(-xe^{at}/c_t).
$$
右边是极限复合 Poisson 的零点质量。反向并不来自变换收敛：恒等于 $1/n$ 的变量弱趋于零，但每个变量的零点质量都为零，极限变量却有零点质量一。这里只能给出上界，求下界需要额外控制很小的正种群。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** $c_t=bt$，初始家族贡献恒为零，故极限为形状 $\beta/b$、尺度 $bt$ 的 Gamma 分布。由变换在零处的导数（或密度矩）可得均值为 $(\beta/b)(bt)=\beta t$，方差为 $(\beta/b)(bt)^2=\beta b t^2$。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 两个独立和项分别来自祖先和移民，所以均值、方差可逐项相加，得到
$$
xe^{at}+\frac{\beta}{b}c_t,\qquad
2xe^{at}c_t+\frac{\beta}{b}c_t^2 .
$$
有限模型中均值为 $z_n m_n^k+\beta\sum_{j=0}^{k-1}m_n^j$，其中 $m_n=\mathbb E\xi_n$。把 $k=\lfloor nt\rfloor$ 代入并除以 $n$，第一项趋到 $xe^{at}$；第二项的和为 $\beta$ 乘 $e^{av}$ 在 $0\le v\le t$ 的 Riemann 和，因为 $n\log m_n\to a$。故第二项趋于 $(\beta/b)c_t$。若移民只有有限均值，不能由同样的理由把有限模型的方差也与极限交换。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** $m_n=1-2/n$，所以 $a=-2$。半个二阶阶乘矩是 $\Pr(\xi_n=2)\to1/2$，故 $b=1/2$；确定的一名移民给 $\beta=1$。平稳极限的形状是 $2$，尺度为 $1/4$。有限模型从不同年龄的家族求和，$\mathbb E W_n=1/(1-m_n)=n/2$，所以归一化均值恒为 $1/2$，与极限相同。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** $\mathbb E I=\sum_{k\ge1} k^{-p}<\infty$，而 $\mathbb E I^2=\sum_{k\ge1}(2k-1)k^{-p}=\infty$，因为 $1<p<2$。本章只约束移民均值，所以仍可用（15.4）。对每个充分大的 $n$，平稳构造包含年龄为零的移民批次，故 $W_n\ge I$（配在这个构造里），$\mathbb E(W_n/n)^2=\infty$。其方差是无穷，而极限 Gamma 方差有限；这是弱收敛不保证二阶矩收敛的明例。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 记 $c_\infty=b/|a|$、$r=\beta/b$。先对（15.2）里的初始量按给定 Gamma 分布积分，得到
$$
(1+c_\infty u_t(\theta))^{-r}(1+c_t\theta)^{-r}
=(1+(c_t+c_\infty e^{at})\theta)^{-r}.
$$
因为 $c_t=c_\infty(1-e^{at})$，右边就是 $(1+c_\infty\theta)^{-r}$，与初始变换相同。由拉普拉斯变换唯一性，给定 Gamma 分布在极限转移下保持不变。

</div>

## 第十六章　临界家系的存活率，怎样读出慢变尾部

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1** $r(u)=u^2/2$，所以
$$
y_{n+1}-y_n=\frac{1/2}{1-1/(2y_n)}
=\frac12+\frac1{4(y_n-1/2)}.
$$
由 $y_0=1$ 得 $y_n\ge1+n/2$，代回增量并求和又得 $y_n=n/2+O(\log(n+2))$。把这条估计代回一次，对 $n\ge1$ 有
$$
\frac1{4(y_n-1/2)}=\frac1{2n}+O\!\left(\frac{\log(n+2)}{n^2}\right).
$$
误差级数可和，主项求和为 $\tfrac12\log n+O(1)$；加上每步的 $1/2$ 就得到所求。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2** 直接积分得 $\Phi(u)=(u^{-\alpha}-u_*^{-\alpha})/(\alpha c)$。记 $g(u)=u(1-cu^\alpha)$，就有
$$
\Phi(g(u))-\Phi(u)
=\frac{(1-cu^\alpha)^{-\alpha}-1}{\alpha c u^\alpha}.
$$
函数 $(1-z)^{-\alpha}$ 在 $z=0$ 的导数为 $\alpha$，取 $z=cu^\alpha\to0$，分子与分母等价，故比值趋于一。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3** 这里 $\alpha=1/2$，$L(x)\sim2/\log x$。记 $a_n=\log(1/q_n)$，(16.1) 等价于 $n\sqrt{q_n}/a_n\to1$。取对数，$\log n-\tfrac12 a_n-\log a_n=o(1)$；因为 $a_n\to\infty$ 且 $\log a_n/a_n\to0$，所以 $a_n/\log n\to2$。回代得 $\sqrt{q_n}\sim2\log n/n$，即 $q_n\sim4(\log n)^2/n^2$。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4** 把 $C=1/3$ 代入三种系数，$\sum_{k\ge2}k^{-2}\le\int_1^\infty t^{-2}\,dt=1$，故一次系数为正，零次系数显然非负。一次系数与 $\sum_{k\ge2} k p_k$ 的和等于一；再由零次系数补回总概率为一。二阶矩包含 $\sum_{k\ge2}k^2p_k=(1/3)\sum_{k\ge2}1/k=\infty$。由上一节的导数积分，$r(u)\sim u^2\log(1/u)/6$。所以 $n q_n\log(1/q_n)\to6$；取对数先得 $\log(1/q_n)\sim\log n$，再得 $q_n\sim6/(n\log n)$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5** 各自的时钟 $\Phi_i$ 满足 $\Phi_i(u)\sim u/(\alpha r_i(u))$，因此 $\Phi_2(u)/\Phi_1(u)\to\kappa$。代入两个存活率后，$\Phi_2(q_{n,1})/\Phi_1(q_{n,1})\to\kappa$，而 $\Phi_1(q_{n,1})\sim n\sim\Phi_2(q_{n,2})$，故 $\Phi_2(q_{n,1})/\Phi_2(q_{n,2})\to\kappa$。对同一时钟 $\Phi_2$ 用反向夹逼：固定倍数 $a$ 的时钟比收敛到 $a^{-\alpha}$，左、右各取一个围住 $\kappa^{-1/\alpha}$，极限便只可能是 $\kappa^{-1/\alpha}$。

</div>

## 第十七章　只看活到这一代的家系，尾部还留下什么

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1** 由 16.4，$q_n\sim6/(n\log n)$ 且 $\alpha=1$。所以给定存活，$6Z_n/(n\log n)$ 弱收敛到均值一的指数分布：这个归一因子除以 $q_n$ 趋于一。另一方面，给定 $Z_1=k$ 时 $\mathbb E[Z_n\mid Z_1=k]=k$，由 Jensen 得 $\mathbb E[Z_n^2\mid Z_1=k]\ge k^2$（$n=1$ 直接取等）。于是 $\mathbb E Z_n^2\ge\mathbb E Z_1^2=\infty$，再除以正数 $q_n$ 得到条件二阶矩仍无穷。每个 $n$ 的归一因子非零，并未改变这一点。弱收敛不保证二阶矩收敛。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2** 对 $\lambda>0$，$\Psi_t(\lambda)^{-\alpha}=\lambda^{-\alpha}+t$，再作用 $\Psi_s$ 就把 $s$ 再加一次，故得到 $\Psi_{s+t}(\lambda)$。设两段长度为 $\ell_n,j_n$，分别满足 $\ell_n/n\to t,j_n/n\to s$。先用 (17.1)，第一段的终点除以 $q_n$ 趋于 $\Psi_t(\lambda)>0$；把终点作为第二段的输入，再用同一式得到 $\Psi_s(\Psi_t(\lambda))$。若不分段，长度 $(\ell_n+j_n)/n\to s+t$，两种算法一致。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3** 存活家系数 $N_n$ 服从 $\operatorname{Bin}(k,q_n)$，所以
$$
\Pr(N_n=1\mid N_n>0)=\frac{kq_n(1-q_n)^{k-1}}{1-(1-q_n)^k}\longrightarrow1.
$$
给定恰一个家系存活及其标号，该家系的层宽分布就是独立单祖先家系的存活条件分布，其他层宽均为零；对标号混合也不改变这个分布。给定 $S_n>0$ 而不再要求 $N_n=1$，任何有界测试函数的期望差至多其最大绝对值的两倍乘以 $\Pr(N_n>1\mid N_n>0)$，该差趋于零。因此弱极限仍是 $W_\alpha$。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4** 记 $u_m(x)=g^{\circ m}(x)$，$x_n=1-e^{-\lambda q_n}$，$y_n=1-(1-q_{n-m})e^{-\lambda q_n}$。对给定的 $Z_m$ 乘上存活概率后取期望，再除以 $q_n$，条件变换等于
$$
\frac{ F_m(e^{-\lambda q_n})-F_m((1-q_{n-m})e^{-\lambda q_n})}{q_n}
=\frac{u_m(y_n)-u_m(x_n)}{q_n}.
$$
第十六章给 $q_{n-m}/q_n\to(1-\theta)^{-1/\alpha}$，所以 $y_n/q_n\to\lambda+(1-\theta)^{-1/\alpha}$，而 $x_n/q_n\to\lambda$。将两项分别代入 (17.1)，极限是
$$
\Psi_\theta\big(\lambda+(1-\theta)^{-1/\alpha}\big)-\Psi_\theta(\lambda).
$$
取 $\Psi_\theta(0)=0$ 时，公式在 $\lambda=0$ 为一。条件均值满足 $\mathbb E[q_nZ_m\mid Z_n>0]\le\mathbb E Z_m=1$，所以条件律紧；和正文一样，变换唯一性保证这是实际弱极限的变换。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5** 在 $\lambda=1$，变换值为 $1-2^{-1/\alpha}$，所以 $W_1$ 的值是 $1/2$，$W_{1/2}$ 的值是 $3/4$。两律因而不同，但均值都是一。若其中一个的上尾在所有 $x\ge0$ 都不小于另一个，由于两律不同，必有一点严格大。生存函数右连续，所以右边一段正长度内仍严格大。对尾概率积分会推出该变量的均值严格较大，与两者均值相同矛盾。故不是单向的逐点上尾支配。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解答 18.1。** 两种规则的 $\nu$ 相同，故 $\kappa(\theta)=\log(e^{-\theta}+e^\theta)=\log(2\cosh\theta)$。固定一正一负时 $\sum e^{\theta Y_j}=2\cosh\theta$ 总是确定量，故 $\sigma_\theta^2=0$。若两步独立对称，单步权 $e^{\theta Y}$ 的方差为 $\sinh^2\theta$，两项总权方差为 $2\sinh^2\theta$，故 $\sigma_\theta^2=\tanh^2\theta/2$。两种都具有同样的多对一公式，但第二种在 $\theta\ne0$ 时已有正的鞅差方差。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解答 18.2。** 终点为 $1$ 需两次 $+1$ 与一次 $-1$；三个顺序中只有 $++-$ 和 $+-+$ 的前缀都非负。未倾斜随机游走的每个顺序概率为 $1/8$，乘 $m^3=8$ 得期望 $2$。按终点加权，所有这些顶点都多乘 $e^\theta/(2\cosh\theta)^3$，所以期望为 $2e^\theta/(2\cosh\theta)^3$。倾斜步长的正号概率为 $e^\theta/(2\cosh\theta)$、负号为 $e^{-\theta}/(2\cosh\theta)$，两条顺序的总概率给同一结果。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解答 18.3。** $m=3/2$，$\operatorname{Var}D=3-(3/2)^2=3/4$，而 $B_0=D/m$，故 $\sigma_0^2=(3/4)/(9/4)=1/3$。$\rho_0=1/m=2/3$。由定理可取 $L^2$ 极限，有 $E W_\infty(0)^2=1+(1/3)/(1-2/3)=2$。位移在 $\theta=0$ 时不参与权重，确实完全不影响这个人口公式。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解答 18.4。** 每条长度 $n$ 的路径多走 $nc$，故 $\widetilde X(u)=X(u)+nc$；单代指数积分乘 $e^{\theta c}$，得 $\widetilde\kappa(\theta)=\kappa(\theta)+\theta c$。因此指数权的两个新增项相消，$\widetilde W_n=W_n$ 逐树成立。由速度定义，$\widetilde v_*=v_*+c$，而实际最右位置也在每个非空世代增加 $nc$。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解答 18.5。** $e^{\kappa(\theta)}=\tfrac12e^\theta+\tfrac32 e^{-\theta}$，所以
$$
\rho_\theta=\frac{\tfrac12e^{2\theta}+\tfrac32e^{-2\theta}}
                   {(\tfrac12e^\theta+\tfrac32e^{-\theta})^2}\longrightarrow 2.
$$
任意 $\theta>0$ 时单步的指数权有两个不同值，且两条边独立，故 $\sigma_\theta^2>0$。所以充分大的正参数下 $\rho_\theta>1$，二阶范数无界。这不能单凭该结论断言鞅的几乎处处极限必为零；二阶界和几乎处处收敛是两件事。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**解答 19.1。** $\nu=m\delta_{-2}$，故 $\kappa(\theta)/\theta=-2+\log m/\theta$ 随正参数严格下降，趋于 $-2$。每条第 $n$ 代路径位移都是 $-2n$，所以任何存活树上 $M_n=-2n$；不存在“最右”一词保证运动方向向右的道理，它只表示与同代其他顶点相比最大。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**解答 19.2。** 最大步长期望子代数为 $2(3/4)=3/2>1$，引理 19.1 给 $v_*=1$。只保留 $+1$ 边得到子代数 $\mathrm{Bin}(2,3/4)$ 的超临界过程，所以根的这种子树有正的存活概率 $p$。两条边均取 $-1$ 的概率为 $1/16$，所以 $p<1$。原树第 $n$ 代恰有 $2^n$ 个顶点；给定到该代的信息，它们向下的独立试验全部失败的概率为 $(1-p)^{2^n}$。全树任何地方都没有此类路径的概率对每个 $n$ 都不超过这个数，因而为零。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**解答 19.3。** 最大步长期望数是 $1$，引理 19.1 与定理 19.3 仍给 $v_*=1$。现在只保留 $+1$ 得到 $\mathrm{Bin}(2,1/2)$ 子代数。它的生成函数为 $(1+s)^2/4$，与 $s$ 的差为 $(1-s)^2/4$，所以唯一固定点为 $1$，从每个固定顶点出发必灭绝。顶点可用有限二元字编号，顶点集可数；取可数交，几乎处处没有任何顶点能开始一条全 $+1$ 无限路。速度结论只要求损失相对总代数可以任意小，不要求全程零损失。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**解答 19.4。** $m=3/2$，$\nu$ 在 $\pm1$ 上各有质量 $3/4$，所以 $\kappa(\theta)=\log(3/2)+\log\cosh\theta$。最大步长期望数 $3/4<1$，引理 19.1 给某个唯一有限 $\theta_*>0$，且 $v=\tanh\theta_*$。最优方程为 $\theta_*v-\log\cosh\theta_*=\log(3/2)$。用 $\theta_*=\tfrac12\log((1+v)/(1-v))$ 及 $\log\cosh\theta_*=-\tfrac12\log(1-v^2)$，化简得题面方程。其左边在 $v=0$ 为 $0$，趋于 $v=1$ 时为 $\log2$，且在 $(0,1)$ 的导数为 $\tfrac12\log((1+v)/(1-v))>0$。右边严格介于两端值之间，唯一性与范围皆得。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**解答 19.5。** 长度 $4$ 的二元步长字各对应一个不同末端顶点。末端至少前进 $3$ 需三个或四个 $1$，份数为 $\binom43+\binom44=5$，且这数不随机。路径 $0,1,1,1$ 在第一步的位置是 $0<3/4$，却以 $3$ 到达好块终点。当 $a=1$，只保留 $1,1,1,1$，每块恰有一名子代，不超临界，但也不灭绝。最大步长从根一路有一条边可取，全取 $1$ 即给 $M_n=n$；没有位移能超过 $n$，所以实际速度为 $1$。这也说明好块超临界是支持下界的充分办法，不是达到边界速度的必要条件。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解答。** 开头两个上升，先建根的第一个孩子，再建该孩子的第一个孩子。随后两步回到根。最后一升一降创建第二个孩子并返回；这个孩子没有后代。根的孩子数是二，第一个孩子的后代数是一，第二个的是零。最大深度为二，三次上升各用一条新边，所以总边数为三。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解答。** 在几何后代律下，一个固定的三边平面树概率都是 $2^{-7}$，同一条件归一化不改变概率比，星形比路径为 $1:1$。在 Poisson$(1)$ 下，$p_0=p_1=e^{-1}$、$p_3=e^{-1}/6$。星形的树概率为 $p_3p_0^3=e^{-4}/6$，路径树为 $p_1^3p_0=e^{-4}$，条件后仍为 $1:6$。这两种后代律都临界，只有前一种在固定大小后上面这个树空间中均匀。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解答。** 四步从零到 $h$ 的非负路径数，也就是 $2^4 K_4(0,h)$，对 $h=0,2,4$ 分别为 $2,3,1$。回程计数相同，所以有 $4,9,1$ 条长度八的 Dyck 路径分别经过这三种高度，和为 $\mathrm{Cat}_4=14$。概率分别为 $2/7,9/14,1/14$。虽然 $1,3$ 落在高度范围 $0$ 到 $4$ 里，但偶数次 $\pm1$ 增量不可能落在奇数上。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解答。** 高度至多 2 时，根的每个孩子只可能有一串叶子，没有第三层。若该支占用 $k$ 条边，则它恰是一条根到孩子的边和 $k-1$ 条孩子到叶子的边，形状唯一。按根的孩子顺序记录这些占用边数，正好得到 $n$ 的一项有序正整数分拆。反过来每项分拆都还原一棵树。相邻 $n$ 个单位中有 $n-1$ 个可断开的间隙，每个间隙独立选断或不断，故数为 $2^{n-1}$。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解答。** 令 $\sigma=\sqrt{t(1-t)}$。积分 $x f_{R_t}(x)$，换元 $v=x^2/(2\sigma^2)$，得均值 $2\sqrt{2/\pi}\,\sigma$。对 $\log f_{R_t}(x)$ 求导为 $2/x-x/\sigma^2$，唯一最大点是 $\sqrt2\,\sigma$。在 $t=1/2$ 两者为 $\sqrt{2/\pi}$、$1/\sqrt2$。弱收敛可传递有界连续函数的期望，$x$ 本身无界；要据此给归一化高度的均值极限，还需例如一阶一致可积性。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**练习 21.1 解答。** 部分和列为 $(0,-1,0,1,0,-1,0,-1)$，最低值 $-1$ 在时刻 $1,5,7$ 到达。时刻 1 切开得到 $(+1,+1,-1,-1,+1,-1,-1)$，去末步后的轮廓就是 $(+1,+1,-1,-1,+1,-1)$。若在时刻 5 切开，开头三步为 $(+1,-1,-1)$，第 3 步就提前跌到 $-1$。它返程时碰到了本来更早的那个最低点。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**练习 21.2 解答。** 从 (21.1) 的局部比值，极限为 $(1-a)^{-1/2}e^{-y^2/(2(1-a))}$。在 $a=1/2$ 时，$y=0$ 给 $\sqrt2$，$y=1$ 给 $\sqrt2e^{-1}$。它是条件律相对于原律的比，不是单个事件的概率。半途靠近零的路径更容易在剩余时间满足末端条件，于是条件平均把这些路径的质量放大；整体密度仍积分为一。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**练习 21.3 解答。** 路径树的非根深度为 $1,2,3$，三条边的两次面积分别为 $1,3,5$，合为九，即 $2(1+2+3)-3$，平均根距离 $6/4=3/2$。星形树的三个孩子都深度一，每边的两次面积为一，总和三，即 $2(1+1+1)-3$，平均根距离 $3/4$。两树边数相同，最大高度和轮廓面积都可能很不一样。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**练习 21.4 解答。** 令两顶点最近共同祖先为 $v$。深度优先轮廓访问 $v$ 的子树占一个连续区间，所以两次访问之间不可能回到 $v$ 的父亲，最低深度不小于 $d(\mathrm{root},v)$。若两次访问都不是 $v$ 自身，则它们在 $v$ 的两个不同子树里，在其间必回到 $v$；若一个端点就是 $v$，同样访问到该深度。距离是端点深度之和减两倍共同祖先深度，得到公式。对任意 $a\le b$，换函数时两个端点总变动至多 $2\|f-g\|_\infty$，最低值乘二的变动也至多这个数，取上确界得到 $4$ 倍界。归一轮廓在整数时刻的距离最大值就是归一直径；插值下端点各移到最近的整数时刻只会造成至多 $2/\sqrt{2n}$ 的误差。因此连续映射定理给直径的极限 $\mathcal D(e)$。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**练习 21.5 解答。** 旋转只改变桥上高度被访问的顺序，再统一减去最低值 $B(\tau)$，因而 $\sup e=\sup B-B(\tau)=\max B-\min B$。所以 $H_n/\sqrt{2n}$ 依分布趋于标准布朗桥的全距。若还要期望趋同，需要高度族的一致可积性（例如有某个 $1+\varepsilon$ 阶绝对矩统一有界，$\varepsilon>0$）。本题的连续映射论证只是弱收敛，不能对最高点偶尔特别大的情况自动给期望界。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

$m=1$、$a_2=(1/2)2\cdot1=1$。故 (22.2) 的 $n$ 项每项为一，给 $\mathbb E[Z_n(Z_n-1)]=n$。又 $\mathbb E Z_n=1$，故 $\mathbb E Z_n^2=n+1$、$\operatorname{Var}Z_n=n$。按对数偏置后，$K$ 在 $0,\ldots,n-1$ 等概率，所以 $\mathbb E^\ast K=(n-1)/2$。均匀的是全部图贡献的对，不是单棵固定树中的分叉深度。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

Poisson 的二阶下降阶乘矩为均值的平方，故 $m=2,a_2=4$。在 $n=3$ 时按 (22.2) 的三项为 $4\cdot2^4,4\cdot2^3,4\cdot2^2$，即 $64,32,16$。总和为 $112$，分别除之得到 $(4/7,2/7,1/7)$。共同路径每往下一代多走一步，能展开成两个独立家系的时间就少了一步，所以权重以 $1/2$ 的比率往后降。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

$m=1/2$、$a_2=1/2$。记 $L=n-1-K$，则 (22.3) 给
$$
\Pr^\ast(L=\ell)=\frac{2^{-\ell}}{\sum_{j=0}^{n-1}2^{-j}}
=\frac{2^{-\ell-1}}{1-2^{-n}},\qquad0\le\ell<n .
$$
其极限是 $\Pr(L=\ell)=2^{-\ell-1}$，总和为一。最后分叉 $K=n-1$ 对应 $L=0$，概率趋于 $1/2$。虽有不少树早已断代，按可用端点对重新加权后，长到很晚才分叉的两条路在观测中更常见。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

普通边均值零、方差一；同胞两条边也是边际方差一且协方差零。给定任一分叉深度，一条完整端点路径总共走五条方差一的独立边，所以端点方差都是五。另一条路径共享 $K$ 条普通边，贡献协方差 $K$，其余跨支贡献为零。因 $K$ 在 $0,1,2,3,4$ 均匀，协方差为 $\mathbb E^\ast K=2$，两端点相关系数是 $2/5$。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

两类树的原概率相同，而且都能选对，所以先挑树再挑对时，三个孩子的概率仍为 $1/2$。按对数偏置时，两孩子树有 $2\cdot1=2$ 个有序对，三孩子树有 $3\cdot2=6$ 个。重新加权后，三孩子的概率成为 $(6/2)/(2/2+6/2)=3/4$。不同的是来自每棵树的观测总权重，而不是选中的同一个有序对怎样排序。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

$L(\theta)=L(-\theta)=2\cosh\theta$，而合并参数零给 $L(0)=2$，故 $r=1/(2\cosh^2\theta)$。可出现的有序同胞边只有 $(+1,-1),(-1,+1)$，各在原 $\omega$ 中占一。指数倾斜后两项分别得权 $e^{2\theta}$、$e^{-2\theta}$，所求概率为 $e^{2\theta}/(e^{2\theta}+e^{-2\theta})$。因为公共边的合并参数正好为零，方向偏好在共用前缀上确实抵消了。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

单边总质量 $L(t)=m\exp(\sigma^2t^2/2)$，因此
$$
r=L(2\theta)/L(\theta)^2=e^{\sigma^2\theta^2}/m.
$$
当 $|\theta|<\sqrt{\log m}/\sigma$，$r<1$，分叉靠近根；等号时 $K$ 均匀；大于时 $r>1$，从末端回看是有限尺度。普通后续边在正态密度上乘 $e^{\theta y}$ 并归一化，配方得 $N(\sigma^2\theta,\sigma^2)$。公共边用 $2\theta$ 倾斜，得到 $N(2\sigma^2\theta,\sigma^2)$。边数偏重和单步位置分布偏重是两道不同的计算。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

令 $M(t)=\mathbb E e^{tY}$。因为有 $m(m-1)$ 个有序同胞对且同胞位移独立，
$J(\theta,-\theta)=m(m-1)M(\theta)M(-\theta)$，所以 $b=(m-1)/m$。又 $r=1/[mM(\theta)M(-\theta)]$。Cauchy–Schwarz 应用于 $e^{\theta Y/2}$、$e^{-\theta Y/2}$，给 $M(\theta)M(-\theta)\ge1$。若取等，二者成比例，$e^{\theta Y}$ 就几乎处处常数，这与题设矛盾，故 $r<1/m$。于是 $r+b-1<0$，(23.4) 中乘的有限几何和严格正，协方差确为负。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

$r=1$ 时候选 $K=0,\ldots,5$ 等概率，故 $\Pr_\theta^\ast(K\ge4)=2/6=1/3$。交叉矩由 (23.4) 等于 $1+6b$，协方差为 $6b$。端点相同的一项从头到尾没有分叉，虽在展开两个鞅乘积时贡献 $r^6=1$，却不能当作第六或其他某一代发生分叉的有序不同端点对。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

两种规则均有 $\nu=\delta_{-1}+\delta_1$，所以
$$
r=\frac{2\cosh(2\theta)}{(2\cosh\theta)^2}.
$$
相反边规则有两个次序，分叉边位置和总为零，故 $J=2$、$b=2/(2\cosh\theta)^2$。这时 $r+b=1$，(23.4) 的方差恒为零；也可用每个父点的加权质量总和恒为 $2\cosh\theta$ 直接核对。同号规则的两个有序对同为 $(1,1)$ 或同为 $(-1,-1)$，故 $J=2\cosh(2\theta)$、$b=r$。方差为 $(2r-1)\sum_{k=0}^{n-1}r^k=\tanh^2\theta\sum_{k=0}^{n-1}r^k$，在 $\theta\ne0,n\ge1$ 时严格正。相同的 $r$ 给相同的归一化分叉代数，却不会抵消 $b$ 的不同。

</div>
