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

## 第二十四章

[返回本章](24_fractional_moments_of_additive_martingales.md)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

$D_1$ 公平，均值零；条件于 $\epsilon$ 后乘子 $2+\epsilon$ 已知而 $E\eta=0$，所以 $D_2$ 的条件均值为零。两差之和以概率 $1/4,1/2,1/4$ 依次取 $4,-2,0$，故左边是 $(4^p+2\cdot2^p)/4$。右边是 $2^{2-p}(1+(3^p+1)/2)$。$p=2$ 时两边均为 $6$，由于此时交叉项均值恰为零，平方正交给等式。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

$\log\rho_p=(p-1)(3p/4-1)\log2$。在所问范围内，负号恰等价于 $1<p<4/3$。取 $p=5/4$ 给 $\log\rho_p=-(\log2)/64$，即 $\rho_p=2^{-1/64}$。二阶时 $\rho_2=\sqrt2>1$；这里清单总质量的方差为正（两个独立、非恒定的指数正态项），第十八章的公式给二阶矩无界。因此正极限和均值一依赖可用的分数矩，而不意味着 $L^2$ 收敛。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

$m=E D=2$，故 $B=D/2$ 等概率取 $1/2$ 或 $3/2$，$\rho_p=2^{1-p}$。于是 $E|B-1|^{3/2}=2^{-3/2}$，$C_{3/2}^2=2$，代入得到
$$
 E|W_\infty-W_n|^{3/2}
 \le \frac{2^{-1/2}2^{-n/2}}{1-2^{-1/2}}.
$$
每个顶点至少一个孩子，灭绝概率为零，所以 $W_\infty>0$ 几乎必然。这不是说 $W_\infty$ 恒等于一；子代数已经随机。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

级数 $\sum_{k\ge1}k^{-5/2}$ 收敛，故归一化良好；$E D^s=c\sum_{k\ge1}k^{s-5/2}$ 有限当且仅当 $s<3/2$。取 $p=5/4$，有 $E|D/m-1|^p<\infty$，且 $\rho_p=m^{1-p}<1$，其中 $m=E D>1$。由定理极限保均值且几乎必然正，因为从无零子代。$E W_1^2=\infty$；由非负鞅 $E[W_n\mid\mathcal F_1]=W_1$ 和 Jensen，所有 $n\ge1$ 都有 $E W_n^2\ge E W_1^2=\infty$，所以不可能在 $L^2$ 中收敛。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

每个清单两条边同取 $Y$，所以 $E\sum e^{\theta\xi_j}=2E e^{\theta Y}=2\cosh\theta$。$\kappa(\theta)=\log(2\cosh\theta)$，并且
$$
 \rho_2=\frac{2\cosh(2\theta)}{(2\cosh\theta)^2}
       =1-\frac{1}{2\cosh^2\theta}<1
$$
对每个有限 $\theta$ 成立。$B$ 是两个正权重相加，只有两个可能值，具有任意阶矩。于是每个有限参数下都有二阶收敛与几乎必然的正极限；没有本章高斯例子那样在某个有限值处由正极限变成零。清单内相关没有破坏证明，因为独立性用在不同父点之间。

</div>

## 第二十五章

[返回本章](25_tilted_spine_and_additive_martingale_collapse.md)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

对正态密度乘 $e^{\theta x-\ell(\theta)}$ 后配方，脊柱位移为 $N(4\theta,4)$。$\kappa=\log2+2\theta^2$，故 $\theta\xi-\kappa$ 有均值 $2\theta^2-\log2$、方差 $4\theta^2$（$\theta=0$ 时退化为常数 $-\log2$）。$P$ 下正极限的范围是 $|\theta|<\sqrt{(\log2)/2}$。端点的漂移为零，但有正方差；定理的零漂移论证说明端点也属塌缩区。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

在临界点，$S_n\sim N(0,n\sigma^2\theta^2)$，其中 $\Phi$ 为标准正态分布函数；所求为 $1-\Phi(K/(\sigma|\theta|\sqrt n))$，趋向 $1/2$ 而不是一。对任意 $m$，所有 $n\ge m$ 的超出事件的并至少和其中一个事件一样大，所以该并的概率至少为这些概率的极限 $1/2$。这些并随 $m$ 递减，给无穷多次超出 $K$ 的概率至少一半。再对所有正整数阈值取交，$\limsup S_n=\infty$ 仍至少有一半概率；此事件不受有限个增量的改变，属于尾域，概率因此为一。它蕴含对任意指定高度有无穷多次超出，但没有说远期每个时刻都在其上。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

沿脊柱由大数律 $S_n/n\to d$，所以 $e^{S_n}\ge e^{dn/2}$ 对充分大的 $n$ 成立；$W_n$ 至少为这条标记路的权重，结论不依赖保留标记，故在 $Q$ 下成立。在 $P$ 下，Markov 给 $\Pr_P(W_n\ge e^{dn/2})\le e^{-dn/2}$，可对 $n$ 求和。第一 Borel–Cantelli 引理说明这事最多发生有限多次，不需要各世代事件独立。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

由（25.1）和 $Q$ 下 $W_n\to\infty$，
$$
 E_P[W_n1_{\{W_n\le K\}}]=Q(W_n\le K)\to0.
$$
总期望恒等于一，所以互补部分的期望趋向一。但 $P$ 下 $W_n\to0$，对固定 $K>0$ 有 $\Pr_P(W_n>K)\to0$。三条并不矛盾：小概率的部分可以取越来越大的值，承载几乎全部均值。这个例子也表明此处不能用几乎处处收敛单独交换极限与未截断的期望。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

原位移等于 $a$，做指数倾斜后仍是点质量于 $a$。有 $\kappa=\log b+\theta a$、$d=\theta a-\kappa=-\log b<0$，每一路在第 $n$ 代的权重是 $e^{\theta na-n(\log b+\theta a)}=b^{-n}$；共 $b^n$ 路，故 $W_n=1$。无论 $\theta$ 取多大，各条路径没有相对位置差，倾斜不可能挑出一条越积越重的脊柱。门槛看的是漂移与质量归一化之间的关系，不是参数数字本身。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

第一代灭绝率 $f(0)=3/4$，所以第二代灭绝率为 $f(f(0))=3/4+(3/4)^2/4=57/64$。于是 $q_2=7/64$。本题 $a=1/4$、$m=1/2$，(26.1) 的两端为 $1/16=4/64$ 和 $1/4=16/64$，确实夹住该值。把 $a$ 当作 $m$ 会漏掉一次可有两个子代的情况。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

尾和 $\mathbb EI=\sum_{k\ge1}k^{-1/2}$ 发散。另一方面，$\mathbb P(I>u)=(\lfloor u\rfloor+1)^{-1/2}\le u^{-1/2}$ 对 $u\ge1$ 成立，故
$$
\mathbb E I^{1/4}=\int_0^\infty\frac14 u^{-3/4}\mathbb P(I>u)\,du
\le1+\int_1^\infty\frac14 u^{-5/4}\,du=2.
$$
对数矩有限，因而平稳分布存在；由于 $W\ge B_0=I_0$，其均值无穷。从空态使用 (26.6)–(26.7) 得 $d_{\mathrm{TV}}\le 2m^{n/4}/(1-m^{1/4})$，也可与平凡界一取较小者。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

$\lceil e^k\rceil\ge e^k$，所以 $\mathbb E\log(1+I)\ge C\sum_{k\ge1}k/k^2=\infty$。对 $m=1/3$，定理 26.1 给无平稳概率且从任意初值逃离每个有限集合。对 $m=0$，非负子代数零均值迫使子代数恒为零，故每一步 $X_{t+1}=I_{t+1}$，$\mathcal L(I)$ 是唯一平稳律。这里的关键差别是旧输入是否可能留下后代。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

年龄 $j$ 的单条谱系以概率 $m^j$ 延续，条件于移民数后做独立二项稀释。批次的生成函数为 $\exp\{\beta m^j(z-1)\}$，即 Poisson 均值 $\beta m^j$。独立相乘后，从空态有 $X_n\sim\mathrm{Pois}(\beta(1-m^n)/(1-m))$，平稳状态 $W\sim\mathrm{Pois}(\beta/(1-m))$。后一参数是各年龄批次的均值总和，不只是最新一批的均值。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

此时 $r_j=q_j\le(1/3)^j$，初始谱系存活概率至多 $\min(1,2\cdot3^{-n})$。于是全变差在截断到一后不超过 $(2+3/2)3^{-n}=(7/2)3^{-n}$。伯努利子代时每批贡献是均值 $3^{-j}$ 的伯努利变量，空态第 $n$ 代均值为 $\sum_{j<n}3^{-j}$，平稳均值减去它正好为 $(3/2)3^{-n}$。固定 $I=1$ 时，这个均值差实际上对同均值的其他子代分布也成立，因为每个年龄的期望仍是 $m^j$。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

$m^\alpha=(1/4)^{1/2}=1/2$，所以 $\mathbb P(W>x)\sim4x^{-1/2}$。年龄从零开始，其条件极限概率为 $(1/2)^{j+1}$。年龄为 $0$ 的概率为 $1/2$，为 $1$ 的为 $1/4$，至少为 $2$ 的为 $\sum_{j\ge2}(1/2)^{j+1}=1/4$。最后一项也可直接用前两项的补集算出。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

尾积分给 $\mathbb EW^\eta=\int_0^\infty\eta x^{\eta-1}\mathbb P(W>x)\,dx$。有限区间上因 $\eta>0$ 可积，远端与 $\int_1^\infty x^{\eta-\alpha-1}\,dx$ 同敛散，所以正阶矩有限恰当 $\eta<\alpha$。在 $\eta=\alpha$，比较的是发散的 $1/x$ 积分；因此 $\alpha=1$ 时均值无穷，而 $\alpha>1$ 时均值有限，并能用上一章公式写成 $\mathbb EI/(1-m)$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

$m^\gamma=1/2$，所以几何比为 $(1/2)/(3/4)=2/3$。归一化权重带来 $(1-b)^{-1}=4$，等比求和再给 $(1-2/3)^{-1}=3$。故后段和超过 $\varepsilon x$ 的概率不超过 $12C\varepsilon^{-1}2^{-K}x^{-1}$。增大 $K$ 才减少这个误差，不能在固定 $K$ 下只靠令 $\varepsilon$ 变小改善它。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

有限截断的尾常数是 $c(1+m^\alpha+m^{2\alpha})$。除以全量的 $c/(1-m^\alpha)$，比值化简为 $1-m^{3\alpha}$。由于截断过线蕴含全量过线，这也是所问条件捕获率的极限。代入 $m^\alpha=4/5$ 得 $1-64/125=61/125<1/2$，因此三个批次不够。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

事件 $L\ge K$ 就是至少一个年龄 $j\ge K$ 的批次活动，约定无活动时 $L=-1$。联合界和 $1-(1-m^j)^3\le3m^j$ 给 $\mathbb P(L\ge K)\le3m^K/(1-m)$，可截到一。这里每个批次至多贡献三人，$x\ge3$ 时没有任何单批能过线；而对任意有限 $x$，有限多个年龄同时各有三个后代的概率为正，取批次数足够多就有 $\mathbb P(W>x)>0$。于是给定总量过线，过线批次数反而恒为零，幂尾假设在定理中不是可随意删去的。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

第二代要存活，第一代必为二，因此第一代条件前缀与尺寸加权前缀相同，距离零。原本第二代的层宽零、二、四的概率分别为 $5/8,1/4,1/8$；在第二代存活下，二与四相应概率是 $2/3,1/3$，尺寸加权后则各半。两个前缀密度之比只依赖末层宽，因此距离是二点分布的全变差 $|2/3-1/2|=1/6$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

此时 $n-k\sim n$，$q_{n-k}\sim1/(a n)$，所以 $a k q_{n-k}\sim n^{-1/2}$，给所求上界。证明在两步用了不等式，尤其把同一前缀两种观测律的比较换成了多支同时存活造成的偏差，因此并未给出误差的精确常数或等价式。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

$t/(1-t)=1$，故正根 $x$ 满足 $1-e^{-x}=x/2$，数值约 $1.59362$。极限为 $(x/2)e^{-x}=(x/2)(1-x/2)$，约 $0.1619$。零也满足未除法的等式，但它不是密度越过一的正交叉点。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

在 $k=n$ 时 $q_{n-k}=q_0=1$，所以密度比是 $1/(q_n Z_n)$。它大于一恰在 $q_nZ_n<1$ 的前缀上，这个集合给出两概率之差即全变差。截止存活律下 $q_n Z_n\Rightarrow \operatorname{Exp}(1)$，故集合概率趋于 $1-e^{-1}$；尺寸加权律下趋于单位尺度 Gamma 二，故集合概率趋于 $1-2e^{-1}$。相减得到 $e^{-1}$。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

对固定 $x>0$，有 $1-e^{-t x/(1-t)}-t x=t^2(x-x^2/2)+O(t^3)$。固定任意 $0<\eta<2$，在 $x=2-\eta$ 处右端主项为正，在 $x=2+\eta$ 处为负，故唯一正根 $x_t\to2$。于是 $v(t)/t=x_t e^{-x_t}\to2e^{-2}$。命题 28.1 在先固定 $t$ 再让 $n$ 大时给 $v(t)\le t/(1-t)$，其小 $t$ 的线性系数是一，比 $2e^{-2}$ 大，仍是有效上界。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

第一代为零或二；若第一代有两个孩子，各自延续到第二代的概率为 $1/2$、独立。因此原树中缩减第一代的零、一、二计数概率分别为 $5/8,1/4,1/8$。去掉零计数后，一与二各占 $2/3,1/3$。未删枝的第一代只要给定第二代存活就必有两个，所以两种层宽甚至在这个小深度已经不同。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

正整数几何变量的参数为 $1-t=1/4$，因此至少三条的概率是 $t^2=9/16$。由几何级数求导可得均值 $1/(1-t)=4$，方差 $t/(1-t)^2=12$。这不是原来整层人数的均值：整层还包括其后会消失的枝。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

每个现有祖系在新区间后贡献一个参数 $(1-t)/(1-s)=1/3$ 的正整数几何数，两份独立。和为三要么 $(1,2)$ 要么 $(2,1)$，故概率 $2(1/3)^2(2/3)=4/27$。和为二只能两份都是一，概率 $1/9$。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

写 $p=1-t$。给定 $r$，Gamma 分布的 Laplace 变换是 $(1+p\lambda)^{-r}$。乘几何权重 $p t^{r-1}$ 对 $r\ge1$ 求和得到
$p/(1+p\lambda-t)=1/(1+\lambda)$，即均值一的指数变换，和 Yaglom 极限一致。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

全部末代顶点分属两个第一代祖系，所以共同主干分成两个时首个有两支的代数为一。每支恰有两个末代顶点，所以随机抽一个无序的不同顶点对，同一祖系的概率为 $2\binom22/\binom42=1/3$。这些对仍共享第一个祖系，而全体末代顶点不共享，由此可见两种谱系问题不能用同一个分叉统计量回答。

</div>


## 第三十章

[返回本章](30_linear_birth_death_branching_exact_yaglom.md)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

纯分裂时（30.2）给 $u_t=1,p_t=e^{-\lambda t}$，故人数恰为从一取值的几何分布；零概率恒零。纯消失时 $u_t=e^{-\mu t},p_t=1$，一个根只是其指示变量。$m$ 个独立根各自存活概率同为 $e^{-\mu t}$，又没有后代，所以 $Z_t\sim\operatorname{Bin}(m,e^{-\mu t})$。在 $t=0$ 这两种情形均退化到起始人数。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

每个根的存活概率为 $u_t=1/(1+at)$，故总存活概率 $1-(1-u_t)^m\sim m/(at)$。至少两个根各自存活的概率由并界至多 $\binom m2 u_t^2$；除以总存活概率后趋零。恰一个根存活的条件下，哪个根存活的混合不改变其后代的条件几何分布，因为每一支原来独立同分布。因此在总存活条件下，人数除以 $at$ 的分布与单根条件分布的差在总变差中趋零；由推论 30.3 得率一指数极限。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

这里 $r=-1$，$u_t=(2e^t-1)^{-1}$，$p_t=e^t/(2e^t-1)\to1/2$。从一计数的几何分布均值为 $1/p_t$、方差 $(1-p_t)/p_t^2$，分别趋于二和二。无条件人数均值却为 $e^{-t}$，这是还要乘以渐消的入选概率的结果。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

最终消失概率与零质量同为 $1/3$。正部权重 $2/3$，条件指数率 $2/3$，故 $P_1(W>2)=(2/3)e^{-4/3}$，$E_1[W\mid W>0]=3/2$。将后者乘上 $P_1(W>0)=2/3$，得无条件均值一，与 $L^2$ 鞅极限的均值相符。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

对 $\beta\ne0$，代入 $r_T=\beta/T$、$e^{-r_TT}=e^{-\beta}$ 得
$$
 T u_T\longrightarrow\frac{\beta}{a(1-e^{-\beta})},\qquad
 T p_T\longrightarrow c=\frac{\beta}{a(e^\beta-1)}.
$$
两式在正负 $\beta$ 时都正。对条件几何尾，$(1-p_T)^{\lfloor Tx\rfloor}\to e^{-cx}$ 对 $x\ge0$，故 $Z_T/T$ 趋于率 $c$ 的指数律。$\beta=0$ 时精确 $u_T=p_T=(1+aT)^{-1}$，两系数同为 $1/a$，也是上式的连续延拓。这里模型参数随观察期变，不能用一个先固定的次临界末期几何极限代替计算。

</div>

## 第三十一章

[返回本章](31_conditioned_continuous_branching_and_backbone.md)

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

每根最终消失概率 $q=1/3$，两根独立故为 $q^2=1/9$。条件过程的分裂率一、消失率三，每根在 $s$ 的均值为 $e^{-2s}$，所以总均值 $2e^{-2s}$。从状态二向上、向下的跳率分别为 $2$ 和 $6$。给定最终消失，并非说在当前时刻链已必须为零。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

置 $h=u_{T-s}=[1+a(T-s)]^{-1}$、$v=u_T=(1+aT)^{-1}$。对任意整数 $z\ge0$，将 $z$ 个独立概率 $h$ 的事件取并：Bonferroni 给 $0\le zh-[1-(1-h)^z]\le\binom z2 h^2$。密度 $D_T=[1-(1-h)^{Z_s}]/v$ 与极限密度 $Z_s$ 的绝对差于是至多 $Z_s|h/v-1|+\binom{Z_s}{2}h^2/v$。由上一章临界矩，$E Z_s=1$、$E\binom{Z_s}{2}=as$。故所需总变差至多
$$
 \frac12\left[\frac{as}{1+a(T-s)}
     +\frac{as(1+a T)}{[1+a(T-s)]^2}\right]=O(T^{-1})
$$
对固定 $s$ 成立。若让 $s$ 随 $T$ 走，两个分子不能当成固定常数，这不是任意长前缀的同一误差结论。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

$\rho=1/2$，由（31.4）得到 $P(Z=z)=z/2^{z+1}$，$z\ge1$。令 $Y=Z-1$，其生成式为 $[(1-\rho)/(1-\rho s)]^2$，即两个从零计数的独立几何变量之和。于是 $E Z=1+2\rho/(1-\rho)=3$，$\operatorname{Var}Z=2\rho/(1-\rho)^2=4$。普通迟时条件律从一计数且参数 $1/2$，均值二；依尺寸加权确实把大规模增加了权重。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

设骨架人数 $L_s$。它从一开始按率 $r=\lambda-\mu$ 纯分裂，故 $E L_s=e^{rs}$。在 $ds$ 内，所有当时长存谱系的必灭附生总条件强度是 $2\mu L_s$。补偿并取期望，得
$$
 E(\text{截至 }t\text{ 的必灭支系出现数})
       =\int_0^t 2\mu e^{rs}\,ds
       =\frac{2\mu}{r}(e^{rt}-1).
$$
这份统计每次出现只加一，随后不因该支消失而减掉，也不因其中粒子又分裂而增加；因此它不是末期必灭粒子总数。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

对尺寸加权，$h(i)=i,c=r$，所以从一到二的率是 $2\lambda$。永不消失则用 $h(i)=1-q^i,c=0$，同一率为 $\lambda(1-q^2)/(1-q)=\lambda(1+q)=\lambda+\mu$。两种加权都使从一到零的率为零，但由于 $\lambda>\mu$，两个向上率严格不同。单凭「不再掉到零」不能识别用的是哪份早期路径律。

</div>


## 第三十二章

[返回本章](32_critical_multitype_poisson_survival_constants.md)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

单型临界 Poisson 均值是一，所以 $M=1$，两向量均归一为 $u=v=1$，$b=1/2$。生存递推化为 $p_{n+1}=1-e^{-p_n}$。它在零附近为 $p_n-p_n^2/2+O(p_n^3)$，由定理 32.1 得 $p_n\sim2/n$。这同单型模型的子代方差为一所得的临界存活常数吻合。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

所有行和为一，所以 $u=(1,1)^{\mathsf T}$。左平稳向量的平衡关系为 $v_1/5=3v_2/10$，且和为一，给 $v=(3/5,2/5)^{\mathsf T}$。由于 $\sum v_j u_j^2=1$，故 $b=1/2$。从 $p_0=(1,1)^{\mathsf T}$ 起，每当存活概率两坐标相同，$M$ 相乘后仍是这个相同的数，递推后两坐标一起变为 $1-e^{-p}$。所以每个有限代都完全相同，不只是渐近首项相同。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

直接相乘可见 $Mu=u,v^{\mathsf T}M=v^{\mathsf T}$；$v$ 两项和为一，且 $(2/3)(3/4)+(1/3)(3/2)=1$。因此
$$
 b=\tfrac12[(2/3)(9/16)+(1/3)(9/4)]=9/16.
$$
由（32.3），$n p_{n,1}\to4/3$、$n p_{n,2}\to8/3$，故后者相对前者的概率比趋于二，而不是等于各自灭绝概率的比。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

非零非负向量 $x$ 至少有一个正坐标。因原始的 $M$ 没有全零列，$Mx$ 不可能全部为零。若 $x=\Psi(x)$，则对每个坐标都有 $x_i\le(Mx)_i$，并在 $(Mx)_i>0$ 的任一个坐标严格成立。用所有系数 $v_i>0$ 加权，得 $v^{\mathsf T}x<v^{\mathsf T}Mx=v^{\mathsf T}x$，矛盾。这个严格不等式只需一个坐标严格，不需要先讨论向量的其它零坐标。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

所有初始个体的家系独立，因此第 $n$ 代非空概率为 $1-\prod_i(1-p_{n,i})^{m_i}$。由于初始个体数固定，展开乘积得 $\sum_i m_i p_{n,i}+O(n^{-2})$，首项为 $(\sum_i m_i u_i)/(bn)$。在例题 32.3 中取 $m=(2,1)$，$\sum_i m_i u_i=3$，首项为 $16/(3n)$；初始三棵家系中同时有两棵活到很晚的事件是更低阶的贡献。

</div>

## 第三十三章

[返回本章](33_multitype_yaglom_rank_one_mass_limits.md)

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

行和为一使 $u$ 为全一向量，因 $v$ 的总和为一，$b=\tfrac12\sum_j v_j=1/2$。定理 33.2 中总个体数除以 $n$ 趋于均值 $1/2$ 的指数变量，即率为二。这也符合直接将类型忘掉后的单型临界 Poisson 模型，此时各个母代的总子代数都是独立的 $\operatorname{Poisson}(1)$。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

此时 $b=9/16,v=(2/3,1/3)^{\mathsf T}$。因此条件联合极限是 $(2W/3,W/3)$，其中 $W$ 为均值 $9/16$ 的指数变量。两坐标的条件极限均值为 $3/8$ 与 $3/16$，由（33.3）也直接得到。归一后的极限比例为 $(2/3,1/3)$，即数量比为二比一。虽然起始第二型的存活优势更大，条件于最后仍存活时的类型比例却与起始类型无关。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

给定行向量 $Z_n=z$，下一代第 $j$ 坐标服从均值 $(zM)_j$ 的 Poisson 分布，各坐标条件独立。故列向量的条件均值为 $M^{\mathsf T}z^{\mathsf T}$，条件协方差为 $\operatorname{diag}(zM)$。对条件协方差取期望得到 $\operatorname{diag}(m_nM)=\operatorname{diag}(m_{n+1})$；条件均值的协方差为 $M^{\mathsf T}C_n M$。全协方差公式给两项之和，初始单个个体的类型已固定故 $C_0=0$。转置位置正是由原先的均值矩阵约定（行表示母代、列表示子代）决定的。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

初始固定有限个家系相互独立。第 $n$ 代仍存活的总事件概率由练习 32.5 为 $C/n$ 的首项，$C>0$；至少两个初始家系同时幸存的概率由有限对的并集界为 $O(n^{-2})$，除以总体非空概率后趋零。所以条件于非空，几乎所有渐近质量来自恰一个初始家系仍存活。给定这一家系的起始类型，独立性使其它家系灭绝的信息不改变它自身的幸存条件律，而定理 33.2 对每种类型均给同一个极限。有限个可能初始家系的这种极限一致，故整体条件向量仍趋向 $Wv^{\mathsf T}$。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

扣除条件均值的外积，由（33.3）得条件协方差矩阵极限 $2b^2 vv^{\mathsf T}-b^2vv^{\mathsf T}=b^2vv^{\mathsf T}$，秩为一。若 $v^{\mathsf T}a=0$，则该方向的条件原二阶矩极限是 $a^{\mathsf T}(2b^2 vv^{\mathsf T})a=0$，所以 $Z_na/n$ 甚至依条件均方趋零。个体出生当然仍随机，矩阵在有限代也不必退化；这里只说在放大到代数 $n$ 的总量尺度后，非主类型方向的波动变成更低阶，不再贡献这个极限矩阵。

</div>


## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

$m=3/2\le1+b=2$，参数合法。按（34.2），零概率 $1-(3/2)/2=1/4$，一的概率 $(3/2)/4=3/8$，二的概率 $(3/8)/2=3/16$。均值 $3/2$，二阶阶乘矩 $2mb=3$，方差 $3+3/2-9/4=9/4$，与 $m(1+2b-m)$ 相同。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

$M_0=1,M_1=2,M_2=2,M_3=1$。因 $b_j=m_j$，$B_3=1/M_0+1/M_1+1/M_2=2$，故 $q_3=1/(1+2)=1/3$，$A_3=3$。条件正几何首项概率为 $1/3$，故 $\mathbb P(Z_3\ge3\mid Z_3>0)=(2/3)^2=4/9$。注意后代率顺序进入 $B_3$，不只进入最后的积。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

$M_n=1$，$B_n=\sum_{j=0}^{n-1}2^{-j-1}=1-2^{-n}$，因此 $q_n\to1/2$，即永不灭绝概率 $1/2$。$W_n=Z_n$，$A_n\to2$，所以按命题 34.6，$W$ 正值条件分布为首项概率 $1/2$ 的正整数几何分布。二阶矩由（34.6）趋于 $2+1=3$，由于 $L^2$ 收敛，亦为 $\mathbb EW^2$。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

$M_n=m^n$，$B_n=\sum_{j=0}^{n-1}m^{-j}$，故 $B_\infty=m/(m-1)$，$M_n^{-1}\to0$。定理 34.5 给永不灭绝概率 $(m-1)/m$；命题 34.6 给 $W$ 正值条件分布指数律，均值 $m/(m-1)$。二者相乘为一，与无条件均值保持一致。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

每个存活个体至多有一名后代，故始祖一直留下的概率为 $m^n$，$Z_n$ 取一的概率 $m^n$，否则零。$W_n$ 以概率 $m^n$ 取 $m^{-n}$，否则零，均值恒为一。最终灭绝以概率一发生，故 $W_n\to0$ 几乎必然；其二阶矩为 $m^{-n}$，趋于无穷，所以不可能在 $L^2$ 中收敛。越来越大的值出现在越来越稀少的存活路径上。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

$a=0$ 给 $m_j=b_j=1$、$M_n=1,B_n=n$。所以 $q_n=1/(n+1)$，$A_n=n+1$，条件分布为首项概率 $1/(n+1)$ 的正几何。尾概率 $\mathbb P(Z_n\ge3\mid Z_n>0)=[n/(n+1)]^2$，对 $n=0$ 也给零。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

当 $a=-1/2$，$q_n\sim(3/2)n^{-3/2}$，$A_n\sim(2/3)n$，两者乘积等价 $n^{-1/2}$，即 $M_n=(n+1)^{-1/2}$ 的等价式。当 $a=1/2$，则 $q_n\sim(1/2)n^{-1/2}$、$A_n\sim2n$，两者乘积等价 $n^{1/2}$，同样符合 $M_n=(n+1)^{1/2}$。两个模型存活条件规模都为线性阶，但存活率完全不同。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

$\zeta(2)=\pi^2/6$，由（35.3）生存概率为 $6/\pi^2$；（35.6）的正值条件指数律均值为 $\pi^2/6$。条件指数的二阶矩为 $2(\pi^2/6)^2$，乘正值概率 $6/\pi^2$，总体二阶矩为 $\pi^2/3$，也就是 $2\zeta(2)$，与命题 35.7 一致。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

$a=1$ 时单祖先 $q_n\sim1/\log n$，四个家系总生存概率 $1-(1-q_n)^4\sim4/\log n$。给定至少一个存活，恰有一个的概率为
$$
 \frac{4q_n(1-q_n)^3}{1-(1-q_n)^4}\longrightarrow1.
$$
始祖数为固定四，不随世代增长，是此极限的一项前提。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

写 $q=1/\zeta(a)\in(0,1)$。极限幸存始祖数为两次独立 Bernoulli$(q)$ 的和，条件于至少一条存活后，一条、两条的权重分别为
$$
 \frac{2q(1-q)}{1-(1-q)^2}=\frac{2(1-q)}{2-q},\qquad
 \frac{q^2}{1-(1-q)^2}=\frac q{2-q}.
$$
按命题 35.5，极限是以这些权重混合标准指数与形状二、尺度一的 Gamma，两者均值分别一、二。所以混合均值为 $2/(2-q)>1$，不能是标准指数律；规模除的是单祖先存活条件均值 $A_n$，不是两个始祖的平均总条件规模。

</div>


## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

两条确定关系为 $N_0+N_1+N_2=5,N_1+2N_2=4$。相减得 $N_0=N_2+1$，且 $N_1=4-2N_2$。非负整数要求 $N_2=0,1,2$，所以可能的向量是 $(1,4,0),(2,2,1),(3,0,2)$。若三个概率均正，由（36.3）它们都确实具有正概率。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

三节点链的概率为 $p_0p_1^2=(1/2)(1/4)^2=1/32$，根分出两个叶的概率为 $p_0^2p_2=(1/2)^2(1/4)=1/16$。两者相加得到 $V=3$ 的概率 $3/32$，所以链的条件概率为 $(1/32)/(3/32)=1/3$。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

临界倾斜要求 $e^{2\theta_*}=p_0/p_2=3$，故 $\theta_*=(\log3)/2$，$M(\theta_*)=3/4+(1/4)3=3/2$。原分布规模三的树只有根分出两个叶，概率 $(1/4)(3/4)^2=9/64$；在临界公平二叉律下相应概率为 $(1/2)^3=1/8$。用（36.5）得到 $(3/2)^3 e^{-2\theta_*}(1/8)=(27/8)(1/3)(1/8)=9/64$，吻合。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

临界等价于倾斜后的零子节点概率等于二子节点概率，因为 $q_0+q_1+q_2=1$ 且 $q_1+2q_2=1$。由倾斜公式，这等价于 $p_0=p_2 e^{2\theta_*}$，所以 $e^{\theta_*}=\sqrt{p_0/p_2}$。单子节点对子代数减一的均值贡献为零，因此其原始概率不出现在临界参数方程中；当然最终归一化后的全部概率仍依赖它。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

由（36.1），$3N_3=n-1$，所以 $n-1$ 必为三的倍数。若 $n=3k+1$，则 $N_3=k,N_0=n-k=2k+1$。两类概率均正时，该计数的多项式概率正，由（36.3）也知每个此类合法规模具有正概率。这是跨度三的格点限制。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

总节点数约束 $N_0+N_1+N_2=n$，总边数约束 $N_1+2N_2=n-1$。两式相减得 $N_0-N_2=1$，第二式直接给 $N_1=n-1-2N_2$。因此只要知道规模与 $N_2$，其余两类计数已经确定，不可能出现三个独立的分类涨落。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

此时 $\sigma^2=2/3$，$c=(-1/3,0,1/3)^\top$。普通多项式的叶节点方差系数是 $q_0(1-q_0)=2/9$，扣除 $c_0^2/\sigma^2=(1/9)/(2/3)=1/6$，得到极限方差 $2/9-1/6=1/18$。叶与二子节点的普通协方差为 $-1/9$，扣除 $c_0c_2/\sigma^2=-1/6$，得到 $-1/9+1/6=1/18$，正好与叶节点极限方差相等。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

若 $Z=bA$，则 $\Sigma=\sigma^2bb^\top$，$c=\sigma^2b$。所以 $\Sigma-cc^\top/\sigma^2=0$，极限为确定的零向量。在原条件 $\sum_i A_i=-1$ 下，$n^{-1/2}\sum_i Z_i=-b/\sqrt n$ 是确定向量，且趋零。这直接说明条件化消去了与 $A$ 线性相关的涨落方向。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

由（37.6）后的核空间刻画，零方向恰由 $\mathbf1=(1,1,1,1)^\top$ 和 $a=(-1,0,1,2)^\top$ 张成。它们线性独立，且所有四个支撑点概率正保证不存在其他零方向，因此秩为四减二等于二。这两个方向分别对应总节点数与中心化总边数的约束。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

分母的独立子代数总和有均值 $n$、方差 $n\sigma^2$，事件是取 $n-1$，离均值仅差一，跨度一局部中心极限定理给概率渐近于 $(2\pi n\sigma^2)^{-1/2}$。分子的 $n-1$ 个总和均值为 $n-1$，事件取 $n-1-j$（固定 $j$），概率渐近于 $(2\pi(n-1)\sigma^2)^{-1/2}$。因此两概率比趋一，代入（37.2）并除以 $n$，即得到期望分类比例趋于 $q_j$。条件树中的分类比例不能简单用原非临界子代律的概率替代；这里的 $q$ 必须为临界倾斜后的概率。

</div>


## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

$m_n=(1/3)3=1$，二阶阶乘矩为 $(1/3)3\cdot2=2$，故 $b_n=1$，$\lambda=0,b=1$。由（38.6），$nP(Z_{\lfloor nt\rfloor}>0)\to1/t$。与后代零或二的等概率模型相比，均值相同但阶乘二阶矩更大，所以生存概率的渐近常数更小。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

此处 $b=1/2$，$H_\lambda(2)=(1-e^{-2\log3})/\log3=8/(9\log3)$。故

$$
 \lim_n nP(Z^{(n)}_{2n}>0)=
 \frac1{(1/2)H_\lambda(2)}=\frac{9\log3}{4}.
$$

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

由于被积函数 $e^{-\lambda s}$ 恒正，$H_\lambda(t)=\int_0^t e^{-\lambda s}\,ds$ 随 $t$ 严格增加。固定 $t>0$，若 $\lambda_2>\lambda_1$，则对每个 $s\in(0,t]$，$e^{-\lambda_2s}<e^{-\lambda_1s}$，积分严格下降。故在固定 $b>0$ 下，生存常数 $1/(bH_\lambda(t))$ 随 $t$ 严格下降、随 $\lambda$ 严格增加。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

$\xi_n\equiv1$ 使 $m_n=1$、$\lambda=0$，但 $b_n=\mathbb E[\xi_n(\xi_n-1)]/2=0$，违反（38.1）要求的 $b>0$；因此二次衰减不再存在。实际从一祖先出发每代恰有一个个体，生存概率恒为一，乘 $n$ 后趋于无穷大，而非有限常数。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

$k$ 个祖先的家系独立。令单始祖的生存概率为 $q=q_{n,\lfloor nt\rfloor}$，则至少一个家系存活的概率为 $1-(1-q)^k=kq+O(q^2)$，其中 $k$ 固定。由（38.6），$q=O(1/n)$，故乘以 $n$ 后极限是 $k/(bH_\lambda(t))$；二阶余项消失。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

$H_0(3)=3$，$c_3=b t=3$。条件规模极限为均值三的指数分布，其方差为九。由（38.6），单始祖生存概率乘以 $n$ 的极限为 $1/(1\cdot3)=1/3$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

$H_{\log2}(1)=(1-1/2)/\log2=1/(2\log2)$，因此 $c_1=(1/2)2H_{\log2}(1)=1/(2\log2)$；概率乘 $n$ 的极限为 $1/[(1/2)/(2\log2)]=4\log2$。条件 Laplace 变换的极限为

$$
 \frac1{1+s/(2\log2)}.
$$

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

当 $m=1$ 时，二阶阶乘矩递推 $B_{j+1}=B_j+2b$，且 $B_0=0$，故 $B_j=2bj$。由于 $\mathbb EZ_j=1$，有 $\mathbb EZ_j^2=B_j+1$，所以 $\operatorname{Var}(Z_j)=B_j+1-1=2bj$。从零阶开始的方差也正确为零。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

$bH_0(1)=1/2,c_1=1/2$，初始尺度 $x=2$，故极限家系数 $J\sim\operatorname{Poisson}(4)$，各家系规模 $E_i$ 为均值 $1/2$ 的指数分布且相互独立。总和的均值为 $\mathbb EJ\mathbb EE_i=4(1/2)=2$；由全方差，

$$
 \operatorname{Var}\left(\sum_{i=1}^{J}E_i\right)
 =4\operatorname{Var}(E_i)+4(\mathbb EE_i)^2
 =4(1/4)+4(1/4)=2.
$$

灭绝原子位于零，概率 $P(J=0)=e^{-4}$，实际灭绝概率同样趋向该值。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

固定 $t>0$ 时由（38.6）有每个家系存活概率 $q_{n,j}=O(1/n)$。并集上界给至少一个存活的概率至多 $k_nq_{n,j}=O(k_n/n)\to0$。在其补事件上总规模恒为零，所以 $P(S^{(n)}_j/n>\epsilon)\le P(S^{(n)}_j>0)\to0$ 对任意 $\epsilon>0$ 成立，即总规模除以 $n$ 依概率趋零，因而分布极限也为零点质量。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

$\mathbb E e^{-(\log4)L}=(1/2)(1/2)+(1/2)(1/4)=3/8$，乘 $m=2$ 得 $3/4$。在 $t=2$，前面的因子 $e^{ut}$ 为 $16$，故 $\mathbb EB_j(2)\le16(3/4)^j$。从 $j=0$ 求和得总期望至多 $16/(1-3/4)=64$。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

固定点方程是 $q=1/4+(3/4)q^2$，两根为 $1/3$ 和 $1$，故最终变空概率为最小根 $1/3$。定时时长与连续指数时长都正且有限，并满足命题 40.1。它们只为代际树添日期，不改变某份对象是否有后代，所以有限树事件及其概率完全相同。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

对每个固定 $j$，$S_{j+1}$ 几乎必然有限，故 $\mathbb P(S_j\le t<S_{j+1})\le\mathbb P(S_{j+1}>t)\to0$。式（40.3）中每一项至多 $m^j$，而 $\sum_j m^j<\infty$，故可将极限交换到无穷求和内部，得到 $M(t)\to0$。正是交换极限这一步需要可和的控制。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

$M(2.3)=3^{\lfloor2.3\rfloor}=9$，$M(3)=3^3=27$；按出生、离开发生时的定义，时刻 3 已经计入新一代。在 $k\le t<k+1$，$3^{-t}M(t)=3^{k-t}$，从 1 下降并趋近 $1/3$；到下一个整数再跳回 1。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

代入 $\overline G(t)=e^{-rt}$、$G(ds)=re^{-rs}ds$，并乘 $e^{rt}$，得到 $H(t)=1+mr\int_0^tH(u)\,du$，其中 $H(t)=e^{rt}M(t)$。这个恒等式与局部有界性先给 $H$ 连续，再给 $H'(t)=mrH(t),H(0)=1$。故 $H(t)=e^{mrt}$，还原为 $M(t)=e^{r(m-1)t}$。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

$L>0$ 使 $u\mapsto e^{-uL}$ 对每份时长严格下降；用有界收敛可知其期望连续且从 1 降到 0。因 $m>1$，与 $1/m$ 相交恰一次，且交点在正数处。倾斜均值 $b_\alpha=m\mathbb E[L e^{-\alpha L}]$，被 $m/(e\alpha)$ 控制，因为 $s e^{-\alpha s}$ 的最大值为 $1/(e\alpha)$；不要求原始时长均值有限。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

$3\mathbb Ee^{-\alpha L}=6/(2+\alpha)=1$，故 $\alpha=4$。倾斜密度为 $3e^{-4s}2e^{-2s}=6e^{-6s}$，所以 $b_\alpha=1/6$。式（41.3）的常数是 $(1-1/3)/(4/6)=1$；年龄的极限分布函数为 $1-e^{-6a}$（$a\ge0$）。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

方程为 $e^{-\alpha}+e^{-\sqrt2\alpha}=1$。若两时长都为同一步长 $d>0$ 的整数倍，它们的比值必有理，但 $\sqrt2$ 无理。所以是否有密度不是关键；两份正概率时长没有公共格距，倾斜后仍然如此，因此可用非格点极限。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

$\alpha=\log2$。在 $t=k$，归一化均值为 1，刚更替，尚存对象年龄都为 0；在 $t=k+1/2$，归一化均值为 $2^{-1/2}$，仍是同一代，年龄都为 $1/2$。相位造成的差别对任意 $k$ 都保留，故全时间轴上不能得同一个极限。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

年龄的极限有密度正比于 $e^{-\alpha s}\overline G(s)$，所以均值为
$$
 \frac{\int_0^\infty s e^{-\alpha s}\overline G(s)\,ds}
      {\int_0^\infty e^{-\alpha s}\overline G(s)\,ds}.
$$
分子至多 $\int_0^\infty s e^{-\alpha s}ds=1/\alpha^2$，分母正且有限，故比值有限。若原时长指数速率 $r$，极限年龄是指数速率 $\alpha+r=mr$，均值 $1/(mr)$。

</div>


## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

一代后 $B$ 型生存当且仅当产生两个同型子代，故 $q_1=1/2$。$A$ 型无子代需同时同型计数为零且没有产生 $B$，故 $p_1=1-1/4=3/4$。递推给 $q_2=1/2-(1/2)^2/2=3/8$。$f(1-p_1)=17/32$、$1-\beta q_1=3/4$，故 $p_2=1-51/128=77/128>3/8$。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

$0<q_n\le1$，所以倒数增量 $1/[2(1-q_n/2)]$ 在 $[1/2,1]$，且 $q_0^{-1}=1$。累加得 $1+n/2\le1/q_n\le1+n$，取倒数即为所求。界只把 $nq_n$ 的下、上极限夹在 1 与 2 之间；还要用 $q_n\to0$ 推出倒数增量收敛到 $1/2$，再对增量取平均，才得极限 2。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

$p_n\sim2\sqrt{1/4}n^{-1/2}=n^{-1/2}$，而 $q_n\sim2/n$，所以 $p_n/q_n\sim\sqrt n/2$。比率虽发散，分子本身仍趋零，因非空事件递减，从 $A$ 起步的永存概率仍为零。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

指数是 $s/2=3/4$，可选 $\gamma=7/8$，于是倒数下界的累加量是 $n^{7/8}$ 量级，严格超过目标倒数的 $n^{3/4}$ 量级。常数长度只带来有界的倒数增量，不能从 $p_n\le1/(\kappa L)$ 推出与 $n^{-3/4}$ 相冲突的小阶。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

灭绝事件上两个计数都为零，因此条件 $A$ 计数均值为 $1/p_n\sim\sqrt n/(2\sqrt\beta)$，总均值为 $(1+\beta n)/p_n\sim(\sqrt\beta/2)n^{3/2}$。这只是均值的计算，稀少而很大的家系也参与其中；不能把条件均值当成某次家系的实际人数，也不能用两个均值之比代替条件类型比例的分布。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

从类型 2 能走到 2、3、4 三型；常数从末端按 $\sqrt{2C}$ 一路仍为 2，指数为 $2^{-2}=1/4$，故非空概率渐近 $2n^{-1/4}$。类型 4 跨两条等于 1 的边，(43.3) 给期望 $\binom n2$，不是 $n^2$。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

类型 2 的期望为 $n/4$，类型 3 为 $\binom n2/16\sim n^2/32$。除以 $p_{1,n}^{(3)}\sim n^{-1/4}/\sqrt{2}$，末型条件均值渐近 $(\sqrt{2}/32)n^{9/4}$。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

截到 3 型的指数为 $1/4$，全链的指数为 $1/16$，差为 $3/16$。常数比中头两条边的贡献消去，余下 $(1/2)^{-(1/8+1/16)}=2^{3/16}$，故所求概率渐近 $2^{3/16}n^{-3/16}$。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

从类型 1 只能到达 1、2；第 2 条边断开，无论第 3 条边怎样，不能进入高两型。由两型结果，生存概率渐近 $2\sqrt{1/2}\,n^{-1/2}=\sqrt2\,n^{-1/2}$。条件于存活也不可能有类型 4，概率恒为零。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

只保留类型 $i$ 的同型支系，仍是原始的临界二叉家系。因此条件出现概率是 $q_n/p_{i,n}^{(d)}\sim(2/C_i^{(d)})n^{-(1-\alpha_i^{(d)})}$。而类型 $i$ 无条件计数均值为 1，故条件均值是 $1/p_{i,n}^{(d)}\sim n^{\alpha_i^{(d)}}/C_i^{(d)}$。两者的比值（均值除以出现概率）正是 $1/q_n\sim n/2$，即少数真的留下起始型的家系里，该型的条件规模足够大，掩盖多数家系该型缺席的情况。

</div>


## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

$\rho=\sqrt2$，$v=(1,\sqrt2)^\mathsf{T}$，归一化左向量为 $(1/2,1/(2\sqrt2))$。加权鞅恒为 $W^{[A]}=1$，另一类无祖先，故两个相位的向量分别为 $(1,0)$ 和 $(0,1/\sqrt2)$。直接数数，第 $2q$ 代有 $2^q$ 个 $A$，第 $2q+1$ 代有 $2^q$ 个 $B$；分别除对应的 $\rho$ 幂得到同一结果。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

完整转一轮的繁殖倍数为 $24$，所以 $h=3$、$\rho=24^{1/3}$。由 $2v_B=\rho v_A$、$3v_C=\rho v_B$ 给 $v_B=\rho/2$、$v_C=\rho^2/6$，且 $4v_A=\rho v_C$。从单个 $A$ 出发，三期归一化分别为 $(1,0,0)$、$(0,2/\rho,0)$、$(0,0,6/\rho^2)$；它们各与本期 $v$ 的内积为 1。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

两步骨架为单型 Galton–Watson，单祖先的两代子代数以概率 $1/4$ 为 0、以概率 $3/4$ 为 4。均值 3、方差 3，故 $\rho=\sqrt3$。骨架归一化极限 $W$ 的均值 1、方差为 $3/[3(3-1)]=1/2$：这是将每一步的无条件鞅增量方差按几何级数加起来所得。两期极限为 $(W,0)$ 和 $(0,W/\sqrt3)$，因为每代 $A$ 都恒生一个 $B$。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

直接平均各代比例：偶期是 1、奇期是 0，故平均为 $1/2$。归一化计数的平均是 $(1/2,1/(2\sqrt2))$，其中 $A$ 的比例为 $\sqrt2/(1+\sqrt2)$，不等于 $1/2$。先求比例把两期当成等量，先求计数平均则保留了每期归一化总量的差别。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

偶期减去奇期为
$2(W^{[0]}-W^{[1]})(w_{C_0}^\mathsf{T}-w_{C_1}^\mathsf{T})$。
由于两个向量分别在不相交的非空类上有正坐标，该向量为零只在两个 $W$ 相等时。一个相位族灭绝使其 $W$ 为零，另一族存活使后者为正，不会满足相等。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

生成元为 $\begin{pmatrix}-1&1\\4&-2\end{pmatrix}$。特征根满足 $(\lambda+1)(\lambda+2)-4=0$，主根是 $(-3+\sqrt{17})/2>0$。由左向量的第一坐标方程 $-w_A+4w_B=\lambda w_A$，长期数量比为 $w_B/w_A=(1+\lambda)/4$。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

$M$ 与 $I$ 可交换，$e^{\beta t(M-I)}=e^{-\beta t}e^{\beta tM}$，展开最后一项就是给 $M^k$ 配 Poisson$(\beta t)$ 权重。不可约性仅需每对类型存在一个正的路径长度 $k$，不要求所有 $k$ 都可达；每个有限 $k$ 的 Poisson 权重严格为正，因此各位置的求和都是正数。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

令 $\lambda=\beta(m-1)>0$。加权鞅在时刻 $s$ 的跳幅为 $e^{-\lambda s}(K-1)$，预测平方变化的速率是 $e^{-2\lambda s}\beta Z(s)E(K-1)^2$。由 $EZ(s)=ze^{\lambda s}$，取期望并从 0 积分到无穷，得极限方差 $z\beta E(K-1)^2/\lambda$。若 $K=2$，结果为 $z$，不为零：即使子代数确定，哪时分枝仍是随机的。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

共享钟的每次跳转都把当时全部的同类型个体换成另一类型，故沿样本路径，比例在 $(1,0)$ 与 $(0,1)$ 间无限切换，不能趋到正的混合比例。对于共同速率为 $\beta$ 的独立钟模型和频率为 $\beta$ 的共享钟模型，第 45.3 节只证明了相同的期望计数矩阵，两个路径分布仍不同。练习 45.1 的异速率模型并不使用那个共同速率均值等式。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

令 $w^\mathsf{T}$ 为 $A$ 的正左向量。由 $\lambda w^\mathsf{T}u=w^\mathsf{T}Au=(\rho(M)-1)w^\mathsf{T}D_\beta u$，可见 $\lambda/(\rho(M)-1)$ 是各 $\beta_i$ 的加权平均，权重与 $w_i u_i>0$ 成正比。因此介于两极值之间；因为 $\rho(M)>1$，乘回 $\rho(M)-1$ 不会翻转不等号。

</div>
