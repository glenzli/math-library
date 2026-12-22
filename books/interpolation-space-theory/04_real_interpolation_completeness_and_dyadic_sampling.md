# 第四章　实插值的完备性、二进刻度与逼近

只需把价格依次设为 $1/8,1/4,1/2,1,2,4,8$，就能在一张表上看出最低费用的走势。若把这个表向两头无限延长，只看这些二进刻度够不够？另一方面，插值范数可以让一列对象彼此越来越接近，但它们的极限未必落在任一端点。要把中间空间当作 Banach 空间使用，就得确定极限落在哪里，以及能否用两端都认得的对象逼近它。

## 4.1 先让极限落在和空间

沿用定义 2.1 和定义 2.3。以下 $A=(A_0,A_1)$ 是相容的实或复 Banach 空间对，$K_A(t,x)$ 是两端拆分的最低费用；$\|x\|_\Sigma=K_A(1,x)$，$\|x\|_\Delta=\max(\|x\|_{A_0},\|x\|_{A_1})$ 分别用在和与交上。给定 $0<\theta<1$，把归一化后的读数记为 $\phi_x(t)=t^{-\theta}K_A(t,x)$，$t>0$。

**命题 4.1（和、交与实插值空间的完备性）。** 和空间 $A_0+A_1$ 在 $\|\cdot\|_\Sigma$ 下、交空间 $A_0\cap A_1$ 在 $\|\cdot\|_\Delta$ 下都是 Banach 空间。对每个 $0<\theta<1$ 和 $1\le q\le\infty$，空间 $A_{\theta,q}$ 在定义 2.3 的范数下是 Banach 空间，并有连续包含
$$
A_0\cap A_1\ \subseteq\ A_{\theta,q}\ \subseteq\ A_0+A_1 .
$$
具体地，令
$$
D_{\theta,q}=
\begin{cases}
[q\theta(1-\theta)]^{-1/q},&q<\infty,\\
1,&q=\infty.
\end{cases}
$$
则 $\|x\|_{A_{\theta,q}}\le D_{\theta,q}\|x\|_\Delta$ 对交空间中的 $x$ 成立；对 $x\in A_{\theta,q}$，有 $K_A(1,x)\le 2^\theta(\log 2)^{-1/q}\|x\|_{A_{\theta,q}}$（$q<\infty$），而 $q=\infty$ 时这个倍数可取 $1$。

**证明。** 交空间中在 $\|\cdot\|_\Delta$ 下 Cauchy 的序列分别在 $A_0$ 和 $A_1$ 内收敛。由于连续嵌入同一个 Hausdorff 环境，两极限在环境中必须是同一个元素。该元素属于交空间，序列同时在两端收敛，故在最大值范数下收敛。

对和空间中任一在 $\|\cdot\|_\Sigma$ 下 Cauchy 的序列，选一个子列 $(y_j)$ 使 $\|y_{j+1}-y_j\|_\Sigma<2^{-j}$。由定义 2.1，可把每个差写成 $u_j+v_j$，其中 $u_j\in A_0$、$v_j\in A_1$，且 $\|u_j\|_{A_0}+\|v_j\|_{A_1}<2^{1-j}$。两端各自完备，故级数分别收敛到 $u\in A_0$ 与 $v\in A_1$。由
$$
\left\|\sum_{j\ge m}(u_j+v_j)\right\|_\Sigma
\le\left\|\sum_{j\ge m}u_j\right\|_{A_0}
   +\left\|\sum_{j\ge m}v_j\right\|_{A_1},
$$
这里左侧表示两端尾和的和，可知子列在和空间收敛到 $y_1+u+v$。原序列在和范数下 Cauchy，故也收敛到该元素。范数的非退化性已由引理 2.2 证明。

对交空间中的 $x$，由两种全归一端的拆分，$\phi_x(t)\le \min(t^{-\theta},t^{1-\theta})\|x\|_\Delta$。在 $t=1$ 处分段积分，或取上确界，得到第一个包含常数。对任意 $x\in A_{\theta,q}$，在 $1\le t\le2$ 上由引理 2.2 有 $\phi_x(t)\ge 2^{-\theta}K_A(1,x)$，给出第二个常数；取上确界时直接用 $t=1$。

现在设 $(x_n)$ 在 $A_{\theta,q}$ 中 Cauchy。第二个包含常数保证它在和空间中也 Cauchy，故有和范数极限 $x$。对每个固定 $t>0$，引理 2.2 的比较和 $K_A(t,\cdot)$ 的三角不等式给出
$$
|K_A(t,x_n-x_m)-K_A(t,x_n-x)|
\le K_A(t,x_m-x)\le \max(1,t)\|x_m-x\|_\Sigma\longrightarrow0 .
$$
固定足够大的 $n$，对有限 $q$ 用 Fatou 引理，对 $q=\infty$ 逐个 $t$ 取极限再取上确界，均有
$$
\|x_n-x\|_{A_{\theta,q}}\le\liminf_{m\to\infty}\|x_n-x_m\|_{A_{\theta,q}}.
$$
右侧有限，所以由命题 2.4 的线性封闭性知 $x\in A_{\theta,q}$。Cauchy 性又使右侧随 $n\to\infty$ 趋零，得到所需的插值范数收敛。

## 4.2 每一倍区间只查一次

**命题 4.2（二进采样）。** 对 $x\in A_0+A_1$、$j\in\mathbb Z$，置 $a_j=2^{-j\theta}K_A(2^j,x)$。对 $1\le q<\infty$，允许两边取无穷，有
$$
2^{-\theta}(\log 2)^{1/q}\left(\sum_{j\in\mathbb Z}a_j^q\right)^{1/q}
\le \|x\|_{A_{\theta,q}}
\le 2^{1-\theta}(\log 2)^{1/q}\left(\sum_{j\in\mathbb Z}a_j^q\right)^{1/q}.
\tag{4.1}
$$
对 $q=\infty$，有 $\sup_j a_j\le\|x\|_{A_{\theta,\infty}}\le 2^{1-\theta}\sup_j a_j$。

**证明。** 若 $2^j\le t<2^{j+1}$，引理 2.2 给出
$$
(t/2^j)^{-\theta}a_j\le\phi_x(t)
\le(t/2^j)^{1-\theta}a_j.
$$
左侧至少为 $2^{-\theta}a_j$，右侧至多为 $2^{1-\theta}a_j$。每个这样的区间的 $dt/t$ 测度都为 $\log 2$，对有限 $q$ 直接积分并求和。取上确界时，右侧同样成立，左侧则可用采样点本身。

有了这个形式，可以比较同一 $\theta$ 下的不同 $q$。若 $1\le q_0<q_1<\infty$，则 $\sum_j|a_j|^{q_1}\le(\sup_j|a_j|)^{q_1-q_0}\sum_j|a_j|^{q_0}$ 且 $\sup_j|a_j|\le\|a\|_{\ell^{q_0}}$。因此 $\|a\|_{\ell^{q_1}}\le\|a\|_{\ell^{q_0}}$；$q_1=\infty$ 由后一个不等式直接得到。结合命题 4.2，$A_{\theta,q_0}$ 连续包含于 $A_{\theta,q_1}$。这不是将有限测度空间上的积分不等式套到无限的 $dt/t$ 测度上，而是费用曲线在每个二进区间上不能变化得太快。

对有限 $q$，如果 $x\in A_{\theta,q}$，则 $(a_j)\in\ell^q(\mathbb Z)$，所以 $a_j$ 在 $j\to\pm\infty$ 时都趋于零。由同一价格区间上的比较，
$$
\phi_x(t)\longrightarrow0\quad(t\downarrow0\text{ 和 }t\uparrow\infty).
\tag{4.2}
$$
若只知道上确界有限，两个尾端可以一直保持正的大小。

## 4.3 两个刻度之间抽出共同元素

**定理 4.3（交空间的逼近范围）。** 对每个相容空间对 $A$ 与 $0<\theta<1$，若 $1\le q<\infty$，则 $A_0\cap A_1$ 在 $A_{\theta,q}$ 中稠密。它在 $A_{\theta,\infty}$ 中的闭包恰好是满足式（4.2）的所有 $x\in A_{\theta,\infty}$。

**证明。** 固定 $x\in A_{\theta,q}$。$x=0$ 时可直接用零逼近，以下设 $x\ne0$。取 $0<a<b$，分别选
$$
x=u_a+v_a=u_b+v_b,\qquad u_a,u_b\in A_0,\quad v_a,v_b\in A_1,
$$
使各自在价格 $a,b$ 的费用不超过最低费用的两倍（$x\ne0$ 保证最低费用严格正，所以可用下确界选取）。令
$$
y=u_b-u_a=v_a-v_b\in A_0\cap A_1,\qquad x-y=u_a+v_b .
$$
$u_a$ 是在小刻度保留的第一端部分，$v_b$ 是在大刻度保留的第二端部分。只须使这两份余量在插值范数下都趋零。

当 $t<a$，由 $u_a=x-v_a$ 且引理 2.2 给出 $(t/a)K_A(a,x)\le K_A(t,x)$，故 $K_A(t,u_a)\le 3K_A(t,x)$。当 $t\ge a$，直接用 $K_A(t,u_a)\le\|u_a\|_{A_0}\le 2K_A(a,x)$。对另一份余量，当 $t>b$，用 $v_b=x-u_b$ 和 $K_A(b,x)\le K_A(t,x)$ 得 $K_A(t,v_b)\le3K_A(t,x)$；当 $t\le b$，用 $K_A(t,v_b)\le t\|v_b\|_{A_1}\le 2(t/b)K_A(b,x)$。因此
$$
\begin{aligned}
\phi_{u_a}(t)&\le
\begin{cases}
3\phi_x(t),&t<a,\\
2(a/t)^\theta\phi_x(a),&t\ge a,
\end{cases}\\
\phi_{v_b}(t)&\le
\begin{cases}
2(t/b)^{1-\theta}\phi_x(b),&t\le b,\\
3\phi_x(t),&t>b .
\end{cases}
\end{aligned}
\tag{4.3}
$$
若 $q<\infty$，第一份在 $(0,a)$、第二份在 $(b,\infty)$ 的 $L^q(dt/t)$ 范数随 $a\downarrow0,b\uparrow\infty$ 趋零，因为 $\phi_x$ 的 $q$ 次方可积。其余两段范数分别不超过 $2(q\theta)^{-1/q}\phi_x(a)$ 和 $2[q(1-\theta)]^{-1/q}\phi_x(b)$，也由式（4.2）趋零。故 $\|x-y\|_{A_{\theta,q}}\to0$。

若 $q=\infty$ 且 $\phi_x$ 满足式（4.2），对式（4.3）取上确界。外端两段的上确界由尾端趋零控制，其余两段分别被 $2\phi_x(a)$、$2\phi_x(b)$ 控制，同样得到逼近。最后，交空间中的每个 $y$ 满足
$$
\phi_y(t)\le\min(t^{-\theta}\|y\|_{A_0},t^{1-\theta}\|y\|_{A_1}),
$$
所以两端都趋零。而 $|\phi_x(t)-\phi_y(t)|\le\phi_{x-y}(t)$，插值上确界范数收敛保证这些归一化读数一致收敛。任一插值范数极限也满足两端趋零，这就证明了闭包的反向包含。

**例题 4.4（有界读数与可逼近是两件事）。** 设 $A_0=\ell^1$、$A_1=\ell^1(v)$，其中 $v_n=2^n$、$n\ge1$，并固定 $0<\theta<1$。对于数列 $x_n=2^{-n\theta}$，判断 $x$ 是否属于 $A_{\theta,\infty}$，以及是否可用交空间在该范数下逼近。

**解。** $x\in\ell^1$。对整数 $m\ge1$，命题 2.6 在 $t=2^{-m}$ 上把前 $m$ 项的最低价给第二端、其余项给第一端。于是
$$
\phi_x(2^{-m})
=\sum_{n=1}^m2^{-(m-n)(1-\theta)}
 +\sum_{n>m}2^{-(n-m)\theta}.
$$
两个几何和都有与 $m$ 无关的上界；第一项求和中 $n=m$ 贡献 $1$。对整数 $m\le0$，$2^{-m}\ge1$，第一端就能给出 $\phi_x(2^{-m})\le\|x\|_{\ell^1}$。由命题 4.2，全部价格上的归一化读数有界，故 $x\in A_{\theta,\infty}$。但 $t=2^{-m}\downarrow0$ 时读数始终不小于 $1$，不满足式（4.2），故不属于交空间的闭包。差别出现在越来越小的刻度上，不能只检查固定有限段的价格。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1**　设 $X$ 为任一 Banach 空间，两个端点底层都是 $X$，第一端范数为 $\|\cdot\|_X$，第二端范数为 $\alpha\|\cdot\|_X$，其中 $\alpha>0$。求 $K_A(t,x)$，以及所有 $0<\theta<1$、$1\le q\le\infty$ 的精确插值范数。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2**　设 $A=(\ell^1(u),\ell^1(v))$，其中 $u,v$ 是两列有限正权重。证明前 $N$ 坐标的截断 $P_N$ 在每个 $A_{\theta,q}$ 上都是压缩映射，即范数不超过 $1$。若 $q<\infty$，证明 $P_Nx\to x$ 于插值范数；若 $q=\infty$，证明该收敛恰对定理 4.3 所给的闭包中的 $x$ 成立。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3**　沿用例题 4.4 的两端，改取 $x_n=2^{-n\theta}n^{-\beta}$，其中 $\beta\ge0$。证明对有限 $q$，$x\in A_{\theta,q}$ 当且仅当 $\beta q>1$；所有 $\beta\ge0$ 都给出 $A_{\theta,\infty}$ 中的元素，其中恰有 $\beta>0$ 时能用交空间在上确界范数下逼近。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4**　设 $A=(A_0,A_1)$ 是任一相容空间对，并把端点交换得到 $B=(A_1,A_0)$。证明 $K_B(t,x)=tK_A(t^{-1},x)$，并证明对每个 $0<\theta<1$、$1\le q\le\infty$，$B_{1-\theta,q}$ 与 $A_{\theta,q}$ 等距相同。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5**　证明对 $A_0\cap A_1$ 中的每个 $x$，有
$$
\|x\|_{A_{\theta,q}}
\le D_{\theta,q}\|x\|_{A_0}^{1-\theta}\|x\|_{A_1}^{\theta}
$$
（$D_{\theta,q}$ 见命题 4.1）。说明在相容空间对的一般类别中，此倍数不能减小。

</div>
