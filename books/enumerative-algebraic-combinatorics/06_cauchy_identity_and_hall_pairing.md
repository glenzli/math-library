# 第六章　Cauchy 恒等式与 Hall 内积

数一个非负整数矩阵时，可以同时给每一行的总数和每一列的总数记账：位置 $(i,j)$ 填入 $a$，便贡献 $(x_i y_j)^a$。独立选各位置的数字，生成函数很容易写成一个乘积。比较意外的是，同一个乘积还可以按杨图形状拆成两份 Schur 多项式的乘积，而两边使用的恰是同一个形状。这个展开不只给出另一种计数法，也说明为什么完全对称式和单项对称式能互相读取系数。

## 6.1 一个可以直接清分母的行列式

记 $\mathbf x=(x_1,\ldots,x_n)$、$\mathbf y=(y_1,\ldots,y_m)$ 为两列相互独立的变量，$t$ 记录总次数。我们要计算形式级数
$$
K(\mathbf x,\mathbf y;t)=\prod_{i=1}^n\prod_{j=1}^m(1-tx_i y_j)^{-1}.
$$
先在 $m=n$ 时求一个有理行列式，记 $\Delta(\mathbf x)=\prod_{i<j}(x_i-x_j)$，$\Delta(\mathbf y)$ 同样定义。

**引理 6.1（Cauchy 行列式）。** 对等长的两列变量，
$$
\det\left(\frac1{1-x_i y_j}\right)_{1\le i,j\le n}
=\frac{\Delta(\mathbf x)\Delta(\mathbf y)}{\prod_{i,j}(1-x_i y_j)}.
\tag{6.1}
$$

**证明。** 将左侧乘以全分母，得多项式 $P_n$。交换两个 $x_i$ 会交换行，交换两个 $y_j$ 会交换列，全分母在这两种操作下均不变。因此 $P_n$ 分别对两组变量交错，令任意两个同组变量相等时为零。对应的一次差整除它；所有这些差是两两不相伴的素多项式，故 $\Delta(\mathbf x)\Delta(\mathbf y)$ 整除 $P_n$。展开行列式的任一项并清分母，每个 $x_i$ 恰去掉本行分母里的一个因子，因而在 $x_i$ 中次数至多 $n-1$；对每个 $y_j$ 同理。各 Vandermonde 乘积已在每个变量中达到这个次数，故若 $P_n$ 非零，剩下的商只能是常数。

确定这个常数时，令 $x_n=y_n=0$。此时最后一行与列都是 $1$，从前 $n-1$ 行各减最后一行，再按最后一列展开，留下的矩阵项为
$$
\frac1{1-x_i y_j}-1=\frac{x_i y_j}{1-x_i y_j}
\qquad(1\le i,j<n).
$$
从各行、列提出 $x_i,y_j$ 后，剩下 $n-1$ 阶的同一行列式。此特化后的全分母也正是 $n-1$ 阶的全分母；两个 Vandermonde 特化后同样各多出 $\prod_{i<n}x_i$、$\prod_{j<n}y_j$。由 $P_1=1$ 归纳，$P_n$ 非零且常数为 $1$，即得式 (6.1)。

## 6.2 两个形状为什么必须相同

**定理 6.2（Cauchy 恒等式）。** 对任意两列有限变量，
$$
K(\mathbf x,\mathbf y;t)=\sum_\lambda t^{|\lambda|}s_\lambda(\mathbf x)s_\lambda(\mathbf y),
\tag{6.2}
$$
其中 $\lambda$ 遍取划分（包括空划分）；变量数少于 $\ell(\lambda)$ 时，相应的 Schur 多项式为零。

**证明。** 先令两列各长为 $n$，把式 (6.1) 的 $x_i$ 换成 $t x_i$。左边的每一项为 $\sum_{k\ge0}t^k x_i^k y_j^k$。先截为有限和，从每列选出一项并用行列式的多线性展开。若两个选中的指数相同，对应的两列向量 $(x_i^k)_i$ 相同，该项为零。对一组不同的指数 $k_1<\cdots<k_n$，所有列位置的安排相加，得到
$$
t^{k_1+\cdots+k_n}
\det(x_i^{k_j})_{i,j=1}^n
\det(y_i^{k_j})_{i,j=1}^n .
$$
这里第一个行列式固定指数的升序，其他安排的符号留给第二个行列式。任意指定次数只涉及有限多个指数，因此可逐次去掉截断。

把指数列反转成递减顺序，两个行列式的反转符号相消。令 $k_{n+1-j}=\lambda_j+n-j$，就把严格递减的非负指数列与长度至多 $n$ 的划分一一对应，并且 $\sum_j k_j=|\lambda|+\binom n2$。第五章定理 5.2 把两个行列式分别写成 $\Delta(\mathbf x)s_\lambda(\mathbf x)$ 和 $\Delta(\mathbf y)s_\lambda(\mathbf y)$。式 (6.1) 中的分子此时恰为 $t^{\binom n2}\Delta(\mathbf x)\Delta(\mathbf y)$，在整环的形式级数中把这个公共非零因子消去，得到式 (6.2)。两列长度不相同时，先在较短一列补上变量使两列等长，再把补入的变量都设为零。按杨表定义，这恰好只保留不使用那些新标号的表，故得到原长度的 Schur 多项式。

例如令 $\mathbf y=(z)$。只有单行形状能在一个变量上取非零值，且 $s_{(d)}(z)=z^d$。于是式 (6.2) 在这一特例中读成 $\sum_{d\ge0}t^d z^d h_d(\mathbf x)$，回到第四章的单行生成函数。

## 6.3 系数由哪一组函数读出来

在第一章固定次数的稳定空间 $\Lambda_d$ 中，使用第五章的 Schur 基，定义 **Hall 内积**为满足 $\langle s_\lambda,s_\mu\rangle=\delta_{\lambda,\mu}$ 的有理双线性型；不同次数正交。这里是双线性，不对任一坐标取共轭。因置零操作相容，式 (6.2) 的 $t^d$ 系数给出 $\Lambda_d$ 的两份副本之间的核 $K_d=\sum_{\lambda\vdash d}s_\lambda(\mathbf x)s_\lambda(\mathbf y)$。也可先取两列各至少 $d$ 个变量再读取稳定系数。内积只作用于第一列时，对任何 $f\in\Lambda_d$ 有
$$
\langle f(\mathbf x),K_d(\mathbf x,\mathbf y)\rangle_{\mathbf x}=f(\mathbf y),
\tag{6.3}
$$
因为展开 $f$ 的 Schur 坐标后正好逐项读回去。

记 $h_\mu=\prod_i h_{\mu_i}$，$m_\mu$ 为第一章的单项对称式。把 $K$ 的乘积先按每个 $y_j$ 分组，第 $j$ 组为 $\sum_{d\ge0}h_d(\mathbf x)t^d y_j^d$。当各 $y_j$ 的指数重排为同一划分 $\mu$ 时，其系数都是 $h_\mu(\mathbf x)$，每个不同的指数排列恰出现一次。因此
$$
K=\sum_\mu t^{|\mu|}h_\mu(\mathbf x)m_\mu(\mathbf y).
$$
在式 (6.3) 中取 $f=m_\nu$，比较单项对称式的系数，得到
$$
\langle m_\nu,h_\mu\rangle=\delta_{\nu,\mu}.
$$
因此 $\{h_\mu\}$ 与 $\{m_\mu\}$ 是互为对偶的基：上述等式保证各次数的 $h_\mu$ 线性无关，而它们与单项基项数相同。

## 6.4 幂和为什么要带一个组合系数

令 $p_j(\mathbf x)=\sum_i x_i^j$，对划分 $\lambda$ 写 $p_\lambda=\prod_i p_{\lambda_i}$。用 $c_j(\lambda)$ 表示部件 $j$ 在 $\lambda$ 中出现的次数。令
$$
z_\lambda=\prod_{j\ge1} j^{c_j(\lambda)}c_j(\lambda)! .
$$
因为 $K$ 的常数项是 $1$，可在有理系数形式级数中取对数。逐因子展开得
$$
\log K=\sum_{j\ge1}\frac{t^j}{j}p_j(\mathbf x)p_j(\mathbf y).
$$
把各次的指数级数相乘，选中第 $j$ 类项 $c_j(\lambda)$ 次贡献分母 $j^{c_j(\lambda)}c_j(\lambda)!$，故
$$
K=\sum_\lambda \frac{t^{|\lambda|}}{z_\lambda}p_\lambda(\mathbf x)p_\lambda(\mathbf y).
\tag{6.4}
$$
固定次数，把该展开代入式 (6.3)。任意 $f$ 都由 $\{p_\lambda\}$ 线性张成，且个数等于 $\dim\Lambda_d$，所以它们在 $\mathbb Q$ 上是一组基。再对 $f=p_\mu$ 比较幂和坐标，得到 $\langle p_\mu,p_\lambda\rangle=z_\lambda\delta_{\lambda,\mu}$。这里有理系数是实质条件：练习 6.5 检查为什么不能直接把幂和当成整系数基。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1。** 两列各有两个变量时，直接清分母核对式 (6.1)。再将右边的核乘积展开到 $t^2$，逐项比较式 (6.2) 在 $t^2$ 处的两个形状。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2。** 求非负整数 $2\times2$ 矩阵中，行和为 $(2,1)$、列和为 $(1,2)$ 的矩阵数。先直接列举，再把它解释为式 (6.2) 的一个系数，并由半标准杨表求同一系数。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3。** 在次数 $3$ 的稳定空间中，先用 Pieri 规则展开 $h_2h_1$ 与 $h_1^3$，再用 $h$ 基与 $m$ 基对偶，求 $m_{(2,1)}$ 的 Schur 坐标及 $\langle m_{(2,1)},m_{(2,1)}\rangle$。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4。** 在式 (6.4) 中将 $\mathbf y$ 取成唯一变量 $z$，写出 $h_3$ 的幂和展开。再用 $z_\lambda$ 的正交公式求 $\langle h_3,p_2p_1\rangle$ 与 $\langle h_3,h_3\rangle$。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5。** 在至少两个变量中，证明 $p_2,p_1^2$ 虽构成二次有理对称式的基，却不构成二次整系数对称式的 $\mathbb Z$-基。具体找出一个没有整系数表示的二次对称式。

</div>
