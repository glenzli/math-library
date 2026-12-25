# 第一百五十五章　Pieri 规则：给 Schur 多项式乘上一行或一列，为什么每种形状只出现一次

两个 Schur 多项式的乘积通常会产生许多形状，而且同一形状可能出现多次。但若其中一个形状只有一行或一列，乘法有一条几何规则：在原形状旁添出一条带，每一列至多添一格，或反过来每一行至多添一格。这个规则可以直接在上一章的交替行列式上看出来。横带与竖带的条件不同，因此乘上对偶的两个简单多项式时，出现的形状也不同。

## 155.1 横带、纵带与交错的行长

在同一组 $m$ 个变量上，记 $h_r$ 为[完全齐次对称多项式](152_semistandard_tableaux_schur_and_jacobi_trudi.md)，记 $e_r$ 为初等对称多项式，即从 $m$ 个变量中选 $r$ 个不同变量相乘再求和。约定 $h_0=e_0=1$、$e_r=0$ 对 $r>m$；它们分别是一行或一列的 Schur 多项式。

给 $\lambda\subseteq\mu$，若 $\mu\setminus\lambda$ 在每列至多一格，称为**横带**；若在每行至多一格，称为**纵带**。对横带，逐行写便得到交错条件
$$
 \mu_1\ge\lambda_1\ge\mu_2\ge\lambda_2
 \ge\cdots\ge\mu_m\ge\lambda_m .
 \tag{155.1}
$$
确实，若有 $\mu_{i+1}>\lambda_i$，那么第 $\lambda_i+1$ 列在第 $i$ 和 $i+1$ 行都出现新增格；反过来，如果第 $i$ 行与下面某行在同列 $j$ 都新增一格，就有 $\lambda_i<j\le\mu_{i+1}$。纵带的行长条件更直接：每个 $\mu_i-\lambda_i$ 都是零或一。

## 155.2 横带：让每一行的指数在一个独立区间中变化

**定理（横带 Pieri 规则）。** 若 $\lambda$ 的行数不超过 $m$，则对 $r\ge0$，
$$
 h_r s_\lambda=\sum_{\substack{\mu\supseteq\lambda\\
                        \mu/\lambda\text{ 是大小为 }r\text{ 的横带}}}s_\mu .
 \tag{155.2}
$$
允许将超过 $m$ 行的项略去，因为它们在这些变量上是零。

**证明。** 将各形状补零到 $m$ 项。记 $\theta_i=\lambda_i+m-i$，$\nu_i=\mu_i+m-i$，并写 $A_{ij}=x_j^{\theta_i}$。式 (155.1) 等价于下列的独立选择：
$$
 \nu_1\ge\theta_1,\qquad \theta_i\le\nu_i\le\theta_{i-1}-1
       \quad(2\le i\le m).
$$
这些区间也保证 $\nu_i$ 严格递减，并自动恢复合法的 $\mu$。每个选择给出一个 Schur 分子行列式 $\det(x_j^{\nu_i})$，对它附加因子 $t^{\sum_i(\nu_i-\theta_i)}=t^{|\mu|-|\lambda|}$ 后求和。由行列式对各行的线性性，可以逐行先行求和。新矩阵的首行是 $x_j^{\theta_1}/(1-tx_j)$，第 $i\ge2$ 行的第 $j$ 项为
$$
 \sum_{p=0}^{\theta_{i-1}-\theta_i-1}t^p x_j^{\theta_i+p}
 =\frac{x_j^{\theta_i}-t^{\theta_{i-1}-\theta_i}x_j^{\theta_{i-1}}}{1-t x_j}.
$$
每列提出 $(1-tx_j)^{-1}$ 后，剩下的是 $A$ 的首行和「原第 $i$ 行减去某倍原第 $i-1$ 行」；这相当于左乘一个对角全为一的下三角矩阵，所以行列式仍为 $\det A$。

用[Schur 双交替行列式公式](153_schur_bialternants_and_hook_content.md)，除以共同的 Vandermonde 行列式，带权和等于 $s_\lambda\prod_j(1-t x_j)^{-1}$。各步可以在有理函数域的形式 $t$ 级数中做，每个次数只涉及有限多个形状。最后用式 (152.1) 提取 $t^r$ 系数即得结论。证毕。

## 155.3 纵带：尝试加一，碰到相同行就归零

**定理（纵带 Pieri 规则）。** 同样在 $m$ 个变量中，
$$
 e_r s_\lambda=\sum_{\substack{\mu\supseteq\lambda\\
                        \mu/\lambda\text{ 是大小为 }r\text{ 的纵带}}}s_\mu .
 \tag{155.3}
$$

**证明。** 在分子矩阵 $A$ 的第 $i$ 行同时保留原指数和指数加一的备选，第二项附因子 $t$。所得矩阵元素是 $x_j^{\theta_i}+t x_j^{\theta_i+1}=x_j^{\theta_i}(1+t x_j)$，所以按列提出因子后，行列式为 $\det A\prod_j(1+t x_j)$。

另一方面，按行线性展开得到每行各选择 $\varepsilon_i\in\{0,1\}$ 的诸项，附因子 $t^{\sum_i\varepsilon_i}$，指数变成 $\theta_i+\varepsilon_i$。因为原指数严格递减、每行只可能加一，新指数仍不增。如果某两个相邻新指数相等，行列式有相同两行而为零。其余情形指数严格递减，正好是某个分拆的 $\mu_i+m-i$，且 $\mu_i-\lambda_i=\varepsilon_i$，即所需纵带；每个这样的 $\mu$ 只出现一次。除以 Vandermonde 后，提取 $t^r$，并用 $\prod_j(1+t x_j)=\sum_r e_r t^r$，即得所述公式。证毕。

例如在至少四个变量上，从 $\lambda=(2,1)$ 添两格，横带得到 $(4,1),(3,2),(3,1,1),(2,2,1)$；纵带得到 $(3,2),(3,1,1),(2,2,1),(2,1,1,1)$。差别在于，横带可以把两个新格都放进首行，而纵带可以用它们一口气长出两行。

## 习题

<div data-mb-exercise="ch155-ex01">

在至少三个变量中，分别展开 $s_{(2)}h_2$ 与 $s_{(2)}e_2$，并指出二者共有的形状。

</div>

<div data-mb-exercise="ch155-ex02">

证明反复乘以 $h_1$ 得到
$$
 h_1^n=\sum_{\lambda\vdash n}f^\lambda s_\lambda
$$
（超过变量数的行数所对应的项按零处理）。说明这里的链怎样恢复成标准表。

</div>

<div data-mb-exercise="ch155-ex03">

设 $a\ge b\ge1$。只用横带规则证明 $s_{(a,b)}=h_a h_b-h_{a+1}h_{b-1}$，不要先引用 Jacobi–Trudi 的二阶特例。

</div>

<div data-mb-exercise="ch155-ex04">

将三个变量都赋值为一，用钩含量公式或式 (153.3) 的第一组乘积核对正文的 $s_{(2,1)}h_2$ 展开。

</div>

<div data-mb-exercise="ch155-ex05">

计算 $e_2^2$ 的 Schur 展开。用四个变量全赋一核对两边的值。

</div>
