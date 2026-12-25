# 第三百二十八章　Murnaghan–Nakayama 边带规则：为何 Schur 函数乘一个幂和只需要移动一行交替行列式？

Pieri 规则解释 Schur 函数乘一行或一列时如何添加水平条带或竖直条带。若乘的不是 Schur 函数而是单个幂和函数 $p_k$，则出现的是一种带符号计数：只允许添加不含 $2\times2$ 方块且边连通的斜形边带，符号由边带跨过的行数决定。这一 Murnaghan–Nakayama 规则可以完全通过 Schur 的交替行列式证明，而且相应的幂和展开系数具有由边带链给出的精确计算方法。

## 328.1 边带与其高度

设 $\lambda\subseteq\mu$ 为两个划分的 Young 形状。若非空斜形 $\mu/\lambda$ 满足：

- 所有格以共边邻接方式连通（仅共享一个角不算邻接）；
- 不含四格组成的 $2\times2$ 小方块，

则称它为边带（border strip，也称 ribbon）。定义其高度
$$
 \operatorname{ht}(\mu/\lambda)=
 \text{它占据的非空行数}-1.
$$
因此单行边带高度为零，单列长 $k$ 的边带高度为 $k-1$。给定 $k\ge1$，需要考察的是所有 $\mu\supseteq\lambda$ 且 $|\mu|-|\lambda|=k$ 的边带。

**目标公式（Murnaghan–Nakayama）。**
$$
 p_k s_\lambda
 =\sum_{\substack{\mu\supseteq\lambda, |\mu|-|\lambda|=k\\
                    \mu/\lambda\text{ 为边带}}}
   (-1)^{\operatorname{ht}(\mu/\lambda)}s_\mu.
 \tag{328.1}
$$
其中 $p_k=\sum_i x_i^k$ 是[第 327 章](327_hall_inner_product_and_skew_schur_functions.md)的幂和函数。对于固定 $\lambda,k$，选择变量数 $m\ge|\lambda|+k$ 足以容纳所有可能的新形状；以下证明在这样的有限变量中完成，从而得到稳定对称函数恒等式。

## 328.2 乘幂和等于逐行提高指数

将 $\lambda$ 补零至 $m$ 行，记
$$
 a_i=\lambda_i+m-i,\qquad a_1>a_2>\cdots>a_m\ge0.
$$
定义交替行列式
$$
 D_a(X)=\det\big(x_j^{a_i}\big)_{1\le i,j\le m}.
$$
由[双交替行列式公式](153_schur_bialternants_and_hook_content.md)，
$$
 s_\lambda(X)=\frac{D_a(X)}{\Delta(X)},
 \qquad \Delta(X)=\det\big(x_j^{m-i}\big)_{1\le i,j\le m}.
$$

**引理。** 对任意指数列表 $a$ 与 $k\ge1$，有
$$
 p_k D_a=\sum_{i=1}^m D_{a+k\varepsilon_i},
 \tag{328.2}
$$
其中 $\varepsilon_i$ 为第 $i$ 个坐标单位向量，即第 $i$ 个行列式只将第 $i$ 行指数提高 $k$。

**证明。** 展开行列式，
$$
 D_a=\sum_{\pi\in S_m}\operatorname{sgn}(\pi)
     \prod_{i=1}^m x_{\pi(i)}^{a_i}.
$$
固定一个排列项，乘以 $\sum_jx_j^k$ 时，每个 $j$ 恰对应唯一的行指标 $i=\pi^{-1}(j)$，即把该行指数提高 $k$。对排列项和行指标交换求和次序，正得到式 (328.2)。证毕。

若提高后的指数与另一行指数相等，则相应行列式有相同的两行，等于零。否则可通过交换行将指数重新排成严格递减次序。因为只有 $a_i$ 增大，这一行只可能上移到某个位置 $j\le i$，经过 $i-j$ 次相邻交换，产生符号 $(-1)^{i-j}$，其他指数只向下移动一行。

## 328.3 行指数的移动恰对应添加边带

**引理。** 对固定的划分 $\lambda$ 与 $k\ge1$，将某一个 $a_i$ 提高 $k$ 后，若未造成重复指数，再排成严格递减指数列表 $a'$。新划分 $\mu_q=a'_q-m+q$ 满足 $\mu\supseteq\lambda$，且 $\mu/\lambda$ 为长度 $k$ 的边带。该提高的行从位置 $i$ 上移到位置 $j$，边带高度恰等于 $i-j$。反过来，任一长度 $k$ 的允许边带恰来自一次这样的行指数移动。

**证明。** 若有 $a_i+k$ 上移至位置 $j$，则排序后的指数为
$$
 a'_q=\begin{cases}
 a_i+k,&q=j,\\
 a_{q-1},&j<q\le i,\\
 a_q,&q<j\text{ 或 }q>i.
 \end{cases}
$$
因为排序后指数严格递减且皆非负，按 $\mu_q=a'_q-m+q$ 定义的行长非增且非负（最后一项非负，前面不更小），即确为一个划分。其各行长度为
$$
 \mu_j=\lambda_i+k-i+j,\quad
 \mu_q=\lambda_{q-1}+1\quad(j<q\le i),\quad
 \mu_q=\lambda_q\quad(q<j\text{ 或 }q>i).
 \tag{328.3}
$$
在第 $j$ 行，有 $a'_j>a_j$（无论是原行位置还是向上移来），因此 $\mu_j>\lambda_j$。其后直到第 $i$ 行，每行新长度为上一原行长度加一，严格大于原行长度；其他行不变。故 $\lambda\subseteq\mu$，新增格恰占据第 $j,j+1,\ldots,i$ 行，且总格数增加 $k$，因为所有行指数总和恰增加 $k$。

在第 $q$ 行（$j<q\le i$），新增格从列 $\lambda_q+1$ 开始，到列 $\lambda_{q-1}+1$ 结束；而其上方第 $q-1$ 行的新增格从列 $\lambda_{q-1}+1$ 开始。由于 $\mu$ 行长非增，两行的新增格恰共享列 $\lambda_{q-1}+1$，从而它们在该列共边相连而没有两个共同列。每行内新增格本身连续，所以整个斜形连通；任意相邻两行新增格只重叠一列，故不存在 $2\times2$ 方块。它是边带，且高度为占据行数减一，即 $i-j$。

反过来，若给定允许边带 $\mu/\lambda$，连通性保证非空新增行是连续的 $j,\ldots,i$。每个非空行的新增格在列方向形成连续区间 $[\lambda_q+1,\mu_q]$。相邻两个非空行必须发生共边连接，否则连通性断开；又不能重叠至少两列，否则出现 $2\times2$ 方块。因此相邻新增行恰重叠一列。由于 $\lambda,\mu$ 均按行长非增，其重叠区间为 $[\lambda_{q-1}+1,\mu_q]$，于是必须有 $\mu_q=\lambda_{q-1}+1$ 对 $j<q\le i$。总格数增加 $k$，从而
$$
 k=\mu_j-\lambda_j+
       \sum_{q=j+1}^i(\lambda_{q-1}+1-\lambda_q)
   =\mu_j-\lambda_i+(i-j).
$$
这给出式 (328.3) 的第一式，其他行也全部符合该式。所以新指数列表恰为将旧第 $i$ 行指数增加 $k$ 并移至第 $j$ 行所得；因新划分指数严格递减，不存在重复指数。$i,j$ 分别是新增边带最下、最上的行号，故此移动唯一。证毕。

结合式 (328.2) 与本引理，忽略重复指数导致的零行列式后，每个非零项恰对应一个允许边带，并带符号 $(-1)^{i-j}$，正好是 $(-1)^{\operatorname{ht}(\mu/\lambda)}$。将式 (328.2) 两侧除以共同的 $\Delta(X)$，即完成式 (328.1) 的证明。

## 328.4 从空图形开始的带符号边带链

当 $\lambda=\varnothing$ 时，加上一个边带得到普通 Young 图形。一个普通 Young 图形本身不含 $2\times2$ 方块，当且仅当第二行长度至多一，即它是钩形 $(k-j,1^j)$，其中 $0\le j\le k-1$；这些图形都连通、高度为 $j$。所以式 (328.1) 特化为
$$
 p_k=\sum_{j=0}^{k-1}(-1)^js_{(k-j,1^j)}.
 \tag{328.4}
$$
例如
$$
 p_1=s_{(1)},\quad p_2=s_{(2)}-s_{(1,1)},\quad
 p_3=s_{(3)}-s_{(2,1)}+s_{(1,1,1)}.
$$

对划分 $\nu=(\nu_1,\ldots,\nu_\ell)$，从空图形开始依次使用式 (328.1) 乘上 $p_{\nu_1},\ldots,p_{\nu_\ell}$，得到
$$
 p_\nu=\sum_{\lambda:|\lambda|=|\nu|}\kappa_{\lambda,\nu}s_\lambda,
 \tag{328.5}
$$
其中
$$
 \kappa_{\lambda,\nu}
 =\sum_{\substack{\varnothing=\lambda^{(0)}\subsetneq\cdots
                             \subsetneq\lambda^{(\ell)}=\lambda\\
   \lambda^{(i)}/\lambda^{(i-1)}\text{ 为长度 }\nu_i\text{ 的边带}}}
   \prod_{i=1}^{\ell}(-1)^{\operatorname{ht}(\lambda^{(i)}/\lambda^{(i-1)})}.
 \tag{328.6}
$$
也可以把这些图形链看成把终点形状逐一删去边带，反向读取给定长度序列。此处特意用 $\kappa_{\lambda,\nu}$ 表示系数，区别于第 156 章的 Kostka 数，而不预先称作群的特征标，以区分本章纯对称函数证明和对称群的表示理论识别。

由 Schur 正交归一性，
$$
 \kappa_{\lambda,\nu}=\langle s_\lambda,p_\nu\rangle.
$$
结合幂和基的 Hall 内积，对固定次数得到正交恒等式
$$
 \sum_{\lambda:|\lambda|=n}\kappa_{\lambda,\nu}\kappa_{\lambda,\mu}
 =\delta_{\nu\mu}z_\nu
 \qquad(|\nu|=|\mu|=n).
 \tag{328.7}
$$
这是将 $p_\nu,p_\mu$ 按 Schur 基展开后逐项配对的直接结果。又因为对易性保证乘幂和的次序不影响多项式，式 (328.6) 的总带符号计数不依赖部件处理次序，尽管具体边带链可能改变。

在对称群表示论中，Frobenius 特征映射将不可约表示的特征标系数识别为这些 $\kappa_{\lambda,\nu}$，因此式 (328.6) 也常被表述为 Murnaghan–Nakayama 特征标规则。这里已完全证明其对称函数与边带计数版本；从对称群不可约表示到该映射的识别是另一个表示论步骤，并非从边带规则本身无条件推出的事实。

## 习题

<div data-mb-exercise="ch328-ex01">

从空划分出发，列出长度三的全部普通 Young 边带及其高度，并求 $p_3$ 的 Schur 展开。

</div>

<div data-mb-exercise="ch328-ex02">

对 $\lambda=(2)$，逐一检验向其中添加两格所得各个包含它的形状，计算 $p_2s_{(2)}$ 的 Schur 展开。

</div>

<div data-mb-exercise="ch328-ex03">

由边带规则计算 $p_{(2,1)}=p_2p_1$ 及 $p_{(1,1,1)}=p_1^3$ 的 Schur 展开。与 $p_3$ 展开比较，核对三者在 Hall 内积下彼此正交。

</div>

<div data-mb-exercise="ch328-ex04">

计算 $p_{(2,2)}=p_2^2$ 的 Schur 展开，并由其 Schur 系数的平方和核对 Hall 内积范数平方 $z_{(2,2)}$。

</div>

<div data-mb-exercise="ch328-ex05">

证明边带规则在 $k=1$ 时只给系数为正一的单格添加。由此证明 $\kappa_{\lambda,(1^n)}$ 等于形状为 $\lambda$ 的标准 Young 表数量，其中 $|\lambda|=n$，再对 $\lambda=(2,2)$ 求该系数。

</div>
