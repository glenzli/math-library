# 第三百二十七章　Hall 内积、幂和基与斜 Schur 函数：乘积中的系数为何等于一块斜形表的展开系数？

Schur 多项式的半标准表表示让它有明显的组合意义，Jacobi–Trudi 和 Cauchy 恒等式又揭示其行列式及双字母结构。要处理不同 Schur 函数的乘积，还需要一种精确提取系数的内积。Hall 内积在幂和基上定义，却使整个 Schur 基成为正交归一基；将字母表分成两个部分，则自然产生斜形表。我们将证明斜 Schur 函数的行列式公式及其与乘积系数之间的精确对偶关系。

## 327.1 稳定对称函数与幂和基

为避免变量个数的边界效应，本章在有理系数的稳定对称函数环中工作：对每个齐次次数 $n$，取至少 $n$ 个变量的对称齐次多项式，并按增加变量再将新变量置零的兼容关系识别。每个固定次数都只有有限维，乘积和内积的恒等式可在足够多变量下逐项核对。

对由正整数部件组成的划分 $\lambda=(\lambda_1\ge\cdots\ge\lambda_\ell>0)$，定义
$$
 p_k(X)=\sum_i x_i^k,\qquad
 p_\lambda(X)=\prod_{j=1}^\ell p_{\lambda_j}(X).
$$
令 $m_j(\lambda)$ 为部件 $j$ 的重数，并记
$$
 z_\lambda=\prod_{j\ge1}j^{m_j(\lambda)}m_j(\lambda)!.
 \tag{327.1}
$$
对空划分约定 $p_\varnothing=1,z_\varnothing=1$。

幂和函数 $\{p_\lambda:|\lambda|=n\}$ 是每个齐次次数的有理基。事实上，令 $m_\lambda(X)$ 为单项对称函数，即所有指数多重集为 $\lambda$ 的单项式各取一次的和。在展开 $p_\lambda$ 时，若各因子选用了互不相同的变量，则得到的单项式形状恰为 $\lambda$，而任一这样的单项式出现 $\prod_j m_j(\lambda)!$ 次（相同大小部件的因子可以交换）。若若干因子使用同一变量，它们的指数合并，从而形状的部件数严格少于 $\ell$。因此在按部件数排列的单项对称基中，幂和函数的系数矩阵为三角矩阵，且对角元非零。单项对称函数显然为基，故幂和亦为基；这里选择有理系数是为了使这些对角元可逆。

## 327.2 Cauchy 核的两种展开

定义 Hall 内积为按齐次次数正交且
$$
 \langle p_\lambda,p_\mu\rangle
 =\delta_{\lambda\mu}z_\lambda
 \tag{327.2}
$$
的对称双线性型。因 $z_\lambda>0$，扩张到实系数后它是正定内积。

令 $X,Y$ 是两组独立字母表，定义 Cauchy 核
$$
 K(X,Y)=\prod_{i,j}(1-x_i y_j)^{-1}.
$$
所有无穷级数均按双字母表的齐次次数理解。由形式幂级数 $-\log(1-u)=\sum_{k\ge1}u^k/k$，有
$$
 \begin{aligned}
 K(X,Y)
 &=\exp\left(\sum_{k\ge1}\frac{p_k(X)p_k(Y)}{k}\right)\\
 &=\sum_\lambda\frac{p_\lambda(X)p_\lambda(Y)}{z_\lambda}.
 \end{aligned}
 \tag{327.3}
$$
最后一步逐个展开指数因子：对于每种部件大小 $k$，出现 $m_k$ 次给分母 $k^{m_k}m_k!$，相乘就是式 (327.1) 的 $z_\lambda$。

另一方面，[第 154 章的 Schur Cauchy 恒等式](154_schur_cauchy_identity_and_matrix_margins.md)给
$$
 K(X,Y)=\sum_\lambda s_\lambda(X)s_\lambda(Y).
 \tag{327.4}
$$
由式 (327.2) 和 (327.3)，对任意齐次对称函数 $f$，在 $X$ 变量上以 Hall 内积配对核函数，得到
$$
 \langle f(X),K(X,Y)\rangle_X=f(Y).
 \tag{327.5}
$$
这是因为在幂和基中每个对角内积恰消去核展开中的分母 $z_\lambda$。

**定理。** Schur 基在 Hall 内积下正交归一，即 $\langle s_\lambda,s_\mu\rangle=\delta_{\lambda\mu}$。

**证明。** 取 $f=s_\mu$，在式 (327.5) 中用式 (327.4) 展开核函数，得到
$$
 s_\mu(Y)=\sum_\lambda\langle s_\mu,s_\lambda\rangle s_\lambda(Y).
$$
[第 156 章](156_kostka_numbers_dominance_and_schur_bases.md)已经证明 Schur 函数在每次齐次空间中组成基，因此逐系数比较便得正交归一性。证毕。

特别地，任意两个 Schur 函数乘积中 $s_\lambda$ 的系数恰为 $\langle s_\mu s_\nu,s_\lambda\rangle$。以下将用斜形表来表达这个内积。

## 327.3 斜 Young 形状与 Jacobi–Trudi 行列式

设划分 $\mu$ 包含于划分 $\lambda$（逐行 $\mu_i\le\lambda_i$，不足行数补零）。斜形 $\lambda/\mu$ 是从 $\lambda$ 的 Young 图中删去左上角的子图 $\mu$ 后剩下的格。对这些格用有序的有限字母表 $X$ 填入数字，仍要求行弱递增、列严格递增。定义
$$
 s_{\lambda/\mu}(X)=\sum_{T\text{ 为斜形半标准表}}x^T.
$$
若 $\mu$ 为空，则恢复普通 Schur 函数；若 $\lambda=\mu$，则只有空表，函数为一。任取 $r\ge\ell(\lambda)$，用零补足两划分至 $r$ 行。

**定理（斜 Jacobi–Trudi）。**
$$
 s_{\lambda/\mu}(X)=\det
 \big(h_{\lambda_i-\mu_j-i+j}(X)\big)_{1\le i,j\le r}.
 \tag{327.6}
$$

**证明。** 沿用[第 152 章的格路模型](152_semistandard_tableaux_schur_and_jacobi_trudi.md)。若字母表有 $m\ge1$ 个变量，令向右步在高度 $a$ 的权重为 $x_a$，向上步权重一。起点 $P_j=(\mu_j-j,1)$，终点 $Q_i=(\lambda_i-i,m)$。从 $P_j$ 到 $Q_i$ 的向右步数为 $\lambda_i-\mu_j-i+j$，每个弱递增的向右步高度列对应唯一格路，所以路径总权重恰为相应的 $h$ 函数；步数为负时不存在路径，约定 $h_d=0$。由[LGV 不相交路径定理](151_nonintersecting_paths_lgv_determinants.md)，行列式等于顶点不交路径族的带符号权重和，非恒等起终点配对不能不交：起点横坐标和终点横坐标均按行号严格递减，而顶点不交的向右、向上路径在每一高度保持同一左右顺序，故必须同序配对。

现在将第 $i$ 条同序路径的向右步高度作为斜形第 $i$ 行各格的数字，依次对应列 $\mu_i+1,\ldots,\lambda_i$。路径向上保证行弱递增。对相邻两行 $i,i+1$，它们具有共同横坐标的地方恰为
$$
 x=j-i-1,\qquad \mu_i<j\le\lambda_{i+1}.
$$
这些 $j$ 正是两行都有格的列。该横坐标处，上方表行路径的纵区间上端为它在列 $j$ 的数字，下方表行路径的纵区间下端为它在列 $j$ 的数字。因此上格数字严格小于下格数字，正好使这两个纵区间按上下顺序不交。

反之，若两条路径顶点不交，在第一个共同横坐标上，上行路径刚从高度一进入，故其纵区间必须严格在下行路径区间下方。这给出第一个共有列的严格不等式。在后续共同横坐标上，上方路径区间下端是其前一列数字，而下方路径区间下端是不小于其前一列数字的当前列数字。由已得的前一列严格关系，上方路径区间仍必须严格在下方路径区间之下，否则会相交。于是每个共有列都满足严格递增。若有隔行路径在某横坐标重合范围内，其间各行路径的横坐标范围也都含该点，因为每条路径的左右端点坐标均随行号严格递减。邻接路径的有序分离可传递到隔行路径。因此全族不交恰对应半标准斜形表。

路径族的权重等于相应表中各数字的权重积，且恒等配对的符号为正一。由 LGV 公式得式 (327.6)。证毕。

这也证明斜 Schur 函数是对称函数，因为所有 $h_d$ 对称。若额外补入长为零的行，新增行在原列块为零、右下块为对角一的上三角矩阵，故不改变公式。

## 327.4 从字母表分离看余乘结构

将两份字母表 $X,Y$ 排序，使所有 $X$ 字母都先于所有 $Y$ 字母。对普通形状 $\lambda$ 的任一半标准表，抽取其中使用 $X$ 字母的格。因为行弱增、列严增，这些格在每行形成前缀且在每列也从上方开始；若某行包含一个 $X$ 格，该列上方的格只要存在就更小，故同样为 $X$ 格。因此这些格恰构成某个 Young 子形状 $\mu\subseteq\lambda$。其余格构成 $\lambda/\mu$，用 $Y$ 字母填入。

反过来，将一张形状 $\mu$ 的 $X$ 半标准表与一张形状 $\lambda/\mu$ 的 $Y$ 半标准表合并，内部条件保持；跨越二者边界的行或列中，$X$ 字母总严格小于 $Y$ 字母，故也满足半标准条件。两种构造互逆，且权重乘积保持，因而
$$
 s_\lambda(X+Y)=\sum_{\mu\subseteq\lambda}s_\mu(X)s_{\lambda/\mu}(Y).
 \tag{327.7}
$$
这里 $X+Y$ 指两袋字母的并列，不是逐变量相加。因为上文已证明对称性，选择字母表内部的具体编号不影响结果。

对任意对称函数 $f$，记 $\Delta f=f(X+Y)$，视为两份对称函数空间的分次张量积中的元素。张量积内积定义为
$$
 \langle a(X)b(Y),g(X)h(Y)\rangle_{X,Y}
 =\langle a,g\rangle\langle b,h\rangle.
$$

**引理。** 余乘 $\Delta$ 与通常乘积在 Hall 内积下互为伴随：
$$
 \langle\Delta f,g\otimes h\rangle=\langle f,gh\rangle.
 \tag{327.8}
$$

**证明。** 由线性只需检查 $f=p_\lambda,g=p_\mu,h=p_\nu$。因为 $\Delta p_k=p_k(X)+p_k(Y)$，展开 $\Delta p_\lambda$ 后，项 $p_\mu(X)p_\nu(Y)$ 只可能在 $\lambda$ 的部件多重集等于 $\mu,\nu$ 的部件多重集并（含重复计数）时出现。若不满足此条件，两侧同为零。满足时该项系数为
$$
 \prod_j\binom{m_j(\lambda)}{m_j(\mu)}.
$$
用张量积内积乘 $z_\mu z_\nu$，逐部件的二项系数正好把两重数阶乘合并成 $m_j(\lambda)!$，各个 $j$ 的幂次也相加，故结果为 $z_\lambda$，与右侧 $\langle p_\lambda,p_\mu p_\nu\rangle$ 相同。证毕。

## 327.5 斜 Schur 函数提取乘积系数

**定理。** 对任意三个划分 $\lambda,\mu,\nu$，约定 $s_{\lambda/\mu}=0$ 当 $\mu\not\subseteq\lambda$，则
$$
 \langle s_{\lambda/\mu},s_\nu\rangle
 =\langle s_\lambda,s_\mu s_\nu\rangle.
 \tag{327.9}
$$

**证明。** 将式 (327.7) 与 $s_\mu(X)s_\nu(Y)$ 采用张量积内积，利用 Schur 基的正交归一性，左侧恰抽取出 $\mu$ 对应的斜 Schur 项并与 $s_\nu$ 配对；根据式 (327.8)，同一内积又等于右侧。证毕。

若用 $c_{\mu\nu}^\lambda$ 表示 $s_\lambda$ 在 $s_\mu s_\nu$ 中的系数，那么式 (327.9) 同时给
$$
 s_{\lambda/\mu}=\sum_\nu c_{\mu\nu}^\lambda s_\nu.
$$
此处建立的是同一个系数的两种提取方式，尚未给出该系数由某些特殊斜形表计数的 Littlewood–Richardson 规则。仅由斜形表函数在单项式基中的非负性，并不能立即推出它在 Schur 基下系数非负；后者需要额外的组合证明。

## 习题

<div data-mb-exercise="ch327-ex01">

计算划分 $(2,1,1)$、$(3,1)$ 与 $(1,1,1,1)$ 所对应的 $z$ 值，并分别给出这三个幂和函数的 Hall 内积范数平方及彼此间的内积。

</div>

<div data-mb-exercise="ch327-ex02">

将 $h_2=s_{(2)}$ 和 $s_{(1,1)}$ 用 $p_1^2,p_2$ 表示，直接从式 (327.2) 核对它们彼此正交而范数平方皆为一。

</div>

<div data-mb-exercise="ch327-ex03">

取 $\lambda=(2,1),\mu=(1)$。由斜形表的直接权重计数及式 (327.6) 两种方法求 $s_{\lambda/\mu}$，并将其展开成普通 Schur 函数。

</div>

<div data-mb-exercise="ch327-ex04">

对 $\lambda=(3,2),\mu=(1)$，先计算斜 Jacobi–Trudi 行列式，再将变量限制为 $x,y$ 两个，以斜形表直接列出所有单项式的权重并核对。

</div>

<div data-mb-exercise="ch327-ex05">

利用第 3 题的斜 Schur 展开及式 (327.9)，计算 $s_{(1)}s_{(2)}$ 和 $s_{(1)}s_{(1,1)}$ 各自的 $s_{(2,1)}$ 系数。说明为何这与基本 Pieri 规则给出的系数相同。

</div>
