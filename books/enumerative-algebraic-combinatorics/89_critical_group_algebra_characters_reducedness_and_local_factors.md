# 第八十九章　临界群代数的特征标、约化性与局部因子

上一章把图的拉普拉斯格理想的商代数识别为有限临界群的群代数。这个代数的维数由生成树数决定，但它的几何结构还依赖于底域特征：在良好特征下，代数拆成许多个互不相交的点；在坏特征下，若干点会合并成带幂零元的局部因子。本章先通过特征标显式建立良好特征下的分解，再用循环群因子计算坏特征下的局部代数与幂零结构。

## 89.1 有限交换群代数与特征标

设 $K$ 为有限阿贝尔群（加法记号），$N=|K|\ge1$，底域 $\mathbb k$ 为代数闭域。对于图的临界群，以上一章结论为起点，
$$
 R/J_\Lambda\cong \mathbb k[K],\qquad
 N=\det L.
$$
群代数以 $U_c$（$c\in K$）为基，乘法 $U_cU_d=U_{c+d}$。定义一个特征标为群同态 $\chi:K\to\mathbb k^\times$，即满足 $\chi(0)=1$ 及 $\chi(c+d)=\chi(c)\chi(d)$。特征标集合记作 $\widehat K_{\mathbb k}$，对每个特征标有代数映射
$$
 \operatorname{ev}_\chi:\mathbb k[K]\longrightarrow\mathbb k,
 \qquad \sum_c a_cU_c\longmapsto\sum_c a_c\chi(c).
$$
反过来任何含幺 $\mathbb k$ 代数同态 $\psi:\mathbb k[K]\to\mathbb k$ 都给出一个特征标，因为 $U_c$ 有逆 $U_{-c}$，其像非零，而乘法关系强制 $c\mapsto\psi(U_c)$ 为群同态。因此这些特征标恰是群代数的 $\mathbb k$ 值点。

对于图上的变量 $x_v$，格商同构把它映为 $U_{[e_v]}$，所以相应点的坐标恰为 $\chi([e_v])$。这些坐标全非零，但不同特征下能够得到的点数量可能相差很多。

## 89.2 良好特征下的完整分解

假设 $\operatorname{char}\mathbb k=0$，或 $\operatorname{char}\mathbb k=p>0$ 且 $p\nmid N$。对 $c\in K$，令 $T_c$ 为群代数上左乘 $U_c$ 的线性算子。若 $c$ 的阶为 $d$，则 $T_c^d=I$。元素阶整除群阶（由其循环子群在 $K$ 中的陪集划分），所以此时 $d$ 在域中非零，多项式 $z^d-1$ 与其导数 $dz^{d-1}$ 互素，在代数闭域上分裂为互不相同的根。因此 $T_c$ 可对角化：其最小多项式整除一个分裂为互异线性因子的多项式，故空间是各特征空间的直和。

这些 $T_c$ 两两交换，因此可同时对角化。具体而言，先按第一个算子的特征空间分解；任一与它交换的算子保持每个特征空间，且其限制的最小多项式仍整除前述互异线性因子多项式，因此各限制仍可对角化。依次对有限多个算子分解，最终得到共同特征空间的直和。

任意共同特征向量 $z\ne0$ 满足 $T_cz=\chi(c)z$。因为 $T_c$ 可逆且 $T_cT_d=T_{c+d}$，特征值 $\chi(c)$ 非零并构成特征标。这个共同特征空间至多一维：写 $z=\sum_g a_gU_g$，比较 $U_c$ 的系数，$T_cz$ 中该系数为 $a_0$，而 $\chi(c)z$ 中为 $\chi(c)a_c$，所以
$$
 a_c=\chi(c)^{-1}a_0.
$$
因此特征向量完全由 $a_0$ 决定。另一方面，对任意特征标，向量 $\sum_g\chi(g)^{-1}U_g$ 非零（$U_0$ 的系数为一），并确实经 $T_c$ 乘后产生因子 $\chi(c)$。所以每个特征标都有恰好一维的共同特征空间，而共同特征空间总维数为 $N$，由此得到 $|\widehat K_{\mathbb k}|=N$。

定义
$$
 e_\chi=\frac1N\sum_{g\in K}\chi(g)^{-1}U_g.
$$
分母 $N$ 在域中可逆，故良定义。若 $\theta$ 为非平凡特征标，选 $h$ 使 $\theta(h)\ne1$，平移重排对全群的求和得到
$$
 \theta(h)\sum_g\theta(g)=\sum_g\theta(g+h)=\sum_g\theta(g),
$$
因而 $\sum_g\theta(g)=0$；若特征标平凡，和为 $N$。所以
$$
 \operatorname{ev}_\eta(e_\chi)=\frac1N\sum_g\chi(g)^{-1}\eta(g)
 =\begin{cases}1,&\chi=\eta,\\0,&\chi\ne\eta.\end{cases}
$$
这些 $e_\chi$ 是 $N$ 个线性无关的向量，组成一组基。全体评价映射的乘积给出代数同构
$$
 \boxed{\mathbb k[K]\xrightarrow{\sim}\prod_{\chi\in\widehat K_{\mathbb k}}\mathbb k,
 \qquad a\longmapsto(\operatorname{ev}_\chi(a))_\chi.}
 \tag{89.1}
$$
对应地，$e_\chi^2=e_\chi$，不同特征标的幂等元乘积为零，且 $\sum_\chi e_\chi=1$。这些结论由同构右边的坐标幂等元直接得出。特别地良好特征下群代数没有非零幂零元（约化性），并且它含有恰好 $N$ 个不同的点。

## 89.3 坏特征中非零幂零元必然出现

设 $\operatorname{char}\mathbb k=p>0$ 且 $p\mid N$。我们先不依赖群的结构分解，直接证明 $K$ 中存在非零 $c$ 使 $pc=0$。

考察所有 $p$ 元组 $(g_1,\ldots,g_p)\in K^p$ 满足 $g_1+\cdots+g_p=0$。前 $p-1$ 个分量任取，最后一个分量唯一确定，因此元组数为 $N^{p-1}$，可被 $p$ 整除。循环旋转这 $p$ 个分量保持零和条件，得到素数阶循环群作用。每个轨道要么长度 $p$ 要么长度一；长度一当且仅当元组所有分量相同，此时它们等于某个满足 $pc=0$ 的元素 $c$。所以这种 $c$ 的个数也可被 $p$ 整除，而零元素是其中之一，故至少还有一个非零元素。

取这样一个 $c$，群代数中 $U_c-U_0\ne0$（两个基元不同）。在特征 $p$ 的交换代数中由二项式展开，
$$
 (U_c-U_0)^p=U_{pc}-U_0=0.
$$
因此群代数必不约化。结合良好特征情形得到完整判据：
$$
 \boxed{\mathbb k[K]\text{ 约化}\quad\Longleftrightarrow\quad
 \operatorname{char}\mathbb k=0
 \text{ 或 }\operatorname{char}\mathbb k\nmid N.}
 \tag{89.2}
$$
这个非约化性证明实际上不需要底域代数闭。良好特征下，若底域不代数闭，先作代数闭包上的扩域即可由 (89.1) 排除原代数中的非零幂零元：原代数的群基在扩域后仍线性无关，故扩域映射单射。但底域上不一定能拆成 $N$ 个一维因子。

## 89.4 用整格 Smith 形式计算局部因子

对于拉普拉斯格有限群，可以利用整数矩阵的 Smith 标准形。这里所用的标准线性代数结论是：对任意满秩整数方阵 $L$，存在整数可逆矩阵 $P,Q$（行列式为正或负一），使 $PLQ$ 对角化为正整数 $d_1,\ldots,d_n$，且 $d_i\mid d_{i+1}$。简述本情形的证明。交换行列并改变符号，将一个非零元移至左上角且令它为正数 $d$。若首列或首行有元素除以 $d$ 余数非零，用整数行或列消元取出余数并将其移至左上角，使正主元严格减小；若都可整除，则用整数行列消元将首列、首行的其他项清为零。若清理后剩余块仍有一项不被 $d$ 整除，把该项所在行加到首行，使首行出现这个不整除项，再用列操作得到更小的正主元。严格减小只能发生有限次，故最终得到首行首列清零而整个剩余块均被 $d$ 整除的形状。满秩保证剩余块也满秩；在它上面归纳执行同样操作，整除 $d$ 的性质被整数行列操作保持，因此下一个主元必为 $d$ 的倍数。对矩阵尺寸的归纳给出所述整除链，全部操作都是整系数可逆行列变换。由于这些行列变换是整格双射，得到
$$
 K\cong\bigoplus_{i=1}^n\mathbb Z/d_i\mathbb Z,
 \qquad \prod_i d_i=|\det L|=N.
$$
允许 $d_i=1$，其循环因子平凡。本节以下同样适用于任何给定循环群分解的有限阿贝尔群，不需要图的特殊性质。

对循环群 $\mathbb Z/d\mathbb Z$，群代数等于 $\mathbb k[z]/(z^d-1)$：将 $z$ 映为群生成元的基元，循环基元 $1,z,\ldots,z^{d-1}$ 构成两边的对应向量空间基，乘法也一致。群直和的群代数为各群代数的张量积，因为将张量基映为直和群的基元得到保持乘法的双射。因此
$$
 \mathbb k[K]\cong
 \mathbb k[z_1,\ldots,z_n]/(z_1^{d_1}-1,\ldots,z_n^{d_n}-1).
 \tag{89.3}
$$
设 $\mathbb k$ 代数闭且特征 $p>0$，写 $d_i=p^{a_i}b_i$，其中 $a_i\ge0$、$b_i$ 与 $p$ 互素。在此特征下
$$
 z_i^{d_i}-1=(z_i^{b_i}-1)^{p^{a_i}}
            =\prod_{\zeta_i^{b_i}=1}(z_i-\zeta_i)^{p^{a_i}}.
$$
因 $b_i$ 互素于特征，$z_i^{b_i}-1$ 有恰好 $b_i$ 个不同根。不同根对应的幂次因子两两互素，按多项式中国剩余定理，
$$
 \mathbb k[z_i]/(z_i^{d_i}-1)
 \cong\prod_{\zeta_i^{b_i}=1}
       \mathbb k[\epsilon_i]/(\epsilon_i^{p^{a_i}}),
$$
其中各分量令 $\epsilon_i=z_i-\zeta_i$。有限乘积作为向量空间也是有限直和，张量积对有限直和分配，因此 (89.3) 给出代数同构
$$
 \boxed{\mathbb k[K]\cong
 \prod_{\substack{\zeta_i^{b_i}=1\\1\le i\le n}}
 \mathbb k[\epsilon_1,\ldots,\epsilon_n]/
   (\epsilon_1^{p^{a_1}},\ldots,\epsilon_n^{p^{a_n}}).}
 \tag{89.4}
$$
其中每个因子只有一个极大理想 $(\epsilon_1,\ldots,\epsilon_n)$，因为所有变量幂零，而模该理想得到 $\mathbb k$；若常数项非零则可用有限几何级数取逆。这些都是有限维局部代数。记
$$
 N_{p'}=\prod_i b_i,\qquad N_p=\prod_i p^{a_i}.
$$
由 (89.4) 可知不同点数为 $N_{p'}$，每点的局部代数维数为 $N_p$，其总体维数仍是 $N_{p'}N_p=N$。若 $p$ 不整除 $N$，所有 $a_i=0$，于是 $\epsilon_i=0$，每个因子都是底域自身，这也恢复了 (89.1)。

局部因子的幂零极大理想具有精确消失阶数：设 $D=\sum_i(p^{a_i}-1)$。允许的标准单项式最高总次数为 $D$，而 $\prod_i\epsilon_i^{p^{a_i}-1}$ 非零且次数恰为 $D$，故局部极大理想 $\mathfrak n$ 满足 $\mathfrak n^{D+1}=0$、$\mathfrak n^D\ne0$（当 $D=0$ 时 $\mathfrak n^0$ 是整个非零代数）。这说明坏特征发生的不只是点数减少，合并后还有可以计算的多变量幂零方向。

## 89.5 圈图和完全图

对简单圈 $C_N$，第八十二章已给出临界群 $\mathbb Z/N\mathbb Z$，所以格商代数为 $\mathbb k[z]/(z^N-1)$。特征零时在代数闭域上有 $N$ 个点；若特征 $p$ 且 $N=p^a b$、$p\nmid b$，则分解为 $b$ 个局部因子 $\mathbb k[\epsilon]/(\epsilon^{p^a})$。例如五顶点圈在特征五时只有一个点，局部代数为 $\mathbb k[\epsilon]/(\epsilon^5)$；在特征二时却有五个不同的点。

对完全图 $K_{n+1}$，临界群为 $(\mathbb Z/(n+1)\mathbb Z)^{n-1}$。若 $n+1=p^a b$ 且 $p\nmid b$，则其在特征 $p$ 的群代数有 $b^{n-1}$ 个点，每个局部因子为
$$
 \mathbb k[\epsilon_1,\ldots,\epsilon_{n-1}]/
              (\epsilon_1^{p^a},\ldots,\epsilon_{n-1}^{p^a}).
$$
例如 $K_4$ 的临界群为 $(\mathbb Z/4)^2$：在代数闭特征二域上只有一个点，局部因子维数十六，极大理想的最高非零幂为六；在特征三域上却有十六个点。这些特征依赖性与停车单项式退化的 Hilbert 基维数并不冲突，因为两种代数即使维数相等，乘法规则也不同。

## 习题

<div data-mb-exercise="ch89-ex01">

设底域为代数闭特征零域，求 $\mathbb k[\mathbb Z/3\mathbb Z]$ 的三个评价映射及相应幂等元，直接核对它们的和为一。

</div>

<div data-mb-exercise="ch89-ex02">

在代数闭特征二域上分解 $\mathbb k[\mathbb Z/12\mathbb Z]$。求不同点数、各局部因子维数、其极大理想的精确幂零阶数。

</div>

<div data-mb-exercise="ch89-ex03">

在特征三的代数闭域上求完全图 $K_6$ 的临界群代数的点数与每点维数，写出其局部因子的一般形式并给出极大理想的最高非零幂。

</div>

<div data-mb-exercise="ch89-ex04">

在实数域上说明 $\mathbb R[\mathbb Z/3\mathbb Z]$ 为约化代数但不能拆成三个实数因子。给出其准确的实代数分解。

</div>

<div data-mb-exercise="ch89-ex05">

对带根三角形在代数闭特征三域上，证明格商代数同构于 $\mathbb k[\epsilon]/(\epsilon^3)$，而停车单项式代数不同构于前者。利用底座维数或极大理想的幂说明区别。

</div>
