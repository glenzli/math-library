# 第二十九章　Hirzebruch 的 chi-y 属与特征数特化

此前分别利用 Todd、L 和 A-hat 类计算了全纯 Euler 特征、符号与自旋指数。实际上对光滑复射影簇，还有一个带参数的特征多项式把结构层的 Euler 特征、普通拓扑 Euler 示性数以及复取向符号连接起来。它来自所有全纯微分形式丛的 Euler 量的生成函数，并可通过 HRR 成为单个乘法幂级数的最高次数积分。本章证明这种生成函数的特征根公式，解释三个特殊参数的计算意义和任何参数下的 Serre 对偶关系；随后再研究乘积，使其成为从特征类到多项式不变量的统一读数。

## 29.1　外幂的 Chern 特征生成函数

设 $E$ 为秩 $r$ 复向量丛，形式 Chern 根 $x_1,\ldots,x_r$。定义带形式变量 $y$ 的虚丛多项式
$$
\lambda_y(E^*)=\sum_{p=0}^r [\Lambda^p E^*]y^p.
\tag{29.1}
$$
对其 Chern 特征按 $y$ 的次数逐项计算。

**命题 29.1（外幂 Chern 特征）。** 有
$$
\operatorname{ch}(\lambda_y(E^*))=\prod_{i=1}^r(1+y e^{-x_i}).
\tag{29.2}
$$

**证明。** 按分裂原理可将 $E$ 形式分裂为若干线丛。其对偶线丛的 Chern 根为 $-x_i$；第 $p$ 外幂分裂为从这些线丛选择 $p$ 个的张量积的直和。对每个子集 $J$，相应线丛的 Chern 特征为 $e^{-\sum_{i\in J}x_i}$，故左式为
$$
\sum_{J\subseteq\{1,\ldots,r\}} y^{|J|}e^{-\sum_{i\in J}x_i}.
$$
按有无每个指标因式分解，正得 (29.2)。因所得各次系数均对称，分裂原理保证原丛上的等式。证毕。

此构造的变量 $y$ 与上同调次数无关；它标号外幂阶数，而各 $x_i$ 仍具有普通上同调次数二。

## 29.2　从 HRR 得到 chi-y 属

设 $X$ 为光滑复射影簇，复维数 $d$，记 $\Omega_X^p=\Lambda^p T_X^*$ 为全纯 $p$ 形式向量丛。定义
$$
\chi_y(X)=\sum_{p=0}^d \chi(X,\Omega_X^p)y^p.
\tag{29.3}
$$
每个系数是相应全纯向量丛的层 Euler 特征，因此 $\chi_y(X)\in\mathbb Z[y]$，次数至多 $d$。

**定理 29.2（特征根公式）。** 若 $T_X$ 的形式 Chern 根为 $x_i$，则
$$
\chi_y(X)=\int_X\prod_{i=1}^d T_y(x_i),\qquad
T_y(x)=\frac{x(1+y e^{-x})}{1-e^{-x}}.
\tag{29.4}
$$

**证明。** 第二十五章的 HRR 定理对每个 $\Omega_X^p$ 给
$$
\chi(X,\Omega_X^p)=\int_X\operatorname{ch}(\Omega_X^p)\operatorname{td}(T_X).
$$
按 $y^p$ 求和，积分与有限和交换。利用命题 29.1 和 Todd 定义 (25.2)，被积项即为
$$
\prod_i(1+y e^{-x_i})\prod_i\frac{x_i}{1-e^{-x_i}},
$$
得到 (29.4)。证毕。

尽管 $T_y$ 的常数项为 $1+y$ 而不是恒为一，(29.4) 对实际切丛始终是良定义的多项式。若用虚丛关系作除法，例如除去一个平凡线丛时需要除以 $1+y$，可先在有理函数域 $\mathbb Q(y)$ 中计算，最后由 (29.3) 或代数化简确认所得为多项式再作特化。不能直接在 $y=-1$ 时先对常数项为零的虚丛因子取逆。

## 29.3　三个特化及其几何含义

**定理 29.3（Todd、Euler 与符号特化）。** 对上述 $X$，
$$
\chi_0(X)=\chi(X,\mathcal O_X),\qquad
\chi_{-1}(X)=\chi_{\rm top}(X).
\tag{29.5}
$$
若 $d$ 为偶数，则
$$
\chi_1(X)=\sigma(X)
\tag{29.6}
$$
为复取向的普通四倍数维交形式符号；若 $d$ 奇数，则 $\chi_1(X)=0$。

**证明。** $y=0$ 时 (29.3) 直接给结构层 Euler 特征，特征根公式也退化到 Todd 类。$y=-1$ 时 $T_{-1}(x)=x$，故积分为顶 Chern 类 $\int_Xc_d(T_X)$，它等于实切丛的 Euler 数，也即普通拓扑 Euler 示性数，由复定向下的顶 Chern/Euler 类关系及 Poincaré–Hopf 定理得到。
当 $y=1$，
$$
T_1(x)=x\frac{1+e^{-x}}{1-e^{-x}}
=2\,\frac{x/2}{\tanh(x/2)}.
$$
所以在乘积中因子 $2^d$ 提到外面，余下是实化切丛的 $L$ 类特征乘积但各形式根缩为原来的一半。取积分只看根次数 $d$（普通次数 $2d$）的齐次分量，根缩半将该分量乘以 $2^{-d}$，正好抵消外面的 $2^d$。因此
$$
\chi_1(X)=\int_X L(T_{X,\mathbb R}).
$$
若 $d$ 偶数，实维数为四的倍数，由第二十八章外部 Hirzebruch 符号定理得 (29.6)；若 $d$ 奇数，$L$ 类只含次数四的倍数，积分顶次数不存在，故为零。证毕。

这样得到的是不同特化计算不同不变量，并非它们彼此相等。特别 $\chi_{\rm top}$ 和结构层的全纯 Euler 特征一般差很多。

## 29.4　Serre 对偶给多项式对称性

**命题 29.4（chi-y 的对偶对称）。** 设 $d=\dim_\mathbb C X$，则
$$
\chi_y(X)=(-y)^d\chi_{1/y}(X),
\tag{29.7}
$$
作为多项式恒等式理解右侧清除负次数后的表达。更具体地，
$$
\chi(X,\Omega_X^{d-p})=(-1)^d\chi(X,\Omega_X^p).
\tag{29.8}
$$

**证明。** 外幂的完美楔积给丛同构
$$
(\Omega_X^p)^*\otimes K_X\cong\Omega_X^{d-p}.
$$
经典 Serre 对偶给 $H^j(X,\Omega_X^p)^*$ 与 $H^{d-j}(X,\Omega_X^{d-p})$ 同构，故取维数交错和并令 $l=d-j$：
$$
\begin{aligned}
\chi(X,\Omega_X^{d-p})
&=\sum_l(-1)^l\dim H^l(X,\Omega_X^{d-p})\\
&=\sum_j(-1)^{d-j}\dim H^j(X,\Omega_X^p)\\
&=(-1)^d\chi(X,\Omega_X^p).
\end{aligned}
$$
再将这一系数关系代入 (29.3)，即得 (29.7)。证毕。

有一个完全形式的核对：从幂级数直接得
$$
(-y)T_{1/y}(-x)= -T_y(x).
$$
对全部根相乘，左侧根取负在顶齐次次数 $d$ 上又出现符号 $(-1)^d$，与右侧的 $(-1)^d$ 抵消，亦支持 (29.7)。不过几何证明还直接展示了对偶关系发生在各个层上同调次数之间。

## 29.5　乘积公式

**定理 29.5（chi-y 属的乘法）。** 若 $X,Y$ 均为光滑复射影簇，则
$$
\chi_y(X\times Y)=\chi_y(X)\chi_y(Y).
\tag{29.9}
$$

**证明。** 乘积切丛等于两个因子切丛的外拉回直和，特征根集合为两个拉回列表的并。由 (29.4)，乘积的被积项为来自两因子的特征根乘积的拉回乘积。对乘积基本类积分时，只有各因子的各自顶次数部分贡献：任何低次项若要补足乘积总次数便要求另一因子超过其维数而为零。积分因此等于两个因子上的积分的乘积，得 (29.9)。证毕。

这也说明该属把复流形的直积变为整数多项式的乘积；取 $y=-1,0,1$ 时分别恢复相应 Euler、Todd Euler 特征和偶复维数条件下的符号乘法。

## 习题

<div data-mb-exercise="ch29-ex01" data-mb-answer="ch29-ex01-answer">

**习题 29.1。** 对秩二复丛 $E$，用两个根 $x_1,x_2$ 展开 (29.2)，分别解释 $y^0,y^1,y^2$ 的系数。

</div>

<div data-mb-exercise="ch29-ex02" data-mb-answer="ch29-ex02-answer">

**习题 29.2。** 对光滑复曲线 $C$ 的亏格 $g$，由曲线 Riemann–Roch 与 Serre 对偶计算 $\chi_y(C)$，并验证三个特化。

</div>

<div data-mb-exercise="ch29-ex03" data-mb-answer="ch29-ex03-answer">

**习题 29.3。** 若 $X$ 复维数为三，设 $\chi(X,\mathcal O_X)=a$、$\chi(X,\Omega_X^1)=b$，利用对偶公式写出 $\chi_y(X)$ 的全部系数并计算 $\chi_{-1}$。

</div>

<div data-mb-exercise="ch29-ex04" data-mb-answer="ch29-ex04-answer">

**习题 29.4。** 利用乘积公式与 $\mathbb{CP}^1$ 的曲线公式，计算 $\chi_y(\mathbb{CP}^1\times\mathbb{CP}^1)$，给出拓扑 Euler 数与符号。

</div>

<div data-mb-exercise="ch29-ex05" data-mb-answer="ch29-ex05-answer">

**习题 29.5。** 在 $y=1$ 特化中，说明根缩半引起的因子为何恰与 $2^d$ 抵消，并解释奇复维数为何积分为零。

</div>

[查看本章题解](SOLUTIONS.md#第二十九章)
