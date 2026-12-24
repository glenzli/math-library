# 第二十五章　Todd 类与 Hirzebruch–Riemann–Roch 公式

前面的章节利用 Chern 类计算了射影丛、完全交和分支双覆盖的切丛与特征数。纯粹的拓扑 Chern 数还可以回答与复几何密切相关的另一个问题：一个全纯向量丛的各阶层上同调维数之交错和究竟是多少。Todd 类正是使这种解析 Euler 量由拓扑特征类计算得到的权重。本章从形式幂级数及分裂原理推导低次 Todd 多项式和对偶恒等式，再将经典 Hirzebruch–Riemann–Roch 定理明确作为外部输入，解释其怎样计算曲线、曲面和射影空间的全纯 Euler 特征。这里不会把该定理本身误说成仅由形式幂级数即可证明。

## 25.1　Todd 类的特征幂级数

设 $E$ 为复向量丛，按分裂原理以形式 Chern 根 $x_1,\ldots,x_r$ 表示它的总 Chern 类
$$
c(E)=\prod_{i=1}^r(1+x_i).
$$
每个根位于形式次数二。用有理系数幂级数
$$
Q(x)=\frac{x}{1-e^{-x}}
=1+\frac{x}{2}+\frac{x^2}{12}-\frac{x^4}{720}+\cdots
\tag{25.1}
$$
定义 Todd 类
$$
\operatorname{td}(E)=\prod_{i=1}^r Q(x_i).
\tag{25.2}
$$
分子与分母的共同零因子在形式幂级数中先约去，余下分母常数项为一，故有唯一形式逆。每个次数的乘积是根的对称多项式，可写成有理系数 Chern 类多项式，由分裂原理下降到原空间。在有限维底空间中只用到有限次项。

**命题 25.1（乘法与对偶）。** Todd 类满足
$$
\operatorname{td}(E\oplus F)=\operatorname{td}(E)\operatorname{td}(F),\qquad
\operatorname{td}(E^*)=e^{-c_1(E)}\operatorname{td}(E).
\tag{25.3}
$$

**证明。** 直和的 Chern 根为两个根列表的并，因此第一式直接由 (25.2) 得到。对单个根有
$$
Q(-x)=\frac{x}{e^x-1}=e^{-x}Q(x).
$$
对偶丛的形式根为 $-x_i$，于是各因子相乘得到 $e^{-\sum_i x_i}\operatorname{td}(E)$，而 $\sum_i x_i=c_1(E)$。分裂原理保证这些形式恒等式在原曲面或流形上仍成立。证毕。

复向量丛短正合列在连续向量丛的意义下可选 Hermite 度量而分裂，故 Todd 类对短正合列也乘法。其常数项为一，所以在有限维上可逆，并可把定义扩张到虚丛差 $E-F$：
$$
\operatorname{td}(E-F)=\operatorname{td}(E)\operatorname{td}(F)^{-1}.
\tag{25.4}
$$

## 25.2　低次 Todd 多项式

记 $\operatorname{td}_j(E)$ 为底空间上同调次数 $2j$ 的部分。

**定理 25.2（前三次 Todd 类）。** 有
$$
\begin{aligned}
\operatorname{td}_0(E)&=1,\\
\operatorname{td}_1(E)&=\tfrac12 c_1(E),\\
\operatorname{td}_2(E)&=\tfrac1{12}(c_1(E)^2+c_2(E)),\\
\operatorname{td}_3(E)&=\tfrac1{24}c_1(E)c_2(E).
\end{aligned}
\tag{25.5}
$$

**证明。** 在根多项式中按根次数截断，(25.1) 的一次项直接给 $\tfrac12\sum_i x_i$。二次项由一个根的二次或两个不同根的一次贡献，故
$$
\tfrac1{12}\sum_i x_i^2+\tfrac14\sum_{i<j}x_i x_j
=\tfrac1{12}(c_1^2-2c_2)+\tfrac14c_2
=\tfrac1{12}(c_1^2+c_2).
$$
三次项中单根三次系数为零；其余是一个根的二次乘另一个根的一次，或三个不同根的一次相乘。于是
$$
\operatorname{td}_3
=\frac1{24}\sum_{i\ne j}x_i^2 x_j
+\frac18\sum_{i<j<k}x_i x_j x_k.
$$
展开 $c_1c_2$ 可见每个有序不同根项 $x_i^2x_j$ 出现一次，而每个三不同根项出现三次。因此 $\sum_{i\ne j}x_i^2x_j=c_1c_2-3c_3$，代回可得 $\operatorname{td}_3=c_1c_2/24$。证毕。

注意 $\operatorname{td}_3$ 没有独立的 $c_3$ 项，并非因为复三维空间上的顶 Chern 类没有信息，而是这个特定特征多项式内部恰好有抵消。

## 25.3　全纯 Euler 特征与 HRR

设 $X$ 为光滑复射影代数簇，复维数 $d$，$E$ 为其全纯向量丛所对应的局部自由层。定义全纯 Euler 特征
$$
\chi(X,E)=\sum_{i=0}^d(-1)^i
\dim_{\mathbb C}H^i(X,E).
\tag{25.6}
$$
这些维数因射影性与层相干性而有限。这里的 $\chi(X,E)$ 不同于 $X$ 的普通拓扑 Euler 示性数；即使 $E=\mathcal O_X$ 为平凡全纯线丛，也不能混淆两者。

**外部定理 25.3（Hirzebruch–Riemann–Roch）。** 在上述光滑复射影假设下，设 $T_X$ 为复切丛，$\operatorname{ch}(E)$ 为第十章的 Chern 特征，则经典 HRR 定理断言
$$
\chi(X,E)=\int_X \operatorname{ch}(E)\operatorname{td}(T_X).
\tag{25.7}
$$
积分指评价次数 $2d$ 的部分于复流形的基本类。该定理连接椭圆算子指数或代数几何层上同调与特征类；本章不证明 HRR 全部内容，以下各结论以它作为已知输入，并对所有多项式化简和具体积分另行给出证明。

**推论 25.4（曲线及结构层）。** 若 $X$ 为光滑连通复射影曲线，亏格 $g$，线丛 $L$ 的次数为 $\deg L$，则
$$
\chi(X,L)=\deg L+1-g.
\tag{25.8}
$$
对光滑复射影曲面及复三维簇的平凡结构层，分别有
$$
\chi(X,\mathcal O_X)=\frac1{12}\int_X(c_1^2+c_2)\quad(d=2),
\qquad
\chi(X,\mathcal O_X)=\frac1{24}\int_X c_1c_2\quad(d=3).
\tag{25.9}
$$

**证明。** 对线丛 $\operatorname{ch}(L)=e^{c_1(L)}$。曲线仅要取一次根次数，故 HRR 的被积项为 $c_1(L)+c_1(T_X)/2$。第一项积分是次数，第二项由切丛 Euler 类和曲面 Euler 数给 $\frac12(2-2g)=1-g$。这得 (25.8)。当结构层平凡，Chern 特征恒为一，曲面与三维只需取 (25.5) 中相应 Todd 次数，得到 (25.9)。证毕。

HRR 尤其说明 (25.9) 的特征数组合为整数，即使公式中有分母。这些整性来自指数或层上同调，而不是所有独立 Chern 类组合天然能整除十二或二十四。

## 25.4　射影空间上的剩余系数公式

对 $\mathbb{CP}^n$ 取 $h=c_1(\mathcal O(1))$，规范化 $\int_{\mathbb{CP}^n}h^n=1$。射影 Euler 正合列给虚丛关系
$$
[T_{\mathbb{CP}^n}]=(n+1)[\mathcal O(1)]-[\mathcal O].
$$
因 $Q(0)=1$，所以其 Todd 类为 $Q(h)^{n+1}$。

**定理 25.5（所有整数扭转的射影 Euler 特征）。** 对任意整数 $k$，
$$
\chi(\mathbb{CP}^n,\mathcal O(k))=\binom{k+n}{n},
\tag{25.10}
$$
其中右端为多项式意义的广义二项式 $\frac{(k+1)\cdots(k+n)}{n!}$，并约定 $n=0$ 时为一。

**证明。** 由 HRR 与前述 Euler 正合列，
$$
\chi=[h^n]e^{kh}\left(\frac{h}{1-e^{-h}}\right)^{n+1}
=\operatorname{Res}_{h=0}\frac{e^{kh}}{(1-e^{-h})^{n+1}}\,dh.
$$
这里形式留数是 Laurent 级数中 $h^{-1}\,dh$ 的系数，第一个等式来自积分规范。令 $u=1-e^{-h}$，常数项零且一次项为 $h$，故它可作为形式局部坐标，$e^{kh}=(1-u)^{-k}$、$dh=du/(1-u)$。形式留数在这样可逆坐标变换下不变：逐 Laurent 单项式考察，除 $u^{-1}du$ 外都是形式导数且留数零；$du/u$ 在 $u=h$ 乘一个常数项非零的单位时留数为一。于是
$$
\chi=\operatorname{Res}_{u=0}u^{-n-1}(1-u)^{-k-1}\,du
=[u^n](1-u)^{-k-1}=\binom{k+n}{n}.
$$
最后一步为广义二项式展开，对所有整数 $k$ 有效，包括负指数与分母指数变为非负的情形。证毕。

例如 $n=2,k=-1$ 或 $-2$ 时，右端为零；$k=-3$ 时为一。这只是上同调维数的交错和，不能不加额外上同调消失定理就据此断言所有负扭转的上同调都为零。

## 习题

<div data-mb-exercise="ch25-ex01" data-mb-answer="ch25-ex01-answer">

**习题 25.1。** 设 $L$ 为复线丛、$x=c_1(L)$，计算 $\operatorname{td}(L\oplus L)$ 到根次数三，并用 (25.5) 核对。

</div>

<div data-mb-exercise="ch25-ex02" data-mb-answer="ch25-ex02-answer">

**习题 25.2。** 设秩二复丛 $E$ 的 $c_1(E)=0$，计算 Todd 类的根次数一、二、三部分。

</div>

<div data-mb-exercise="ch25-ex03" data-mb-answer="ch25-ex03-answer">

**习题 25.3。** 若光滑亏格三的射影曲线上的线丛次数为七，利用 HRR 计算其全纯 Euler 特征；说明为何不能只凭这一数值分别确定两个上同调群的维数。

</div>

<div data-mb-exercise="ch25-ex04" data-mb-answer="ch25-ex04-answer">

**习题 25.4。** 计算 $\mathbb{CP}^3$ 上 $\mathcal O(2)$、$\mathcal O(-2)$、$\mathcal O(-4)$ 的全纯 Euler 特征。

</div>

<div data-mb-exercise="ch25-ex05" data-mb-answer="ch25-ex05-answer">

**习题 25.5。** 设光滑复三维簇满足 $\int c_1c_2=48$，计算结构层的全纯 Euler 特征，并说明在 (25.9) 中为何没有使用 $\int c_3$。

</div>

[查看本章题解](SOLUTIONS.md#第二十五章)
