# 第三章　Hilbert 空间上的高斯测度

第二章把随机向量的波动汇集成协方差算子。反过来，若我们先指定一个算子，能否找到与之对应的高斯分布？沿每个单位方向都取方差为 $1$，听来和欧氏空间的标准正态没什么区别，但在无限维中，第一章的平方和早已给出了反例。还有一个方向需要补齐：给定一个确实取值于 Hilbert 空间的高斯向量，只知道每个实投影有有限二阶矩，为什么能对整个向量的长度平方取期望？

## 3.1 用所有实投影定义高斯

**定义 3.1（Hilbert 空间上的高斯概率律）。** 设 $H$ 为实可分 Hilbert 空间，配备范数 Borel $\sigma$-代数。若 $H$ 上的 Borel 概率测度 $\mu$ 在每个映射 $x\mapsto\langle x,u\rangle$（$u\in H$）下的像都是一维正态分布 $\mathcal N(a,v)$，其中 $a\in\mathbb R$、$0\le v<\infty$，就称 $\mu$ 为高斯测度。方差为零的 $\mathcal N(a,0)$ 指 $a$ 处的点质量。概率律是高斯测度的随机向量称为高斯向量；每个实投影都均值为零时称为中心化。

这个定义要求所有方向，不只要求基中的每个坐标。二维向量 $(G,\varepsilon G)$ 中，$G$ 是标准正态，$\varepsilon$ 是独立的等概率符号。两个坐标各自都是标准正态；但投影到方向 $(1,1)$ 得到 $(1+\varepsilon)G$，它在零处有质量 $1/2$，又不恒为零，所以不是任何一维正态。核查成对的线性组合已经能看出问题。

以下要用到有限维特征函数。对 $\mathbb R^d$ 上的概率律 $\rho$，它是 $\widehat\rho(t)=\int e^{it\cdot x}\,d\rho(x)$，$t\in\mathbb R^d$，其中 $i^2=-1$。一维正态的公式为
$$
\widehat{\mathcal N(a,v)}(t)=e^{ita-vt^2/2}.
\tag{3.1}
$$
对标准正态，记特征函数为 $\varphi$。可在积分号下求导，因为正态密度乘 $|x|$ 可积。由密度 $p$ 满足 $p'(x)=-xp(x)$，分部积分得到 $\varphi'(t)=-t\varphi(t)$，且 $\varphi(0)=1$。就此解出标准正态的公式，随后作尺度变换和平移；$v=0$ 直接代入点质量即可。

**引理 3.2（有限维特征函数确定概率律）。** 对任意正整数 $d$，若 $\mathbb R^d$ 上的两个 Borel 概率测度有相同的特征函数，则二者相等。

**证明。** 固定 $\varepsilon>0$，记 $g_\varepsilon$ 为 $d$ 个相互独立的 $\mathcal N(0,\varepsilon^2)$ 分量的联合密度。把式（3.1）的标准正态积分缩放、再对各维相乘，可得
$$
g_\varepsilon(z)=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}
 e^{-it\cdot z}e^{-\varepsilon^2\|t\|^2/2}\,dt .
$$
若给分布为 $\rho$ 的向量加上独立的这份高斯噪声，所得密度为 $x\mapsto\int g_\varepsilon(x-y)\,d\rho(y)$，这是对非负积分换序并作平移得到的。上式代入后，关于 $t,y$ 的积分可换序，因为去掉模为 $1$ 的因子后剩下可积高斯且 $\rho$ 的质量为 $1$。所以两个特征函数相同的测度加噪后有同一个密度。

对任意有界连续 $f:\mathbb R^d\to\mathbb R$，用同一个标准高斯向量 $Z$ 表示噪声 $\varepsilon Z$。当 $\varepsilon\downarrow0$，$\mathbb E f(Y+\varepsilon Z)\to\mathbb E f(Y)$，依据是连续性与有界收敛。因此两个原测度对每个这样的 $f$ 积分相同。对非空闭集 $F$，连续函数 $x\mapsto\max(1-n\,\operatorname{dist}(x,F),0)$ 有界且逐点趋于 $\mathbf1_F$。两个测度在所有闭集上一致，闭集生成 Borel $\sigma$-代数且对有限交封闭，故二者相等。

## 3.2 所有投影正态，长度平方就可积

**命题 3.3（高斯向量的均方有限性）。** 设 $H$ 是实可分 Hilbert 空间，$X$ 是任一 $H$ 值高斯向量。不预设 $\mathbb E\|X\|^2<\infty$，则仍有 $\mathbb E\|X\|^2<\infty$。因此存在唯一的 $m\in H$，使每个 $u\in H$ 都有 $\mathbb E\langle X,u\rangle=\langle m,u\rangle$，且 $X-m$ 有定义 2.1 中的协方差算子。

**证明。** 先设 $X$ 中心化。取一组正交归一基 $(f_n)$，令 $P_N$ 为前 $N$ 个基向量的正交投影，写
$$
T_N=\|P_NX\|^2,\qquad s_N=\mathbb ET_N=\sum_{n\le N}\mathbb E|\langle X,f_n\rangle|^2 .
$$
若基有限，$N$ 超过维数时取全基；零空间的结论直接成立。每个中心正态变量 $\xi$ 满足 $\mathbb E\xi^4=3(\mathbb E\xi^2)^2$，由标准正态密度分部积分两次或零方差情形直接得到。逐对用 Cauchy–Schwarz 估计交叉项，不假设坐标独立，得
$$
\mathbb ET_N^2
=\sum_{j,k\le N}\mathbb E\!\left[|\langle X,f_j\rangle|^2|\langle X,f_k\rangle|^2\right]
\le 3s_N^2 .
$$
若 $s_N>0$，在事件 $A_N=\{T_N>s_N/2\}$ 的补集上，$T_N\le s_N/2$。所以
$$
s_N/2\le\mathbb E[T_N\mathbf1_{A_N}]
\le \sqrt{\mathbb ET_N^2}\sqrt{\mathbb P(A_N)},
\qquad \mathbb P(A_N)\ge 1/12 .
$$
若 $s_N$ 无界，就会有任意大的 $s_N/2$ 使 $\mathbb P(\|X\|^2>s_N/2)\ge 1/12$，与 $\|X\|^2$ 几乎处处有限矛盾。故 $(s_N)$ 有界。由 Parseval 等式，$T_N$ 递增到 $\|X\|^2$，单调收敛给出有限的 $\mathbb E\|X\|^2$。

对一般高斯律 $\mu$，在乘积概率空间 $(H\times H,\mu\otimes\mu)$ 上取相互独立、同分布的坐标向量 $U,V$。按式（3.1）相乘，每个 $\langle U-V,u\rangle$ 是中心正态，故 $U-V$ 满足上段的结论。用 Tonelli 定理得到
$$
\int_H\int_H\|x-y\|^2\,d\mu(x)\,d\mu(y)<\infty .
$$
于是至少有一个 $y_0\in H$ 使内层积分有限。由 $\|x\|^2\le 2\|x-y_0\|^2+2\|y_0\|^2$，得到 $\int\|x\|^2\,d\mu(x)<\infty$，这也就是原向量 $X$ 的二阶矩。

现在 $u\mapsto\mathbb E\langle X,u\rangle$ 是实有界线性泛函，绝对值至多为 $(\mathbb E\|X\|^2)^{1/2}\|u\|$。Hilbert 空间的 Riesz 表示定理（同定义 2.1 所用）给出唯一的 $m$。中心化后的 $X-m$ 均方有限并中心化，故定义 2.1 适用。

这一步用的是高斯四阶矩与二阶矩的固定比例，不是从投影各自可积直接推出整体可积。第二章反例 2.10 的非高斯向量便不具有这样的整体二阶矩。

## 3.3 哪些算子能成为高斯协方差

**定义 3.4（正迹类算子）。** 设 $C:H\to H$ 是有界、自伴、非负的实线性算子，即 $\langle Cu,u\rangle\ge0$ 对每个 $u\in H$ 成立。若对某一组正交归一基 $(f_n)$ 有 $\sum_n\langle Cf_n,f_n\rangle<\infty$，这里称 $C$ 为正迹类算子。其迹定义为这个和；下一个引理说明它与基无关。有限基按有限和计算，空基按零计算。

**引理 3.5（有限对角和给出可求和的谱）。** 设 $C$ 满足定义 3.4。则 $C$ 紧，存在有限或可数的正特征值 $\lambda_j>0$ 及对应的正交归一向量 $e_j$，其中每个特征值按重数计，满足
$$
H=\ker C\oplus\overline{\operatorname{span}}\{e_j\},
\qquad
Cu=\sum_j\lambda_j\langle u,e_j\rangle e_j .
$$
每一组正交归一基的对角和均等于 $\sum_j\lambda_j<\infty$，从而都等于 $\operatorname{tr}C$。

**证明。** 将 $\langle C(x+ty),x+ty\rangle\ge0$ 看成关于 $t\in\mathbb R$ 的二次式，得到
$$
|\langle Cx,y\rangle|^2\le \langle Cx,x\rangle\langle Cy,y\rangle .
$$
若二次项为零，线性项必须为零，所以上式也涵盖退化情形。取单位 $y$ 的上确界，得 $\|Cx\|^2\le\|C\|\langle Cx,x\rangle$，$\|C\|$ 为算子范数。用定义 3.4 中的基和前 $N$ 轴投影 $P_N$，对有限展开用三角及 Cauchy–Schwarz 不等式，再取范数极限，得到
$$
\|C(I-P_N)x\|\le \|x\|\left(\sum_{n>N}\|Cf_n\|^2\right)^{1/2},
\qquad \sum_n\|Cf_n\|^2\le\|C\|\sum_n\langle Cf_n,f_n\rangle<\infty .
$$
所以 $C$ 按算子范数由有限秩算子 $CP_N$ 逼近。有限秩近似说明 $C$ 的单位球像全有界：给定半径先让算子误差小于一半，再用有限维像的有限网覆盖。其闭包在完备空间里紧。

以上已验证紧性和自伴性，可以使用《泛函分析》第十三章定理 13.4 的紧自伴谱分解；本章不重证该分解。非负性排除了负特征值。最后对任意正交归一基 $(b_n)$，展开并交换非负和，由 Parseval 等式得
$$
\sum_n\langle Cb_n,b_n\rangle
=\sum_j\lambda_j\sum_n|\langle b_n,e_j\rangle|^2
=\sum_j\lambda_j .
$$
取第一次用于定义的基知最后的和有限，取任意基则得到所需的不变性。

**定理 3.6（Hilbert 高斯测度的分类）。** 对任意实可分 Hilbert 空间 $H$，其中每个高斯概率律都具有命题 3.3 的均值 $m\in H$ 和正迹类协方差 $C$。反过来，对每个 $m\in H$ 与每个正迹类 $C$，恰有一个高斯概率律 $\mathcal N_H(m,C)$ 具有这些参数。若 $(\lambda_j,e_j)$ 是引理 3.5 的正特征对，$(G_j)$ 是相互独立的标准正态，则它是
$$
X=m+\sum_j\sqrt{\lambda_j}\,G_je_j
\tag{3.2}
$$
的概率律，级数按 $H$ 范数几乎处处收敛，也在 $L^2$ 中收敛。并有
$$
\mathbb E\|X\|^2=\|m\|^2+\operatorname{tr}C,\qquad
\operatorname{supp}\mathcal N_H(m,C)=m+(\ker C)^\perp=m+\overline{C(H)}.
\tag{3.3}
$$

**证明。** 必要性由命题 3.3、定义 2.1 和命题 2.2 给出。用 $\mathbb E\langle X-m,m\rangle=0$ 展开长度平方，可得式（3.3）中的二阶矩等式。

反过来，由 $\sum_j\lambda_j<\infty$，将引理 3.5 的正特征方向组成的闭子空间等距识别为坐标空间，用定理 1.2 构造式（3.2），可先在可数正态乘积空间上取 $G_j$。有限个正特征值时直接取有限和，没有正特征值时取 $X=m$。命题 2.4 给出其协方差为 $C$，核中的方向恒为零。对每个 $u\in H$，式（3.2）的投影部分和的特征函数由独立性和式（3.1）给出；投影几乎处处收敛，故有界收敛给出
$$
\mathbb E e^{it\langle X,u\rangle}
=e^{it\langle m,u\rangle-(t^2/2)\langle Cu,u\rangle}.
$$
这里方差和收敛到 $\langle Cu,u\rangle$ 是引理 3.5 的展开式。由引理 3.2 的一维情形，$\langle X,u\rangle$ 具有这一均值与方差的正态律。

对任意具有参数 $(m,C)$ 的高斯向量，上式都成立。用 $u=\sum_{j=1}^N t_jf_j$ 且取式中的标量 $t=1$，便得到任意一组基前 $N$ 个坐标的联合特征函数；由引理 3.2，这些坐标联合律已经唯一。在无限维的情形按任一正交归一基等距识别 $H$ 和 $\ell^2$，命题 1.5 得到 $H$ 上的唯一性；有限维则一次使用全基。

在构造式（3.2）中，向 $\ker C$ 的分量是常量，而每条正特征方向上的正态密度在全实轴严格为正。把特征向量和核的任一正交归一基并在一起，命题 2.7 给出支集 $m+(\ker C)^\perp$。每个正特征向量都是 $C(\lambda_j^{-1}e_j)$，而 $C(H)\subseteq(\ker C)^\perp$，所以该正交补也等于 $\overline{C(H)}$。

无限维里的单位算子 $I$ 不是正迹类：任一单位轴都给出一个对角项 $1$。因此“每条单位方向都标准正态”不足以指定一个在 $H$ 上的 Borel 概率律，实际上这样的律不存在。这正是第一章独立坐标反例的算子版本。

**例题 3.7（原坐标相关，换轴后独立）。** 在 $\mathbb R^3$ 中，设 $G,J$ 是独立标准正态，$X=(1,0,0)+G(1,1,0)+2J(0,0,1)$。求协方差、迹、支集和 $\mathbb E\|X\|^2$。

**解。** 每个投影是 $G,J$ 的实线性组合再加常量，式（3.1）和引理 3.2 给出高斯性。协方差矩阵及其谱为
$$
C=\begin{pmatrix}1&1&0\\1&1&0\\0&0&4\end{pmatrix},\qquad
2\text{ 对应 }(1,1,0)/\sqrt2,\quad
4\text{ 对应 }(0,0,1),\quad
0\text{ 对应 }(1,-1,0)/\sqrt2 .
$$
迹为 $6$，支集是仿射平面 $x_1-x_2=1$，二阶矩为 $1+6=7$。一、二坐标分别观察时都在波动，但它们的差恒定；谱分解把恒定约束和真正的两条随机轴分开了。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1**　在 $\mathbb R^2$ 上取高斯向量 $X$，均值 $m=(1,-1)$，协方差矩阵 $C=\begin{pmatrix}2&1\\1&2\end{pmatrix}$。求标准坐标中的联合特征函数，判断两坐标是否独立。换用 $f_+=(1,1)/\sqrt2$ 和 $f_-=(1,-1)/\sqrt2$ 后，给出两个坐标的边缘分布和独立性。求 $\mathbb E\|X\|^2$。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2**　在 $H=\ell^2$ 的标准基 $(e_n)$ 下，令 $u_n=2^{-n}$、$De_n=4^{-n}e_n$，定义 $Cx=Dx+\langle x,u\rangle u$。验证 $C$ 正迹类，求它的迹及高斯律 $\mathcal N_H(0,C)$ 的支集。用一列独立标准正态和另一个与这列独立的标准正态写出此律的表示，并计算第一、二坐标的协方差。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3**　设 $H,K$ 为实可分 Hilbert 空间，$T:H\to K$ 为有界线性算子，$b\in K$。若 $X\sim\mathcal N_H(m,C)$，证明 $TX+b$ 是高斯向量，求均值、协方差，并把支集写成由 $T$ 与 $(\ker C)^\perp$ 产生的闭仿射子空间。指出这里为什么不能删去闭包。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4**　设 $X\sim\mathcal N_H(m,C)$，正特征值为 $\lambda_j$。证明 $\|X-m\|^2$ 的方差是 $2\sum_j\lambda_j^2$，并给出它偏离 $\operatorname{tr}C$ 超过任意 $r>0$ 的概率上界。结论须包含零协方差。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5**　在实空间 $H=L^2(0,1)$ 中，令
$$
(Cf)(s)=\int_0^1[\min(s,t)-st]\,f(t)\,dt .
$$
证明 $C$ 是正迹类算子，求 $\mathcal N_H(0,C)$ 的级数表示和 $\mathbb E\|X\|_{L^2}^2$。可使用 Fourier 理论中的正弦正交归一基 $\sqrt2\sin(n\pi t)$；提示：先对连续 $f$ 把积分在 $t=s$ 分段，再求两次导数。这里的概率律只要求取值于 $L^2$，不要求固定时刻的点值有定义。

</div>
