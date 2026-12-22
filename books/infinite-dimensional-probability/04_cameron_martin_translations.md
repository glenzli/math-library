# 第四章　高斯测度的平移与 Cameron–Martin 空间

把平面上一个有正态密度的随机点向右挪一点，挪后的密度仍然处处为正。因而平移会改变某些事件的概率，却不会把原来的零概率事件变成正概率。无限维高斯向量也可以加上任意一个固定向量；但是，即使平移前后支集相同，两个概率律也可能分别把全部质量给了互不相交的集合。决定区别的不是移动的 Hilbert 范数，而是每次移动相对于该方向自身的波动有多大。

## 4.1 按各坐标的标准差计算位移

本章设 $H$ 为实可分 Hilbert 空间，$\mu=\mathcal N_H(0,C)$，$C$ 是第三章的正迹类算子。写 $M=(\ker C)^\perp$。取引理 3.5 中的正特征对 $(\lambda_j,e_j)$；它们在 $M$ 中构成正交归一基。记 $x_j=\langle x,e_j\rangle$，$h_j=\langle h,e_j\rangle$，其中 $x,h\in H$。所有按 $j$ 的求和只包含正特征值的坐标；若没有这样的坐标，和为零。

对每个 $h\in H$，记 $T_h(x)=x+h$，并定义平移律 $\mu_h=(T_h)_*\mu$，即 $\mu_h(A)=\mu(A-h)$，$A$ 为 $H$ 中任一 Borel 集。两个 Borel 概率律若有完全相同的零测集，称为等价，记作 $\nu\sim\mu$；若有 Borel 集 $A$ 使 $\mu(A)=1$ 且 $\nu(A)=0$，称为互相奇异，记作 $\nu\perp\mu$。奇异并不要求支集不相交。

**定义 4.1（Cameron–Martin 空间）。** 在 $H$ 中令 $C^{1/2}$ 在每条正特征方向 $e_j$ 上乘以 $\sqrt{\lambda_j}$，在 $\ker C$ 上为零。其谱展开在范数下收敛，因为所有 $\sqrt{\lambda_j}$ 都不超过 $\sqrt{\|C\|}$；在每个特征子空间上的作用都是标量乘法，所以定义与特征基的选择无关。称 $\mathcal H_C=C^{1/2}(H)$ 为该高斯律的 Cameron–Martin 空间。对 $h\in\mathcal H_C$，用 $\|h\|_C$ 表示满足 $C^{1/2}a=h$ 且 $a\in M$ 的唯一向量 $a$ 的 $H$ 范数。

**命题 4.2（加权坐标判据）。** 对每个 $h\in H$，
$$
h\in\mathcal H_C
\quad\Longleftrightarrow\quad
h\in M,\qquad \sum_j\frac{h_j^2}{\lambda_j}<\infty .
\tag{4.1}
$$
当 $h$ 属于此空间时，上面的和等于 $\|h\|_C^2$。$\mathcal H_C$ 按 $\|\cdot\|_C$ 是 Hilbert 空间，按原来的 $H$ 范数则在 $M$ 中稠密；当 $C$ 有无穷多个正特征值时，$\mathcal H_C\ne M$。

**证明。** 若 $C^{1/2}a=h$，则 $h\in M$ 且其坐标 $h_j=\sqrt{\lambda_j}\langle a,e_j\rangle$。去掉 $a$ 的核分量后仍是原像，又由各 $\lambda_j>0$，$M$ 中的原像只能是
$$
a=\sum_j \frac{h_j}{\sqrt{\lambda_j}}e_j .
$$
反过来，若式（4.1）的右端成立，这个展开按 Parseval 等式收敛到 $M$ 中的一点，并且 $C^{1/2}a=h$。因此 $C^{1/2}|_M$ 成为 $M$ 到 $\mathcal H_C$ 的等距线性双射，把 $M$ 的内积传过去即可；该内积记作 $\langle h,k\rangle_C=\sum_j h_jk_j/\lambda_j$。各 $e_j$ 均属于 $\mathcal H_C$，故稠密性成立。

若正特征值有无穷多个，由它们可求和，可选严格递增的下标 $j_k$ 使 $\lambda_{j_k}\le 2^{-k}$。于是 $h=\sum_{k\ge1}\sqrt{\lambda_{j_k}}e_{j_k}$ 属于 $M$，但式（4.1）的权重和是 $\sum_{k\ge1}1$，所以不属于 $\mathcal H_C$。有限秩时式（4.1）则表明 $\mathcal H_C=M$，秩为零时两者都是零空间。

## 4.2 有限投影的密度比

在 $\mu$ 下，坐标 $x_j$ 相互独立且服从 $\mathcal N(0,\lambda_j)$，由定理 3.6 的表示式可见。在 $\mu_h$ 下，第 $j$ 个坐标平移为 $\mathcal N(h_j,\lambda_j)$。若 $h\in M$，双方都集中在 $M$ 上，可以只研究这些正方差方向。

若至少有一个正特征值，取前 $N$ 个这样的坐标，它们构成非退化的有限维正态向量；若正特征值有限，$N$ 超过总数时按全部坐标计算。将一个方向的平移密度除以原密度，得到 $\exp((h_j/\lambda_j)x_j-h_j^2/(2\lambda_j))$。由有限坐标的独立性，相乘便得到
$$
S_N=\sum_{j\le N}\frac{h_j^2}{\lambda_j},\qquad
\ell_{h,N}(x)=\sum_{j\le N}\frac{h_j x_j}{\lambda_j},\qquad
L_N(x)=\exp\!\left(\ell_{h,N}(x)-\frac12S_N\right).
\tag{4.2}
$$
因而对只依赖前 $N$ 个坐标的 Borel 事件 $A\subseteq M$，有 $\mu_h(A)=\int_A L_N\,d\mu$。没有正特征值而 $h\in M$ 时，两律都是零向量处的点质量，密度比为 $1$。

## 4.3 无限坐标下：等价或奇异

**定理 4.3（Hilbert 高斯律的 Cameron–Martin 平移）。** 设 $H,\mu,C$ 如上，任取 $h\in H$。当 $h\in\mathcal H_C$ 时，$\mu_h\sim\mu$。此时 $\ell_{h,N}$ 在 $L^2(\mu)$ 中收敛到一个实随机变量 $\ell_h$，其律为 $\mathcal N(0,\|h\|_C^2)$，并且
$$
\frac{d\mu_h}{d\mu}(x)=
\exp\!\left(\ell_h(x)-\frac12\|h\|_C^2\right)
\quad\text{对 }\mu\text{ 几乎处处的 }x .
\tag{4.3}
$$
此式意为每个 Borel 事件下的 $\mu_h$ 概率都等于右侧密度对 $\mu$ 的积分。若 $h\notin\mathcal H_C$，则 $\mu_h\perp\mu$。

**证明。** 先设 $h\in\mathcal H_C$。由式（4.1）知 $h\in M$，且 $S_N$ 递增到 $S=\|h\|_C^2<\infty$。在 $\mu$ 下，$\ell_{h,N}$ 为中心正态，方差 $S_N$；第 $K$ 次截断与第 $N$ 次截断之差 $\ell_{h,K}-\ell_{h,N}$ 方差是 $S_K-S_N$（$K\ge N$）。因此这些部分和是 $L^2(\mu)$ 中的 Cauchy 序列，得到极限 $\ell_h$。$L^2$ 收敛还推出一阶平均误差趋于零，由 $|e^{itv}-e^{itw}|\le |t||v-w|$ 可把特征函数取到极限，式（3.1）及引理 3.2 给出所述的正态律。

标准正态指数矩为 $\mathbb E e^{tG}=e^{t^2/2}$，见第二章反例 2.10 的配方计算。对式（4.2）应用该公式，有
$$
\int L_N\,d\mu=1,\qquad \int L_N^2\,d\mu=e^{S_N}.
$$
对 $K\ge N$，把 $L_K$ 写成 $L_N$ 乘上只依赖后续坐标的因子。该因子独立于 $L_N$，期望为 $1$，故 $\int L_KL_N\,d\mu=e^{S_N}$，从而
$$
\|L_K-L_N\|_{L^2(\mu)}^2=e^{S_K}-e^{S_N}.
$$
所以 $L_N$ 也在 $L^2(\mu)$ 中收敛，记其极限为 $L$。可从两个 $L^2$ 收敛中选共同子列而得几乎处处收敛：沿子列让两个误差平方的和可求和，再用单调收敛，几乎处处的误差平方和有限。对子列取指数的极限，得 $L=\exp(\ell_h-S/2)>0$ 几乎处处。也有 $\int L\,d\mu=1$，因为 $L^2$ 收敛推出 $L^1$ 收敛。

若 $A\subseteq M$ 只依赖最前面有限个坐标，则取足够大的 $N$ 有 $\int_A L_N\,d\mu=\mu_h(A)$；由 $L^1$ 收敛得到 $\int_A L\,d\mu=\mu_h(A)$。由命题 1.5 的坐标生成和唯一性结论，两概率律在 $M$ 的 Borel 集上一致；有限维只需取全基。两律都集中在闭子空间 $M$，于是它们在 $H$ 的所有 Borel 集上一致。这里得到的是 $L\,d\mu=d\mu_h$；$L>0$ 几乎处处又说明二者有同样的零测集。

若 $h\notin M$，$M$ 和 $M+h$ 不相交，且分别具有 $\mu$ 和 $\mu_h$ 的全概率，所以两律互相奇异。剩下的情形为 $h\in M$ 而 $S_N\to+\infty$。选取严格递增的 $N_k$ 使 $S_{N_k}\ge k^2$。在 $\mu$ 下 $\ell_{h,N_k}(x)/S_{N_k}$ 的均值为 $0$；在 $\mu_h$ 下，因为 $\ell_{h,N_k}(x+h)=\ell_{h,N_k}(x)+S_{N_k}$，它的均值为 $1$。两种情形的方差都是 $1/S_{N_k}$。因而对任意 $\varepsilon>0$，每次偏离各自均值超过 $\varepsilon$ 的概率至多 $1/(k^2\varepsilon^2)$。从第 $m$ 次起出现这种偏差的总概率，不超过这个可求和序列的尾和，随 $m\to\infty$ 趋于零。再对 $\varepsilon=1,1/2,1/3,\ldots$ 取可数交，得到
$$
\frac{\ell_{h,N_k}(x)}{S_{N_k}}\longrightarrow
\begin{cases}
0&\mu\text{ 几乎处处},\\
1&\mu_h\text{ 几乎处处}.
\end{cases}
$$
取极限为零的集合，它是 Borel 集，具有 $\mu$ 全概率和 $\mu_h$ 零概率。这两种律的支集都等于 $M$，但它们是互相奇异的。

若原概率律是 $\mathcal N_H(m,C)$ 而不中心化，先用 $x\mapsto x-m$ 中心化。这样只需在式（4.3）中将 $\ell_h(x)$ 改为 $\ell_h(x-m)$，平移等价与奇异的条件不变。定理只比较协方差相同的两个高斯律；改变协方差不在此判据的范围内。

**例题 4.4（普通长度更短，仍可能奇异）。** 在 $\ell^2$ 上，令 $\lambda_j=4^{-j}$，比较 $h_j=4^{-j}$ 的平移和 $k_j=2^{-j-2}$ 的平移。

**解。** $\|h\|^2=\sum_j16^{-j}=1/15$，$\|k\|^2=\tfrac1{16}\sum_j4^{-j}=1/48$。更重要的是
$$
\sum_j\frac{h_j^2}{\lambda_j}=\sum_j4^{-j}=1/3,\qquad
\sum_j\frac{k_j^2}{\lambda_j}=\sum_j1/16=+\infty .
$$
因此 $\mu_h$ 等价于 $\mu$，$\mu_k$ 却与 $\mu$ 奇异。这里 $\|k\|<\|h\|$；把 $k$ 再乘任意小的正数，权重和仍然无穷，奇异性不变。两种平移与原律的支集始终都是整个 $\ell^2$。小的普通位移不等于小的高斯位移。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1**　设 $H=\mathbb R^3$ 且 $C=\operatorname{diag}(4,1,0)$。求 $\mathcal H_C$ 和其范数，写出 $h=(2,-1,0)$ 时的密度 $d\mu_h/d\mu$，并判断 $k=(0,0,10^{-6})$ 平移后的概率律与 $\mu$ 的关系。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2**　证明 $\mathcal H_C$ 是 $H$ 的 Borel 子集。若 $C$ 有无穷多个正特征值，证明 $\mu(\mathcal H_C)=0$；若只有有限个（包括零个），则求 $\mu(\mathcal H_C)$。解释这与 $\mathcal H_C$ 在 $M$ 中稠密是否矛盾。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3**　设 $H=\ell^2$ 且 $\lambda_j=4^{-j}$。令 $h_j=2^{-j}/j$。证明 $h\in\mathcal H_C$，但不存在 $b\in\ell^2$ 使 $\ell_h(x)=\langle x,b\rangle$ 对 $\mu$ 几乎处处成立。提示：将两边分别乘以 $x_j$ 再对 $\mu$ 取期望。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4**　对 $h,k\in\mathcal H_C$，记 $L_h=d\mu_h/d\mu$ 与 $L_k=d\mu_k/d\mu$。证明
$$
\int_H L_hL_k\,d\mu=e^{\langle h,k\rangle_C},\qquad
\|L_h-1\|_{L^2(\mu)}^2=e^{\|h\|_C^2}-1 .
$$
推导时说明有限坐标密度比的乘积可按何种方式取到极限。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5**　对 $H$ 上的概率律定义全变差距离 $d_{\mathrm{TV}}(\nu,\mu)=\sup_A|\nu(A)-\mu(A)|$，上确界取遍 Borel 集。令 $\Phi$ 为标准正态分布函数。证明对 $h\in\mathcal H_C$，
$$
d_{\mathrm{TV}}(\mu_h,\mu)=2\Phi\!\left(\|h\|_C/2\right)-1;
$$
对 $h\notin\mathcal H_C$，距离为 $1$。提示：在 $d\mu_h/d\mu>1$ 的集合上积分，利用 $\ell_{h,N}$ 在原律与平移律下的均值之差。

</div>
