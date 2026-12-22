# 第五章　球面网与样本协方差的集中

第三章事先给定有限个方向，可以用并集界让它们同时保距。样本协方差面对的是另一种任务：数据到手后，任意方向都可以拿来量方差，不能预先列出所有要测的方向。能否仍只验有限个方向，却对整个球面作出保证？关键不是让网格无限细，而是让任意方向的误差可以从附近的检查方向和最大误差本身推出。

## 5.1 给无限方向找有限近邻

以下 $d\ge1$ 为整数，$\|\cdot\|_2$ 为 $\mathbb R^d$ 的欧氏范数，$S^{d-1}=\{u:\|u\|_2=1\}$。

**定义 5.1（球面 $\varepsilon$ 网）。** 对 $\varepsilon>0$，若有限集合 $\mathcal V\subset S^{d-1}$ 使任意 $u\in S^{d-1}$ 都能找到 $v\in\mathcal V$ 满足 $\|u-v\|_2\le\varepsilon$，就称 $\mathcal V$ 为一张 $\varepsilon$ 网。这里按欧氏距离邻近，不是按夹角定义。

**引理 5.2（体积控制网的大小）。** 对任意 $\varepsilon>0$，存在一张 $\varepsilon$ 网，大小不超过 $(1+2/\varepsilon)^d$。

**证明。** 从球面上任选一点，然后只要还有距现有所有点都大于 $\varepsilon$ 的点，就加入一个这样的点。若已经取了 $M$ 个点，以它们为中心、半径为 $\varepsilon/2$ 的开球两两不交，并全含在以原点为中心、半径为 $1+\varepsilon/2$ 的球内。将 $d$ 维 Lebesgue 体积相比，得到
$$
M(\varepsilon/2)^d\le (1+\varepsilon/2)^d ,
$$
其中约去了有限且为正的单位球体积。因而选择过程一定在有限步停止。停止的定义正是所有方向都在某个已选点的 $\varepsilon$ 邻域内。

**引理 5.3（用网估计对称矩阵）。** 设 $A$ 是实对称 $d\times d$ 矩阵，定义 $\|A\|_{\mathrm{op}}=\sup_{\|u\|_2=1}\|Au\|_2$。若 $0<\varepsilon<1/2$ 且 $\mathcal V$ 是一张 $\varepsilon$ 网，则
$$
\|A\|_{\mathrm{op}}
\le \frac{1}{1-2\varepsilon}\max_{v\in\mathcal V}|v^{\mathsf T}Av|.
\tag{5.1}
$$

**证明。** 有限维实对称矩阵的正交对角化给出 $\|A\|_{\mathrm{op}}=\max_{\|u\|_2=1}|u^{\mathsf T}Au|$：两侧都等于特征值绝对值的最大值。令 $u$ 达到右侧的最大值，取距它不超过 $\varepsilon$ 的 $v\in\mathcal V$。由
$$
u^{\mathsf T}Au-v^{\mathsf T}Av=(u-v)^{\mathsf T}Au+v^{\mathsf T}A(u-v),
$$
两个误差项之和的绝对值至多 $2\varepsilon\|A\|_{\mathrm{op}}$。于是 $\|A\|_{\mathrm{op}}\le\max_{v\in\mathcal V}|v^{\mathsf T}Av|+2\varepsilon\|A\|_{\mathrm{op}}$。把最后一项移到左边，得到式（5.1）。

取 $\varepsilon=1/4$ 已经够用，倍数只有 $2$，而网的大小至多 $9^d$。有限个方向不是用来报告近似的最大方向，而是把所有方向上的最大误差压回自身一个较小的倍数。

## 5.2 每条方向的方差放在同一张图里

**定义 5.4（按方向控制的次高斯向量）。** 设 $X$ 是中心化实随机向量，取值于 $\mathbb R^d$。若所有单位向量 $v$ 的投影 $\langle X,v\rangle$ 都满足定义 4.1，且皆可用同一个有限上界尺度 $K$，则称 $X$ 的单位方向次高斯尺度不超过 $K$。中心化指每个坐标都可积且期望为零。这里不假设不同坐标独立；但只检查标准基上的 $d$ 个方向并不符合这一定义。

令 $\Sigma=\mathbb E(XX^{\mathsf T})$，其各项有限：坐标二阶矩由命题 4.2 控制，不同坐标的乘积由 Cauchy–Schwarz 控制。于是 $v^{\mathsf T}\Sigma v=\mathbb E\langle X,v\rangle^2$。下文从独立同分布的样本 $X_1,\ldots,X_n$ 出发，假定总体均值零已知，使用
$$
\widehat\Sigma=\frac1n\sum_{i=1}^n X_iX_i^{\mathsf T}
$$
作为样本二阶矩。若均值由同一份样本来估计，会多一个校正项，见练习 5.2。

**定理 5.5（样本协方差的算子范数集中）。** 设 $X_1,\ldots,X_n$ 是上述 $X$ 的独立样本，$n\ge1$，且单位方向次高斯尺度不超过 $K>0$。记 $b_*=8K^2$。对每个 $u>0$，
$$
\Pr\!\left(\|\widehat\Sigma-\Sigma\|_{\mathrm{op}}\ge2u\right)
\le \min\!\left(1,\ 2\cdot 9^d
 \exp\!\left[-\frac{n u^2}{2(2b_*^2+b_*u)}\right]\right).
\tag{5.2}
$$
给定 $0<\delta<1$，令 $z=d\log9+\log(2/\delta)$。则以至少 $1-\delta$ 的概率，
$$
\|\widehat\Sigma-\Sigma\|_{\mathrm{op}}
\le 32K^2\left(\sqrt{\frac zn}+\frac zn\right).
\tag{5.3}
$$
若单位方向尺度可取零，则 $X=0$ 几乎必然，两个矩阵也都是零。

**证明。** 固定一个单位向量 $v$，令 $Z_i=\langle X_i,v\rangle$。各 $Z_i$ 相互独立并有次高斯尺度 $K$，所以式（4.5）给出
$$
\Pr\bigl(|v^{\mathsf T}(\widehat\Sigma-\Sigma)v|\ge u\bigr)
\le 2\exp\!\left[-\frac{nu^2}{2(2b_*^2+b_*u)}\right].
$$
按引理 5.2，预先选一张大小不超过 $9^d$ 的 $1/4$ 网，并对每个网点使用上式。由引理 5.3，若矩阵差的算子范数至少为 $2u$，必有网点的二次型绝对值至少为 $u$。取这些事件的并集界即得式（5.2）。不同方向的事件依赖于同一批样本，这一步不要求它们独立。

为了把指数至少做到 $z$，令 $\tau=z/n$，取 $u=2b_*(\sqrt{\tau}+\tau)$。直接展开，
$$
u^2-2\tau b_*u-4\tau b_*^2=4b_*^2\tau^{3/2}\ge0.
$$
故 $nu^2/[2(2b_*^2+b_*u)]\ge z$。代入所得失败概率不超过 $2\cdot9^d e^{-z}=\delta$，且 $2u=32K^2(\sqrt\tau+\tau)$，即式（5.3）。若 $K=0$，用命题 4.2 分别作用于各坐标即可。

由引理 5.3 证明中的谱范数表达，式（5.3）保证所有单位方向的样本方差同时接近总体方差，包括在看过样本后才选的主方向。这是**绝对**误差界；如果总体在某方向上的方差很小，并不保证该方向有同样小的**相对**误差。

**例题 5.6（方差已知为一，矩阵仍有随机误差）。** 设 $X=(\varepsilon_1,\ldots,\varepsilon_d)$，各坐标相互独立且等概率取 $\pm1$。给定 $\epsilon,\delta\in(0,1)$。求 $\Sigma$，并给出一个足以保证 $\|\widehat\Sigma-\Sigma\|_{\mathrm{op}}\le\epsilon$ 的样本量，成功概率要求至少 $1-\delta$。

**解。** 每个坐标中心化且方差为 $1$，不同坐标的乘积期望为零，所以 $\Sigma=I_d$。由 Hoeffding 引理，单个符号变量尺度为 $1$；对单位方向 $v$ 用命题 4.2，$\sum_j v_j\varepsilon_j$ 的尺度为 $(\sum_j v_j^2)^{1/2}=1$。由定理 5.5，设 $z=d\log9+\log(2/\delta)$，只要
$$
n\ge \left\lceil\frac{4096z}{\epsilon^2}\right\rceil,
$$
就有 $\sqrt{z/n}\le\epsilon/64<1$，从而 $32(\sqrt{z/n}+z/n)\le64\sqrt{z/n}\le\epsilon$。这只是使用该尾界得到的一个充分样本量，不是最小样本量。这个例子中样本协方差的对角线始终精确等于 $1$；估计误差来自有限样本下不同坐标的交叉项没有刚好抵消。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1**　设 $A$ 为任意实 $d_1\times d_2$ 矩阵，不要求对称。分别在 $S^{d_1-1}$ 和 $S^{d_2-1}$ 上取 $\varepsilon_1$ 网 $\mathcal V_1$、$\varepsilon_2$ 网 $\mathcal V_2$，其中 $\varepsilon_1+\varepsilon_2<1$。证明
$$
\|A\|_{\mathrm{op}}\le
(1-\varepsilon_1-\varepsilon_2)^{-1}\max_{u\in\mathcal V_1,\,v\in\mathcal V_2}|u^{\mathsf T}Av|.
$$
说明为何此时用两个球面的网，而不是仅用式（5.1）的二次型。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2**　在定理 5.5 的假设下，令 $\bar X=n^{-1}\sum_i X_i$，并令 $\widetilde\Sigma=n^{-1}\sum_i(X_i-\bar X)(X_i-\bar X)^{\mathsf T}$。用一张 $1/2$ 网证明 $\Pr(\|\bar X\|_2\ge r)\le 2\cdot5^d e^{-n r^2/(8K^2)}$ 对每个 $r>0$ 成立。再结合式（5.3），给出至少 $1-\delta$ 置信度下 $\|\widetilde\Sigma-\Sigma\|_{\mathrm{op}}$ 的明示上界。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3**　设 $\Sigma$ 是正定矩阵，最小特征值为 $\lambda_{\min}(\Sigma)>0$。当 $n<d$ 时，证明无论 $X_1,\ldots,X_n$ 取何值，都有 $\|\widehat\Sigma-\Sigma\|_{\mathrm{op}}\ge\lambda_{\min}(\Sigma)$。若改用练习 5.2 的 $\widetilde\Sigma$，结论对哪些 $n$ 仍必然成立？

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4**　设 $d\ge2$，$J$ 在 $1,\ldots,d$ 上均匀分布，$\varepsilon$ 与 $J$ 独立且等概率取 $\pm1$，$X=\sqrt d\,\varepsilon e_J$，$e_j$ 为标准基。证明 $\Sigma=I_d$，并用次高斯尾界给出任何共同次高斯尺度 $K$ 的一个下界。对 $n=d$ 个独立样本，精确计算 $\Pr(\|\widehat\Sigma-I_d\|_{\mathrm{op}}\ge1)$。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5**　设中心化 $Z\in\mathbb R^r$ 满足 $\mathbb E ZZ^{\mathsf T}=I_r$，且单位方向次高斯尺度不超过 $K>0$。令确定性矩阵 $B$ 为 $d\times r$，$X=BZ$。用定理 5.5 证明，对 $n$ 个独立样本的 $\widehat\Sigma_X$，以至少 $1-\delta$ 的概率有
$$
\|\widehat\Sigma_X-\Sigma_X\|_{\mathrm{op}}
\le32K^2\|BB^{\mathsf T}\|_{\mathrm{op}}
\left(\sqrt{\frac{r\log9+\log(2/\delta)}{n}}+
\frac{r\log9+\log(2/\delta)}{n}\right).
$$
解释这里的维数为何可以用 $r$ 而非 $d$，以及结论是否要求 $B$ 可逆。

</div>
