# 第二章　用信息行列式得到有限估计

一份简短的试验表若只记录了三次成功，普通逻辑回归的截距会不断增大。把系数推得很远时，每次试验的拟合概率都越来越接近一，曲线在这些位置也越来越平。Firth 方法利用这部分曲率来调整拟合准则。只含截距时，可以直接看出调整相当于加上半次成功和半次失败。

## 2.1　大系数使信息行列式衰减

沿用[第一章](01_separation_and_finite_mle.md)的固定设计、二元响应和记号。假设 $X$ 满列秩。因为对数似然的负 Hessian 不随响应 $y$ 而变，其条件期望也相同，故费舍尔信息矩阵为
$$
I(\beta)=X^{\mathsf T}W(\beta)X.
$$
它在每个有限参数处正定。Firth 方法在逻辑回归里最大化下面这个光滑的惩罚目标
$$
\ell_{\rm F}(\beta)=\ell(\beta)+\tfrac12\log\det I(\beta).
\tag{2.1}
$$
在正则模型的渐近展开中，得分修正旨在消除参数估计的一阶偏差项。这里分析的是固定设计的有限样本目标（2.1）。[Firth（1993）](https://doi.org/10.1093/biomet/80.1.27)

**定理 2.1（满秩设计的有限性）。** 存在只依赖于 $X$ 的常数 $A,\kappa>0$，使所有 $\beta$ 都满足 $\det I(\beta)\le A\exp(-\kappa\|\beta\|)$。因此 $\ell_{\rm F}$ 在有限处取得全局最大值，对完全分离和准完全分离也成立。

**证明。** 对 $W^{1/2}X$ 用 Cauchy–Binet 公式，将其 Gram 矩阵的行列式展开为
$$
\det I(\beta)=
\sum_{J\subseteq\{1,\ldots,n\},\ |J|=d}
(\det X_J)^2\prod_{i\in J}w_i(\beta).
\tag{2.2}
$$
这里 $X_J$ 取 $X$ 中由 $J$ 指定的 $d$ 行。只需考虑 $\det X_J\ne0$ 的项，且满列秩保证至少有一项。对每个这样的 $J$，连续函数 $u\mapsto \max_{i\in J}|x_i^{\mathsf T}u|$ 在单位球面上有正的最小值 $\kappa_J$。其最小值为正是因为 $X_J$ 可逆，它的各行不可能同时与某个单位向量正交。取有限个 $\kappa_J$ 的最小值 $\kappa>0$。

令 $\eta_i=x_i^{\mathsf T}\beta$，直接写出 $w_i=e^{-|\eta_i|}/(1+e^{-|\eta_i|})^2$，得 $w_i\le e^{-|\eta_i|}$，并且 $w_i\le1/4$。从每个非零项所对应的 $J$ 中取一个使 $|\eta_i|$ 最大的行，便有 $|\eta_i|\ge\kappa\|\beta\|$。用指数界估计这个因子，用 $1/4$ 估计其余因子，得到
$$
\det I(\beta)\le
4^{1-d}\!\left(\sum_{|J|=d}(\det X_J)^2\right)
\exp(-\kappa\|\beta\|).
$$
括号乘以前面的常数就是所需的 $A$。由于 $\ell(\beta)\le0$，式（2.1）至多为 $\tfrac12\log A-\tfrac12\kappa\|\beta\|$，在无穷远趋于负无穷。结合连续性与闭球的紧性可知，全局最大值在某个有限参数处取得。

## 2.2　调整得分中的杠杆

定义 $h_i=w_i x_i^{\mathsf T}I^{-1}x_i$。这些 $h_i$ 是矩阵
$$
H=W^{1/2}X I^{-1}X^{\mathsf T}W^{1/2}
$$
的对角元。因为 $H$ 是到 $W^{1/2}X$ 的列空间的正交投影，有 $0\le h_i\le1$ 且 $\sum_i h_i=d$。

**命题 2.2（调整得分）。** 对每个有限参数 $\beta$，
$$
\nabla\ell_{\rm F}(\beta)=
\sum_{i=1}^n x_i\left[y_i-\pi_i+h_i\bigl(\tfrac12-\pi_i\bigr)\right].
\tag{2.3}
$$
任何全局最大点都满足调整得分为零。

**证明。** 对矩阵行列式用微分恒等式 $\mathrm d\log\det I=\operatorname{tr}(I^{-1}\mathrm d I)$。为看到这一步，将 $I+tB$ 写成 $I(I_d+tI^{-1}B)$，再用 $\det(I_d+tM)=1+t\operatorname{tr}(M)+O(t^2)$，其中 $I_d$ 是单位矩阵。对第 $j$ 个参数分量求导，得到
$$
\frac{\partial w_i}{\partial\beta_j}
=w_i(1-2\pi_i)x_{ij},\qquad
\frac{\partial I}{\partial\beta_j}
=\sum_i w_i(1-2\pi_i)x_{ij} x_i x_i^{\mathsf T}.
$$
将第二式代入迹，使用 $\operatorname{tr}(I^{-1}x_i x_i^{\mathsf T})=x_i^{\mathsf T}I^{-1}x_i$。再乘以 $\tfrac12$、加上普通得分 $X^{\mathsf T}(y-\pi)$，就得到（2.3）。有限最大点位于开放参数空间 $\mathbb R^d$ 内，故其梯度为零。

对于每次响应，修正项的大小由当前的 $h_i$ 决定，方向由 $\pi_i$ 在 $1/2$ 的哪一侧决定。一般设计的 $h_i$ 会随参数变化。练习 2.5 展示了惩罚目标在某处具有正曲率的例子。求得一个调整得分的零点以后，仍需检验它是否最大化目标。

## 2.3　只拟合截距时的半次计数

**推论 2.3（截距模型）。** 若 $x_i=1$，共有 $s=\sum_i y_i$ 次成功，则唯一的 Firth 拟合概率和截距分别为
$$
\widehat\pi_{\rm F}=\frac{s+1/2}{n+1},\qquad
\widehat\beta_{\rm F}=\log\frac{s+1/2}{n-s+1/2}.
\tag{2.4}
$$

**证明。** 共同概率为 $\pi$，信息为 $n\pi(1-\pi)$。因此以概率 $\pi\in(0,1)$ 表示（2.1），除去与参数无关的常数，得到
$$
(s+\tfrac12)\log\pi+(n-s+\tfrac12)\log(1-\pi).
$$
两个系数均为正，所以它对 $\pi$ 严格凹，且在两端都趋于负无穷。一阶导数为零给出（2.4），因为截距与 $\pi$ 之间一一对应。也可在（2.3）中代入 $h_i=1/n$，得到调整得分 $s+1/2-(n+1)\pi$。

例如三个响应都是 $1$ 时，（2.4）给出拟合概率 $7/8$、截距 $\log7$。半次计数的直接计算依赖这一设计的结构。加入任意协变量后，需按（2.1）或（2.3）计算整个模型。

## 习题

<div data-mb-exercise="logistic-separation-02-half-count">

**练习 2.1。** 只拟合截距，$n=4$。分别求全部失败、一次成功时的 Firth 概率和截距。若四次独立试验的真实成功概率是 $p$，求 $\widehat\pi_{\rm F}$ 的期望以及相对于 $p$ 的偏差。

</div>

<div data-mb-exercise="logistic-separation-02-saturated">

**练习 2.2。** A、B 两组分别用设计行 $(1,0)$、$(0,1)$，两个系数各给一组的对数胜算。A 组两次均失败，B 组四次中三次成功。写出信息矩阵并求两个 Firth 拟合概率及 B 组与 A 组的对数胜算之差。

</div>

<div data-mb-exercise="logistic-separation-02-change-basis">

**练习 2.3。** 设 $M$ 是可逆的 $d$ 阶实矩阵，取新设计 $\widetilde X=XM$，同一线性预测对应 $\beta=M\widetilde\beta$。证明两个惩罚目标只相差一个常数，给出新旧最大点集合的关系，并证明每个 $h_i$ 保持相同。

</div>

<div data-mb-exercise="logistic-separation-02-score">

**练习 2.4。** 取 $x_i=(1,z_i)^{\mathsf T}$，$z=(-1,0,1)$、$y=(0,0,1)$。在 $\beta=(0,\log2)^{\mathsf T}$，计算三个 $h_i$、普通得分和调整得分。

</div>

<div data-mb-exercise="logistic-separation-02-nonconcavity">

**练习 2.5。** 一维无截距设计取 $x_1=1,x_2=4$，响应 $y=(0,1)$。在 $\beta=\log3$ 证明 $\ell_{\rm F}''(\beta)>0$。可以把信息写成 $I=I_1+I_2$，其中 $I_i=x_i^2w_i$，分别计算 $\log I_i$ 的斜率与曲率，再用 $I_i/I$ 加权求出 $\log I$ 的二阶导数。

</div>
