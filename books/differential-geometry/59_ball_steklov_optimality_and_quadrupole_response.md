# 第五十九章　同样多的材料，为什么圆球的最低通量谱值最大

在体积固定的无权 Euclidean 区域中，首个正 Steklov 特征值在球上达到最大值。本章利用坐标函数的 Rayleigh 商、边界二阶矩的散度估计及径向积分比较，证明全局最优性及等号的唯一性；随后计算球的第一正谱簇受小幅形状变分时的一阶分裂。

## 59.1 用坐标函数得到全局上界

设 $D\subset\mathbb R^n$ 是有界连通开集，满足 $D=\operatorname{int}\overline D$，且闭包为带非空光滑边界的紧区域，$n\ge2$，取无权 Euclidean 度量。令 $\omega_n$ 为单位球体积，令 $R>0$ 由 $|D|=\omega_n R^n$ 确定。这里的 $\sigma_1(D)$ 是首个正 Steklov 特征值。

**定理。** $\sigma_1(D)\le 1/R$，且等号成立当且仅当 $D$ 是一个半径为 $R$ 的球。

**证明。** 平移区域，使边界面积质心在原点，即 $\int_{\partial D}x\,d\sigma=0$。逐个把坐标函数 $x_i$ 代入 (54.4) 的体能量版本，得到
$$
 \sigma_1(D)\int_{\partial D}x_i^2\,d\sigma
 \ \le\ \int_D|\nabla x_i|^2\,dx=|D|.
$$
若某一坐标函数的边界迹为零，相应不等式仍成立。对 $i=1,\ldots,n$ 求和，得到
$$
 \sigma_1(D)\int_{\partial D}|x|^2\,d\sigma\le n|D|.
 \tag{59.1}
$$
为得到边界二阶矩的下界，记 $r=|x|$。向量场 $r x$ 在原点也是 $C^1$ 的，因为其在原点的导数为零，且非零点处的导数范数至多为 $2r$。在 $x\ne0$ 处，其散度为 $(n+1)r$，由连续性可延至原点。由 $x\cdot \nu\le r$ 及散度公式可得
$$
 \int_{\partial D}|x|^2\,d\sigma
 \ge \int_{\partial D}r(x\cdot\nu)\,d\sigma
 =(n+1)\int_D r\,dx .
$$
该估计既不要求区域相对于原点为星形，也不要求原点位于区域内部。

以原点为中心取等体积球 $B_R$。差集 $D\setminus B_R$ 与 $B_R\setminus D$ 的体积相等，所以
$$
 \int_D r\,dx-\int_{B_R} r\,dx
 =\int_{D\setminus B_R}(r-R)\,dx
    +\int_{B_R\setminus D}(R-r)\,dx\ge0.
 \tag{59.2}
$$
极坐标计算 $(n+1)\int_{B_R}r\,dx=n\omega_nR^{n+1}$。代回 (59.1) 得所求上界。等号迫使 (59.2) 的两个非负积分都为零；除去零体积的球面，两个差集的体积必须为零。若 $D$ 含有球外点或球面点，由开性可找到正体积的球外区域；若 $B_R$ 中有点不属于 $D$，它要么不在 $\overline D$ 中，要么是 $D$ 的光滑边界点，两种情形下都可在球内找到正体积的区域不属于 $D$。这说明 $D=B_R$。反过来，球上 $\sigma_1=1/R$ 已在第五十四章算出。

等号的集合论步骤使用光滑区域的局部单侧性：任一边界点在适当的光滑局部坐标中有一侧开半球不属于区域。这样排除仅在零测度裂隙上与球不同的集合；没有额外的凸性或星形性假设。

## 59.2 虽然是极大值，一阶行为未必是横线

上述比较不要求区域接近球。为确定球在无穷小非对称变形下的各个谱分支的一阶变化，采用第五十八章的分裂矩阵。

令 $\Sigma=\partial B_R$、$A=|\Sigma|=n\omega_nR^{n-1}$，记 $\theta=x/R\in S^{n-1}$。首个正值 $\sigma=1/R$ 有重数 $n$，边界正交规范基可取 $z_i=\sqrt{n/A}\,\theta_i$。边界梯度是环境坐标梯度投影到切平面后除以 $R$；因此

归一化来自球面对称性：$\int_\Sigma\theta_i\theta_j\,d\sigma=(A/n)\delta_{ij}$；当 $i\ne j$ 时由反射得零，对角元相等且其和为 $A$。
$$
 \langle\nabla_\Sigma z_i,\nabla_\Sigma z_j\rangle
    =\frac{n}{A R^2}(\delta_{ij}-\theta_i\theta_j).
$$
又 $H=(n-1)/R$，所以 (58.4) 对法向速度 $\rho$ 给
$$
 C_{ij}=\frac n{A R^2}\left[
          \delta_{ij}\int_\Sigma\rho\,d\sigma
          -(n+1)\int_\Sigma\rho\theta_i\theta_j\,d\sigma\right].
 \tag{59.3}
$$
若一阶保体积，即 $\int_\Sigma\rho\,d\sigma=0$，则 $\operatorname{tr}C=0$，因为 $\sum_i\theta_i^2=1$。若 $C\ne0$，则既存在负特征值也存在正特征值。由 (58.2)，第一正特征值的右导数为负、左导数为正，故任一侧的充分小非零变形均使其下降，且其在零点不具有双侧导数。若 $C=0$，仅能判定一阶变化为零，不能推知区域仍为球。

此处的一阶保体积仅约束初速度的平均值。若要将任意时间的区域直接与原球作固定体积的全局比较，需要整个变形实际保持体积；上述非零一阶斜率的局部下降结论本身不要求后续体积严格不变。

在一阶保体积条件下，分裂矩阵由法向速度的二次角向分量确定。具体地，零均值条件下，矩阵为零当且仅当 $\rho$ 与每个 $\theta\mapsto\theta^{\mathsf T} S\theta$ 正交（$S$ 为任意实对称迹零矩阵，内积取边界面积积分）：$\int\rho\theta\theta^{\mathsf T}d\sigma$ 本身迹为零，若其与所有此类矩阵 $S$ 的迹配对均为零，则矩阵本身为零。

## 59.3 把球朝一个轴拉长时，最先掉下来的模式

取 $\rho=\theta_1^2-1/n$，其均值为零。反射对称性使 (59.3) 的非对角元都为零。令 $\mathbb E_\Sigma$ 表示边界面积归一平均，记 $M_4=\mathbb E_\Sigma\theta_1^4$、$M_{22}=\mathbb E_\Sigma\theta_1^2\theta_2^2$。旋转把 $\theta_1$ 的方向变为 $(\theta_1+\theta_2)/\sqrt2$，展开四次方，奇次项由反射消失，得到 $4M_4=2M_4+6M_{22}$。再对 $\theta_1^2\sum_k\theta_k^2=\theta_1^2$ 取平均，有 $M_4+(n-1)M_{22}=1/n$。所以
$$
 M_4=\frac3{n(n+2)},\qquad M_{22}=\frac1{n(n+2)}.
$$
代入 (59.3)，沿第一坐标轴的斜率为 $-2(n+1)(n-1)/[n(n+2)R^2]$，其余 $n-1$ 个坐标方向的斜率均为 $2(n+1)/[n(n+2)R^2]$。正向变形时，第一坐标轴上的模式对应最小斜率；反向变形时，最低分支来自其余方向。局部计算确定了导致谱值下降的模式，而第 59.1 节的全局不等式也适用于一阶矩阵为零的变形。

## 习题

<div data-mb-exercise="ch59-ex01">

**练习 59.1。** 由 $B_R$ 施加线性变形 $x_i\mapsto e^{c_i t}x_i$，其中 $\sum_{i=1}^n c_i=0$。核对体积始终不变；求分裂矩阵的全部特征值及最低谱值的左右导数。

</div>

<div data-mb-exercise="ch59-ex02">

**练习 59.2。** 若速度 $\rho$ 关于球心反对称，即 $\rho(-\theta)=-\rho(\theta)$，证明分裂矩阵为零。说明平移对应什么速度，为什么一般不能由一阶矩阵为零推断谱保持不变。

</div>

<div data-mb-exercise="ch59-ex03">

**练习 59.3。** 证明面积质心是 $a\mapsto\int_{\partial D}|x-a|^2\,d\sigma$ 的唯一极小点。解释为什么在不以它为中心时，直接使用坐标试探可能不满足 (54.4) 的约束。

</div>

<div data-mb-exercise="ch59-ex04">

**练习 59.4。** 在无权同心圆环域 $D=\{x\in\mathbb R^n:a<|x|<b\}$，$0<a<b$，用 (59.1) 给出含内外半径的 $\sigma_1(D)$ 上界。这个上界比等体积球的特征值小吗？

</div>

<div data-mb-exercise="ch59-ex05">

**练习 59.5。** 在边界质心处于原点的坐标中，给定 $\delta>0$，写 $q=|D\setminus B_{R+\delta}|$。证明 $\sigma_1(D)\le n|D|/[n\omega_nR^{n+1}+(n+1)\delta q]$。当 $q$ 为零时，这条改进能推出区域就是球吗？

</div>

[查看本章题解](SOLUTIONS.md#第五十九章)
