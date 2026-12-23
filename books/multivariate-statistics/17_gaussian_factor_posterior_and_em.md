# 第十七章　因子没有测到，怎样在拟合中把它的波动算进去

一组仪表已经读出了几个数。如果知道各台仪表的误差和载荷，可以回头估一估共同因子当时在哪里，也可以预测一台漏读仪表本应显示多少。不过，用同一批数据学习载荷时，不能把估出来的因子当作真的测量值：它在给定读数后仍有不确定性。本章把这个条件方差准确算出，再把它送进高斯因子模型的极大似然迭代。

## 17.1　给定读数后，用配方求完整的因子分布

沿用[第十六章](16_gaussian_factor_identifiability_and_tetrads.md)的模型，均值已知为零，$\Psi$ 为正对角阵。固定参数 $(\Lambda,\Psi)$ 与一次观测 $y$。因子 $f$ 的条件密度正比于
$$
\exp\!\left(-\frac12[f^{\mathsf T}f+
   (y-\Lambda f)^{\mathsf T}\Psi^{-1}(y-\Lambda f)]\right).
$$
将括号展开，对 $f$ 配方，得到
$$
F\mid Y=y\sim N\bigl(m(y),V\bigr),\qquad
V=(I_r+\Lambda^{\mathsf T}\Psi^{-1}\Lambda)^{-1},\qquad
m(y)=V\Lambda^{\mathsf T}\Psi^{-1}y .
\tag{17.1}
$$
数据更可靠的坐标（较小的 $\psi_i$）有更大的精度权重；因子的标准高斯先验贡献了 $I_r$。配方所需逆矩阵只在因子空间中计算。等价地 $m(y)=\Lambda^{\mathsf T}\Sigma^{-1}y$，可将这个表达式乘以 $V^{-1}$，再代入 $\Sigma=\Psi+\Lambda\Lambda^{\mathsf T}$ 验证。

若只观察部分坐标，用对应的载荷行与误差对角项计算 $m_o,V_o$。未观测坐标的误差独立于已观测误差和因子；因此它们在条件下的预测均值是 $\Lambda_{\rm miss}m_o$，预测协方差是 $\Psi_{\rm miss}+\Lambda_{\rm miss}V_o\Lambda_{\rm miss}^{\mathsf T}$。只把因子后验均值代回模型可以得到中心，但会漏掉第二个不确定性来源。

## 17.2　先预测看不见的二阶矩，再更新参数

给 $n$ 个独立的完整观测 $y_1,\ldots,y_n$，设当前参数为 $(\Lambda_{\rm old},\Psi_{\rm old})$。用 (17.1) 得到共同的 $V$ 和各条 $m_i=m(y_i)$。用于迭代的另一张表是
$$
S_i=\mathbb E_{\rm old}(F_iF_i^{\mathsf T}\mid y_i)=V+m_im_i^{\mathsf T}.
$$
这里不能只存 $m_i m_i^{\mathsf T}$；那样等于假装看不见的因子没有任何条件方差。EM 的 E 步是按旧参数取这些条件期望，M 步则用它们最大化候选参数下的完整数据对数似然的条件均值。因子的先验密度与候选参数无关，所以目标（略去常数）为
$$
Q(\Lambda,\Psi)
=-\frac n2\log\det\Psi
-\frac12\sum_i\mathbb E_{\rm old}
 [(y_i-\Lambda F_i)^{\mathsf T}\Psi^{-1}(y_i-\Lambda F_i)\mid y_i].
$$
写 $\lambda_j^{\mathsf T}$ 为 $\Lambda$ 的第 $j$ 行。因为 $\Psi$ 对角，固定任一正的 $\Psi$ 时，每行独立地最小化
$$
R_j(\lambda_j)=\sum_i
 \bigl(y_{ij}^2-2y_{ij}\lambda_j^{\mathsf T}m_i
       +\lambda_j^{\mathsf T}S_i\lambda_j\bigr).
$$
$\sum_iS_i$ 严格正定（$nV$ 本身正定），所以行最优解唯一，且不依赖固定的 $\Psi$。叠起各行、再对每个新误差方差求一元最优值，得到
$$
\Lambda_{\rm new}=\left(\sum_i y_i m_i^{\mathsf T}\right)
                  \left(\sum_i S_i\right)^{-1},
\qquad
\psi_{j,{\rm new}}=\frac{R_j(\lambda_{j,{\rm new}})}n .
\tag{17.2}
$$
后一式来自最大化 $-\frac n2\log\psi_j-R_j/(2\psi_j)$。若该观测坐标并非所有读数都为零，$R_j>0$：它是 $\sum_i (y_{ij}-\lambda_j^{\mathsf T}m_i)^2+n\lambda_j^{\mathsf T}V\lambda_j$，要为零必须同时有 $\lambda_j=0$ 和该行所有读数为零。若一整行确实都为零，形式更新会落到零方差边界，而正方差模型中的该步没有有限最大值；不能只接受一次“把零填进协方差”的程序结果。

## 17.3　似然不降，不等于找到了唯一因子

设当前参数为 $\eta$、候选为 $\eta'$。对固定实际观测 $y$，
$$
\log p_{\eta'}(y)-\log p_\eta(y)
=\log\mathbb E_{\eta(F\mid y)}
 \left[\frac{p_{\eta'}(y,F)}{p_\eta(y,F)}\right]
\ge \mathbb E_{\eta(F\mid y)}
 \left[\log p_{\eta'}(y,F)-\log p_\eta(y,F)\right].
$$
等式是把旧后验密度乘进去再积分，不等式是 Jensen。不等式对每条数据求和，所以如果 M 步使 $Q$ 不降，观测对数似然也不降。这是普通内点迭代的核对条件，不是全局最优性或可辨识性的证明。尤其当载荷换作 $\Lambda O$ 时，条件因子的坐标也会随之旋转；同一张观测协方差可以对应不同的载荷表。此类更新的早期推导见 [Rubin 与 Thayer](https://doi.org/10.1007/BF02293851)（1982）。

## 习题

<div data-mb-exercise="ch17-ex01">

**17.1** 只有一个因子，两项载荷为 $(1,2)^{\mathsf T}$，$\Psi=\operatorname{diag}(1,2)$。若两项读数为 $y=(2,-1)^{\mathsf T}$，求因子的条件均值、方差和二阶矩。

</div>

<div data-mb-exercise="ch17-ex02">

**17.2** 沿用 17.1，但只看到了第一个坐标的读数二。求因子条件均值、方差，再求第二个读数的条件均值和方差。

</div>

<div data-mb-exercise="ch17-ex03">

**17.3** 一个观测坐标、一个因子，旧载荷为一，旧误差方差为一，观测是 $1,-1$。算一次 EM 的载荷、误差方差和新的观测方差，用这一维高斯似然核对它是否提高。

</div>

<div data-mb-exercise="ch17-ex04">

**17.4** 给定任意内点旧参数，若某一观测坐标的全部读数都为零，求 M 步使该行期望残差最小的载荷取值，并说明为什么在要求误差方差严格为正时不能完成这一行的最大化。

</div>

<div data-mb-exercise="ch17-ex05">

**17.5** 若以正交矩阵 $O$ 将载荷从 $\Lambda$ 换为 $\Lambda O$，推导 $m(y),V$ 在新坐标中的表达，验证共同信号的条件均值不变。

</div>
