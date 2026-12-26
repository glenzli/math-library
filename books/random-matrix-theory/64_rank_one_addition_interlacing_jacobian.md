# 第六十四章　秩一增量后的全部谱点：从交错反推出方向权重

第三章的秩一扰动方程曾用来判断某个外点的位置，而这里关心全部特征值在有限阶时的共同变化。给定原谱，正的秩一扰动产生一组严格交错的新谱。反过来，只要新谱具有这种交错，且迹的增量符合要求，就可以从简单的残数公式恢复各原特征方向上的扰动权重。于是方向的随机性可以直接换成新谱的条件密度。

## 64.1　严格交错与正残数

设 $n\ge2$，$A$ 为实对称或复 Hermitian 矩阵，有简单谱 $\lambda_1<\cdots<\lambda_n$。在其正交特征基下写扰动向量 $v$，并令 $t_i=|v_i|^2>0$。考虑 $A+vv^*$ 的有序谱 $\mu$。以下星号在实情形理解为转置。记
$$
P_\lambda(z)=\prod_i(z-\lambda_i),\qquad
P_\mu(z)=\prod_i(z-\mu_i),\qquad
\Delta(\lambda)=\prod_{i<j}(\lambda_j-\lambda_i).
$$

**命题 64.1（正权向量与交错新谱的双射）。** 从 $t_i>0$ 得到的 $\mu$ 满足
$$
\lambda_1<\mu_1<\lambda_2<\mu_2<\cdots<\lambda_n<\mu_n.
\tag{64.1}
$$
反过来，每个满足 (64.1) 的 $\mu$ 唯一对应一组正权
$$
t_i=-\frac{P_\mu(\lambda_i)}{P_\lambda'(\lambda_i)},
\qquad
\sum_i t_i=\sum_i(\mu_i-\lambda_i).
\tag{64.2}
$$

**证明。** 对 $z\notin\{\lambda_i\}$，秩一行列式恒等式给
$$
\frac{P_\mu(z)}{P_\lambda(z)}=1-v^*(zI-A)^{-1}v
=1-\sum_i\frac{t_i}{z-\lambda_i}.
$$
右边在每个极点间隙的导数为 $\sum_i t_i/(z-\lambda_i)^2>0$。在 $(\lambda_i,\lambda_{i+1})$ 上，右端由负无穷增到正无穷，故有唯一零；在 $(\lambda_n,\infty)$ 上，则由负无穷增到一，亦有唯一零。这样已得到 $n$ 个不同的根，证明交错。

若反过来先给满足 (64.1) 的 $\mu$，则 $P_\mu(\lambda_i)$ 与 $P_\lambda'(\lambda_i)$ 的符号相反（前者有 $n-i+1$ 个负因子，后者有 $n-i$ 个）。式 (64.2) 因此给正权。对给定的两个首一多项式之比作部分分式分解，各极点为简单极点，残数正是 $-t_i$；去掉极点部分后余下的多项式为常数一。于是该比值等于前一段的秩一行列式比，说明这组权实现了指定新谱。残数的唯一性给权重的唯一性。最后比较首一多项式比值在无穷远处的 $1/z$ 系数（或直接取矩阵迹）得迹增量式。证毕。

若总扰动强度固定为 $\theta>0$，可写 $t_i=\theta w_i$，其中 $w_i>0,\sum_iw_i=1$。此时新谱限制在超平面 $\sum_i\mu_i=\sum_i\lambda_i+\theta$ 上，$\mu_n$ 可以从其他 $n-1$ 个坐标恢复。

## 64.2　从有序根到残数的体积

**引理 64.2（交错坐标的 Jacobian）。** 在 (64.1) 的开区域中，
$$
\left|\det\frac{\partial(t_1,\ldots,t_n)}{\partial(\mu_1,\ldots,\mu_n)}\right|
=\frac{\Delta(\mu)}{\Delta(\lambda)}.
\tag{64.3}
$$
若固定总强度为 $\theta>0$，并分别用 $w_1,\ldots,w_{n-1}$ 和 $\mu_1,\ldots,\mu_{n-1}$ 作超平面自由坐标，则
$$
\left|\det\frac{\partial(w_1,\ldots,w_{n-1})}{\partial(\mu_1,\ldots,\mu_{n-1})}\right|_{\theta\ \mathrm{fixed}}
=\theta^{-(n-1)}\frac{\Delta(\mu)}{\Delta(\lambda)}.
\tag{64.4}
$$

**证明。** 由 (64.2)，$\partial_{\mu_j}t_i=t_i/(\mu_j-\lambda_i)$。Cauchy 行列式的绝对值为
$$
\left|\det\left[\frac1{\mu_j-\lambda_i}\right]_{i,j=1}^n\right|
=\frac{\Delta(\lambda)\Delta(\mu)}{\prod_{i,j}|\mu_j-\lambda_i|}.
$$
可直接验证：乘上共同分母 $\prod_{ij}(\mu_j-\lambda_i)$，所得多项式分别对两组变量交错，总次数恰为 $n(n-1)$，于是必是两个 Vandermonde 的常数倍。令各 $\mu_i$ 逐个趋到对应 $\lambda_i$，取简单极点的对角配对项；绝对常数为一。又 $\prod_i|P_\lambda'(\lambda_i)|=\Delta(\lambda)^2$，故 $\prod_i t_i=\prod_{ij}|\mu_j-\lambda_i|/\Delta(\lambda)^2$。将两式相乘得到 (64.3)。

对固定强度的情形，先分别以最后一坐标替换成 $\sum_i t_i$、$\sum_i\mu_i-\sum_i\lambda_i$，两个线性坐标变换的绝对 Jacobian 均为一。由 (64.2) 这两个新坐标都等于 $\theta$，沿该行展开 Jacobian 便得到固定 $\theta$ 时 $(t_i)_{i<n}$ 的变换因子仍为 (64.3)。最后由 $w_i=t_i/\theta$ 乘上 $\theta^{-(n-1)}$ 得所求。证毕。

## 64.3　Dirichlet 方向怎样给出新谱密度

**定理 64.3（固定强度的条件密度）。** 若 $w$ 服从所有参数为 $\kappa>0$ 的 Dirichlet 分布、$\theta>0$ 固定，则在严格交错且迹增量为 $\theta$ 的区域内，$\mu$ 关于自由坐标 $d\mu_1\cdots d\mu_{n-1}$ 的密度为
$$
\frac{\Gamma(n\kappa)}{\Gamma(\kappa)^n}\,
\theta^{1-n\kappa}
\frac{\Delta(\mu)}{\Delta(\lambda)^{2\kappa-1}}
\prod_{i,j}|\mu_j-\lambda_i|^{\kappa-1}.
\tag{64.5}
$$
区间外密度为零。特别地，独立均匀复球面方向的平方权对应 $\kappa=1$，密度化为
$$
\frac{(n-1)!}{\theta^{n-1}}\frac{\Delta(\mu)}{\Delta(\lambda)}.
$$

**证明。** Dirichlet 密度是 $\Gamma(n\kappa)\prod_i w_i^{\kappa-1}/\Gamma(\kappa)^n$。由命题 64.1 的正权双射与 (64.4) 的非零 Jacobian 可作光滑换元。将 $\prod_i w_i=\theta^{-n}\prod_{ij}|\mu_j-\lambda_i|/\Delta(\lambda)^2$ 乘方并代入，然后乘 Jacobian，即得 (64.5)。归一性来自原概率密度。复球面的平方权为归一化的独立指数变量（第二十八章），即参数一的 Dirichlet。证毕。

当 $\theta=0$ 时没有扰动，上面的坐标区域退化，不能在 (64.5) 中直接带入零。这里只使用严格正权和简单原谱；权重为零或原谱重根时，必须另作边界处理。下一章让 $\theta$ 也随机变化，并构造连续多次添加独立复高斯方向的谱转移核。

## 习题

[查看本章题解](SOLUTIONS.md#第六十四章)

<div data-mb-exercise="ch64-ex01">

当 $n=2$，原谱为 $(0,2)$ 且 $\theta=1$，求 $\mu_1$ 的全部可能开区间，并用迹增量写出 $\mu_2$。若改成一般 $\theta>0$，该区间的上端如何变化？

</div>

<div data-mb-exercise="ch64-ex02">

沿用练习 64.1 的原谱和单位强度。若新谱为 $(1/2,5/2)$，用残数公式恢复两个权重，并验证它们之和为一。

</div>

<div data-mb-exercise="ch64-ex03">

在练习 64.1 的单位强度情形，假定方向平方权在单纯形均匀。写出 $\mu_1$ 的条件密度并独立积分核对归一化，再求 $\mathbb E\mu_1$。

</div>

<div data-mb-exercise="ch64-ex04">

对 $n=2$ 直接展开二元 Cauchy 行列式并取绝对值，核对引理 64.2 的 Cauchy 公式，不使用一般交错多项式论证。

</div>

<div data-mb-exercise="ch64-ex05">

令扰动强度改为负数 $-\theta$，$\theta>0$，仍取正方向权。用 $A$ 取负以及有序谱重排说明相应的严格交错次序和迹变化。此时最大的谱点落在原最大谱点的哪一侧？

</div>
