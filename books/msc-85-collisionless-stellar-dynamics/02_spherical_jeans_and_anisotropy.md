# 第二章　球对称 Jeans 方程与速度各向异性

设想两个球状恒星系统，沿半径数到的星一样多，径向速度的散布也完全相同。星还可以在与半径垂直的方向上有不同的运动。这些切向运动会改变维持同一个径向分布所需的引力，因此两份径向资料未必能确定围住的质量。

本章从无碰撞方程取一次速度矩，把这一差异写成球坐标下的具体项。我们会先给出带边界条件的积分解，再构造两份完整的、处处为正的平稳分布来检验这一限制。

## 2.1 从速度积分到应力张量

设 $f$ 是固定球势 $\Phi(\mathbf x)=\phi(r)$ 中的平稳解，位置与速度同时旋转时不变，并满足 $f(\mathbf x,-\mathbf v)=f(\mathbf x,\mathbf v)$。因此在密度为正的地方，平均速度为零。假设可在速度积分下作空间微分，且有关速度矩有限、速度分部积分的边界项消失。一个充分条件是 $f$ 为 $C^1$，且在每个紧的空间区域内速度支撑有界，或是 $f$ 与所用导数随速度足够快衰减。

记位置密度及二阶速度矩为
$$
\rho=\int_{\mathbb R^3}f\,d^3\mathbf v,\qquad
\Pi_{ij}=\int_{\mathbb R^3}v_i v_j f\,d^3\mathbf v .
$$
由于平均速度为零，$\Pi/\rho$ 是速度协方差矩阵。对 $r>0$ 令 $\mathbf n=\mathbf x/r$，$\sigma_r^2$ 是径向分量的方差，$\sigma_t^2$ 是任一个单位切向分量的方差。绕 $\mathbf n$ 旋转的对称性使两个切向方差相同，且径向与切向的交叉矩消失。因此可写为
$$
\Pi=p_t I+(p_r-p_t)\mathbf n\mathbf n^{\mathsf T},\qquad
p_r=\rho\sigma_r^2,\qquad p_t=\rho\sigma_t^2 .
$$

**命题 2.1（球对称径向矩方程）。** 在 $\rho>0$ 的位置有
$$
p_r'(r)+\frac{2}{r}(p_r-p_t)=-\rho(r)\phi'(r).
$$
当 $\sigma_r^2>0$ 时，定义速度各向异性参数 $\beta=1-\sigma_t^2/\sigma_r^2$，可将第二项写成 $2\beta p_r/r$。

**证明。** 稳态无碰撞 Boltzmann 方程乘 $v_i$ 对速度积分。输运项给 $\sum_j\partial_{x_j}\Pi_{ij}$。力项通过速度分部积分给
$$
-\sum_j\partial_{x_j}\Phi\int v_i\partial_{v_j}f\,d^3\mathbf v
=\rho\,\partial_{x_i}\Phi .
$$
因此 $\nabla_{\mathbf x}\cdot\Pi=-\rho\nabla_{\mathbf x}\Phi$。球对称下 $\nabla\cdot\mathbf n=2/r$、$(\mathbf n\cdot\nabla)\mathbf n=0$，可由 $\partial_{x_j}n_i=(\delta_{ij}-n_in_j)/r$ 验证。于是
$$
\nabla\cdot\bigl(p_t I+(p_r-p_t)\mathbf n\mathbf n^{\mathsf T}\bigr)
=\left(p_t'+(p_r-p_t)'+\frac2r(p_r-p_t)\right)\mathbf n .
$$
对比径向分量即得结论。$\square$

## 2.2 外边界条件与质量反推

对给定连续的 $\beta$，在 $r>0$ 固定参考点 $r_*$，令
$$
B(r)=\exp\left(\int_{r_*}^r\frac{2\beta(u)}{u}\,du\right)>0 .
$$
径向方程乘上 $B$ 得 $(Bp_r)'=-B\rho\phi'$。若外边界在有限 $R$，则
$$
p_r(r)=\frac{B(R)p_r(R)+\int_r^R B(u)\rho(u)\phi'(u)\,du}{B(r)}.
$$
若外边界在无穷远，$\lim_{R\to\infty}B(R)p_r(R)=0$，且积分收敛，则
$$
\sigma_r^2(r)=\frac{\int_r^\infty B(u)\rho(u)\phi'(u)\,du}{B(r)\rho(r)} .
$$
这里指定的是乘过积分因子的径向矩在远端的极限，以排除齐次解 $C/B(r)$。

若引力势来自球对称 Newton 源且 $\phi'(r)=GM(r)/r^2$，则据同一方程可写成
$$
M(r)=-\frac{r^2}{G\rho(r)}
      \left(p_r'(r)+\frac{2\beta(r)}{r}p_r(r)\right).
$$
$\rho$ 是示踪星的密度，$M$ 是产生势的全部源质量在半径 $r$ 内的积累。两者在一个自洽模型里需要另外建立联系。

## 2.3 两份精确分布的质量差异

固定 $s^2>0$、$\alpha>0$、$\rho_0>0$。对 $0\le\gamma\le\alpha$ 取势与示踪分布
$$
\begin{aligned}
\phi_\gamma(r)&=s^2\bigl(\alpha r^2-\log(1+\gamma r^2)\bigr),\\
f_\gamma(\mathbf x,\mathbf v)&=
\frac{\rho_0}{(2\pi s^2)^{3/2}}
   \exp\left[-\frac{E_\gamma+\gamma L^2/2}{s^2}\right],
\qquad
E_\gamma=\tfrac12|\mathbf v|^2+\phi_\gamma(r).
\end{aligned}
$$
这里 $\alpha$、$\gamma$ 的量纲均为长度的负二次方。每份分布由能量和角动量模长构成，故平稳。将速度分成 $v_r,v_1,v_2$ 后有 $L^2=r^2(v_1^2+v_2^2)$，因此径向高斯的方差是 $s^2$，每个切向高斯的方差是 $s^2/(1+\gamma r^2)$。三个方向积分给
$$
\rho_\gamma(r)=\frac{\rho_0\mathrm e^{-\phi_\gamma(r)/s^2}}{1+\gamma r^2}
             =\rho_0\mathrm e^{-\alpha r^2}.
$$
特别地，每份 $\rho_\gamma$ 与 $\sigma_r^2$ 都相同，而 $\beta_\gamma=\gamma r^2/(1+\gamma r^2)$ 随 $\gamma$ 变化。因为
$$
\phi_\gamma'(r)=2s^2r\left(\alpha-\frac{\gamma}{1+\gamma r^2}\right),
$$
在 $s^2=\alpha=1$、$r=1$ 处，$\gamma=0$ 和 $\gamma=1$ 的引力加速度大小分别为 $2$ 和 $1$，对应包围质量 $2/G$ 和 $1/G$。

这两种势均有非负的 Newton 源。对 $r>0$ 求径向 Laplace 算子，
$$
\Delta\Phi_\gamma
=2s^2\left(3\alpha-\frac{\gamma(3+\gamma r^2)}{(1+\gamma r^2)^2}\right)\ge0 ,
$$
因为 $(3+u)/(1+u)^2\le3$ 对 $u\ge0$ 成立，且 $\gamma\le\alpha$。原点处各势光滑，结论连续延拓。这些外势的源并未设为示踪星。这个反例表明，即使要求示踪分布是真实非负的平稳解，径向矩资料仍可能允许不同的源质量。

## 练习

<div data-mb-exercise="stellar-jeans-isotropic-gaussian">

**练习 2.1.** 已知 $\rho(r)=\rho_0\mathrm e^{-r^2/a^2}$、$\phi(r)=\kappa r^2/2$，其中 $\rho_0,a,\kappa>0$。在各向同性及 $p_r(\infty)=0$ 的条件下，求 $\sigma_r^2$，并核对微分方程。

</div>

<div data-mb-exercise="stellar-jeans-integrating-factor-family">

**练习 2.2.** 对第 2.3 节的例子取 $\rho_0=\alpha=s^2=1$、$0\le\gamma\le1$，取积分因子在原点的极限为一。求 $B$，再用无穷远积分公式计算 $p_r$，与速度积分所得结果比较。

</div>

<div data-mb-exercise="stellar-jeans-two-enclosed-masses">

**练习 2.3.** 仍取 $\rho_0=\alpha=s^2=1$，比较 $\gamma=0$ 与 $\gamma=1$ 在 $r=2$ 处的 $\beta$。只使用密度与径向矩 $p_r$ 的表达式及质量反推公式，求两种情况下的包围质量。

</div>

<div data-mb-exercise="stellar-jeans-source-density-sign">

**练习 2.4.** 在 $s^2=\alpha=\gamma=1$ 时，将 $\Delta\Phi_\gamma$ 写成分子、分母都是 $r^2$ 的多项式之比。求源密度 $\Delta\Phi_\gamma/(4\pi G)$ 在原点的值和首个非零的径向渐近项，并比较该值与示踪密度 $\rho_0$。

</div>

<div data-mb-exercise="stellar-jeans-finite-shell-boundary">

**练习 2.5.** 在壳 $1\le r\le2$ 取 $\rho=r^{-2}$、$\beta=1/2$、$\phi'=1/r$。分别用 $p_r(2)=1/4$ 与 $p_r(2)=0$ 求 $\sigma_r^2(r)$，并说明这是在哪个方程层次上比较边界资料。

</div>
