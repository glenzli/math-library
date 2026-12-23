# 第十八章　把空间方程放上网格，为什么精度只连附近的点

用上一章的白噪声模型生成地图，最直接的办法是把微分方程改写成格点差分。看似自然的做法是在每个格点随手放一个方差为一的噪声，再解线性方程；但网格变细以后，每格代表的面积变小，这样做会让最终地图的振幅一起消失。本章先确定白噪声在格子上的正确单位，再证明整数幂模型的精度矩阵为何仍稀疏，最后区分格点变细所得到的周期模型和真正无边界的空间模型。

## 18.1 噪声的方差要随格子体积调整

把空间先限制为边长 $L$ 的周期立方体，即对边相接的 $d$ 维环面。每个方向用 $N\ge3$ 个格点，间距 $\ell=L/N$，下标按模 $N$ 取。离散积分的内积为 $\langle f,g\rangle_\ell=\ell^d\sum_j f_jg_j$。若格点噪声为相互独立的中心高斯 $\mathcal W_{\ell,j}$，希望
$$
\operatorname{Var}\!\left(\ell^d\sum_j \mathcal W_{\ell,j} f_j\right)=\ell^d\sum_j f_j^2,
$$
就必须取每格噪声方差为 $\ell^{-d}$。这一调整是为了让格点之和代表白噪声积分，不是让单个格点的噪声读数近似某个连续点值。

记差分 Laplace 算子和椭圆矩阵为
$$
(\Delta_\ell u)_j=\ell^{-2}\sum_{r=1}^d(u_{j+e_r}+u_{j-e_r}-2u_j),\qquad
A_\ell=\kappa^2I-\Delta_\ell.
$$
$\kappa>0$ 保证 $A_\ell$ 严格正定。沿用[第十七章](17_matern_spectrum_and_white_noise_equation.md)的方程，定义
$$
A_\ell^{\alpha/2}X_\ell=\tau^{-1}\mathcal W_\ell .
$$
矩阵幂按正特征值定义。在通常格点坐标下，协方差和精度分别为
$$
\Sigma_\ell=\frac{1}{\tau^2\ell^d}A_\ell^{-\alpha},\qquad
Q_\ell=\tau^2\ell^d A_\ell^{\alpha}.
$$
前者大多是稠密的：即使两个点不直接相邻，也可通过其他点产生相关。若 $\alpha$ 为正整数，后者的非零非对角位置只可能出现在网格图距离不超过 $\alpha$ 的点之间，因为每乘一次 $A_\ell$ 最多通过一条邻边或停在原处。按[第十二章](12_gaussian_markov_random_fields.md)，精度的零元才表示给定其余值后的条件独立；非整数幂则不能用这个有限邻域论证。

## 18.2 细网格逼近什么协方差

令 $I_N=\{-\lfloor N/2\rfloor,\ldots,\lceil N/2\rceil-1\}$。对 $k\in I_N^d$，傅里叶模态 $e^{2\pi i k\cdot j/N}$ 的椭圆特征值为
$$
a_\ell(k)=\kappa^2+4\ell^{-2}\sum_{r=1}^d\sin^2(\pi k_r/N).
$$
直接代入差分式，用 $2-2\cos u=4\sin^2(u/2)$ 就得到它。离散傅里叶矩阵在普通点坐标中用 $N^{-d/2}$ 归一化，故任意网格点 $x,y$ 的协方差为
$$
C_\ell(x,y)=\frac{1}{\tau^2 L^d}
\sum_{k\in I_N^d}e^{2\pi i k\cdot(x-y)/L}\,a_\ell(k)^{-\alpha}.
$$

**定理 18.1（周期网格的点协方差极限）。** 若 $\alpha>d/2$ 且当 $\ell\to0$ 时网格点 $x_\ell,y_\ell$ 分别趋于环面上的 $x,y$，则
$$
C_\ell(x_\ell,y_\ell)\longrightarrow
\frac{1}{\tau^2 L^d}\sum_{k\in\mathbb Z^d}
e^{2\pi i k\cdot(x-y)/L}\left(\kappa^2+(2\pi/L)^2\|k\|^2\right)^{-\alpha}.
$$
若 $\alpha\le d/2$，任一网格点的方差在细网格极限中发散。

**证明。** 每个固定 $k$ 最终包含在频率窗口内；由 $\sin u/u\to1$，有 $a_\ell(k)\to\kappa^2+(2\pi/L)^2\|k\|^2$。利用 $|\sin(\pi k_r/N)|\ge2|k_r|/N$（因 $|k_r|\le N/2$），所有纳入窗口的项又满足 $a_\ell(k)\ge\kappa^2+16\|k\|^2/L^2$。把窗口外项视为零，幂次倒数便被一个可求和的序列控制，条件正是 $2\alpha>d$。若 $\alpha\le d/2$，同一有限频率集合的贡献总趋于其连续值；在 $x=y$ 时所有频率项非负，且连续频率级数发散。因此整体方差极限为正无穷。$\square$

高斯性使点协方差收敛立即给出任意**有限组点**的联合分布收敛。这还不是整张随机曲面在某种函数范数下的收敛。另一方面，固定 $L$ 的极限保留周期边界；对边相隔虽远但在这个模型里确实是邻居。要回到全空间 Matérn 积分，还得另行考虑空间范围增大的步骤。

## 习题

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 代入常数测试函数 $f_j=1$，验证正确网格白噪声的积分方差为 $L^d$。若误用每格方差为一，固定 $\alpha>d/2$ 时，计算得到的点方差会怎样？

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 在一维周期网格取 $\ell=\kappa=\tau=1,\alpha=1$。写出精度的对角元和两个邻居系数，再求某格给定其他格的条件均值及方差。

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 将上题改为 $\alpha=2$，并保证至少五个格点。写出三种距离上的精度系数，说明为什么虽然多了第二邻居，精度矩阵仍然稀疏。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 取 $d=1,L=4,N=4$。比较常数频率和 $k=1$ 网格频率的椭圆特征值；若保持 $L$ 固定而加密网格，$k=1$ 的特征值趋向什么？

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 在二维周期网格比较 $\alpha=1$ 与 $\alpha=2$。哪一种细网格点方差有限？哪一种的精度有限邻域？分别说明有限与否的依据。

</div>

[查看本章题解](SOLUTIONS.md#第十八章)
