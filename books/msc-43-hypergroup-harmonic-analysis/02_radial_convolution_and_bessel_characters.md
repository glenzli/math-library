# 第二章　平面上相加以后只看半径

两支给定长度的平面向量相加，合向量的长度取决于它们的夹角。如果两支向量各自没有首选方向，夹角便在整圈均匀变化。把每次相加后的结果只记录成一个长度，就会得到一条半径分布。保留这条分布足以继续相加，因为两支旋转不变向量的和仍旋转不变。利用这一点，可以在半轴上同时计算卷积所覆盖的区间、长度的分布以及卷积的特征函数。

## 2.1 从平面卷积降到半轴

沿用[第一章](01_conjugacy_classes_and_finite_characters.md)的思路，把群上的分布通过映射送到较小的空间。这里取加法群 $\mathbb R^2$ 及半径映射 $\pi(x)=|x|$。记 $e_\theta=(\cos\theta,\sin\theta)$，用均匀的 $0\le\theta<2\pi$ 将 $r e_\theta$ 的分布记为 $\sigma_r$，其中 $\sigma_0=\delta_0$。对半轴上的概率 $\eta$，定义平面上的旋转不变概率

$$
L\eta=\int_{[0,\infty)}\sigma_r\,d\eta(r).
$$

这是独立取半径和均匀角度后得到的向量分布，且 $\pi_*L\eta=\eta$。反过来，若 $m$ 为任意有限的旋转不变概率，则对任意有界 Borel 函数 $f$，利用旋转不变性及 Fubini，有

$$
\int_{\mathbb R^2} f(x)\,dm(x)
=\int_{\mathbb R^2}\frac1{2\pi}\int_0^{2\pi}f(R_\theta x)\,d\theta\,dm(x),
$$

其中 $R_\theta$ 为旋转 $\theta$ 的矩阵。内层平均只取决于 $|x|$，并且正是 $\int f\,d\sigma_{|x|}$，所以 $m=L(\pi_*m)$。因此半径分布恰能确定旋转不变向量的整个分布。

**定理 2.1（径向超群卷积）。** 定义 $\eta\star\nu=\pi_*(L\eta*L\nu)$，其中 $*$ 是平面加法卷积。这个运算结合、交换，单位为 $\delta_0$。对点质量，有公式

$$
\int f\,d(\delta_r\star\delta_s)
=\frac1{2\pi}\int_0^{2\pi}f\left(\sqrt{r^2+s^2+2rs\cos\theta}\right)\,d\theta
$$

对半轴上的有界 Borel 函数 $f$ 成立。其支撑是 $[|r-s|,r+s]$。对合为 $r\mapsto r$，卷积支撑含单位点 $0$ 恰当 $r=s$。

**证明。** 两独立旋转不变向量一起旋转后分布不变，和的分布也不变。根据上面的唯一提升，$L(\eta\star\nu)=L\eta*L\nu$。由加法卷积的结合交换性和 $L$ 的单射性继承同样的规律。$\sigma_0$ 为原点的点质量，所以 $\delta_0$ 是单位。

若向量独立地按 $\sigma_r,\sigma_s$ 分布，则在给定第一支向量的角度后，两支向量的夹角模 $2\pi$ 仍均匀。余弦定理给出合向量的模，得到积分公式。该连续函数的全部值组成 $[|r-s|,r+s]$，且每个逼近任一值的开邻域在参数上有正测度，故其像分布的支撑正是该区间。若 $r=0$ 或 $s=0$，区间退化成单点，公式同样成立。平面取反不改变半径，故对合为恒等。最后由支撑端点，$0$ 在支撑中恰当 $r=s$。$\square$

对有界连续测试函数，若 $r,s$ 变化，积分公式的被积函数逐点连续且统一有界，故其积分连续，给出乘积测度的弱连续性。支撑区间的两个端点同样连续，因而支撑按紧集的 Hausdorff 距离连续。这核验了这里的交换超群结构。概率的卷积也可以按点质量公式对两个半径测度积分，继而用双线性定义到有限复测度。

## 2.2 算出随机半径的密度

若 $r,s>0$，令 $Z=\cos\theta$，其中 $\theta$ 在 $[0,2\pi)$ 均匀。对两个单调的半圈分别作余弦换元，知 $Z$ 在 $(-1,1)$ 中的密度为 $1/(\pi\sqrt{1-z^2})$。若 $v=\sqrt{r^2+s^2+2rsz}$，则 $z=(v^2-r^2-s^2)/(2rs)$，$dz/dv=v/(rs)$ 在支撑内部成立。将 $1-z^2$ 因式分解，得到 $\delta_r\star\delta_s$ 在开区间 $(|r-s|,r+s)$ 上的密度

$$
\frac{2v}{\pi\sqrt{((r+s)^2-v^2)(v^2-(r-s)^2)}}.
$$

两个端点均无原子，因为触发端点的角度只有有限个。即使 $r=s>0$，半径 $0$ 仍只是支撑的端点。

## 2.3 不变体积与 Bessel 乘积

定义半轴上的平移 $T_s f(r)=\int f\,d(\delta_r\star\delta_s)$。若测度 $\omega$ 对每个 $s\ge0$ 都满足 $\int T_s f\,d\omega=\int f\,d\omega$，其中 $f$ 可为非负 Borel 函数，则称它为此卷积的 Haar 测度。

**命题 2.2（径向 Haar 测度）。** 测度 $d\omega(r)=r\,dr$ 对上述平移不变。

**证明。** 把公式里的余弦积分写成 $\int f(|x+y|)\,d\sigma_s(y)$，其中 $|x|=r$；由于 $\sigma_s$ 旋转不变，该积分只依赖 $r$。用平面的极坐标积分并作非负积分换序，

$$
\int_0^\infty T_s f(r)r\,dr
=\frac1{2\pi}\int_{\mathbb R^2}\int_{\mathbb R^2}
 f(|x+y|)\,d\sigma_s(y)\,dx
=\frac1{2\pi}\int_{\mathbb R^2}f(|x|)\,dx .
$$

最后一步对内层 $x$ 积分使用 Lebesgue 测度的平移不变性，以及 $\sigma_s$ 总质量为一。用极坐标将末项送回半轴即得结论。$\square$

对 $\lambda\ge0$，定义实函数

$$
\chi_\lambda(r)=\frac1{2\pi}\int_0^{2\pi}e^{i\lambda r\cos\theta}\,d\theta .
$$

虚部由两个相差 $\pi$ 的角度抵消。这个公式是零阶 Bessel 函数 $J_0(\lambda r)$ 的圆周积分表示。由于 $\chi_\lambda(r)=\int_{\mathbb R^2}e^{i\lambda x_1}\,d\sigma_r(x)$，而指数在线性坐标相加时相乘，

$$
\begin{aligned}
\int_{[0,\infty)}\chi_\lambda(v)\,d(\delta_r\star\delta_s)(v)
&=\int_{\mathbb R^2} e^{i\lambda z_1}\,d(\sigma_r*\sigma_s)(z)\\
&=\chi_\lambda(r)\chi_\lambda(s).
\end{aligned}
$$

其中第一步使用唯一的旋转不变提升。故 $\chi_\lambda$ 是归一化的径向特征函数，$\chi_\lambda(0)=1$。对一般有限半径测度，定义 $\widehat\eta(\lambda)=\int\chi_\lambda\,d\eta$，按点质量公式积分就得到 $\widehat{\eta\star\nu}=\widehat\eta\,\widehat\nu$。

## 习题

<div data-mb-exercise="hypergroup-02-01">

**2.1** 对 $r>0$，求 $\delta_r\star\delta_r$ 取值不超过 $r$ 的概率，并说明它是否在零处有原子。再求 $\delta_0\star\delta_r$。

</div>

<div data-mb-exercise="hypergroup-02-02">

**2.2** 若随机半径 $V$ 按 $\delta_r\star\delta_s$ 分布，求 $\mathbb E[V^2]$ 与 $\mathbb E[V^4]$，其中 $r,s\ge0$。

</div>

<div data-mb-exercise="hypergroup-02-03">

**2.3** 写出 $\delta_2\star\delta_1$ 的密度和支撑，并用 $z=(v^2-5)/4$ 的代换核对总质量。

</div>

<div data-mb-exercise="hypergroup-02-04">

**2.4** 对 $a>0$，令 $f=\mathbf1_{[0,a]}$。说明 $T_s f(r)$ 的概率意义，利用命题 2.2 计算 $\int_0^\infty T_s f(r)r\,dr$。若 $r>s+a$，求 $T_s f(r)$。

</div>

<div data-mb-exercise="hypergroup-02-05">

**2.5** 由圆周积分证明 $\chi_\lambda(v)=1-\lambda^2v^2/4+O(\lambda^4)$，其中 $\lambda\to0$ 且 $v$ 在一个给定有界区间内。用特征乘积公式重新求 $\mathbb E[V^2]$。

</div>
