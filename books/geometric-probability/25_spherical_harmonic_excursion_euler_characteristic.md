# 第二十五章　球谐超阈集的 Euler 示性数与球面曲率

在平坦环面上把水位降到很低，最后露出整张环面，欧拉示性数为零。把同样的地形换到球上，最后的读数却应当是二。这个差异不能从梯度方差直接看出。本章继续用带符号的临界点数，但先算清球谐函数 Hessian 的两个随机曲率分量，找出球面曲率怎样进入公式。

## 25.1 球谐高度、梯度与 Hessian 的联合分布

沿用[第二十四章](24_spherical_harmonic_level_length_and_great_circle_crofton.md)的单位方差实高斯球谐函数 $F=F_\ell$，其中 $\ell\ge1$，$\lambda=\ell(\ell+1)/2$。在单位球上有 $\Delta F=-2\lambda F$，且任一点的正交切向坐标中 $V=\nabla F$ 的协方差为 $\lambda I_2$。令 $H=\nabla^2F$，它的迹就是 $\Delta F$。写
$$
H=-\lambda F I_2+\begin{pmatrix}A&B\\B&-A\end{pmatrix}.
\tag{25.1}
$$
在固定点，$F,V,A,B$ 为高斯读数。固定该点的球面旋转若把切平面转过半圈，会使 $V$ 反号，而 $F,H$ 不变。由旋转不变性，$V$ 与 $(F,A,B)$ 的交叉协方差都为零。切平面转过直角会使 $(A,B)$ 同时反号，故它们与 $F$ 不相关；转过半个直角会把 $(A,B)$ 旋转九十度，所以 $A,B$ 同方差且不相关。这些不相关关系在联合高斯情形下都是独立，允许某些坐标退化为零。

**命题 25.1（无迹曲率的方差）。** $A,B$ 的共同方差为 $\lambda(\lambda-1)/2$。对给定高度 $z$，
$$
\mathbb E[\det H\mid F=z,V=0]=\lambda^2(z^2-1)+\lambda .
\tag{25.2}
$$

**证明。** 在单位球上 Ricci 曲率就是度量。Bochner 恒等式给
$$
\tfrac12\Delta|\nabla F|^2
=\|H\|_{\mathrm{HS}}^2+
\langle\nabla F,\nabla\Delta F\rangle+|\nabla F|^2 .
$$
对无边界球面积分，左边为零，又因 $\nabla\Delta F=-2\lambda\nabla F$，得
$$
\int_{\mathbb S^2}\|H\|_{\mathrm{HS}}^2\,dA
=(2\lambda-1)\int_{\mathbb S^2}|\nabla F|^2\,dA .
$$
取期望，旋转不变性使两侧积分密度常值，得到 $\mathbb E\|H\|_{\mathrm{HS}}^2=2\lambda(2\lambda-1)$。式（25.1）的平方范数是 $2\lambda^2 F^2+2(A^2+B^2)$；利用 $\mathbb EF^2=1$，得共同方差。最后 $\det H=\lambda^2F^2-A^2-B^2$，用独立性取条件期望，即得（25.2）。与平面计算相比，Bochner 恒等式中的曲率项没有消失。

## 25.2 Hessian 有符号行列式与 Euler 示性数

令 $E_u=\{x\in\mathbb S^2:F(x)\ge u\}$，记 $\varphi(z)=(2\pi)^{-1/2}e^{-z^2/2}$，$\bar\Phi(u)=\int_u^\infty\varphi(z)\,dz$。

**定理 25.2（球谐超阈域的平均欧拉示性数）。** 对任意固定 $u\in\mathbb R$，
$$
\mathbb E\chi(E_u)=2\bar\Phi(u)+2\lambda u\varphi(u).
\tag{25.3}
$$

**证明。** 按[第 21 章临界点面积公式](21_planar_gaussian_critical_points_and_kac_rice.md)的局部换元，在每个坐标片内用正交标架表示梯度 $V$。其协方差正定，因而可在小邻域选出两条独立高斯方向，条件于其余方向后用面积公式数梯度零点。梯度为零的位置上，改变标架所产生的导数项乘着 $V$，因而为零；面积 Jacobian 的非零部分就是从球面正交切空间到两分量坐标的 $H$，以球面面积测度积分。用互不重叠的 Borel 片把局部计数相加。面积公式也给出几乎必然所有临界点非退化；紧致性保证此时临界点有限。给计数加标记 $\mathbf1_{\{F=u\}}$，由条件于零梯度的高度仍有标准高斯密度，得到几乎必然没有临界点恰在指定水位。

从空集开始下降水位，Morse 计数给峰或谷贡献 $+1$、鞍贡献 $-1$，即 $\operatorname{sgn}(\det H)$。在临界点公式用这个符号乘 $|\det H|$，便只剩 $\det H$。绝对和可积，因为期望临界点总数由同一公式和 $\mathbb E|\det H|\le \mathbb E\|H\|_{\mathrm{HS}}^2/2$ 控制。又零梯度密度为 $1/(2\pi\lambda)$，全球面积 $4\pi$。代入（25.2），得
$$
\mathbb E\chi(E_u)
=\frac{2}{\lambda}\int_u^\infty
   [\lambda^2(z^2-1)+\lambda]\varphi(z)\,dz .
$$
用 $(z\varphi(z))'=(1-z^2)\varphi(z)$ 计算，即为（25.3）。

当 $u\to-\infty$，第一项趋于二、第二项趋于零，与整个球的欧拉示性数一致；$u\to+\infty$ 时，两项都趋于零。项 $2\bar\Phi(u)$ 来自平均条件行列式里额外的 $\lambda$，而不是另加了什么边界。单位球无边界。

## 习题

<div data-mb-exercise="ch25-ex01">

**练习 25.1。** 当 $\ell=1$，用 $F(x)=g\cdot x$、$g$ 为三维标准高斯，按 $R=\|g\|$ 对超阈域分类，再直接把（25.3）复算出来。

</div>

<div data-mb-exercise="ch25-ex02">

**练习 25.2。** 写出把切坐标转过角 $\theta$ 后 $(A,B)$ 的二维旋转矩阵（固定一种坐标约定即可）。分别取 $\theta=\pi/2,\pi/4$，说明这些对称性如何给出与高度独立和共同方差。

</div>

<div data-mb-exercise="ch25-ex03">

**练习 25.3。** 对 $\ell=2$，求 $A,B$ 的方差、给定 $F=z,V=0$ 的 Hessian 平均行列式，以及不限制高度时的平均 Hessian 行列式。若误将“行列式的均值”换成“均值的行列式”，结果会差多少？

</div>

<div data-mb-exercise="ch25-ex04">

**练习 25.4。** 不用（25.3），只用 $F$ 与 $-F$ 同分布以及正则水平零集合的结构，证明 $\mathbb E\chi(E_0)=1$。

</div>

<div data-mb-exercise="ch25-ex05">

**练习 25.5。** 由（25.3）证明 $\mathbb E\chi(E_u)+\mathbb E\chi(E_{-u})=2$。在 $\ell=3,u=-1$ 时，判断 $\mathbb E\chi(E_u)$ 的正负，并说明为何不能把该期望当成某个概率。

</div>

[本章习题解答](SOLUTIONS.md#第二十五章)
