# 第三章　完全占据时的横向响应

当一个下能带在整个动量环面上被填满时，一条横向响应公式会对每个动量点的带间矩阵元求积分。分母是能量差的平方，分子来自沿两个方向求导得到的矩阵。把微分后的本征方程代进去，就能看出这个积分与上一章算出的 Chern 数使用的是同一个局部量。要应用这一点，还需检查同一个能量分界能否把两条能带在全环面上分开。

## 3.1　从带间矩阵元得到曲率

设 $H$ 在动量环面上光滑周期，$E_-(k)<E_+(k)$。在一个能选择单位本征向量的邻域内，记下、上能带向量为 $u,v$，复内积取 $\langle a,b\rangle=a^\dagger b$。令

$$
B_{xy}(k)=
\frac{\langle u,(\partial_x H)v\rangle\langle v,(\partial_y H)u\rangle}
{(E_+-E_-)^2}.
$$

它不依赖本征向量各自的相位，且 $B_{yx}=\overline{B_{xy}}$。在本章的静态、独立粒子、完全占据下能带的模型中，采用带间响应积分

$$
\sigma_{xy}=\frac{q^2}{\hbar}\int_{\mathbb T^2}i(B_{xy}-B_{yx})\frac{dk_x\,dk_y}{(2\pi)^2}, \tag{3.1}
$$

其中 $q$ 为粒子电荷，$\hbar>0$，横向取向与 $dk_x\wedge dk_y$ 一致。以下推导从这一响应表达式出发。

**定理 3.1（响应积分的整数系数）。** 在 (3.1) 的模型中有 $i(B_{xy}-B_{yx})=\mathcal F_{xy}$，因此

$$
\sigma_{xy}=\frac{q^2}{h}\,C,\qquad h=2\pi\hbar,
$$

其中 $C$ 是下能带的 Chern 数。

**证明。** 对 $Hu=E_-u$ 关于 $k_\ell$ 微分，再同 $v$ 作内积。因为 $\langle v,u\rangle=0$，有

$$
\langle v,\partial_\ell u\rangle
=\frac{\langle v,(\partial_\ell H)u\rangle}{E_--E_+}.
$$

取 $x$ 方向等式的共轭，与 $y$ 方向的等式相乘。得到

$$
B_{xy}=\langle\partial_x u,v\rangle\langle v,\partial_y u\rangle
=\langle\partial_x u,(I-P)\partial_yu\rangle.
$$

反对称化与[定理 1.1](01_band_projectors_and_berry_curvature.md)的投影迹公式相同，所以 $i(B_{xy}-B_{yx})=\mathcal F_{xy}$。关系在各局部本征向量的邻域内成立，且两边都与相位无关，故在整个环面成立。由 (3.1) 与 $C=(2\pi)^{-1}\int_{\mathbb T^2}\mathcal F_{xy}$ 得结论。$\square$

对[第二章](02_chern_number_degree_and_gap.md)的模型，取共同能量项 $d_0=0$。由于环面紧且 $|\mathbf d_m|$ 处处正，零能位于两能带之间。按本章的取向约定，在 $m=-1$ 与 $m=1$ 时得到的响应分别为 $q^2/h$ 与 $-q^2/h$，在 $m=3$ 时为零。

## 3.2　逐点分开与完全占据

对每个 $k$ 分别计算带间距，得到 $E_+(k)-E_-(k)>0$。若要选取一个严格位于全局带隙中的化学势 $\mu$，使下能带完全占据、上能带完全空置，则需额外满足

$$
\max_k E_-(k)<\mu<\min_k E_+(k). \tag{3.2}
$$

这要求两条能带的能量取值区间彼此分开。在 $H(k)=2\cos k_x\,I+\sigma_z$ 中，带间距恒为 $2$，但下能带最大值为 $1$，上能带最小值为 $-1$。于是不存在满足 (3.2) 的 $\mu$。这个模型的下能带投影仍然良好定义，计算出的 $C=0$ 是一个投影性质；它本身没有给出任意占据方案的响应。

共同的能量偏移 $d_0(k)I$ 可以改变 (3.2)，却保留本征投影。由 $\langle u,v\rangle=0$，它的导数在 (3.1) 的带间矩阵元中也无贡献。这给出了两个可分别检查的条件：全局占据取决于能量区间，曲率由本征空间决定。

## 3.3　对称性可以使曲率逐点抵消

**命题 3.2（共轭对称性）。** 若 $H(-k)=\overline{H(k)}$，则 $\mathcal F_{xy}(-k)=-\mathcal F_{xy}(k)$，从而 $C=0$。

**证明。** 复共轭把下能带映到下能带，故 $P(-k)=\overline{P(k)}$。在动量反演处，两项一阶导数各得到一个负号，交换子里的两个负号抵消。因此

$$
\operatorname{tr}\bigl(P(-k)[(\partial_xP)(-k),(\partial_yP)(-k)]\bigr)
=\overline{\operatorname{tr}\bigl(P(k)[(\partial_xP)(k),(\partial_yP)(k)]\bigr)}.
$$

交换子反自伴，$P$ 自伴，且迹可以循环换位，因此这个迹是纯虚数。乘上 $i$ 后即得曲率的奇性。动量环面在 $k\mapsto-k$ 下保持积分测度，奇函数积分为零。$\square$

取 $\mathbf d=(\cos k_x,\sin(k_x+k_y),2+\cos k_y)$、$d_0=0$。前后两个实矩阵 $\sigma_x,\sigma_z$ 的系数为偶，纯虚 $\sigma_y$ 的系数为奇，因此满足命题假设。第三分量始终大于等于 $1$，带间距处处正。[第一章公式](01_band_projectors_and_berry_curvature.md)在 $(\pi/2,\pi/2)$ 处给出曲率 $1/8$。该例中响应因正负动量的曲率贡献互相抵消而为零。

## 习题

<div data-mb-exercise="interband-matrix-element-at-origin">

**3.1　手算一个带间响应量。** 令 $H(x,y)=x\sigma_x+y\sigma_y+m\sigma_z$，$m>0$。在 $(0,0)$ 取 $u=e_2,v=e_1$，算 $B_{xy},B_{yx}$，并用定理 1.1 核对。

</div>

<div data-mb-exercise="positive-rescaling-spectral-response">

**3.2　随动量改变能量尺度。** 取 $d_0=0$，将 $H$ 改为 $\lambda(k)H$，其中 $\lambda$ 是严格正的光滑周期函数。验证每个带间矩阵元中的 $\partial_\ell\lambda$ 项为零，并求 $B_{xy}$ 的变化。

</div>

<div data-mb-exercise="chemical-potential-interval">

**3.3　公共化学势何时存在。** 令 $H(k)=a\cos k_x\,I+\sigma_z$，其中 $a\ge0$。求满足 (3.2) 的全部 $\mu$，给出其存在条件。

</div>

<div data-mb-exercise="odd-curvature-nonzero-local-values">

**3.4　曲率为何没有逐点消失。** 对 §3.3 的例子，计算 $(\pi/2,\pi/2)$ 的两个 $\mathbf d$ 的偏导和曲率，再求相反动量处的曲率。

</div>

<div data-mb-exercise="complementary-band-cancellation">

**3.5　上能带的 Chern 数。** 用投影公式证明 $I-P$ 的曲率为 $P$ 的相反数。由此算出模型 (2.2) 在 $m=-1$ 时的上能带 Chern 数，以及把两能带的曲率相加后的积分。

</div>
