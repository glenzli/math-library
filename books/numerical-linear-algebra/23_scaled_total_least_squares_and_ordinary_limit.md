# 第二十三章　行列缩放、全最小二乘的普通极限与扰动裕量

当测量中的各列使用不同单位时，不能把所有原始数值的偏差直接平方相加。改用一套合理的行、列权重后，全最小二乘仍能转成上一章的奇异值问题，但转换前后的回归系数并不相同。借这一步还能回答两个可判定的问题：一直提高修改系数矩阵的代价，会不会回到只改右端的普通最小二乘？输入数据略有变化时，有限解会不会突然跑到无穷远？

## 23.1 加权不是直接把缩放后的系数当答案

令 $L\in\mathbb R^{m\times m}$、$D_a\in\mathbb R^{n\times n}$ 都可逆，$\tau>0$，记 $D=\operatorname{diag}(D_a,\tau)$。对增广数据 $C=[A\ b]$，改用 $\|L E D\|_F$ 计量校正 $E=[\Delta A\ \Delta b]$，仍要求 $(C+E)(x,-1)^{\mathsf T}=0$。这是行、列可分离的权模型，不包括把任意结构限制或一般协方差强行变成对角权的情况。

**命题 23.1（等价的缩放全最小二乘）。** 对
$$
C'=LCD=[LAD_a\ \ \tau Lb]
$$
解[第二十二章](22_total_least_squares_projective_attainment_and_shifted_equations.md)的无权问题；若所得有限回归系数为 $z$，原问题的系数是 $x=D_a z/\tau$。固定原系数 $x$ 时的最小加权平方代价为
$$
\frac{\|L(Ax-b)\|_2^2}{\|D_a^{-1}x\|_2^2+\tau^{-2}}.
\tag{23.1}
$$

**证明。** 令 $E'=LED$，$v=(x,-1)^{\mathsf T}$。原约束左乘 $L$ 后等价于 $(C'+E')D^{-1}v=0$。其中 $D^{-1}v=(D_a^{-1}x,-1/\tau)^{\mathsf T}$，乘上非零数 $\tau$ 后正是 $(z,-1)^{\mathsf T}$，其中 $z=\tau D_a^{-1}x$。校正矩阵也双射对应，且新目标为 $\|E'\|_F$，所以有解和无解的判据都严格转移。对于固定 $x$，应用（22.2）到方向 $D^{-1}v$ 时，分子是 $\|C'D^{-1} v\|^2=\|L(Ax-b)\|^2$，分母是 $\|D^{-1}v\|^2$，得到（23.1）。

## 23.2 当系数矩阵越来越不许修改

设 $A$ 满列秩，普通最小二乘的唯一解为 $x_{\rm LS}=(A^{\mathsf T}A)^{-1}A^{\mathsf T}b$。记 $r_*=\|Ax_{\rm LS}-b\|_2$，$a=\underline\sigma(A)>0$。对系数校正的平方范数乘 $\alpha>0$，右端校正保持原权。这就是 $L=I,D_a=\sqrt\alpha I,\tau=1$ 的例子，定义
$$
\rho_\alpha=\underline\sigma([\sqrt\alpha A\ \ b])^2 .
$$

**定理 23.2（普通最小二乘极限及一阶差）。** 对 $\alpha a^2>r_*^2$，加权问题有唯一有限解 $x_\alpha$，并满足
$$
\begin{aligned}
\|x_\alpha-x_{\rm LS}\|_2
 &\le\frac{r_*^2}{\alpha a^2-r_*^2}\|x_{\rm LS}\|_2,\\
\lim_{\alpha\to\infty}\alpha(x_\alpha-x_{\rm LS})
 &=r_*^2(A^{\mathsf T}A)^{-1}x_{\rm LS}.
\end{aligned}
\tag{23.2}
$$
而 $\rho_\alpha$ 随 $\alpha$ 不减，并趋向 $r_*^2$。

**证明。** 由（23.1），$\rho_\alpha$ 是 $f_\alpha(x)=\|Ax-b\|^2/(1+\|x\|^2/\alpha)$ 的下确界。用普通最小二乘解代入得 $\rho_\alpha\le r_*^2$，故 $\sqrt\alpha A$ 的最小奇异值严格大于增广矩阵的最小奇异值时，上章的唯一性判据成立；假设 $\alpha a^2>r_*^2$ 正好保证这种严格性。转换缩放参数 $z=x_\alpha/\sqrt\alpha$ 后，移位方程变成
$$
(H-\rho_\alpha I/\alpha)x_\alpha=A^{\mathsf T}b,\qquad H=A^{\mathsf T}A.
$$
再用 $H x_{\rm LS}=A^{\mathsf T}b$，得到
$$
x_\alpha-x_{\rm LS}=\frac{\rho_\alpha}{\alpha}
 (H-\rho_\alpha I/\alpha)^{-1}x_{\rm LS}.
$$
由于 $H$ 的最小特征值为 $a^2$，取范数及 $\rho_\alpha\le r_*^2$ 得（23.2）首式。对任一固定 $x$，$f_\alpha(x)$ 随 $\alpha$ 增大而不减，取下确界仍不减。又由首式 $x_\alpha\to x_{\rm LS}$，所以 $\rho_\alpha=f_\alpha(x_\alpha)\to r_*^2$。将最后一个向量恒等式乘上 $\alpha$ 后取极限，再用逆矩阵连续性，即得一阶差式。若 $r_*=0$，移位项恒零，在每个正权下都已得到普通解。

## 23.3 一个明写的扰动裕量

以下回到无权问题。记 $a=\underline\sigma(A)$、$s=\underline\sigma(C)$ 且 $a>s$，原全最小二乘解是 $x$。设扰动后的数据 $\widetilde C=[\widetilde A\ \widetilde b]$ 满足 $\|\widetilde C-C\|_2\le\varepsilon$。这里 $\|\cdot\|_2$ 对矩阵指算符范数。

**命题 23.3（远离末坐标为零的危险）。** 若 $2\varepsilon<a-s$，扰动后的全最小二乘仍有唯一有限解 $\widetilde x$，并且
$$
\|\widetilde x-x\|_2\le
\frac{\varepsilon\bigl(\|A\|_2+\|b\|_2+\varepsilon+
 (2\|A\|_2+2s+2\varepsilon)\|x\|_2\bigr)}
 {(a-s-2\varepsilon)(a+s)}.
\tag{23.3}
$$

**证明。** 矩阵作用在任一单位向量上的长度至多改 $\varepsilon$，再取最小，知 $\widetilde a\ge a-\varepsilon$、$\widetilde s\le s+\varepsilon$，并有 $|\widetilde s-s|\le\varepsilon$。故扰动后仍有严格间隔，移位矩阵 $\widetilde H-\widetilde s^2 I$ 的最小特征值不小于
$$
(a-\varepsilon)^2-(s+\varepsilon)^2=(a-s-2\varepsilon)(a+s)>0.
$$
用 $H=A^{\mathsf T}A,c=A^{\mathsf T}b$，并对新旧移位方程相减，得
$$
(\widetilde H-\widetilde s^2 I)(\widetilde x-x)
=(\widetilde c-c)-(\widetilde H-H)x+(\widetilde s^2-s^2)x.
$$
设 $\widetilde A=A+E_a,\widetilde b=b+e_b$，两者的扰动范数都不超过 $\varepsilon$。展开乘积给
$$
\begin{aligned}
\|\widetilde c-c\|_2&\le\varepsilon(\|A\|_2+\|b\|_2+\varepsilon),\\
\|\widetilde H-H\|_2&\le\varepsilon(2\|A\|_2+\varepsilon),\\
|\widetilde s^2-s^2|&\le\varepsilon(2s+\varepsilon).
\end{aligned}
$$
乘上移位矩阵逆的范数上界，得（23.3）。

这个裕量不宣称最优；它的作用是把“奇异值能算到多少”和“回归系数是否稳定”分开。有时最小代价随数据只轻微改变，而最优方向越来越接近最后一坐标为零的超平面，归一化之后系数便急剧放大。关于更多全最小二乘的变体、边界例及求解方法，见 [Van Huffel 与 Vandewalle 的专著](https://doi.org/10.1137/1.9781611971002.ch2)。

## 习题

<div data-mb-exercise="ch23-ex01">

对 $A=(1,0)^{\mathsf T}$、$b=(0,2)^{\mathsf T}$，仅提高系数矩阵校正的平方权为 $\alpha>0$。按 $\alpha<4$、$\alpha=4$、$\alpha>4$ 分类讨论取到性、最小代价与解。

</div>

<div data-mb-exercise="ch23-ex02">

取 $A=(1,0)^{\mathsf T}$、$b=(1,2)^{\mathsf T}$。求 $x_{\rm LS},r_*^2$，在 $\alpha=8$ 时算出加权系数，并核对定理 23.2 的误差界和一阶极限。

</div>

<div data-mb-exercise="ch23-ex03">

令 $A=(1,1)^{\mathsf T}$、$b=(1,3)^{\mathsf T}$，只在第二行使用二倍残差权，即 $L=\operatorname{diag}(1,2)$、$D=I$。求最佳加权平方代价与回归系数。

</div>

<div data-mb-exercise="ch23-ex04">

令 $A=(1,0)^{\mathsf T}$、$b_t=(t,2)^{\mathsf T}$。证明当 $t\ne0$ 时全最小二乘有唯一有限解 $x_t$，而 $t x_t\to3$（$t\to0$）。解释这与最小代价的连续性为何不矛盾。

</div>

<div data-mb-exercise="ch23-ex05">

对 $A=(2,0)^{\mathsf T}$、$b=(0,1)^{\mathsf T}$，若联合数据的算符范数误差不超过 $1/10$，用命题 23.3 认证有限解并给出 $\|\widetilde x-x\|_2$ 的精确有理上界。

</div>
