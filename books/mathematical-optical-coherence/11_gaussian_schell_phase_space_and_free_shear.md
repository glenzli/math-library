# 第十一章　光斑在传播中变宽，为什么相干模态没有变多

第十章把同一个高斯光斑拆成了强度宽度与相干长度两个尺度。现在让它在没有截光的理想自由空间中传播：不同角度的成分向两侧移动，光斑可以越走越宽，既有的混合程度却不能仅凭变宽就说发生了变化。把相干核沿位置差作 Fourier 变换，可以在一张二维图上同时看到位置展宽、局部相位倾斜和始终不变的量。

## 11.1 对位置差而不是对光斑中心变换

在单横向坐标的标量近轴模型中，背景波数记 $k_0>0$，传播距离记 $z$，取 $\tau=z/k_0$。用角空间频率 $p$（和横向坐标互为 Fourier 变量），自由传播算子 $U_\tau$ 的 Fourier 乘子为 $e^{-i\tau p^2/2}$。它是模一乘子，故在 $L^2$ 上酉。相干算子由 $K_0$ 变为 $K_\tau=U_\tau K_0U_\tau^*$，核仍记作 $W_\tau(x,y)$。设起始核足够光滑且快速衰减，以下公式特别适用于本章的高斯核。

写中点 $u=(x+y)/2$、差距 $v=x-y$。若总强度 $T=\operatorname{Tr}K_0>0$，定义归一化的相空间函数
$$
\mathcal W_\tau(u,p)=\frac{1}{2\pi T}\int_{\mathbb R}e^{-ipv}W_\tau(u+v/2,u-v/2)\,dv.
\tag{11.1}
$$
其 $p$ 方向积分为 $I_\tau(u)/T$，由 Fourier 反演在 $v=0$ 得到。一般的正算子 $K_\tau$ 不保证 $\mathcal W_\tau$ 逐点非负，所以不能普遍把 (11.1) 称作概率密度。下节算出的高斯情形确实非负，才使用协方差的词汇。

**命题 11.1（自由传播是相空间剪切）。** 对上述核，
$$
\mathcal W_\tau(u,p)=\mathcal W_0(u-\tau p,p).
\tag{11.2}
$$

**证明。** 从 Fourier 乘子求 $\tau$ 导数，场满足 $\partial_\tau E=(i/2)\partial_x^2 E$，故核满足 $\partial_\tau W=(i/2)(\partial_x^2-\partial_y^2)W$。也可在核的两变量 Fourier 侧直接对乘子求导。换成中点、差距后，$\partial_x^2-\partial_y^2=2\partial_u\partial_v$。在 (11.1) 对 $v$ 分部积分，$\partial_v$ 变成 $ip$，于是 $\partial_\tau\mathcal W_\tau=-p\partial_u\mathcal W_\tau$。沿 $u=u_0+\tau p$ 导数为零，正好给 (11.2)。这也固定了传播剪切的符号：正空间频率使横向中心向正侧移动。

## 11.2 高斯切片给两条可测宽度

在第十章的 Gaussian–Schell 相干核上加可控的二次相位：
$$
W_0(x,y)=I_0\exp\!\left[-\frac{x^2+y^2}{4s^2}
-\frac{(x-y)^2}{2\ell^2}+\frac{i\beta}{2}(x^2-y^2)\right].
$$
二次相位来自给场乘 $e^{i\beta x^2/2}$，不改强度；取 $\ell=\infty$ 表示去掉相干衰减项。以 $\alpha=1/(4s^2)+1/\ell^2$ 记初始的条件空间频率方差。在中点–差距变量中，衰减为 $e^{-u^2/(2s^2)-\alpha v^2/2}$，相位为 $e^{i\beta uv}$。对 $v$ 作高斯 Fourier 变换，(11.1) 成为 $u\sim N(0,s^2)$ 且 $p\mid u\sim N(\beta u,\alpha)$ 的联合密度。于是协方差是
$$
\Sigma_0=\begin{pmatrix}s^2&\beta s^2\\ \beta s^2&\beta^2s^2+\alpha\end{pmatrix},
\qquad
\Delta=\det\Sigma_0=s^2\alpha=\frac14+\frac{s^2}{\ell^2}.
\tag{11.3}
$$

**定理 11.2（传播后的两种宽度与模态）。** 写相空间协方差为 $\Sigma_\tau=\begin{pmatrix}A_\tau&B_\tau\\ B_\tau&C_\tau\end{pmatrix}$。若初始条目为 $A,B,C$，则
$$
A_\tau=A+2\tau B+\tau^2C,\qquad B_\tau=B+\tau C,\qquad C_\tau=C.
\tag{11.4}
$$
强度标准差是 $s_\tau=\sqrt{A_\tau}$；有限的相干长度为 $\ell_\tau=\sqrt{A_\tau/(\Delta-1/4)}$。当 $\Delta=1/4$ 时取 $\ell_\tau=\infty$。首模份额为 $2/(1+2\sqrt\Delta)$，有效模态数为 $2\sqrt\Delta$，均不依传播距离改变。

**证明。** (11.2) 变换随机坐标为 $(u+\tau p,p)$，直接算协方差得 (11.4)，代入可见 $A_\tau C_\tau-B_\tau^2=AC-B^2=\Delta$。对任一中心二维高斯协方差 $\begin{pmatrix}A'&B'\\ B'&C'\end{pmatrix}$，将 $p$ 写成 $(B'/A')u$ 加一个与 $u$ 独立的零均值高斯项，其方差为 $\Delta/A'$。这是对二元高斯密度直接配方的结果。还原 (11.1) 得
$$
W(u+v/2,u-v/2)
=\frac{T}{\sqrt{2\pi A'}}
\exp\!\left[-\frac{u^2}{2A'}-\frac{\Delta v^2}{2A'}+i\frac{B'}{A'}uv\right].
\tag{11.5}
$$
将位置差的衰减拆成强度包络内的 $1/(8A')$ 和额外项 $1/(2\ell_\tau^2)$，得 $\ell_\tau$ 公式。恢复的二次相位不改变相干算子的模态份额，故代入第十章的两条模态公式即可。更直接地，$K_\tau=U_\tau K_0U_\tau^*$，整个谱都保持；新模态是旧模态经过同一酉传播的像。

换言之，在有限相干时 $\ell_\tau/s_\tau=1/\sqrt{\Delta-1/4}$。传播能把强度宽度和相干宽度一起放大，也能在会聚波前中一起缩小；绝对长度变了，不意味着用光斑宽度衡量的相干比例变了。

## 习题

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 取 $s=1,\ell=2,\beta=0,\tau=2$，求传播后的 $A_\tau,B_\tau,C_\tau$、强度和相干宽度，并求二次相位系数。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 取 $s=1,\ell=\infty,\beta=-1/2$。求 $\tau=1$ 的位置方差和位置–频率协方差。光斑缩小会不会使有效模态数低于一？

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 直接用 (11.5) 把观测到的中心高斯协方差 $A'=4,B'=2,C'=2$ 写回相干核，读出相干长度及二次相位系数。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 不假定核是高斯。若 $K_0$ 的某个特征值为 $\lambda_j$、单位模态为 $\psi_j$，证明传播后 $U_\tau\psi_j$ 是同一特征值的单位模态，并说明非零谱的重数为何也不变。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 先给中心 Gaussian–Schell 场乘统一倾斜相位 $e^{ip_0x}$，再自由传播。求空间频率与位置两个均值、协方差相对原实验的变化。不要把平移中心与二次相位导致的协方差变化混在一起。

</div>

[本章习题解答](SOLUTIONS.md#第十一章)
