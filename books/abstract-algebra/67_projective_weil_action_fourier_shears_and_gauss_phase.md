# 第六十七章　有限射影 Weil 作用：Fourier、辛剪切与 Gauss 相位

本章利用有限 Heisenberg 群表示的 Stone–von Neumann 唯一性构造辛群的射影 Weil 表示。每个辛变换诱导一个固定中心的群自同构，相应的扭转表示与原表示等价，其酉交织算子唯一至一个单位模标量。以下证明所选实现满足射影乘法，并给出线性坐标变换、二次相位剪切及有限 Fourier 变换的显式实现。最后通过秩一关系计算其中出现的 Gauss 标量。

## 67.1 辛自同构与唯一到标量的实现

沿用[上一章](66_symplectic_heisenberg_groups_and_stone_von_neumann.md)中奇特征有限域 $F$、辛空间 $(W,\omega)$、群 $H(W)$ 和非平凡中心字符 $\psi$ 的记号。辛群定义为
$$
 \operatorname{Sp}(W,\omega)=\{g\in\operatorname{GL}_F(W):
        \omega(gv,gw)=\omega(v,w)\text{ 对所有 }v,w\in W\}.
$$
每个 $g$ 在 $H(W)$ 上定义自同构 $\alpha_g(v,z)=(gv,z)$：根据 (66.1)，该映射保持乘法，因为 $g$ 保持 $\omega$，逆映射为 $\alpha_{g^{-1}}$。此外 $\alpha_g$ 在中心上恒等，满足 $\alpha_g\alpha_h=\alpha_{gh}$。

固定 Heisenberg 不可约表示 $\rho=\rho_\psi$。扭转表示 $\rho\circ\alpha_g$ 仍不可约，因为自同构为满射，原表示与扭转后的表示有相同的算子像，所以不变子空间相同。它们的中心作用也相同。由唯一性定理，存在可逆线性算子 $S_g$ 使
$$
 \boxed{S_g\rho(h)S_g^{-1}=\rho(\alpha_g(h))
 \quad(h\in H(W)).}
 \tag{67.1}
$$
若 $S_g'$ 同样满足此条件，$(S_g')^{-1}S_g$ 与所有 $\rho(h)$ 对易，由 Schur 引理是非零标量。因此 $S_g$ 的选择仅相差非零复标量。还可将每个 $S_g$ 酉化：因为 $\rho$ 与其扭转都酉，$S_g^\ast S_g$ 与 $\rho(h)$ 对易，故为恒等算子的正实数倍；除以该正实数的正平方根，即得酉实现，不同酉实现间的标量具有单位模。

## 67.2 射影乘法与乘子

对于任意辛变换 $g,h$，利用式 (67.1)，
$$
 \begin{aligned}
 S_gS_h\rho(k)(S_gS_h)^{-1}
 &=S_g\rho(\alpha_h(k))S_g^{-1}\\
 &=\rho(\alpha_g\alpha_h(k))
  =\rho(\alpha_{gh}(k)).
 \end{aligned}
$$
因此 $S_gS_h$ 与 $S_{gh}$ 实现同一自同构，二者相差一个标量：
$$
 S_gS_h=c(g,h)S_{gh}.
 \tag{67.2}
$$
若各实现均为酉算子，则 $c(g,h)\in U(1)$。可选 $S_1=I$，于是 $c(1,g)=c(g,1)=1$。由算子的结合律，
$$
 \boxed{c(g,h)c(gh,k)=c(h,k)c(g,hk).}
 \tag{67.3}
$$
因此 $c$ 是辛群上的归一化单位模二余循环（系数群为单位圆且群作用平凡）。若将实现改为 $S'_g=b(g)S_g$，其中 $b(g)\in U(1)$ 且 $b(1)=1$，则
$$
 c'(g,h)=\frac{b(g)b(h)}{b(gh)}c(g,h).
$$
所以改变实现的标量选择使乘子乘以一个余边界，故乘子的上同调类不变。参见[射影表示与乘子](48_projective_representations_and_multiplier_cocycles.md)，该射影作用为 $\operatorname{Sp}(W,\omega)$ 到射影酉群的群同态，但所选 $S_g$ 不必满足普通群表示的乘法关系。

在奇特征有限域上，这种作用可经适当的标量归一化得到线性 Weil 表示，本章仅证明由唯一性导出的**射影** Weil 作用并给出显式实现算子；尚未证明一般秩的乘子为余边界。以下计算阐明其中的标量问题。

## 67.3 三类辛变换的显式实现

在标准辛坐标 $W=F^m\oplus F^m$ 中，令 $\omega((x,y),(x',y'))=x\cdot y'-y\cdot x'$，并使用上一章的函数空间表示 $\rho(x,y,z)=\psi(z+x\cdot y/2)M_yT_x$。

**线性坐标变换。** 对 $A\in\operatorname{GL}_m(F)$，定义
$$
 g_A(x,y)=(Ax,A^{-\mathsf T}y),\qquad
 (D_Af)(t)=f(A^{-1}t).
$$
这里 $A^{-\mathsf T}=(A^{-1})^\mathsf T$。由于 $g_A$ 保持点积配对，故为辛变换，而 $D_A$ 是相应的酉置换算子。直接计算
$$
 D_AT_xD_A^{-1}=T_{Ax},\qquad
 D_AM_yD_A^{-1}=M_{A^{-\mathsf T}y}.
$$
又由 $(Ax)\cdot(A^{-\mathsf T}y)=x\cdot y$，得到 $D_A$ 恰实现 $g_A$。

**辛剪切。** 对称矩阵 $B^\mathsf T=B$ 定义
$$
 l_B(x,y)=(x,y+Bx),\qquad
 (C_B f)(t)=\psi(-t^\mathsf TBt/2)f(t).
$$
因为 $x^\mathsf T Bx'=x'^\mathsf T Bx$，辛形式中两个附加双线性项相抵消，所以 $l_B$ 是辛变换，$C_B$ 是对角酉矩阵。它与所有 $M_y$ 对易，对平移算子则有
$$
 \begin{aligned}
 (C_BT_xC_B^{-1}f)(t)
 &=\psi(-t^\mathsf TBt/2+(t+x)^\mathsf TB(t+x)/2)f(t+x)\\
 &=\psi(t^\mathsf TBx+x^\mathsf TBx/2)f(t+x).
 \end{aligned}
$$
故 $C_BT_xC_B^{-1}=\psi(x\cdot Bx/2)M_{Bx}T_x$。代入 $\rho(x,y,z)$，标量因子与变换后的点积 $(x)\cdot(y+Bx)$ 一致，所以得到
$$
 C_B\rho(x,y,z)C_B^{-1}=\rho(x,y+Bx,z).
$$

**Fourier 变换。** 定义
$$
 J(x,y)=(y,-x),\qquad
 (\mathcal Ff)(t)=q^{-m/2}\sum_{u\in F^m}\psi(t\cdot u)f(u).
$$
$J$ 保持辛形式，$\mathcal F$ 的酉性由加法字符正交性得到。具体来说，
$\sum_{u\in F^m}\psi((t-v)\cdot u)$ 在 $t=v$ 时等于 $q^m$，否则为零，从而验证 Fourier 矩阵的各行构成标准正交组。逐项换元可得
$$
 \mathcal F T_x\mathcal F^{-1}=M_{-x},\qquad
 \mathcal F M_y\mathcal F^{-1}=T_y.
$$
于是 Weyl 算子经共轭为
$$
 \begin{aligned}
 \mathcal F\rho(x,y,z)\mathcal F^{-1}
 &=\psi(z+x\cdot y/2)T_yM_{-x}\\
 &=\psi(z-x\cdot y/2)M_{-x}T_y
 =\rho(y,-x,z).
 \end{aligned}
$$
第二步使用平移与相位乘法的交换关系 (66.3)。由此得到 $J$ 的实现。再直接计算 Fourier 的平方：
$$
 \mathcal F^2f(t)
 =q^{-m}\sum_{u,v}\psi(u\cdot(t+v))f(v)
 =f(-t).
 \tag{67.4}
$$
这也与 $J^2=-I$ 的坐标反射实现一致。

上述三种算子都是显式酉实现；其中 $D_A$ 满足对应坐标变换的乘法关系，$C_BC_{B'}=C_{B+B'}$，不同类型算子复合时，仍须验证相互关系中的标量。此处尚未选择使整个辛群乘法严格成立的相位归一。

## 67.4 秩一关系中的二次 Gauss 相位

取秩一 $m=1$。此时 $J$ 对应矩阵
$\begin{pmatrix}0&1\\-1&0\end{pmatrix}$，而剪切 $l_1$ 对应 $\begin{pmatrix}1&0\\1&1\end{pmatrix}$。直接计算得 $Jl_1=\begin{pmatrix}1&1\\-1&0\end{pmatrix}$，该矩阵满足二次特征方程，故 $(Jl_1)^3=-I$，在所有奇特征下成立。

取此前定义的 Fourier 算子 $\mathcal F$ 与剪切算子 $C=C_1$，令 $K=\mathcal FC$，则其矩阵核为
$$
 K(t,u)=q^{-1/2}\psi(tu-u^2/2).
$$
记二次 Gauss 和 $G_0=\sum_{z\in F}\psi(-z^2/2)$。完成平方可得
$$
 \begin{aligned}
 K^2(t,v)
 &=q^{-1}\sum_u\psi(tu-u^2/2+uv-v^2/2)\\
 &=q^{-1}G_0\psi(t^2/2+tv).
 \end{aligned}
$$
将指数中关于 $u$ 的部分写成
$-(u-(t+v))^2/2+(t+v)^2/2-v^2/2$ 后，平移求和不改变二次 Gauss 和。再乘一次 $K$，得到
$$
 \begin{aligned}
 K^3(t,w)
 &=q^{-3/2}G_0\sum_v\psi(t^2/2+tv+vw-w^2/2)\\
 &=q^{-1/2}G_0\,\mathbf1_{\{w=-t\}},
 \end{aligned}
$$
最后一步利用 $\sum_v\psi(v(t+w))$ 在 $w=-t$ 时为 $q$，其余为零；和值非零时额外指数 $(t^2-w^2)/2$ 也为零。

因此所求算子关系为
$$
 \boxed{(\mathcal F C)^3=\gamma\,\mathcal F^2,\qquad
       \gamma=q^{-1/2}\sum_{z\in F}\psi(-z^2/2).}
 \tag{67.5}
$$
$\gamma$ 是单位模标量。其绝对值可直接由 Gauss 和计算得到：将二次和与共轭相乘，
$$
 |G_0|^2=\sum_{u,v}\psi(-(u^2-v^2)/2)
 =\sum_{a,b}\psi(-ab/2)=q,
$$
作双射换元 $a=u-v,b=u+v$，其可逆性来自奇特征假设；对 $b\ne0$ 内层求和为零，$b=0$ 贡献 $q$。所以 $|\gamma|=1$。这也与两侧算子均酉相符。

式 (67.5) 具体给出了射影关系中的标量因子。它说明辛矩阵的乘法关系在未经相位归一化的酉实现中可能附带一个非平凡的 Gauss 相位。若要构造线性表示，就必须统一选择所有实现的相位，仅验证各算子满足共轭式 (67.1) 不足以证明普通群表示的乘法关系。

## 习题

<div data-mb-exercise="ch67-ex01">

证明辛群的自同构扭转保持中心字符，并说明如何由上一章唯一性定理得到式 (67.1) 的可逆算子。

</div>

<div data-mb-exercise="ch67-ex02">

从算子结合律推导式 (67.3)，并证明当 $S'_g=b(g)S_g$ 时乘子变更公式。

</div>

<div data-mb-exercise="ch67-ex03">

取 $m=1$，$A=a\ne0$，验证 $D_aT_xD_a^{-1}=T_{ax}$ 和 $D_aM_yD_a^{-1}=M_{a^{-1}y}$，说明 Weyl 算子中的二分之一点积项为何保持不变。

</div>

<div data-mb-exercise="ch67-ex04">

利用加法字符正交性验证有限 Fourier 变换的平方 $\mathcal F^2f(t)=f(-t)$，并说明为什么其四次方为恒等。

</div>

<div data-mb-exercise="ch67-ex05">

取 $F=\mathbb F_3$、$m=1$、$\psi(t)=e^{2\pi it/3}$。计算式 (67.5) 中的 $\gamma$，并写出相应的秩一关系。

</div>
