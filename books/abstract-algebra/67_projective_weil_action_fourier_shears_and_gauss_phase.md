# 第六十七章　有限射影 Weil 作用：Fourier、辛剪切与 Gauss 相位

有限 Heisenberg 群的定义直接来自辛形式，因此每个保持辛形式的线性变换都会给出一个保持中心不变的群自同构。上一章的 Stone–von Neumann 唯一性于是有了新的用途：把固定中心字符的不可约表示沿这样的自同构作扭转，结果必与原表示等价。我们为每个辛变换选一个实现这种等价的酉同态，得到精确到标量的群作用。下面将证明这个射影表示的乘法律，并在函数空间中具体计算线性坐标变换、二次相位剪切和有限 Fourier 变换所对应的辛作用；最后用一个秩一关系展示 Gauss 和如何成为标量相位，而不是把射影表示未经核查地称为普通表示。

## 67.1 辛自同构与唯一到标量的实现

沿用[上一章](66_symplectic_heisenberg_groups_and_stone_von_neumann.md)中奇特征有限域 $F$、辛空间 $(W,\omega)$、群 $H(W)$ 和非平凡中心字符 $\psi$ 的记号。辛群定义为
$$
 \operatorname{Sp}(W,\omega)=\{g\in\operatorname{GL}_F(W):
        \omega(gv,gw)=\omega(v,w)\text{ 对所有 }v,w\in W\}.
$$
每个 $g$ 作用在 $H(W)$ 上定义自同构 $\alpha_g(v,z)=(gv,z)$：根据 (66.1)，这保持乘法恰因为 $g$ 保持 $\omega$，逆映射为 $\alpha_{g^{-1}}$。而且 $\alpha_g$ 在中心上恒等，满足 $\alpha_g\alpha_h=\alpha_{gh}$。

固定唯一等价类的 Heisenberg 不可约表示 $\rho=\rho_\psi$。扭转表示 $\rho\circ\alpha_g$ 仍不可约，因为群自同构满射，原表示与扭转后的表示有相同的实际算子像，所以不变子空间相同。它们的中心作用也相同。由唯一性定理，存在可逆线性算子 $S_g$ 使
$$
 \boxed{S_g\rho(h)S_g^{-1}=\rho(\alpha_g(h))
 \quad(h\in H(W)).}
 \tag{67.1}
$$
若 $S_g'$ 同样满足此条件，$(S_g')^{-1}S_g$ 与所有 $\rho(h)$ 对易，由 Schur 引理是非零标量。因此 $S_g$ 的等价实现唯一到非零复标量。还可以将每个 $S_g$ 酉化：因为 $\rho$ 与其扭转都酉，$S_g^\ast S_g$ 与 $\rho(h)$ 对易，故为正常数倍恒等；除以该正常数的正平方根，便得到酉实现，剩余任意因子绝对值为一。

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
因此 $S_gS_h$ 与 $S_{gh}$ 实现同一个自同构，二者相差一个标量：
$$
 S_gS_h=c(g,h)S_{gh}.
 \tag{67.2}
$$
若各实现已酉化，则 $c(g,h)\in U(1)$。可选 $S_1=I$，于是 $c(1,g)=c(g,1)=1$。由三个算子的结合律，
$$
 \boxed{c(g,h)c(gh,k)=c(h,k)c(g,hk).}
 \tag{67.3}
$$
因此 $c$ 是群上取值于单位圆的一个归一二阶余循环（单位圆上取平凡的群作用）。若将实现改为 $S'_g=b(g)S_g$，其中 $b(g)\in U(1)$ 且 $b(1)=1$，则
$$
 c'(g,h)=\frac{b(g)b(h)}{b(gh)}c(g,h).
$$
所以标量选择使乘子只改变一个余边界，其上同调类不改变。参考以前的[射影表示与乘子](48_projective_representations_and_multiplier_cocycles.md)，这种作用应理解为 $\operatorname{Sp}(W,\omega)$ 到射影酉群的真正同态，而并非原来所选全部 $S_g$ 必满足严格的普通乘法。

在奇特征有限域上，这种作用还可以经过合适的标量选择得到线性 Weil 表示，但本章证明的是由唯一性直接给出的**射影** Weil 作用以及一些明确的实现算子；没有一般性地证明乘子是余边界。下面的显式计算正说明那一步必须另行核对。

## 67.3 三类辛变换的显式实现

在标准辛坐标 $W=F^m\oplus F^m$ 中，令 $\omega((x,y),(x',y'))=x\cdot y'-y\cdot x'$，并使用上一章的函数空间表示 $\rho(x,y,z)=\psi(z+x\cdot y/2)M_yT_x$。

**线性坐标变换。** 对 $A\in\operatorname{GL}_m(F)$，定义
$$
 g_A(x,y)=(Ax,A^{-\mathsf T}y),\qquad
 (D_Af)(t)=f(A^{-1}t).
$$
这里 $A^{-\mathsf T}=(A^{-1})^\mathsf T$。显然 $g_A$ 保持点积交叉项，因此为辛变换，而 $D_A$ 是酉置换。直接计算
$$
 D_AT_xD_A^{-1}=T_{Ax},\qquad
 D_AM_yD_A^{-1}=M_{A^{-\mathsf T}y}.
$$
再注意 $(Ax)\cdot(A^{-\mathsf T}y)=x\cdot y$，可知 $D_A$ 恰实现 $g_A$。

**辛剪切。** 对称矩阵 $B^\mathsf T=B$ 定义
$$
 l_B(x,y)=(x,y+Bx),\qquad
 (C_B f)(t)=\psi(-t^\mathsf TBt/2)f(t).
$$
因为 $x^\mathsf T Bx'=x'^\mathsf T Bx$，辛形式中两项附加交叉因子相减为零，所以 $l_B$ 是辛变换，$C_B$ 是对角酉矩阵。它与所有 $M_y$ 对易，而对平移，
$$
 \begin{aligned}
 (C_BT_xC_B^{-1}f)(t)
 &=\psi(-t^\mathsf TBt/2+(t+x)^\mathsf TB(t+x)/2)f(t+x)\\
 &=\psi(t^\mathsf TBx+x^\mathsf TBx/2)f(t+x).
 \end{aligned}
$$
故 $C_BT_xC_B^{-1}=\psi(x\cdot Bx/2)M_{Bx}T_x$。代入完整的 $\rho(x,y,z)$，标量因子与新的点积 $(x)\cdot(y+Bx)$ 一致，所以得到
$$
 C_B\rho(x,y,z)C_B^{-1}=\rho(x,y+Bx,z).
$$

**Fourier 变换。** 定义
$$
 J(x,y)=(y,-x),\qquad
 (\mathcal Ff)(t)=q^{-m/2}\sum_{u\in F^m}\psi(t\cdot u)f(u).
$$
$J$ 保持辛形式，$\mathcal F$ 由加法字符正交性是酉算子。具体来说，
$\sum_{u\in F^m}\psi((t-v)\cdot u)$ 在 $t=v$ 时等于 $q^m$，否则为零，从而直接核对 Fourier 矩阵的各行正交及单位范数。逐项换元可得
$$
 \mathcal F T_x\mathcal F^{-1}=M_{-x},\qquad
 \mathcal F M_y\mathcal F^{-1}=T_y.
$$
于是完整 Weyl 算子在共轭后为
$$
 \begin{aligned}
 \mathcal F\rho(x,y,z)\mathcal F^{-1}
 &=\psi(z+x\cdot y/2)T_yM_{-x}\\
 &=\psi(z-x\cdot y/2)M_{-x}T_y
 =\rho(y,-x,z).
 \end{aligned}
$$
第二步使用位置与相位不交换的公式 (66.3)。这正是 $J$ 的实现。再直接计算 Fourier 的平方：
$$
 \mathcal F^2f(t)
 =q^{-m}\sum_{u,v}\psi(u\cdot(t+v))f(v)
 =f(-t).
 \tag{67.4}
$$
这也与 $J^2=-I$ 的线性坐标实现相符。

上述三种算子都是完全显式的酉实现；其中 $D_A$ 对相应变换严格满足乘法，$C_BC_{B'}=C_{B+B'}$，而不同类别组合时需要核对跨类别的关系和标量。此处没有使用它们构造整个辛群线性表示的特殊相位归一。

## 67.4 秩一关系中的二次 Gauss 相位

取秩一 $m=1$。此时 $J$ 对应矩阵
$\begin{pmatrix}0&1\\-1&0\end{pmatrix}$，而剪切 $l_1$ 对应 $\begin{pmatrix}1&0\\1&1\end{pmatrix}$。易算 $Jl_1=\begin{pmatrix}1&1\\-1&0\end{pmatrix}$，其平方减一次再加单位阵为零，故 $(Jl_1)^3=-I$，在所有奇特征下成立。

选用已定义的 Fourier 算子 $\mathcal F$ 与剪切算子 $C=C_1$，令 $K=\mathcal FC$，则其矩阵核为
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
确实将指数中关于 $u$ 的部分写成
$-(u-(t+v))^2/2+(t+v)^2/2-v^2/2$ 后，平移求和不改变二次 Gauss 和。再乘一次 $K$，得到
$$
 \begin{aligned}
 K^3(t,w)
 &=q^{-3/2}G_0\sum_v\psi(t^2/2+tv+vw-w^2/2)\\
 &=q^{-1/2}G_0\,\mathbf1_{\{w=-t\}},
 \end{aligned}
$$
最后由于 $\sum_v\psi(v(t+w))$ 恰在 $w=-t$ 时为 $q$，其余为零；非零情形下额外指数 $(t^2-w^2)/2$ 也为零。

因此这个有明确辛关系的算子乘积精确等于
$$
 \boxed{(\mathcal F C)^3=\gamma\,\mathcal F^2,\qquad
       \gamma=q^{-1/2}\sum_{z\in F}\psi(-z^2/2).}
 \tag{67.5}
$$
$\gamma$ 是单位模数的标量。可以不使用复杂的 Gauss 和符号公式而直接核对：将二次和与共轭相乘，
$$
 |G_0|^2=\sum_{u,v}\psi(-(u^2-v^2)/2)
 =\sum_{a,b}\psi(-ab/2)=q,
$$
这里作双射换元 $a=u-v,b=u+v$，因为特征为奇；对 $b\ne0$ 内层求和为零，$b=0$ 给 $q$。所以 $|\gamma|=1$。这也与两侧算子均酉相符。

式 (67.5) 正是射影关系中标量不应丢去的一个具体实例。它说明同样的辛矩阵关系在未调整相位的酉实现中可能附带一个非平凡的 Gauss 相位。若后来需要真正的线性表示，就必须统一选择所有实现的相位，不能仅凭每个单独算子满足共轭式 (67.1) 而断言所有群关系已经精确成立。

## 习题

<div data-mb-exercise="ch67-ex01">

证明辛群的自同构扭转保持中心字符，并说明为什么由上一章唯一性定理能得到式 (67.1) 的可逆算子。

</div>

<div data-mb-exercise="ch67-ex02">

从算子结合律推导式 (67.3)，并证明当 $S'_g=b(g)S_g$ 时乘子变更公式。

</div>

<div data-mb-exercise="ch67-ex03">

取 $m=1$，$A=a\ne0$，直接核对 $D_aT_xD_a^{-1}=T_{ax}$ 和 $D_aM_yD_a^{-1}=M_{a^{-1}y}$，说明 Weyl 算子中的半点积标量为何保持。

</div>

<div data-mb-exercise="ch67-ex04">

利用加法字符正交性直接核对有限 Fourier 变换的平方 $\mathcal F^2f(t)=f(-t)$，并说明为何四次方为恒等。

</div>

<div data-mb-exercise="ch67-ex05">

取 $F=\mathbb F_3$、$m=1$、$\psi(t)=e^{2\pi it/3}$。计算式 (67.5) 中的 $\gamma$，并写出相应的秩一关系。

</div>
