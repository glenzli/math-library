# 第二十五章　一个固定双向量何时生成群上的括号

具体找群余循环未必容易。一个简单做法是取单位元处的固定双向量 $r$，在每个点分别左移和右移，然后相减。这样的差一定满足乘法；Jacobi 却不要求 $r$ 的 Schouten 自括号为零，只要求它在共轭下不变。这个区别用 $2\times2$ 矩阵就能算出来。

## 25.1 两种平移之差与修正的零条件

仍设 $G$ 为实有限维 Lie 群。给定 $r\in\bigwedge^2\mathfrak g$，取
$$
 \pi_r=r^L-r^R,\qquad r^L_g=(L_g)_*r,\qquad r^R_g=(R_g)_*r .
 \tag{25.1}
$$
其右平移模型为 $P_r(g)=\operatorname{Ad}_g r-r$，故由上一章它是乘法的，且 $\delta_r(X)=\operatorname{ad}_X r$。在群余循环语言里 $P_r$ 是由 $r$ 得到的**余边界**，所以称这种 $\pi_r$ 为余边界型。不是所有一余循环都来自这种写法，例如上一章仿射群系数中的 $b$ 项。

用 Schouten 括号的标准约定：两个分解双向量先取四个向量场之间的普通 Lie 括号，再在剩余项中按顺序补外积，即
$$
 [A_1\wedge A_2,B_1\wedge B_2]
 =\sum_{i,j=1}^2(-1)^{i+j}[A_i,B_j]
    \wedge A_{3-i}\wedge B_{3-j} .
 \tag{25.2}
$$
在 Lie 代数外幂中公式相同。对张量场，Schouten 自括号为零等价于 Jacobi（将 (25.2) 展开在坐标场上，剩余系数就是坐标函数的 Jacobi 和的两倍）。本章只用这一零条件，不将无关的符号约定混到坐标泊松括号中。

**命题 25.1（余边界的 Poisson 判据）。** $\pi_r$ 是 Poisson 张量，当且仅当 $[r,r]$ 被所有 $\operatorname{Ad}_g$ 固定。若 $G$ 连通，这等价于 $\operatorname{ad}_X[r,r]=0$ 对每个 $X\in\mathfrak g$ 成立。特别地，$[r,r]=0$ 是充分条件，称此时的 $r$ 为三角型；它不是必要条件。

**证明。** 左不变场的括号对应 Lie 代数的原括号，右不变场对应其相反括号（取逆将 $X^L$ 送到 $-X^R$）。左右不变场的流是两种互相交换的平移，故跨边的括号为零。由 (25.2) 展开得
$$
 [\pi_r,\pi_r]=[r,r]^L-[r,r]^R.
$$
右平移到单位元，右侧为 $\operatorname{Ad}_g[r,r]-[r,r]$，给出第一条等价。对 $\operatorname{Ad}_{\exp(tX)}$ 求导得第二条的必要性，反向用 $\operatorname{Ad}_{\exp(tX)}=\exp(t\operatorname{ad}_X)$，再用连通 Lie 群由单位元邻域生成，从而得到所有 $g$ 上的不变性。

## 25.2 在三维 Lie 代数中算出三角条件

在 $\mathfrak{sl}_2(\mathbb R)$ 取
$$
 H=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\quad
 E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\quad
 F=\begin{pmatrix}0&0\\1&0\end{pmatrix}.
$$
普通矩阵换位子给 $[H,E]=2E$、$[H,F]=-2F$、$[E,F]=H$。令 $\Omega=H\wedge E\wedge F$。

**推论 25.2（所有固定双向量都给泊松括号，但有些不是三角型）。** 对
$$
 r=\alpha H\wedge E+\beta H\wedge F+\gamma E\wedge F
$$
有 $[r,r]=2(\gamma^2-4\alpha\beta)\Omega$。每个这样的 $r$ 都使 (25.1) 成为 $SL_2(\mathbb R)$ 上的 Poisson 张量，且恰在 $\gamma^2=4\alpha\beta$ 时为三角型。

**证明。** 对 $\operatorname{ad}_H,\operatorname{ad}_E,\operatorname{ad}_F$ 逐个用上述交换表，迹均为零；对顶阶外幂的导子作用等于迹乘该体积，因此 $\operatorname{ad}_X\Omega=0$。群 $SL_2(\mathbb R)$ 连通：对第一列施加旋转可将其移到正水平轴，余下是具有正对角线的上三角矩阵；旋转群和这个三角子群都连通。所以 $\Omega$ 在所有伴随变换下不变。

由 (25.2)，$[E\wedge F,E\wedge F]=2[E,F]\wedge E\wedge F=2\Omega$。两项 $H\wedge E$ 和 $H\wedge F$ 的自括号都有重复外积，故各为零。二者的交叉括号为 $-4\Omega$：分别从 $[H,F]=-2F$ 和 $[E,H]=-2E$ 得到 $-2\Omega$。它们与 $E\wedge F$ 的交叉括号都因重复而消失。双向量的 Schouten 括号在两个自变量间对称，所以交叉项贡献 $-8\alpha\beta\Omega$。代入命题 25.1 即得。

因此取 $r=E\wedge F$ 时，自括号正是 $2\Omega$，并不为零，却仍通过了群上的 Jacobi 检查。强加普通零条件会漏掉这一整类例子。

## 25.3 一个可以直接计算辛叶的群括号

令
$$
 g=\begin{pmatrix}a&b\\ c&d\end{pmatrix},\qquad ad-bc=1,
 \qquad r=E\wedge F .
$$
左不变场在矩阵点的值为 $gE,gF$，右不变场的值为 $Eg,Fg$。分别作为对四个坐标求导的向量，它们是
$$
 \begin{array}{c|rrrr}
 &a&b&c&d\\\hline
 E^L&0&a&0&c\\
 F^L&b&0&d&0\\
 E^R&c&d&0&0\\
 F^R&0&0&a&b
 \end{array}
$$
把两组外积相减，就得到下列六个坐标括号，其余由反对称性给出：
$$
 \{a,b\}=-ab,\quad \{a,c\}=-ac,\quad \{a,d\}=-2bc,\quad
 \{b,c\}=0,\quad \{b,d\}=-bd,\quad \{c,d\}=-cd .
 \tag{25.3}
$$

**命题 25.3（秩的跳变与一个局部 Casimir）。** 在矩阵对角子群 $b=c=0$ 上，$\pi_r$ 的秩是零；其余各点秩是二。在开集 $c\ne0$ 中，$b/c$ 是 Casimir，该开集内的辛叶恰是其各水平集的连通分量。

**证明。** 在对角子群上 (25.3) 的所有项都为零，且四个矩阵坐标的微分张成余切空间，所以张量为零。若 $b,c$ 不全零，且 $a,d$ 至少有一个非零，公式中有形如 $ab,ac,bd,cd$ 的非零项。若 $a=d=0$，则 $bc=-1$，故 $\{a,d\}\ne0$。在三维流形上非零反对称张量秩恰为二。

当 $c\ne0$ 时，$\{a,b/c\}=0$，因为 $\{a,b\}c-b\{a,c\}=0$；与 $d$ 的括号同理，与 $b,c$ 的括号也直接为零，所以它和所有函数的括号为零。在该开集可用 $(a,d,c)$ 作坐标，因为 $b=(ad-1)/c$；函数 $b/c=(ad-1)/c^2$ 的微分不会为零：若 $a,d$ 不全零，至少一个相应偏导非零，否则 $c$ 偏导为 $2/c^3\ne0$。因此水平集是二维光滑切片；Casimir 条件使秩二的辛方向恰张成切片的全部切空间。每个连通分量便是一片叶。这里描述的是开集 $c\ne0$ 的叶，不需靠一个在 $c=0$ 无定义的比值给全群贴标签。

## 习题

<div data-mb-exercise="ch25-ex01">

取第二十四章的仿射群，判定哪些 $\pi=(\alpha(e^t-1)+\beta b)\partial_t\wedge\partial_b$ 来自 (25.1)，并写出相应 $r$。

</div>

<div data-mb-exercise="ch25-ex02">

在仿射群与加法 $\mathbb R$ 的直积上，取新增中心方向 $Z$，令 $r=H\wedge(E+Z)$。证明所得 $\pi_r$ 是乘法的，但不是 Poisson；再用实坐标 $(t,b,s)$ 复算 Jacobi 的失败。

</div>

<div data-mb-exercise="ch25-ex03">

在 $\mathfrak{sl}_2$ 中取 $r=H\wedge E$。判断其是否三角型，逐个计算 $\delta_r(H),\delta_r(E),\delta_r(F)$，再写出对偶基的三个括号。

</div>

<div data-mb-exercise="ch25-ex04">

回到 (25.3)，考察 $c=0,b\ne0$ 的部分。说明其各连通分量为什么是辛叶，写出每一片上的一对坐标 $p,q$ 使 $\{p,q\}=1$。

</div>

<div data-mb-exercise="ch25-ex05">

证明在 $SL_2(\mathbb R)$ 上，$r\mapsto\pi_r$ 没有非零核。若用 $g\mapsto hgh^{-1}$ 共轭，它会把 $\pi_r$ 送到哪个固定双向量给出的张量？

</div>
