# 第二章　二次弹性能量与正定条件

把一个小正方形画在纸上。让各条横线按高度向右错动，方格就斜成了平行四边形：底和高没有变，角度却变了。若改成沿横纵两个方向按同一比例拉伸，方格仍是正方形，边长和面积都会增加。这两种变化都可以做得很小。现在想用一个二次式给小应变分配能量，并要求只要应变不为零，能量就严格为正。只看面积变化，第一种错动便会漏掉；只看均匀拉伸，也不能知道公式会给错动多少能量。一个含有两个参数的二次式，能不能同时分辨这两种变化？参数是否必须各自为正？更关键的是，试过这两个简单情形之后，怎样判断其余应变的能量？

## 2.1 小应变上的二次式

沿用第一章定义 1.5 与命题 1.6 的小应变约定。设 $d$ 为正整数，位移 $u:\Omega\to\mathbb R^d$ 在开集 $\Omega\subset\mathbb R^d$ 内的点 $x$ 可微。写形变为 $\varphi(x)=x+u(x)$，记该点的位移梯度为 $A=\nabla u(x)$，其中 $A_{ij}=\partial_j u_i(x)$。形变梯度是 $F=I_d+A$，$I_d$ 为 $d$ 阶单位矩阵。小应变是位移梯度的对称部分：
$$
E=\frac12(A+A^{\mathsf T}).
$$
展开乘积可得 $\frac12(F^{\mathsf T}F-I_d)=E+\frac12A^{\mathsf T}A$。当把位移梯度当作小量、仅保留一次项时，留下的就是 $E$。以下考察的是对称矩阵 $E$ 上的代数模型，不需要再对位移作额外假设。

**定义 2.1（对称矩阵、迹与内积）。** 对正整数 $d$，记
$$
\mathrm{Sym}_d=\{E\in\mathbb R^{d\times d}:E^{\mathsf T}=E\}.
$$
对 $E,H\in\mathrm{Sym}_d$，定义迹、Frobenius 内积及其范数为
$$
\operatorname{tr}E=\sum_{i=1}^d E_{ii},\qquad
\langle E,H\rangle_F=\sum_{i,j=1}^d E_{ij}H_{ij}
=\operatorname{tr}(E^{\mathsf T}H),\qquad
\|E\|_F^2=\langle E,E\rangle_F.
$$

迹只加对角元，范数平方却要加上整个矩阵的条目平方。特别地，对称矩阵中相等的两个非对角元占据不同位置，两处都要计入。

**定义 2.2（二次能量、正定与各向同性）。** 给定正整数 $d$ 和实数 $\mu,\lambda$，定义 $Q:\mathrm{Sym}_d\to\mathbb R$ 为
$$
Q(E)=\mu\|E\|_F^2+\frac{\lambda}{2}(\operatorname{tr}E)^2.
$$
若对每个非零 $E\in\mathrm{Sym}_d$ 都有 $Q(E)>0$，则称 $Q$ **正定**。若对每个 $E\in\mathrm{Sym}_d$ 和每个满足 $R^{\mathsf T}R=RR^{\mathsf T}=I_d$ 的实矩阵 $R$，都有 $Q(RER^{\mathsf T})=Q(E)$，则称 $Q$ **各向同性**。

这里检验的是非零应变，不是非零位移。例如，平移的位移处处相同，位移梯度为零，因而小应变也为零。另外，$Q(tE)=t^2Q(E)$。如果某个非零矩阵给出非正能量，把它乘上很小的非零实数也不会使能量变正。因此，只考虑幅度很小的应变，并不能免去对某个矩阵方向的检验。

**命题 2.3（各向同性）。** 对任意正整数 $d$ 和任意实参数 $\mu,\lambda$，定义 2.2 的二次能量 $Q$ 都是各向同性的。

**证明。** 任取 $E\in\mathrm{Sym}_d$ 与正交矩阵 $R\in\mathbb R^{d\times d}$。转置后有 $(RER^{\mathsf T})^{\mathsf T}=RER^{\mathsf T}$，所以变换后的矩阵仍在 $Q$ 的定义域内。对同阶实方阵 $B,C$，交换求和指标可得 $\operatorname{tr}(BC)=\operatorname{tr}(CB)$，因为两边都等于 $\sum_{i,j}B_{ij}C_{ji}$。因此
$$
\operatorname{tr}(RER^{\mathsf T})=\operatorname{tr}(ER^{\mathsf T}R)=\operatorname{tr}E.
$$
再由定义 2.1 和 $R^{\mathsf T}R=I_d$，
$$
\|RER^{\mathsf T}\|_F^2
=\operatorname{tr}(RE^{\mathsf T}ER^{\mathsf T})
=\operatorname{tr}(E^{\mathsf T}E)=\|E\|_F^2.
$$
代入定义 2.2 就得到所需等式。可见，正交换基不改变能量；但这一点本身没有限制能量的正负。

## 2.2 两种平面应变的能量

先回到方格的两种变化。一种让角度改变，另一种沿两个坐标方向作同样的伸缩。把它们写成位移，可以直接算出各自检验的是哪个参数条件。

**例题 2.4（二维纯剪切）。** 设 $d=2$，$\mu,\lambda\in\mathbb R$。取位移 $u(x_1,x_2)=(\gamma x_2,0)$，其中 $\gamma\in\mathbb R$。求小应变及其能量，并判断何时对所有 $\gamma\ne0$ 能量都为正。

**解。** 纵坐标不变，每条横线的水平位移与高度成正比。这是开头的错动。按本章 §2.1 的位移梯度约定，
$$
\nabla u=\begin{pmatrix}0&\gamma\\0&0\end{pmatrix},
\qquad
E=\frac12(\nabla u+(\nabla u)^{\mathsf T})
=\begin{pmatrix}0&\gamma/2\\\gamma/2&0\end{pmatrix}.
$$
这里的纯剪切指这个小应变矩阵。它的迹为零，两个非对角元各贡献 $(\gamma/2)^2$，所以由定义 2.2，
$$
\|E\|_F^2=\frac{\gamma^2}{2},\qquad Q(E)=\frac{\mu\gamma^2}{2}.
$$
非零 $\gamma$ 给出严格正的能量，当且仅当 $\mu>0$。无论怎样改变 $\lambda$，这类应变的能量都不受影响。

**例题 2.5（二维纯膨胀）。** 设 $d=2$，$\mu,\lambda\in\mathbb R$。取位移 $u(x_1,x_2)=(a x_1,a x_2)$，其中 $a\in\mathbb R$。求小应变及其能量，并判断何时对所有 $a\ne0$ 能量都为正。

**解。** 两个坐标方向的伸缩相同。$a>0$ 时是膨胀，$-1<a<0$ 时是收缩。位移梯度本身已经对称，故 $E=aI_2$。由定义 2.1 和定义 2.2，
$$
\operatorname{tr}E=2a,\qquad
\|E\|_F^2=2a^2,\qquad
Q(E)=2\mu a^2+\frac{\lambda}{2}(2a)^2=2(\mu+\lambda)a^2.
$$
于是对所有 $a\ne0$ 能量都为正，当且仅当 $\mu+\lambda>0$。与纯剪切不同，这次范数项和迹项都起作用；试验检验的是两个参数的组合，并不是 $\lambda$ 单独的符号。

这两道例题给出了二维正定性的必要条件。困难在于，任意应变未必是其中一种。例如，一个方向伸长、另一个方向等量缩短，可以有非零对角元而迹仍为零。要从两个试验推到所有矩阵，关键不是再列举几种形状，而是弄清均匀伸缩与扣除它之后的余量在能量里怎样相加。

## 2.3 扣除共同的伸缩量

如果想从 $E$ 中扣除一份均匀伸缩，就要从每个对角元减去同一个数，同时保留所有非对角元。这个数应该取多少？要求余下的对角元之和为零，就会迫使它等于原来对角元的平均值。

**命题 2.6（迹零与纯迹的正交分解）。** 对任意正整数 $d$ 和任意 $E\in\mathrm{Sym}_d$，存在唯一的分解
$$
E=E_0+E_{\mathrm{tr}},\qquad
E_0\in\mathrm{Sym}_d,\quad \operatorname{tr}E_0=0,\qquad
E_{\mathrm{tr}}\in\{aI_d:a\in\mathbb R\}.
$$
其中迹零部分为 $E_0=E-\frac{\operatorname{tr}E}{d}I_d$，纯迹部分为 $E_{\mathrm{tr}}=\frac{\operatorname{tr}E}{d}I_d$，且 $\langle E_0,E_{\mathrm{tr}}\rangle_F=0$。

**证明。** 写 $E_{\mathrm{tr}}=aI_d$。由定义 2.1，$\operatorname{tr}(E-aI_d)=\operatorname{tr}E-da$。因为 $d>0$，令余量的迹为零恰好确定 $a=\operatorname{tr}E/d$。按这个值取 $a$，两个部分都是对称矩阵，且满足所需条件；反过来，任何符合条件的分解都必须取同一个 $a$，从而也必须取同一个 $E_0$。

正交性同样可以按条目计算。$aI_d$ 的非对角元全为零，内积只留下对角元的乘积之和，即
$$
\langle E_0,aI_d\rangle_F=a\sum_{i=1}^d(E_0)_{ii}
=a\operatorname{tr}E_0=0.
$$
这个计算对任意迹零矩阵与任意单位矩阵的实倍数都成立。

现在展开 $\langle E_0+E_{\mathrm{tr}},E_0+E_{\mathrm{tr}}\rangle_F$。由命题 2.6，交叉项 $2\langle E_0,E_{\mathrm{tr}}\rangle_F$ 为零，所以范数平方等于两个部分的范数平方之和。另一方面，若 $E_{\mathrm{tr}}=aI_d$，则 $\operatorname{tr}E=da$，而 $\|E_{\mathrm{tr}}\|_F^2=da^2$。于是 $(\operatorname{tr}E)^2=d\|E_{\mathrm{tr}}\|_F^2$。代入定义 2.2 得
$$
\begin{aligned}
Q(E)
&=\mu\|E_0\|_F^2+\left(\mu+\frac{d\lambda}{2}\right)\|E_{\mathrm{tr}}\|_F^2\\
&=\mu\|E_0\|_F^2+\frac{2\mu+d\lambda}{2d}(\operatorname{tr}E)^2.
\end{aligned}
\tag{2.1}
$$
原式里的范数项同时作用于两个部分，而迹项只作用于纯迹部分。式 $(2.1)$ 把纯迹部分的两份贡献合并在一起；混合应变并没有带来新的交叉项。

**例题 2.7（单向伸长不是纯膨胀）。** 设 $d=2$，$\mu,\lambda,s\in\mathbb R$。将 $E=\operatorname{diag}(s,0)$ 分成迹零与纯迹两部分，并计算 $Q(E)$。

**解。** 由命题 2.6，平均对角元为 $s/2$，所以
$$
E_{\mathrm{tr}}=\frac{s}{2}I_2,\qquad
E_0=\operatorname{diag}(s/2,-s/2).
$$
两个部分的范数平方各为 $s^2/2$。代入式 $(2.1)$，得到 $Q(E)=(\mu+\lambda/2)s^2$。当 $s\ne0$ 时，两个部分都不为零：原来只有一个方向伸长，扣去共同的伸缩量后，余下的是一伸一缩，而不是零。

## 2.4 正定判据与等号边界

式 $(2.1)$ 让两个试验各有明确的作用：用一个非零迹零矩阵检验第一个系数，用一个非零纯迹矩阵检验第二个系数。正定性是否真的要求两个系数都为正，取决于这两类非零矩阵是否都存在。

**定理 2.8（正定判据）。** 对任意整数 $d\ge2$ 和任意实数 $\mu,\lambda$，定义 2.2 的 $Q$ 在 $\mathrm{Sym}_d$ 上正定，当且仅当
$$
\mu>0,\qquad 2\mu+d\lambda>0.
$$

**证明。** 先设 $Q$ 正定。因为 $d\ge2$，可以取 $H=\operatorname{diag}(1,-1,0,\ldots,0)$，其前两个对角元为 $1,-1$，其余为零。它非零，迹为零，范数平方为 $2$，故由定义 2.2 得 $Q(H)=2\mu>0$。再取非零矩阵 $I_d$。其迹和范数平方都等于 $d$，所以
$$
Q(I_d)=d\mu+\frac{\lambda}{2}d^2=\frac d2(2\mu+d\lambda)>0.
$$
因 $d>0$，这给出第二个严格不等式。

反过来，设两个不等式都成立。任取非零 $E\in\mathrm{Sym}_d$，用命题 2.6 将它分解为 $E_0+E_{\mathrm{tr}}$。这两个分量不可能同时为零。根据定义 2.1，非零分量的范数平方严格为正，而另一个分量的范数平方至少为零。式 $(2.1)$ 第一行的两个系数 $\mu$ 与 $(2\mu+d\lambda)/2$ 都严格为正，故 $Q(E)>0$。这对每个非零 $E$ 都成立，因而 $Q$ 正定。

**例题 2.9（边界上的非零零能量应变）。** 固定整数 $d\ge2$。分别取 $(\mu,\lambda)=(0,1)$ 和 $(1,-2/d)$，判断能量是否非负，并找出所有使能量为零的应变。

**解。** 第一组参数满足 $2\mu+d\lambda=d>0$，但 $\mu=0$。由定义 2.2，$Q(E)=\frac12(\operatorname{tr}E)^2$，所以能量处处非负，恰在所有迹零矩阵上取零。定理 2.8 证明中的 $H$ 就是非零反例。

第二组参数满足 $\mu>0$，但 $2\mu+d\lambda=0$。由式 $(2.1)$，此时 $Q(E)=\|E_0\|_F^2$。能量仍处处非负，恰在 $E_0=0$ 时取零。按命题 2.6，这些矩阵正是 $aI_d$，其中 $I_d$ 是非零反例。若保持 $\mu=1$，把 $\lambda$ 改为 $-1/d$，则 $2\mu+d\lambda=1>0$，由定理 2.8，能量变为正定。可见，负的 $\lambda$ 本身并不妨碍正定；关键在于纯迹部分的总系数。

**例题 2.10（一维少了哪个条件）。** 设 $d=1$，$\mu,\lambda\in\mathbb R$，求定义 2.2 的能量正定的充要条件。

**解。** 每个矩阵都是 $E=[e]$，其中 $e\in\mathbb R$。它的迹为 $e$，范数平方为 $e^2$，故 $Q([e])=(\mu+\lambda/2)e^2$。这对每个 $e\ne0$ 为正，当且仅当 $2\mu+\lambda>0$。一维没有非零迹零矩阵，因而不能像定理 2.8 的证明那样单独检验 $\mu$。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1（分解与核算）。** 设 $d=2$，$\mu,\lambda\in\mathbb R$，且
$$
E=\begin{pmatrix}3&-2\\-2&1\end{pmatrix}.
$$
求 $E_0$ 和 $E_{\mathrm{tr}}$，核对两个分量的范数平方之和等于 $\|E\|_F^2$。分别用能量定义和式 $(2.1)$ 计算 $Q(E)$。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2（只检验一组基够吗）。** 设 $d=2$、$\mu=1$，取
$$
A=\operatorname{diag}(1,0),\qquad
B=\operatorname{diag}(0,1),\qquad
S=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
求所有实数 $\lambda$，使 $Q$ 在 $A,B,S$ 各自的每个非零倍数上都为正，却在某个对称矩阵上取负值。另判断 $\lambda=-1$ 时，$Q$ 是否正定、是否处处非负。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3（非负与零能量）。** 设 $d\ge2$，$\mu,\lambda\in\mathbb R$。求 $Q(E)\ge0$ 对所有 $E\in\mathrm{Sym}_d$ 成立的充要条件。在该条件成立时，按两个系数是否为零，写出所有满足 $Q(E)=0$ 的矩阵。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4（给定迹时的最小能量）。** 设 $d\ge2$，$\mu,\lambda,t\in\mathbb R$。在满足 $\operatorname{tr}E=t$ 的所有 $E\in\mathrm{Sym}_d$ 中，判断 $Q$ 是否有最小值。若有，求最小值及所有取到它的矩阵；若没有，判断它是否有下界。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5（最优的范数界）。** 设 $d\ge2$，$\mu,\lambda\in\mathbb R$。求使
$$
c\|E\|_F^2\le Q(E)\le C\|E\|_F^2
$$
对每个 $E\in\mathrm{Sym}_d$ 都成立的最大实数 $c$ 和最小实数 $C$。分别说明哪些非零矩阵在下界或上界取等号。

</div>
