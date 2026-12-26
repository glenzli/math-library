# 第三十六章　Hilbert 空间 Gaussian 测度的正二次型重加权与行列式

第三十五章的 Gaussian 开链重加权能够直接在 Neumann 特征基上处理，是因为原协方差与所用平方范数共享特征方向。若将平方范数换成另一个有界非负二次型，它不再需要与协方差交换，该方法怎样推广？本章在实可分 Hilbert 空间中，从 Gaussian 级数和紧算子谱分解证明一般正二次型的积分归一化与加权协方差。这里所有算子都属于普通 Hilbert 空间数学，不引入形式上具有恒等协方差却未必存在的无限维随机向量。

## 36.1　Gaussian 级数与白化坐标

设 $H$ 是实可分 Hilbert 空间，$C:H\to H$ 为非负自伴迹类算子。按紧自伴谱定理，取其正交规范基 $(v_j)$（含零空间），$Cv_j=c_jv_j$，其中 $c_j\ge0$ 且 $\sum_j c_j<\infty$。在概率空间上取独立标准实 Gaussian 随机变量 $g_j$，构造
$$
 X=\sum_j\sqrt{c_j}g_j v_j .
 \tag{36.1}
$$
由 $\mathbb E\sum_j c_j g_j^2=\sum_j c_j<\infty$，随机系数平方和几乎必然有限，所以级数在 $H$ 中几乎必然收敛，同时在均方意义下收敛。对任意 $u\in H$，$\langle X,u\rangle$ 是中心 Gaussian（有限项 Gaussian 的均方极限，其特征函数收敛），协方差为 $C$。由任意有限组线性组合可知它们联合 Gaussian。

引入对每个 $h\in H$ 定义的随机变量
$$
 W(h)=\sum_j g_j\langle v_j,h\rangle \quad\text{在 }L^2(\mathbb P)\text{ 中}.
$$
这是等距线性映射 $H\to L^2(\mathbb P)$，其中 $\mathbb E W(h)W(k)=\langle h,k\rangle$，有限组输出联合 Gaussian。特别在任何正交规范基 $(e_j)$ 下，$W(e_j)$ 都是相互独立的标准 Gaussian。恒等式
$$
 \langle X,u\rangle=W(C^{1/2}u)
 \tag{36.2}
$$
由原级数逐项可知。$W$ 是以 Hilbert 向量作为参数的随机线性泛函，不是声称存在取值于 $H$、协方差为恒等的随机向量；在无限维中后者通常不成立。

## 36.2　将非交换的二次型归到一个正算子

令 $A:H\to H$ 是有界自伴非负算子，记
$$
 Q_A(X)=\langle X,AX\rangle,\qquad
 K=C^{1/2}AC^{1/2},\qquad T=A^{1/2}C^{1/2}.
 \tag{36.3}
$$
$T^*T=K$。$K$ 非负且迹类：$C^{1/2}$ 为 Hilbert–Schmidt，$T$ 也是，而
$$
 \operatorname{tr}K=\|T\|_{\mathrm{HS}}^2
                    \le\|A\|\operatorname{tr}C<\infty .
$$
这里可以由任意规范基上 $\sum_j\|Tv_j\|^2\le\|A\|\sum_j\|C^{1/2}v_j\|^2$ 直接得到。

取 $K$ 的正交规范特征基 $(e_j)$，$Ke_j=\kappa_j e_j$，$\kappa_j\ge0$，$\sum_j\kappa_j<\infty$。令 $\xi_j=W(e_j)$。由 (36.2)，
$$
 A^{1/2}X=\sum_j\xi_j Te_j\quad\text{在 } L^2(\mathbb P;H)\text{ 中}.
$$
确实，右端的均方尾项为 $\sum_{j>N}\|Te_j\|^2\to0$，而对任意 $u$，其内积的均方极限为 $W(T^*u)=\langle X,A^{1/2}u\rangle$。在一个可数规范基上检验即标识同一随机向量。又
$$
 \langle Te_i,Te_j\rangle=\langle e_i,Ke_j\rangle
                          =\kappa_j\delta_{ij},
$$
故向量部分和的范数平方恰为 $\sum_{j\le N}\kappa_j\xi_j^2$。该和单调趋于有限极限几乎必然（其期望为 $\sum_j\kappa_j$）；取向量级数均方收敛的几乎必然收敛子列即得
$$
 Q_A(X)=\sum_j\kappa_j\xi_j^2\quad\text{几乎必然}.
 \tag{36.4}
$$
这一步的特征基是 $K$ 的，而不要求 $A,C$ 同时对角化。

## 36.3　加权常数与新的 Gaussian 协方差

**定理 36.1（正二次型重加权）。** 对 $t\ge0$，设
$$
 Z(t)=\mathbb E e^{-tQ_A(X)},\qquad
 d\mathbb P_t=Z(t)^{-1}e^{-tQ_A(X)}d\mathbb P.
$$
则
$$
 Z(t)=\prod_j(1+2t\kappa_j)^{-1/2}
     =\det(I+2tK)^{-1/2},
 \tag{36.5}
$$
其中行列式指以迹类特征值定义的 Fredholm 行列式。新概率下 $X$ 是中心 Gaussian，协方差为
$$
 C_t=C^{1/2}(I+2tK)^{-1}C^{1/2}.
 \tag{36.6}
$$

**证明。** 单个标准 Gaussian 的积分由配方得到 $\mathbb E\exp(-t\kappa\xi^2)=(1+2t\kappa)^{-1/2}$。对 (36.4) 的部分和使用独立性，取极限由 $e^{-tQ_{A,N}}\le1$ 支配得前一乘积。由于 $0\le\log(1+2t\kappa_j)\le2t\kappa_j$，对数和有限，所以乘积严格正，并正是迹类行列式的定义。

在新概率下，任取有限组 $\xi_j$，将 $Q_A$ 拆成该组及余项平方和，后者由独立性与可测极限性质独立于该组；归一化时余项因子消去。有限组的密度为各自指数乘原 Gaussian 密度后归一化的乘积。因此所有 $\xi_j$ 相互独立，新方差为 $(1+2t\kappa_j)^{-1}$。

由 (36.2)，对 $u\in H$，
$$
 \langle X,u\rangle=
    \sum_j\xi_j\langle e_j,C^{1/2}u\rangle .
$$
这在原概率下均方收敛；因新概率密度至多 $1/Z(t)$，亦在新概率下均方收敛。因此有限组线性泛函仍联合 Gaussian。新协方差的双线性型为
$$
 \mathbb E_t[\langle X,u\rangle\langle X,v\rangle]
 =\sum_j\frac{\langle e_j,C^{1/2}u\rangle
                   \langle e_j,C^{1/2}v\rangle}{1+2t\kappa_j},
$$
等于 (36.6)。这也说明 $0\le C_t\le C$（二次型意义）且为迹类。证毕。

如果 $A=I$，则 $K=C$，每个原协方差特征值直接变为 $c_j/(1+2tc_j)$；如果 $A,C$ 不交换，(36.6) 仍成立，但不可直接对各自排序的特征值做逐项乘法。

## 36.4　归一化常数的导数与矩

由 (36.5)，对 $t\ge0$（在零点取右导数），
$$
 -\frac{d}{dt}\log Z(t)=\sum_j\frac{\kappa_j}{1+2t\kappa_j}
                           =\mathbb E_t Q_A(X),
 \tag{36.7}
$$
$$
 \frac{d^2}{dt^2}\log Z(t)=2\sum_j\frac{\kappa_j^2}{(1+2t\kappa_j)^2}
                           =\operatorname{Var}_t Q_A(X).
 \tag{36.8}
$$
逐项微分由 $\sum\kappa_j<\infty$ 和 $\sum\kappa_j^2<\infty$（前者推出后者）提供一致可求和界。最后两个矩等式由新概率下独立 Gaussian 平方和得到：各项的均值为 $\kappa_j/(1+2t\kappa_j)$，方差为 $2\kappa_j^2/(1+2t\kappa_j)^2$。部分和的均方尾部由均值尾部的平方与方差尾部之和控制，故矩计算可以取极限。这与归一化后期望、方差的通常微分关系一致。

一个可手算的非交换例子为 $H=\mathbb R^2$，$C=\operatorname{diag}(2,1)$，$A=vv^T$，$v=(1,1)^T$。则 $K=(\sqrt2,1)^T(\sqrt2,1)$，特征值为 $3,0$，故 $Z(t)=(1+6t)^{-1/2}$。这不是分别将 $A$ 的特征值 $(2,0)$ 和 $C$ 的特征值 $(2,1)$ 相乘所得的 $(4,0)$，从而显示相对特征方向必须被保留。下一章会利用这一秩一结构将协方差更新简化到有限维矩阵计算。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 设 $H=\ell^2$，$Ce_j=2^{-j}e_j$（$j\ge1$）。证明 (36.1) 的随机向量均方范数有限，并求其期望平方范数。

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 若 $Ae_j=a_je_j$ 与 $Ce_j=c_je_j$ 共用特征基，$0\le a_j\le M$，写出 $K$ 的特征值、加权后的 $C_t$ 特征值及 $Z(t)$。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 对本章末的二维非交换例子，求 $t=1/2$ 时的归一化常数、新的二次型均值以及方差。

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 证明对 $0\le t_1<t_2$ 有 $C_{t_2}\le C_{t_1}$。若 $C$ 严格正定且 $A$ 为非零算子，能否推出每个非零方向上的方差严格下降？给出反例或证明。

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 设 $C$ 的特征值为 $c_j=(j\pi)^{-2}$（$j\ge1$），取 $A=I$。证明归一化行列式乘积的对数绝对收敛，并写出 $t=0$ 时 (36.7) 和 (36.8) 的级数值（可使用 $\sum j^{-2}=\pi^2/6$ 与 $\sum j^{-4}=\pi^4/90$）。

</div>
