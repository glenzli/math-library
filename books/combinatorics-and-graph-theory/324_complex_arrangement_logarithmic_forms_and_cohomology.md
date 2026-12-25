# 第三百二十四章　复超平面配置的对数形式与 Orlik–Solomon 上同调：拟阵回路的外代数关系如何成为真实的几何周期？

复超平面配置的补集不是由离散区域组成，而是一个含有许多绕超平面的闭路和更高维环面的连通开流形。每个超平面定义一个闭的对数一形式，所有这些一形式的外积产生上同调类。我们将证明这些类满足上一章的回路边界关系，并借助旗标构造环面周期，证明无破圈基的类线性无关；最后通过删除、限制和 Mayer–Vietoris 序列证明它们张成整个复系数上同调环。

本章使用通常的 de Rham 上同调定理、Mayer–Vietoris 正合序列，以及空间与圆乘积的 Künneth 分解；这些是代数拓扑的一般工具，不是对配置本身预先假定的结论。

## 324.1 配置补集与对数一形式

设 $\mathcal A=\{H_i:i\in E\}$ 是 $\mathbb C^d$ 中有限个不同的中心复超平面，每个由非零线性函数 $\alpha_i$ 的零集给出。补集为
$$
 X=\mathbb C^d\setminus\bigcup_{i\in E}H_i.
$$
法向量视为对偶空间中的线性函数，组成无环线性拟阵 $M$，其中秩由这些函数的线性张成维数定义。每个 $\alpha_i$ 在 $X$ 中无零点，所以可定义复值光滑一形式
$$
 \omega_i=\frac1{2\pi\mathrm i}\frac{d\alpha_i}{\alpha_i}.
 \tag{324.1}
$$
这里 $\mathrm i^2=-1$；因子 $2\pi\mathrm i$ 使绕单个复零点的正向圆周积分等于一。将 $\alpha_i$ 乘非零常数不改变 $\omega_i$。由微分乘法法则，
$$
 d\left(\frac{d\alpha_i}{\alpha_i}\right)
 =-\frac{d\alpha_i\wedge d\alpha_i}{\alpha_i^2}=0,
$$
所以这些形式都是闭形式。

外积的反交换性保证赋值 $e_i\mapsto\omega_i$ 可延拓为从复系数外代数到 $X$ 上闭微分形式代数的同态。我们首先证明它消去 Orlik–Solomon 回路理想。

## 324.2 回路边界作为对数形式恒等式

**命题。** 对任何回路 $C=\{i_1<\cdots<i_s\}$，有
$$
 \sum_{j=1}^s(-1)^{j-1}
 \omega_{i_1}\wedge\cdots\wedge\widehat{\omega_{i_j}}
 \wedge\cdots\wedge\omega_{i_s}=0.
 \tag{324.2}
$$

**证明。** 回路的线性函数相关，所以 $d\alpha_{i_1}\wedge\cdots\wedge d\alpha_{i_s}=0$。令 $V$ 为复向量空间的径向 Euler 向量场，满足 $d\alpha_i(V)=\alpha_i$，这是 $\alpha_i$ 线性的直接结果。将上述恒零的外积用 $V$ 作内乘，按交替法则展开得到
$$
 0=\sum_{j=1}^s(-1)^{j-1}\alpha_{i_j}
  d\alpha_{i_1}\wedge\cdots\wedge
  \widehat{d\alpha_{i_j}}\wedge\cdots\wedge d\alpha_{i_s}.
$$
在 $X$ 上除以 $\prod_{j=1}^s\alpha_{i_j}$ 再乘 $(2\pi\mathrm i)^{-(s-1)}$，恰得到式 (324.2)。证毕。

这一步要求每个 $\alpha_i$ 为线性齐次函数；对一般仿射方程，径向向量场不再满足所用恒等式，故不应未经修改就把证明直接套用于仿射配置。

由[第 323 章 OS 代数定义](323_orlik_solomon_algebra_and_nbc_flag_basis.md)，上述关系给出分次代数同态
$$
 \Psi:A(M)\otimes_{\mathbb Z}\mathbb C
 \longrightarrow H^*_{\mathrm{dR}}(X;\mathbb C),\qquad
 e_i\longmapsto[\omega_i].
 \tag{324.3}
$$
注意此时只证明了同态存在，还未证明其单射或满射。

## 324.3 构造旗标环面并计算周期

取一个大小为 $p$ 的 NBC 集 $I=\{i_1<\cdots<i_p\}$，令 $F_j$ 为它的前 $j$ 个元素所张成的拟阵闭包。这些闭包和平坦旗标的关系已在第 323.4 节证明。具体对于线性拟阵，$F_j$ 就是所有属于 $\alpha_{i_1},\ldots,\alpha_{i_j}$ 张成空间的配置指标。

将线性无关函数 $\alpha_{i_1},\ldots,\alpha_{i_p}$ 扩张为 $\mathbb C^d$ 的一组线性坐标 $z_1,\ldots,z_d$，使 $z_j=\alpha_{i_j}$ 对 $1\le j\le p$。对任一元素 $e\in F_j\setminus F_{j-1}$，它的线性函数具有形式
$$
 \alpha_e=c_{e,1}z_1+\cdots+c_{e,j}z_j,\qquad c_{e,j}\ne0.
$$
若 $e\notin F_p$，则它在其余坐标 $z_{p+1},\ldots,z_d$ 的部分是非零的线性函数。选择这些其余坐标为固定常数，使每个这样的函数在这些常数处的值都非零。这可以做到，因为有限个真正的超平面的并不能覆盖复向量空间。若 $p=d$，旗标外无元素且无须选择补坐标。

对足够小的 $\varepsilon>0$，令前 $p$ 个坐标分别在不同大小的圆周上变化：
$$
 z_j=\varepsilon^{p-j+1}\exp(2\pi\mathrm i\theta_j),
 \qquad \theta_j\in\mathbb R/\mathbb Z,\quad 1\le j\le p.
 \tag{324.4}
$$
这定义从实环面 $T^p=(\mathbb R/\mathbb Z)^p$ 到 $\mathbb C^d$ 的光滑映射，记作 $T_I$。对于层 $j$ 中的元素 $e$，其 $z_j$ 项的绝对值为 $|c_{e,j}|\varepsilon^{p-j+1}$，而更早的 $z_\ell$ 项合起来除以该值后趋于零（因为 $\ell<j$ 时半径的指数更大）。对于旗标外元素，常数项非零，前 $p$ 个坐标的贡献趋向零。由于地面集有限，可选一个共同的足够小 $\varepsilon$，使上述相对误差的绝对值在整个环面上均严格小于一。因此任一 $\alpha_e$ 都不为零，所构造环面映入补集 $X$。

**引理。** 该环面上的对数一形式满足上同调等式
$$
 [T_I^*\omega_e]=
 \begin{cases}
 [d\theta_j],&e\in F_j\setminus F_{j-1},\\
 0,&e\notin F_p.
 \end{cases}
 \tag{324.5}
$$

**证明。** 对层 $j$ 中的元素，沿环面写 $\alpha_e=c_{e,j}z_j(1+h_e)$，其中误差 $|h_e|<1$。由于 $1+h_e$ 始终位于以一为中心的单位圆盘内，它存在全局光滑对数，可用 $\log(1+h_e)$ 的幂级数（或在该域内的标准分支）定义。于是
$$
 T_I^*\omega_e=d\theta_j+
 \frac1{2\pi\mathrm i}d\log(1+h_e).
$$
第二项为恰当形式，故其上同调类为零。对旗标外元素，用选定非零常数项代替 $c_{e,j}z_j$ 作完全相同的分解；主项为常数，其对数微分为零，故整个拉回为恰当形式。证毕。

若 $p=0$，环面为一点，只需选择一个补集中的点，所有正次形式拉回为零，常数的积分按取值解释。

## 324.4 周期给出 NBC 类的线性无关性

对增序 $p$ 元子集 $K=\{k_1<\cdots<k_p\}$，令 $\omega_K=\omega_{k_1}\wedge\cdots\wedge\omega_{k_p}$，并赋环面标准坐标方向的取向。由式 (324.5) 及闭形式外积的上同调乘积性质，
$$
 \int_{T^p} T_I^*\omega_K=\lambda_I(e_K),
 \tag{324.6}
$$
其中 $\lambda_I$ 正是上一章的旗标整数泛函。理由是拉回后的各一形式在上同调中分别等价于其所属层所对应的 $d\theta_j$，或零；因此 $p$ 阶外积的系数为由这些层指标组成的单位向量列行列式。标准体积形式 $d\theta_1\wedge\cdots\wedge d\theta_p$ 在标准环面上的积分为一。把闭形式中的部分替换成其上同调代表只会使外积相差恰当形式，而闭环面上恰当最高次形式的积分为零（Stokes 定理）。

若若干 NBC 单项式对应的上同调类之和为零，则任意上述旗标环面上的周期都为零。由第 323.4 节证明的泛函下三角矩阵（对角元为一），所有线性组合系数必须为零。结合 OS 代数的 NBC 基定理，式 (324.3) 的同态为单射。此证明还具体给出如何选择一组几何周期来检验这些类的独立性，而不仅仅是比较维数。

## 324.5 用删除与限制证明张成

在上一节证明单射之后，现在对超平面数归纳证明对数形式生成整个上同调环。无超平面时补集为可缩空间 $\mathbb C^d$，只有次数零的常数类，结论显然。

设配置非空，选定 $H=\ker\alpha_H$。令 $X'$ 为删去 $H$ 后的配置补集，$Y=H\cap X'$ 是限制配置在 $H$ 中的补集，原补集即 $X=X'\setminus Y$。限制配置中若干旧超平面可能给出相同交叉超平面，只需保留一次；各旧线性函数在 $H$ 上的限制若定义相同超平面，彼此只差非零常数倍，对数形式相同。因为原超平面彼此不同且都是中心超平面，每个旧超平面在 $H$ 内都给出真正的超平面；若旧配置为空则限制也为空。

取一个固定向量 $v$ 使 $\alpha_H(v)=1$，于是 $x\in\mathbb C^d$ 唯一写为 $x=y+zv$，$y\in H$、$z=\alpha_H(x)$。对每个 $y\in Y$ 可选足够小的光滑正函数 $\delta(y)$，使 $|z|<\delta(y)$ 时对所有旧超平面仍有 $\alpha_i(y+zv)\ne0$；例如令
$$
 \delta(y)=\left(1+\sum_{i\ne H}\frac{2|\alpha_i(v)|}{|\alpha_i(y)|}\right)^{-1}.
$$
则任意非零 $\alpha_i(v)$ 的误差满足 $|z\alpha_i(v)|<|\alpha_i(y)|/2$，其余函数不随 $z$ 变化。定义管状开集 $N=\{y+zv:y\in Y,\ |z|<\delta(y)\}$。通过 $z=\delta(y)w$，$N$ 微分同胚于 $Y\times D$（$D$ 为开单位圆盘），而 $N\cap X$ 同胚于 $Y\times(D\setminus\{0\})$。于是 $N$ 退缩到 $Y$，$N\cap X$ 退缩到 $Y\times S^1$；且 $X',X,N$ 满足 $X'=X\cup N$。

在复系数上同调中，Mayer–Vietoris 序列给
$$
 H^p(X')\longrightarrow H^p(X)\oplus H^p(N)
 \longrightarrow H^p(X\cap N),
 \tag{324.7}
$$
在中间项正合，第二箭头为限制差。利用圆的 Künneth 分解并记 $\eta$ 为圆的一次标准生成类，得到
$$
 H^p(X\cap N)
 \cong H^p(Y)\oplus\eta\,H^{p-1}(Y).
 \tag{324.8}
$$
其中从 $H^p(N)$ 限制所得恰是第一项。定义 $\rho:H^p(X)\to H^{p-1}(Y)$ 为把类限制到 $X\cap N$ 再取 $\eta$ 的系数（让 $\eta$ 写在左侧）。由式 (324.7) 的正合性可知
$$
 \operatorname{ker}\rho
 =\operatorname{im}\big(H^p(X')\to H^p(X)\big).
 \tag{324.9}
$$
确实，若 $\rho(c)=0$，则 $c$ 的限制完全在式 (324.8) 第一项，故存在 $H^p(N)$ 中的类具有相同限制；它和 $c$ 的有序对落在式 (324.7) 第二箭头的核中，因而来自 $H^p(X')$。反过来任何来自 $X'$ 的类在两个开集上限制一致，其在交集的圆系数为零。次数零时约定 $H^{-1}=0$。

由归纳，$H^*(Y)$ 已由限制配置的对数类生成，而每个这类一次生成元都来自 $X'$ 上某个旧超平面的对数类。故限制映射 $H^*(X')\to H^*(Y)$ 满射。另一方面，新超平面的形式在管状坐标中为
$$
 \omega_H=\frac1{2\pi\mathrm i}\frac{dz}{z}.
$$
在 $N\cap X$ 上写 $z=\delta(y)w$，第一项 $d\log\delta(y)$ 恰当，第二项 $dw/w$ 归一化后代表圆的 $\eta$；所以 $[\omega_H]$ 的限制正是 $\eta$。因此任取 $a\in H^{p-1}(Y)$，选择 $X'$ 上的一个提升 $\widetilde a$，则
$$
 \rho\big([\omega_H]\wedge\widetilde a|_X\big)=a.
$$
又由归纳，提升 $\widetilde a$ 可用旧对数类的乘积与线性组合表示。对任意 $c\in H^p(X)$，先取 $a=\rho(c)$ 并减去上述带新超平面因子的类，剩下的类在 $\operatorname{ker}\rho$ 中，由式 (324.9) 来自 $H^p(X')$，再用归纳把它表示为旧对数类的组合。因此全部 $H^p(X)$ 均由这些对数类生成，归纳完成。

## 324.6 Orlik–Solomon 同构与 Betti 数

将第 324.4 节的注入与第 324.5 节的张成合起来，得到中心复超平面配置的 Orlik–Solomon 定理（复系数版本）：
$$
 H^*(X;\mathbb C)\cong A(M)\otimes_{\mathbb Z}\mathbb C
 \tag{324.10}
$$
是分次代数的同构，且在每个次数 $p$ 下，大小为 $p$ 的 NBC 单项式对应的对数外积组成一组基。这里使用 de Rham 定理将闭微分形式给出的上同调类与拓扑上同调类识别；我们没有将复系数同构夸大为未经证明的整数上同调环同构。

若记 $P_X(t)=\sum_p\dim_{\mathbb C}H^p(X;\mathbb C)t^p$，则由第 323 章及配置与拟阵特征多项式的关系 (315.5)，
$$
 P_X(t)=(-t)^r\chi_M(-1/t)
       =(-t)^d\chi_{\mathcal A}(-1/t).
 \tag{324.11}
$$
例如复平面 $\mathbb C^2$ 中三条彼此不同且共原点的复直线，其法向量拟阵为 $U_{2,3}$，故 $P_X(t)=1+3t+2t^2$。这说明与原实平面中三条过原点直线有六个连通区域不同，复补集的几何复杂性反映在高阶上同调中；本例零次上同调维数为一，一次为三，二次为二。

## 习题

<div data-mb-exercise="ch324-ex01">

对 $\mathbb C^2$ 中三个超平面 $\alpha_1=z_1,\alpha_2=z_2,\alpha_3=z_1+z_2$ 的零集，直接计算 $\omega_2\wedge\omega_3-\omega_1\wedge\omega_3+\omega_1\wedge\omega_2$，核对它确为零。

</div>

<div data-mb-exercise="ch324-ex02">

取坐标超平面配置 $z_1=0,\ldots,z_k=0$（$1\le k\le d$），描述补集的拓扑类型，用 OS 代数计算其 Poincaré 多项式，并解释为何与环面上同调一致。

</div>

<div data-mb-exercise="ch324-ex03">

仍用第 1 题的配置，取 NBC 集 $I=\{1,3\}$，构造对应旗标环面的一组坐标及半径，并计算 $\int_{T_I}\omega_1\wedge\omega_3$ 和 $\int_{T_I}\omega_2\wedge\omega_3$。

</div>

<div data-mb-exercise="ch324-ex04">

在删除、限制证明中，设 $c\in H^p(X)$ 的圆分量 $\rho(c)=0$。详细说明从 Mayer–Vietoris 正合性如何推出它来自 $H^p(X')$。再解释 $[\omega_H]$ 如何构造任意 $H^{p-1}(Y)$ 类的圆分量。

</div>

<div data-mb-exercise="ch324-ex05">

复平面中有 $m\ge2$ 条不同的过原点复直线。利用拟阵类型求特征多项式、复补集各阶 Betti 数和实配置（以任意同型实配置的直线实现）的区域数，比较这两类不同计数的关系。

</div>
