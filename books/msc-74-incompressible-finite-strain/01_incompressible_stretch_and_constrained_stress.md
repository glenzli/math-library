# 第一章　橡胶被拉长时，压力从哪里来

在理想橡胶的小块材料上画一个立方格，拉伸一个方向时，另外两个方向都可能收缩。完全不可压的假设使这三个尺寸不能独立变化。它还带来一种特别的应力：该应力会影响材料所受表面力，却不直接为保体积变形做功。先把这一区别写成线性代数，再求两种常见储能模型的应力。

## 1.1 保体积条件只允许哪些局部变化

令 $F$ 为三维均匀仿射变形的形变梯度。考虑所有满足 $J(F)=\det F=1$ 的实 $3\times3$ 矩阵，记为 $SL(3,\mathbb R)$。用 $A:B=\operatorname{tr}(A^{\mathsf T}B)$ 表示矩阵内积，$|A|^2=A:A$，$F^{-\mathsf T}$ 表示 $F^{-1}$ 的转置。设 $F(t)$ 为保体积的可微曲线，$F(0)=F$，$H=F'(0)$。$H$ 表示此曲线初始的瞬时变化量，并非另一个形变梯度。

**命题 1.1（保体积切空间）。** 在任意 $F\in SL(3,\mathbb R)$ 处，所有可由上述曲线产生的 $H$ 恰为
$$
\mathcal T_F=\{H\in\mathbb R^{3\times3}:\operatorname{tr}(F^{-1}H)=0\}.
$$
其正交补是由 $F^{-\mathsf T}$ 张成的一维空间。

**证明。** 将 $F+tH=F(I+tF^{-1}H)$ 的行列式按列展开，得到 $DJ(F)[H]=\det F\operatorname{tr}(F^{-1}H)=F^{-\mathsf T}:H$。保体积曲线对 $t$ 的导数要求这一值为零。反过来，设 $A=F^{-1}H$ 的迹为零，取充分小的 $|t|$ 使 $\det(I+tA)>0$，构造
$$
F(t)=\frac{F(I+tA)}{\det(I+tA)^{1/3}}.
$$
因这是三维矩阵，分母的三次方使行列式恰为一；对其在零点求导，分母导数为 $\operatorname{tr}(A)/3=0$，故 $F'(0)=H$。最后 $F^{-\mathsf T}\ne0$，切空间是它所给的线性泛函的核，因此正交补即它的张成空间。$\square$

例如 $F=\operatorname{diag}(2,1,1/2)$ 时，若直接以 $H=\operatorname{diag}(1,-1,0)$ 改变形变，虽然 $\operatorname{tr}H=0$，却有 $\operatorname{tr}(F^{-1}H)=-1/2$。只有参考态恰为单位矩阵时才可直接以 $\operatorname{tr}H=0$ 表示切条件。

## 1.2 应力由切向功和一个压力决定

设储能密度 $W$ 定义在 $\det F>0$ 的矩阵上且可微。对保体积形变，只沿 $\mathcal T_F$ 取导数。用第一 Piola 应力 $P$ 表示参考体积下的应力功，要求
$$
P:H=DW(F)[H]\qquad(H\in\mathcal T_F).
$$
这里的功关系本身不要求 $P$ 对称。当前配置的应力定义为 $\sigma=J^{-1}PF^{\mathsf T}=PF^{\mathsf T}$。对均匀模型，名义应力的面力通过参考方向计算，当前应力的面力则通过当前方向计算。

**命题 1.2（约束压力的自由度）。** 以上功关系等价于存在 $p\in\mathbb R$ 使
$$
P=\nabla W(F)-p F^{-\mathsf T},\qquad
\sigma=\nabla W(F)F^{\mathsf T}-pI.
$$
若 $W(RF)=W(F)$ 对每个 $R\in SO(3)$ 成立，则 $\sigma$ 对称。

**证明。** 前两个式子来自 $P-\nabla W(F)\in\mathcal T_F^\perp$ 及 $F^{-\mathsf T}F^{\mathsf T}=I$。若 $K^{\mathsf T}=-K$，曲线 $R(t)=\exp(tK)$ 属于 $SO(3)$：$R^{\mathsf T}R=I$，连续性使行列式自 $1$ 起始始终为 $1$。转动不变性求导给 $0=\nabla W(F):KF=(\nabla W(F)F^{\mathsf T}):K$。一个矩阵与所有反对称矩阵正交，故它的反对称部分为零。减去 $pI$ 后仍对称。$\square$

$p$ 是不可压约束的乘子，不存在独立于面力条件的压力本构公式。把延拓 $W$ 换成 $W+g(J)$ 且 $g$ 可微，在约束面上二者只差常数 $g(1)$；额外梯度为 $g'(1)F^{-\mathsf T}$，可并入 $p$。所以约束面以外的延拓选择不能独立确定物理压力。

## 1.3 双不变量模型与单向伸长

记左 Cauchy–Green 张量 $B=FF^{\mathsf T}$。它对称正定。取 $c_1>0, c_2\ge0$，在 $J>0$ 上用以下延拓定义 Mooney–Rivlin 型能量：
$$
W(F)=\frac{c_1}{2}(|F|^2-3)+\frac{c_2}{2}(|F^{-1}|^2-3).
$$
在 $J=1$ 时，$|F|^2=\operatorname{tr}B$，$|F^{-1}|^2=\operatorname{tr}B^{-1}$。若 $s_1,s_2,s_3>0$ 是 $F$ 的奇异值，则 $s_1s_2s_3=1$。算术几何平均不等式给 $\sum s_i^2\ge3$ 和 $\sum s_i^{-2}\ge3$，所以 $W\ge0$，且只有三个奇异值全为一时取等，即 $F$ 为转动矩阵。$c_2=0$ 的特例叫不可压新胡克模型，通常用 $\mu=c_1$ 表示参数。

**命题 1.3（双不变量应力）。** 在保体积约束下，对上述模型有
$$
\sigma=c_1B-c_2B^{-1}-pI.
$$

**证明。** 第一项的梯度是 $c_1F$。令 $G=F^{-1}$，对关系 $GF=I$ 求导得 $DG[H]=-GHG$，于是
$$
D\left(\tfrac12|G|^2\right)[H]
=-G:GHG=-(G^{\mathsf T}GG^{\mathsf T}):H.
$$
右乘 $F^{\mathsf T}$ 得 $-G^{\mathsf T}G=-B^{-1}$。应用命题 1.2 即得所需公式。$\square$

取单向伸长的均匀形变
$$
F=\operatorname{diag}(\lambda,\lambda^{-1/2},\lambda^{-1/2}),
\qquad \lambda>0.
$$
此体积恒为一。若侧面当前应力都为零，利用 $\sigma_{22}=\sigma_{33}=0$ 得 $p=c_1\lambda^{-1}-c_2\lambda$。轴向当前应力为
$$
\sigma_{11}=c_1(\lambda^2-\lambda^{-1})
+c_2(\lambda-\lambda^{-2}).
$$
轴向名义应力是 $P_{11}=\sigma_{11}/\lambda$。例如 $\lambda=2,c_1=2,c_2=1$ 时，轴向当前应力为 $35/4$，名义应力为 $35/8$。当前面积只有原面积的一半，故两类应力与各自面积相乘给同样的轴向力。

## 1.4 剪切不只是切向力

令 $F=I+\gamma e_1\otimes e_2$，其中 $e_i$ 为标准基，$\gamma\in\mathbb R$ 为简单剪切参数。行列式恰为一，且
$$
B=\begin{pmatrix}1+\gamma^2&\gamma&0\\
\gamma&1&0\\0&0&1\end{pmatrix},\qquad
B^{-1}=\begin{pmatrix}1&-\gamma&0\\
-\gamma&1+\gamma^2&0\\0&0&1\end{pmatrix}.
$$

**命题 1.4（剪切读数与法向读数）。** 在这一简单剪切中，
$$
\begin{aligned}
W(F)&=(c_1+c_2)\gamma^2/2,\\
\sigma_{12}&=(c_1+c_2)\gamma,\\
\sigma_{11}-\sigma_{22}&=(c_1+c_2)\gamma^2,\\
\sigma_{22}-\sigma_{33}&=-c_2\gamma^2.
\end{aligned}
$$
若 $\gamma\ne0$，已知 $\sigma_{12}$ 和 $\sigma_{22}-\sigma_{33}$ 可唯一恢复 $c_1,c_2$；仅有 $\sigma_{12}$ 在任意剪切量的记录，不能区分具有相同 $c_1+c_2$ 的材料。

**证明。** 两个矩阵的迹均为 $3+\gamma^2$，代入能量和命题 1.3 得四式，压力在法向应力差中抵消。最后令 $c_2=-(\sigma_{22}-\sigma_{33})/\gamma^2$，$c_1=\sigma_{12}/\gamma-c_2$，即得唯一恢复公式。没有法向信息时，例如 $(c_1,c_2)=(2,1)$ 和 $(1,2)$ 产生完全相同的全部切向记录。$\square$

因此在剪切测试里看到线性的切向力，不足以证明材料是线弹性的。两个模型在同一切向曲线下还可能有不同的法向应力差。下一章将已知的有限形变当成出发点，推导沿着允许方向再作小幅变化时的二阶能量。

## 习题

<div data-mb-exercise="ch01-ex01">

**1.1** 取 $F=\operatorname{diag}(2,1,1/2)$ 与 $H=\operatorname{diag}(2,-1,0)$。验证 $H\in\mathcal T_F$，并求命题 1.1 中曲线的显式表达。为什么直接用 $F+tH$ 不行？

</div>

<div data-mb-exercise="ch01-ex02">

**1.2** 取 $G=\operatorname{diag}(3,1,1/3)$ 与 $W(F)=|F|^2$。若 $P$ 在 $G$ 处满足应力功关系且 $\sigma_{33}=0$，求 $p,P,\sigma$。

</div>

<div data-mb-exercise="ch01-ex03">

**1.3** 对新胡克模型 $\mu=3$、单向伸长 $\lambda=2$，求侧面自由时的 $p,\sigma_{11},P_{11}$。验证 $P_{11}$ 等于沿这条指定伸长路径对能量关于 $\lambda$ 的导数。

</div>

<div data-mb-exercise="ch01-ex04">

**1.4** 给定剪切参数 $\gamma=-2$，测得 $\sigma_{12}=-8$，$\sigma_{22}-\sigma_{33}=-6$。在正文的双不变量模型中恢复参数，并求该点的应力差 $\sigma_{11}-\sigma_{22}$。这两个参数是否满足本书指定的正性条件？

</div>

<div data-mb-exercise="ch01-ex05">

**1.5** 两种能量分别取 $c_1=3,c_2=0$ 和 $c_1=1,c_2=2$。它们对任意简单剪切的能量与切向应力是否相同？再取单向伸长 $\lambda=4$ 且侧面无应力，计算两种材料的轴向名义应力。请说明能量相同的剪切数据为何不足以区分材料。

</div>

[习题解答](SOLUTIONS.md#第一章)
