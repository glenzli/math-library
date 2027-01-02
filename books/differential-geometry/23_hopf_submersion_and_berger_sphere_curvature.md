# 第二十三章　Hopf 纤维化与 Berger 三球面的曲率

Hopf 纤维化将单位三维球面表示为以半径为二分之一的二维球面为底流形的圆丛。保持水平度量不变并缩放竖直纤维的长度，可得到 Berger 度量族；其底流形度量和总空间拓扑均不变，但不同类型的截面曲率随竖直尺度以不同方式变化。本章由 Hopf 投影的微分计算及主圆丛的联络曲率，确定此度量族的截面曲率。

## 23.1　Hopf 投影及底球度量

令 $S^3=\{z=(z_1,z_2)\in\mathbb C^2:z^*z=1\}$ 取标准球面度量。这里 $z^*$ 表示共轭转置；将 $S^3$ 视为四维实欧氏空间中的单位球面。圆周作用 $z\mapsto e^{i\theta}z$ 自由且等距。Hopf 投影可表示为
$$
p(z)=zz^*-\tfrac12 I .
\tag{23.1}
$$
右边是无迹 Hermitian 二阶矩阵，以实内积 $\frac12\operatorname{tr}(AB)$ 量长度。把矩阵写成 $\begin{pmatrix}t&w\\\overline w&-t\end{pmatrix}$，其模长平方为 $t^2+|w|^2$，因此这三维空间是一份普通欧氏空间。$zz^*$ 是秩一投影，故（23.1）有特征值 $1/2,-1/2$，模长为 $1/2$。反过来任何这个半径的无迹 Hermitian 矩阵有同样的两个特征值，加回 $\frac12 I$ 得一个秩一投影。它的单位像向量只能相差一个相位，所以底面是整个 $S^2_{1/2}$，纤维恰是圆周轨道。

**命题 23.1（Hopf 投影保持水平长度）。** 上述度量下 $p:S^3\to S^2_{1/2}$ 是黎曼下沉；水平空间为 $z^*v=0$ 的复直线。

**证明。** 球面切向有 $\operatorname{Re}(z^*v)=0$，再与竖直向量 $iz$ 正交便有 $\operatorname{Im}(z^*v)=0$，故水平等价于 $z^*v=0$。微分 $dp(v)=vz^*+zv^*$；它杀掉 $iz$。若 $z^*v=0$，则
$$
\|dp(v)\|^2=\tfrac12\operatorname{tr}\bigl((vz^*+zv^*)^2\bigr)
=\tfrac12\operatorname{tr}(vv^*+|v|^2zz^*)=|v|^2 .
$$
于是微分在二维实水平空间上等距，像就是底球的切空间，验证所求。$\square$

## 23.2　主圆丛的竖直度量缩放

更一般地，设 $p:M\to B$ 是主圆丛，竖直生成元为 $V$，其流的圆参数周期为 $2\pi$。取不变一形式 $\eta$，使 $\eta(V)=1$；水平空间取 $\ker\eta$。Cartan 公式给 $\iota_V d\eta=\mathcal L_V\eta-d(\eta(V))=0$，且 $d\eta$ 在圆周作用下不变。取任一局部截面，定义底面二形式为 $d\eta$ 沿该截面的拉回。换截面时，两个提升的微分仅相差圆周平移后的竖直项，因不变性及 $\iota_Vd\eta=0$，所得配对相同。因此这些局部二形式粘合为唯一底面二形式 $\Omega$，且 $d\eta=p^*\Omega$。给定底面度量 $h$ 与 $\varepsilon>0$，定义
$$
g_\varepsilon=p^*h+\varepsilon^2\eta^2,\qquad Z=V/\varepsilon.
\tag{23.2}
$$
该式定义正定黎曼度量，$Z$ 为竖直单位向量，且水平度量保持不变。令 $J$ 为底流形上的斜对称线性算子场，由 $h(Jx,y)=\Omega(x,y)$ 确定；它一般不满足复结构的条件。对基本水平提升 $X,Y$，有
$$
[X,Y]^\mathcal V=-\varepsilon\Omega(x,y)Z,\qquad [Z,X]=0 .
$$
第一式来自 $\eta(X)=\eta(Y)=0$，第二式来自提升场的圆周不变性。

**命题 23.2（圆丛里的水平与混合曲率）。** 若 $X,Y$ 为正交单位水平向量并来自局部基本水平场，$x,y$ 是其底面投影，则
$$
K_M(X,Y)=K_B(x,y)-\tfrac34\varepsilon^2\Omega(x,y)^2,\qquad
K_M(X,Z)=\tfrac14\varepsilon^2|Jx|^2.
\tag{23.3}
$$
如果 $J$ 在底面平行，则 $R^M(X,Y)Z=0$。

**证明。** 第一式由（22.4）。为计算混合项，先用（22.2）并利用与 $Z$ 的度量相容性，得到
$$
\nabla_XY=(\nabla^B_x y)^H-\tfrac{\varepsilon}{2}\Omega(x,y)Z,\quad
\nabla_X Z=\nabla_Z X=\tfrac\varepsilon2(Jx)^H,\quad
\nabla_Z Z=0 .
\tag{23.4}
$$
中间一式用 $\langle\nabla_X Z,Y\rangle=-\langle Z,\nabla_XY\rangle$ 读出水平分量，垂直分量为零；再由 $[Z,X]=0$ 得两导数相等。最后一式用 Koszul 公式测试基本水平场，所有项因 $Z$ 是单位、与水平场正交且括号为零而消去，沿 $Z$ 测试也为零。于是
$R^M(X,Z)Z=-\nabla_Z\nabla_X Z=-(\varepsilon^2/4)(J^2x)^H$，与 $X$ 取内积得第二式。

最后将（23.4）代入 $R^M(X,Y)Z$，水平二次求导部分只剩 $\tfrac\varepsilon2((\nabla_x^BJ)y-(\nabla_y^BJ)x)^H$。可能的垂直部分来自 $\Omega(x,Jy)-\Omega(y,Jx)$，两项分别为 $h(Jx,Jy)$ 与 $h(Jy,Jx)$，相消；垂直括号所乘的 $\nabla_Z Z$ 也为零。因此 $J$ 平行时该曲率项为零。$\square$

## 23.3　Berger 三球面的截面曲率

对 Hopf 投影取 $\eta=\operatorname{Im}(z^*dz)$，它在 $iz$ 上值为一、在水平上为零，并在圆周作用下不变。对两水平向量 $X,Y$，
$$
d\eta(X,Y)=2\operatorname{Im}(X^*Y).
$$
水平空间是一个复直线，可选 $X$ 与 $iX$ 为单位配对，故取合适底面取向有 $\Omega=2\,dA_h$，其中 $dA_h$ 是底球面积形式。底面 Levi-Civita 联络保持面积形式：局部定向正交单位标架的联络矩阵由 (18.1) 为斜对称，因此对该标架求导所得面积形式的协变导数为零。由于度量也平行，定义 $h(Jx,y)=2\,dA_h(x,y)$ 的 $J$ 平行，且 $|Jx|=2|x|$。在半径 $1/2$ 的底球上 $K_B=4$；代入（23.3）得到
$$
K_\varepsilon(X,Y)=4-3\varepsilon^2,\qquad
K_\varepsilon(X,Z)=\varepsilon^2.
\tag{23.5}
$$
所得 $g_\varepsilon$ 称为 Berger 度量，由 Hopf 纤维长度的竖直缩放得到。取 $\varepsilon=1$ 时，水平与混合截面的曲率均为一，与单位标准球面的常曲率一致。

**定理 23.3（任意倾角的截面曲率）。** 设 $\Pi$ 是一张 $g_\varepsilon$ 下的二维切平面，$\nu$ 是其单位法向，$c=|\langle\nu,Z\rangle|$。则
$$
K_\varepsilon(\Pi)=c^2(4-3\varepsilon^2)+(1-c^2)\varepsilon^2.
\tag{23.6}
$$

**证明。** 记 $r(a,b,c,d)=g_\varepsilon(R(a,b)c,d)$。先由第十章已证的首对、末对反对称及第一 Bianchi 恒等式推出对换对称性。具体地，
$$
\begin{aligned}
r(a,b,c,d)
 &=r(b,c,d,a)+r(c,a,d,b)\\
 &=2r(c,d,a,b)+r(d,b,a,c)+r(a,d,b,c)\\
 &=2r(c,d,a,b)-r(a,b,c,d),
\end{aligned}
$$
其中每一步均使用 Bianchi 恒等式及两对反对称性。因此 $r(a,b,c,d)=r(c,d,a,b)$。这使配对 $Q(a\wedge b,c\wedge d)=g_\varepsilon(R(a,b)d,c)$ 在二向量空间上定义对称双线性型。其在单位简单二向量上的二次型值就是相应截面曲率。在正交标架 $X,Y,Z$ 上，由 $R(X,Y)Z=0$ 及两对位置的对换对称性，纯水平二向量与两个混合二向量之间的交叉项为零。两混合二向量之间的交叉项由 $\langle R(X,Z)Z,Y\rangle=-(\varepsilon^2/4)h(J^2x,y)=0$ 消去；这里 $J^2=-4I$，且 $x,y$ 正交。于是曲率二次型在 $X\wedge Y,\,X\wedge Z,\,Y\wedge Z$ 基下是对角的，对角元为（23.5）的三个读数。$\Pi$ 的单位面积二向量在 $X\wedge Y$ 上的系数绝对值等于其法向在 $Z$ 上的投影绝对值，即 $c$；余下两个系数平方和为 $1-c^2$。代入二次型即得结果。$\square$

当 $\varepsilon^2>4/3$ 时，水平截面曲率为负而混合截面曲率仍为正；底球的度量和曲率保持不变。这类圆丛度量的竖直缩放属于 canonical variation，可对照 [Besse 的书](https://doi.org/10.1007/978-3-540-74311-8)。

![Berger 度量下水平、混合截面曲率随竖直尺度平方变化](figures/23_berger_sectional_curvature_scaling.svg)

以 $s=\varepsilon^2>0$ 为横轴，两条曲线分别为水平截面曲率 $4-3s$ 与混合截面曲率 $s$，任一倾角的截面曲率介于两者之间。两者在 $s=1$ 处相等，水平曲率在 $s=4/3$ 处变号；阴影的开区间 $4/3<s<2$ 内，水平曲率为负，而水平与竖直 Ricci 特征值 $4-2s$、$2s$ 均为正。

## 23.4　习题

<div data-mb-exercise="ch23-ex01">

**1.** 在单位圆度量下，取两个单位复向量 $z,w$。用最短球面弧证明 $z$ 到 $w$ 的整条 Hopf 纤维的距离为 $\arccos|z^*w|$。再从两个投影矩阵的内积独立核对底球上的距离公式。

</div>

<div data-mb-exercise="ch23-ex02">

**2.** 分别令 $\varepsilon=1/2,1,\sqrt{4/3},2$，求 Berger 球所有截面曲率的最小值、最大值，并指出分别由水平面或含纤维的平面实现。

</div>

<div data-mb-exercise="ch23-ex03">

**3.** 在平凡圆丛 $\mathbb R^2\times S^1$ 上取 $\eta=d\theta+k x\,dy$，其中 $k$ 为实常数，底面欧氏度量。计算 $g_\varepsilon$ 的水平曲率和混合曲率，解释为什么平直底面不能推出总空间平直。

</div>

<div data-mb-exercise="ch23-ex04">

**4.** 用总空间的体积元计算 Berger 球的体积；再从 Hopf 底球的面积和单根纤维长度做第二次计算。两种做法如何反映只有竖直方向被缩放？

</div>

<div data-mb-exercise="ch23-ex05">

**5.** 求 Berger 球的 Ricci 特征值和标量曲率。证明存在一段 $\varepsilon$ 使全部 Ricci 特征值为正，水平截面曲率却为负，写出这一段范围。

</div>

[本章习题解答](SOLUTIONS.md#第二十三章)
