# 第二十六章　管道里各层流速不同，为什么一团染料后来仍能用扩散来描述

在平直管道里滴入少量染料，中心流得快，靠壁处流得慢。如果染料一直留在自己的横向位置，前后距离就会与时间成正比；但分子扩散会让染料粒子逐渐换到不同流速的条带。过足够长的时间，纵向方差反而回到随时间线性增加，只是系数比纯分子扩散大。本章从单粒子的速度相关性求出这个放大的系数，并把它化成一个一维边值问题。

## 26.1　把横向混合和顺流扩散分开

取无穷长的平直通道 $x\in\mathbb R$、横向 $y\in[-a,a]$，$a>0$。给定层流速度 $(U(y),0)$，假设 $U$ 光滑；不求解产生它的外力。横向扩散系数 $D_\perp>0$，纵向扩散系数 $D_\parallel\ge0$，壁上没有示踪物通过。把截面均匀平均记为 $\langle g\rangle=(2a)^{-1}\int_{-a}^a g(y)\,dy$，置 $\bar U=\langle U\rangle$、$f=U-\bar U$。

令 $Y_t$ 为区间内生成元 $D_\perp\partial_{yy}$、边界为反射的布朗运动，从均匀截面分布出发，因而平稳。另取独立的标准布朗运动 $W$。令开始时 $X_0=0$，则顺流位置为
$$
 X_t=\int_0^t U(Y_s)\,ds+\sqrt{2D_\parallel}\,W_t.
 \tag{26.1}
$$
其联合密度对应于带壁面 Neumann 条件的对流–扩散方程 $c_t+U(y)c_x=D_\parallel c_{xx}+D_\perp c_{yy}$。在实验图景里，$Y_t$ 决定某一小滴染料采样的是哪一条流速；流体本身并未被这项被动示踪改变。

## 26.2　纵向方差为什么读的是速度相关的时间积分

**命题 26.1（方差的协方差积分）。** 设 $C(s)=\mathbb E[f(Y_s)f(Y_0)]$，则
$$
 \mathbb E X_t=\bar U t,\qquad
 \operatorname{Var}X_t=2D_\parallel t+2\int_0^t(t-s)C(s)\,ds .
 \tag{26.2}
$$

**证明。** 平稳给 $\mathbb E f(Y_s)=0$，因此 (26.1) 的期望即为 $\bar U t$。居中后的两项独立，纵向布朗项贡献 $2D_\parallel t$。将 $\int_0^t f(Y_s)\,ds$ 平方后在正方形上积分，两个三角形的贡献相同；平稳使两时刻的期望只依赖时差，固定时差 $s$ 的剩余时间长度为 $t-s$。故得协方差积分。$\square$

对截面 Neumann 问题，非恒定模态可写成 $e_n(y)=\sqrt2\cos[n\pi(y+a)/(2a)]$，$n=1,2,\ldots$，它们相对于均匀概率测度正交归一，非零本征值为 $\lambda_n=(n\pi/(2a))^2$。常值分量已从 $f$ 去除。记 $f_n=\langle f e_n\rangle$，反射热半群上每个余弦系数按 $e^{-D_\perp\lambda_n s}$ 衰减，所以
$$
 C(s)=\sum_{n\ge1}f_n^2 e^{-D_\perp\lambda_n s}.
 \tag{26.3}
$$
这里的相关函数非负，不是任意平稳过程中都有的性质；它来自自伴扩散半群在这个模型中的谱分解。

**定理 26.2（Taylor–Aris 扩散系数与截面问题）。** 存在唯一的零均值解 $\chi$ 满足
$$
 -D_\perp\chi''=f,\qquad \chi'(-a)=\chi'(a)=0,\qquad \langle\chi\rangle=0.
$$
并且 $\operatorname{Var}X_t/(2t)\to D_{\rm eff}$，其中
$$
 D_{\rm eff}=D_\parallel+\sum_{n\ge1}\frac{f_n^2}{D_\perp\lambda_n}
             =D_\parallel+\langle f\chi\rangle
             =D_\parallel+D_\perp\langle(\chi')^2\rangle .
 \tag{26.4}
$$

**证明。** $\langle f\rangle=0$ 保证 $\chi'(y)=-D_\perp^{-1}\int_{-a}^y f(s)ds$ 在两端都为零，再用零均值固定积分常数即得唯一性。由 (26.3)，$0\le C(s)\le \langle f^2\rangle e^{-D_\perp\lambda_1 s}$，所以 (26.2) 除以 $2t$ 后可取极限，得到 $D_\parallel+\int_0^\infty C(s)ds$。逐项积分（各项非负）得第一式。截面方程使 $\chi_n=f_n/(D_\perp\lambda_n)$，给第二式；再对 $\langle -D_\perp\chi''\chi\rangle$ 分部积分，零法向导数去掉两端项，给第三式。$\square$

增强量始终非负；只有 $U$ 是常数才没有剪切增强。这里既保留了直接纵向扩散，也保留了横向扩散采样层流速度的效应。历史推导可参见 [Taylor](https://doi.org/10.1098/rspa.1953.0139) 与 [Aris](https://doi.org/10.1098/rspa.1956.0065)。

## 26.3　平行平板中的抛物速度给一个可核对的系数

设 $U(y)=U_m(1-y^2/a^2)$。则 $\bar U=2U_m/3$，且
$$
 \chi'(y)=-\frac{U_m}{3D_\perp}\left(y-\frac{y^3}{a^2}\right).
$$
代入 (26.4)，用 $\langle y^{2j}\rangle=a^{2j}/(2j+1)$，得到
$$
 D_{\rm eff}-D_\parallel
 =\frac{8U_m^2a^2}{945D_\perp}
 =\frac{\bar U^2(2a)^2}{210D_\perp}.
$$
前后两种写法使用不同的速度和宽度标度：$U_m$ 是中心速度，$2a$ 是全通道宽。系数不能拿出来脱离各自定义比较。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1　若所有横向位置流速都一样。** 取 $U(y)=U_0$，求 $C,\chi,D_{\rm eff}$，并用 (26.1) 直接核对全时段的纵向方差。

</div>

<div data-mb-exercise="ch26-ex02">

**26.2　线性 Couette 剪切的增量。** 取 $U(y)=U_0+\gamma y$，求 $\chi'$ 以及 $D_{\rm eff}-D_\parallel$，说明改变剪切方向是否改变结果。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3　同样的速度方差，哪一个余弦更能增强扩散。** 分别令 $f=Ae_1$、$f=Ae_3$，计算相同的截面方差与不同的弥散增量，说明横向混合时间的不同比例。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4　平板抛物速度为什么会有两个系数。** 用 $\chi'$ 单独检查 $8/945$，再将结果用截面平均速度与全宽表达。在各向同性 $D_\parallel=D_\perp$ 时说明总系数还应加哪一项。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5　只知道横向速度的方差，能给什么上界。** 证明 $D_{\rm eff}-D_\parallel\le\langle f^2\rangle/(D_\perp\lambda_1)$，并给出非零 $f$ 的等号条件。

</div>

[查看习题解答](SOLUTIONS.md#第二十六章)
