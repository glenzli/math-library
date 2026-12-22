# 第三章　声阻抗、界面散射与透射

一列很小的声压脉冲从左侧到达两种流体的平面交界。哪一部分折返，哪一部分穿过？只比较声速答不出这个问题：还要同时衔接声压和速度。一个更容易混淆的细节是，透射声压可以比入射声压更大，而透射的能量仍然更少。本章从同一个一阶系统计算这两件事。

例如，让两段流体的声速相同，只把右段密度加大。在同样的时间里，波峰在两侧走过的距离一样长，交界处却仍会产生回声。下面先算这个看似矛盾的情形，再看一层中间介质为什么能在某个频率把回声消掉。

## 3.1　界面两侧，各有一列往返波

设 $x<0$ 和 $x>0$ 为两段均匀、静止、无耗流体，横截面积相同，声波沿界面的法向传播。用 $s\in\{\mathrm L,\mathrm R\}$ 表示所在侧，$\rho_s>0$、$c_s>0$ 分别为平衡密度和声速，$Z_s=\rho_sc_s$ 为该侧的**特性声阻抗**。$u$ 仍指沿全局 $+x$ 方向的质点速度，不随选取左端或右端而改号。模型假定界面没有自身的质量、表面回复力或耗散。

第一章练习 1.4 已经验证，两种反向行波的叠加满足均匀介质内的方程；这里可以反过来从一阶系统推出这一表示。在每侧取 $v=Z_su$，把上一章方程相加、相减，得到

$$
(p+Z_su)_t+c_s(p+Z_su)_x=0,\qquad
(p-Z_su)_t-c_s(p-Z_su)_x=0.
$$

所以若把右行、左行声压分别记作 $p^{\to}$、$p^{\leftarrow}$，每侧都有

$$
p=p^{\to}+p^{\leftarrow},\qquad
u=(p^{\to}-p^{\leftarrow})/Z_s.
$$

右行波的波形是某个 $t-x/c_s$ 的函数，左行则是某个 $t+x/c_s$ 的函数。这里 $Z_s$ 是**单向**行波的压力与相应有向速度幅值之比的绝对值；含往返波的叠加场不一定有 $p/u=Z_s$。

两边需要匹配的是原本的 $p,u$，不是 $p,Z_su$。一阶系统的跨界面形式为

$$
\frac{1}{\rho c^2}p_t+u_x=0,\qquad \rho u_t+p_x=0,
$$

其中 $\rho,c$ 为分段常数。对分段光滑且时间导数在界面邻域有界的波，在 $(-\varepsilon,\varepsilon)$ 积分再令 $\varepsilon\downarrow0$，两条式子的时间项积分都趋零，故要求 $u(0-,t)=u(0+,t)$、$p(0-,t)=p(0+,t)$。反过来，有这两项连续性，分段解的 $u_x,p_x$ 就没有额外界面跳跃项，满足该系统的分布形式。以下使用这个无额外界面效应的模型。

## 3.2　反射与透射：要分清幅值和能流

以 $a_s(t)$ 表示第 $s$ 侧**向界面来**的声压波形在界面上的值，以 $b_s(t)$ 表示同一侧**离开界面**的值。压力和速度连续意味着

$$
a_{\mathrm L}+b_{\mathrm L}=a_{\mathrm R}+b_{\mathrm R},\qquad
\frac{a_{\mathrm L}-b_{\mathrm L}}{Z_{\mathrm L}}
=\frac{b_{\mathrm R}-a_{\mathrm R}}{Z_{\mathrm R}}.
$$

右端的符号是 $b_{\mathrm R}-a_{\mathrm R}$：右侧离开的波沿 $+x$。消元得

$$
\begin{aligned}
r&=\frac{Z_{\mathrm R}-Z_{\mathrm L}}{Z_{\mathrm R}+Z_{\mathrm L}},\\
b_{\mathrm L}&=r a_{\mathrm L}+(1-r)a_{\mathrm R},\\
b_{\mathrm R}&=(1+r)a_{\mathrm L}-r a_{\mathrm R}.
\end{aligned}
$$

从左单侧入射时，令 $a_{\mathrm R}=0$。压力反射系数是 $r$，压力透射系数是 $1+r=2Z_{\mathrm R}/(Z_{\mathrm R}+Z_{\mathrm L})$。若 $Z_{\mathrm R}<Z_{\mathrm L}$，反射声压反号；若两侧阻抗相等，不发生反射，虽然 $c_{\mathrm L},c_{\mathrm R}$ 可以不同。这正是法向入射的一个关键简化：声速分别决定传播时延，匹配系数则由阻抗比决定。

能流要另算。在每侧把两条一阶方程分别乘 $p$、$u$ 相加，得

$$
\partial_t\!\left(\frac{p^2}{2\rho c^2}+\frac{\rho u^2}{2}\right)+\partial_x(pu)=0.
$$

沿 $+x$ 的有符号瞬时能流密度为 $pu=[(p^{\to})^2-(p^{\leftarrow})^2]/Z_s$。对于单频波，若 $p=\operatorname{Re}(P e^{i\omega t})$、$u=\operatorname{Re}(Ue^{i\omega t})$，其周期平均为 $\tfrac12\operatorname{Re}(P\overline U)$，因为乘积中的二倍频项平均为零。左侧单独入射且入射不为零时，反射、透射的能流比例分别为

$$
\mathcal R=r^2,\qquad
\mathcal T=\frac{Z_{\mathrm L}}{Z_{\mathrm R}}(1+r)^2
=\frac{4Z_{\mathrm L}Z_{\mathrm R}}{(Z_{\mathrm L}+Z_{\mathrm R})^2},
\qquad
\mathcal R+\mathcal T=1.
$$

这也给出任意非零平方可积脉冲通过固定截面时的能量比例：对单向分量把瞬时能流绝对值对 $t$ 积分，传播只平移波形。若先从光滑波推导，界面上的常系数线性关系和传播时移都在 $L^2$ 中连续，因此该能量关系也适用于其 $L^2$ 极限。压力和速度在界面都连续，因此界面没有能流缺口。

**例 3.1（压力放大，能流却未放大）。** 若 $Z_{\mathrm R}=3Z_{\mathrm L}$，左侧入射压力记作 $a(t)$，则左侧反射是 $a(t)/2$，右侧透射是 $3a(t)/2$。右侧单向速度只有 $a(t)/(2Z_{\mathrm L})$，而入射速度是 $a(t)/Z_{\mathrm L}$。故反射与透射分别带走 $1/4$ 和 $3/4$ 的能量，而不是压力幅值平方的 $1/4$ 和 $9/4$。

从左观察，令 $Z_{\mathrm R}$ 趋于零或无穷大，界面分别趋于 $p(0,t)=0$ 或 $u(0,t)=0$。这是作为边界条件的两个理想极限，不是在流体方程里把 $\rho$ 或 $c$ 取成零，也不宣称真实声管的开口不存在辐射。

## 3.3　两侧都有入射波：归一化后的散射矩阵

定义能流归一的输入 $\widehat a_s=a_s/\sqrt{Z_s}$ 和输出 $\widehat b_s=b_s/\sqrt{Z_s}$。上一节的消元式变为

$$
\begin{pmatrix}\widehat b_{\mathrm L}\\ \widehat b_{\mathrm R}\end{pmatrix}
=
\begin{pmatrix}r&\tau\\ \tau&-r\end{pmatrix}
\begin{pmatrix}\widehat a_{\mathrm L}\\ \widehat a_{\mathrm R}\end{pmatrix},
\qquad
\tau=\frac{2\sqrt{Z_{\mathrm L}Z_{\mathrm R}}}{Z_{\mathrm L}+Z_{\mathrm R}}.
$$

由 $r^2+\tau^2=1$ 可见两列互相正交，范数都为一。于是入射的归一化平方和等于出射的归一化平方和，不要求两侧入射独立或相位无关。在谐波情况下，同一个实矩阵作用在复幅值上，仍保持复向量的平方范数。单独一个输出可以因叠加而减小为零，但那一份能量不是被界面吸收；另一个输出会承担全部出射能流。

## 3.4　一层流体为什么能让反射消失

左、右均匀半空间的阻抗分别为 $Z_{\mathrm L},Z_{\mathrm R}$。在 $0<x<d$ 插入一层同截面、均匀无耗流体，阻抗 $Z_{\mathrm M}$、声速 $c_{\mathrm M}$。假设右侧没有入射波。从左输入角频率 $\omega>0$ 的简谐波，仍使用 $e^{i\omega t}$ 约定；写 $\theta=\omega d/c_{\mathrm M}$。层内的右行、左行复声压幅值分别带 $e^{-i\omega x/c_{\mathrm M}}$ 和 $e^{i\omega x/c_{\mathrm M}}$，因而

$$
\begin{pmatrix}P(d)\\U(d)\end{pmatrix}=
\begin{pmatrix}
\cos\theta&-i Z_{\mathrm M}\sin\theta\\
-i\sin\theta/Z_{\mathrm M}&\cos\theta
\end{pmatrix}\begin{pmatrix}P(0)\\U(0)\end{pmatrix}.
$$

例如在 $x=0$，两列行波幅值分别是 $(P(0)+Z_{\mathrm M}U(0))/2$ 和 $(P(0)-Z_{\mathrm M}U(0))/2$；乘对应传播相位再相加、相减即可得到矩阵。矩阵的行列式为 $\cos^2\theta+\sin^2\theta=1$，逆矩阵只需将 $\theta$ 改成 $-\theta$。右侧只有右行波，故 $P(d)=Z_{\mathrm R}U(d)$。用逆矩阵得到从左看见的**输入阻抗**

$$
Z_{\mathrm{in}}=\frac{P(0)}{U(0)}
=\frac{Z_{\mathrm R}\cos\theta+i Z_{\mathrm M}\sin\theta}
{\cos\theta+i(Z_{\mathrm R}/Z_{\mathrm M})\sin\theta}.
$$

分母不为零，因为 $Z_{\mathrm R}/Z_{\mathrm M}>0$，且正弦和余弦不会同时为零。若入射非零，$U(d)\ne0$：否则右端两状态都为零，逆推到左端也为零，不可能有非零入射。将分子分母同乘分母的共轭，得 $\operatorname{Re}Z_{\mathrm{in}}=Z_{\mathrm R}/[\cos^2\theta+(Z_{\mathrm R}/Z_{\mathrm M})^2\sin^2\theta]>0$，故 $Z_{\mathrm{in}}+Z_{\mathrm L}\ne0$。左端的压力反射系数是 $(Z_{\mathrm{in}}-Z_{\mathrm L})/(Z_{\mathrm{in}}+Z_{\mathrm L})$，这是由 $P(0)=P_{\mathrm{inc}}+P_{\mathrm{ref}}$、$U(0)=(P_{\mathrm{inc}}-P_{\mathrm{ref}})/Z_{\mathrm L}$ 直接解得。

半波长整数倍的层（$\theta=m\pi$）在输入端等效于 $Z_{\mathrm R}$；奇数个四分之一波长（$\theta=(m+\tfrac12)\pi$）则使 $Z_{\mathrm{in}}=Z_{\mathrm M}^2/Z_{\mathrm R}$。所以当 $Z_{\mathrm M}=\sqrt{Z_{\mathrm L}Z_{\mathrm R}}$ 时，后一种厚度让反射恰好消失。反之，若 $Z_{\mathrm L}\ne Z_{\mathrm R}$，要在某一频率零反射，比较 $Z_{\mathrm{in}}=Z_{\mathrm L}$ 中的实部和虚部系数，必须同时有

$$
(Z_{\mathrm R}-Z_{\mathrm L})\cos\theta=0,\qquad
(Z_{\mathrm M}-Z_{\mathrm L}Z_{\mathrm R}/Z_{\mathrm M})\sin\theta=0.
$$

因而这两个条件也是必要的。这里靠传播相位达到匹配，只对相应频率成立，与单一界面上 $Z_{\mathrm L}=Z_{\mathrm R}$ 时对任意波形不产生反射不同。

**例 3.2（同样两种流体，加一层之后）。** 设 $Z_{\mathrm L}=Z$、$Z_{\mathrm R}=4Z$。直接衔接时压力反射系数 $3/5$。若中层阻抗为 $2Z$，在 $\theta=\pi/2$ 时两端匹配，入射压力幅值为 $P_{\mathrm{inc}}$ 时，$P(0)=P_{\mathrm{inc}}$、$U(0)=P_{\mathrm{inc}}/Z$，所以 $P(d)=-2iP_{\mathrm{inc}}$。幅值加倍、相位差为 $-\pi/2$，但两侧平均能流完全相同：$|P(d)|^2/(2Z_{\mathrm R})=|P_{\mathrm{inc}}|^2/(2Z_{\mathrm L})$。

## 习题

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 设 $Z_{\mathrm R}=Z_{\mathrm L}/2$、$c_{\mathrm R}=2c_{\mathrm L}$。给定来自左侧的非零平方可积脉冲在界面处的波形 $f(t)$，其支撑为 $[0,T_0]$。写出反射、透射压力及它们在远离界面后的空间长度，求两种出射波的能量比例。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 两侧声阻抗相同但密度满足 $\rho_{\mathrm R}=3\rho_{\mathrm L}$。一列角频率为 $\omega$ 的声波从左单侧入射。求两侧的波长比、界面上的压力和质点速度是否变化，并说明为何没有反射不等于波形的空间分布不变。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 设 $Z_{\mathrm L}=Z>0$、$Z_{\mathrm R}=4Z$。给定左侧入射压力波形 $a_{\mathrm L}=f$，求右侧入射 $a_{\mathrm R}$，使左侧出射在所有时刻恰好消失。求右侧出射并分别核对瞬时输入、输出的归一化平方和。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 固定左侧介质，从左侧送入一个非零、有界且平方可积的脉冲 $f$，右侧无入射。分别求 $Z_{\mathrm R}/Z_{\mathrm L}\to0$ 与 $Z_{\mathrm R}/Z_{\mathrm L}\to\infty$ 时的反射波在界面上的波形、总声压、总质点速度与反射能量占比。判断所得条件对应怎样的理想管端。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 在 $Z_{\mathrm L}=Z$ 与 $Z_{\mathrm R}=9Z$ 两侧之间加入厚度 $d>0$、声速 $c_{\mathrm M}>0$、阻抗 $3Z$ 的无耗流体层。求所有正的零反射角频率；在最低一个频率下，以入射压力复幅值为 $1$，求中层右端的 $P(d),U(d)$。比较 $\theta=\pi$ 时从左看到的压力反射系数。

</div>

[查看本章题解](SOLUTIONS.md#第三章)

**延伸阅读。** Kinsler 等的《Fundamentals of Acoustics》[第 6 章](https://electronics.physics.helsinki.fi/wp-content/uploads/2019/10/Kinsler_Reflection_and_Transmission.pdf)从单界面法向入射推广到分层与斜入射；[Illinois 声学课的分层讲义](https://jontallen.ece.illinois.edu/uploads/473.F18/Lectures/Chapter_6b.pdf)也展开了单层匹配条件。本章只处理纵向、无耗、正入射的模型，并不把单频匹配当作宽带结论。
