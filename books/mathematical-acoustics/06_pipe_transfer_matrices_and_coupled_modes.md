# 第六章　把两段声管接起来：传递矩阵与驻波

给一根理想风琴管接上一截面积不同的管子，接头虽不漏气，原来的基频却未必按总长度成比例改变。原因不是一段声压整体高了或低了，而是压力和流量在每一段内一起演化；到了接头，前一段送来的两项数值，恰好就是后一段的起点。只把每段各自的驻波拼起来，通常不能同时满足两个接缝条件。本章把一段管子的作用写成一个二行二列的矩阵。长度、阻抗与边界的影响由此分开，也能算出同样两段管子倒过来接时有什么不同。

## 6.1 一段长度同时改变压力与流量

用第四章的压力 $p$ 和沿正轴体积流量 $q$，只在理想一维、小振幅、无耗的模型内计算。以 $e^{i\omega t}$ 表示时间因子，令 $P,Q$ 为复幅值。均匀段的长度为 $\ell>0$、截面积为 $A>0$、平衡密度为 $\rho>0$、声速为 $c>0$；记 $k=\omega/c$、$\theta=k\ell$、体积流量特性阻抗 $Z=\rho c/A$。对 $\omega>0$，式 (4.1) 给出
$$
P'=-ikZQ,\qquad Q'=-ikP/Z.
$$

**命题 6.1（正向传递矩阵）。** 从左截面向右截面传递的矩阵为
$$
\binom{P_{\mathrm r}}{Q_{\mathrm r}}
=T(Z,\theta)\binom{P_{\mathrm l}}{Q_{\mathrm l}},
\qquad
T(Z,\theta)=\begin{pmatrix}
\cos\theta & -iZ\sin\theta\\
-i\sin\theta/Z & \cos\theta
\end{pmatrix}.
\tag{6.1}
$$
它的行列式为 $1$，逆矩阵为 $T(Z,-\theta)$。沿传播方向的平均功率 $\tfrac12\operatorname{Re}(P\overline Q)$ 不变。

**证明。** 令 $J=\begin{pmatrix}0&Z\\1/Z&0\end{pmatrix}$，则 $J^2=I$，一阶方程的矩阵为 $-ikJ$。从左截面积分长度 $\ell$，矩阵指数的偶次、奇次项分别给出 $\cos\theta\,I$ 和 $-i\sin\theta\,J$。由 $\cos^2\theta+\sin^2\theta=1$ 可直接核对行列式和逆矩阵。再由一阶方程，
$$
(P\overline Q)'=-ikZ|Q|^2+ik|P|^2/Z
$$
是纯虚数，故实部在整段上不变。时间平均的因子 $1/2$ 来自两实振荡量的周期平均。

理想接头使 $P,Q$ 连续（第四章），所以从左到右经过第 $1,\dots,n$ 段时，传递矩阵为 $T_n\cdots T_1$。矩阵次序一般不可调换。若介质与截面在接头附近产生重要的横向流动或损失，本章的点接头模型不再把它们表示出来。

## 6.2 管端给定以后，从另一端看见什么

设右截面满足 $P_{\mathrm r}=Z_{\mathrm L}Q_{\mathrm r}$，其中 $Z_{\mathrm L}$ 为给定的复负载（有限阻抗）。将式 (6.1) 代入并整理，得
$$
Z_{\mathrm{in}}=\frac{P_{\mathrm l}}{Q_{\mathrm l}}
=\frac{Z_{\mathrm L}\cos\theta+iZ\sin\theta}
{\cos\theta+i(Z_{\mathrm L}/Z)\sin\theta}.
\tag{6.2}
$$
若分母为零，原关系给出 $Q_{\mathrm l}=0$，即输入端表现为刚性条件；分子分母不能同为零，因为传递矩阵可逆。若分母非零，平均功率守恒直接给出
$$
\operatorname{Re} Z_{\mathrm{in}}
=\frac{\operatorname{Re}Z_{\mathrm L}}
 {|\cos\theta+i(Z_{\mathrm L}/Z)\sin\theta|^2}.
\tag{6.3}
$$
具体地，从右负载反传可得 $Q_{\mathrm l}=(\cos\theta+i(Z_{\mathrm L}/Z)\sin\theta)Q_{\mathrm r}$，代入两端的平均功率式就得到结论。因此无耗管段不把一个耗能负载变成供能负载。

当 $\theta=\pi/2$ 且 $Z_{\mathrm L}\ne0$，输入阻抗是 $Z^2/Z_{\mathrm L}$，而 $\theta=\pi$ 时又等于 $Z_{\mathrm L}$。四分之一波情况下若右端为泄压条件 $P_{\mathrm r}=0$，左端就看到 $Q_{\mathrm l}=0$；若右端为刚性条件，则左端看到 $P_{\mathrm l}=0$。这里的开、闭互换是对给定频率的边界关系，不是说实际管口本身发生了变化。

## 6.3 调换两段管子为什么会改基频

考虑两段同声速的管，左端刚性、右端泄压。令 $Y_0=(P_0,0)^{\mathsf T}$，非零振型要求 $P_0\ne0$。右端压力为 $(T_2T_1)_{11}P_0$，所以驻波角频率由
$$
\cos\theta_1\cos\theta_2-\frac{Z_2}{Z_1}\sin\theta_1\sin\theta_2=0
\tag{6.4}
$$
决定。不要先除以两个余弦，否则在余弦为零的频率上会漏掉判断。该条件充分，因为 $P_0$ 可任取非零值，逐段传播自动满足接口，并且式 (6.4) 使右端压力为零。

**例 6.2（两段等长）。** 设每段长度为 $\ell$，则 $\theta_1=\theta_2=\theta$。第一个正根在 $(0,\pi/2)$ 内，
$$
\theta_1^{\mathrm{mode}}=\arctan\sqrt{Z_1/Z_2},
\qquad \omega_1=\frac c\ell\,\theta_1^{\mathrm{mode}} .
$$
若两阻抗相同，第一根是 $\pi/4$，得到长 $2\ell$ 的均匀四分之一波管。若 $Z_2>Z_1$，第一根变小；将两管互换，根变为 $\arctan\sqrt{Z_2/Z_1}$，反而更大。总长度完全没变，却不能沿用均匀管的结论。这里比较的是两端边界条件保持不变时的排列顺序，而不是把整根管连同开口、封闭端一起翻转。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1。** 证明两段阻抗相同但相位分别为 $\theta_1,\theta_2$ 的管可以合成 $T(Z,\theta_1+\theta_2)$。另用正向矩阵作用在右行波与左行波的状态上，分别验证这两个方向的乘子是什么。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2。** 对右负载 $Z_{\mathrm L}=3Z$，求 $\theta=\pi/2$ 与 $\theta=\pi$ 时的输入阻抗；在四分之一波的情况下，用两端流量幅值与实阻抗直接核对平均功率相等。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3。** 两段均长 $\ell$、声速相同，左刚右泄，$Z_2=4Z_1$。求第一角频率，并比较互换两段后与同长度均匀管的第一角频率。证明交换前后的两频率之和是均匀管第一角频率的两倍。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4。** 改成两端都泄压，仍保留两段等长、声速相同而阻抗任意。求所有正驻波角频率，并分别计算第一个、第二个模态在中间接缝上是压力节点还是流量节点。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5。** 取纯储能负载 $Z_{\mathrm L}=iX$，$X$ 为实数。证明除输入端相当于刚性的位置外，输入阻抗仍为纯虚数。给出 $X=Z,\theta=\pi/4$ 时的输入端条件，并解释这时没有产生平均功率损失。

</div>
