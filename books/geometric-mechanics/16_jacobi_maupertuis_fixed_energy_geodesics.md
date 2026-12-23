# 第十六章　固定能量后，为什么能把受力轨道看成测地线

一个小球被势能推着走，看起来不像沿着某张地图上的最直路线前进。但如果总能量先固定，小球在每个位置的速率便已经由势能给出，剩下的只是朝哪个方向走。我们可以换一把随位置变化的尺子：把速率高的地方量得更长，就能让受力曲线成为新度量的测地线。换尺子还不够，必须把两种时钟分清；特别是到达速率为零的边界时，新尺子本身会退化。

## 16.1　定义新尺子，并找出两种时间的关系

设 $(Q,g)$ 是黎曼流形，$V:Q\to\mathbb R$ 光滑。自然力学方程与能量为
$$
\nabla^g_{\dot q}\dot q=-\operatorname{grad}_g V,\qquad
E=\frac12 g(\dot q,\dot q)+V(q).
\tag{16.1}
$$
能量沿解不变：对右式求导，得 $g(\nabla^g_{\dot q}\dot q,\dot q)+dV(\dot q)=0$。以下固定能量 $E$，只在开集 $U_E=\{V<E\}$ 内工作。令
$$
\rho(q)=2(E-V(q)),\qquad g_J=\rho g .
\tag{16.2}
$$
$g_J$ 是 $U_E$ 上的 **Jacobi 度量**。当物理轨道 $q(t)$ 位于 $U_E$ 时，$|\dot q|_g^2=\rho$。新度量弧长 $s$ 因而满足
$$
\frac{\mathrm ds}{\mathrm dt}=|\dot q|_{g_J}=\rho(q(t)).
\tag{16.3}
$$
二者并不只差常数，除非沿轨道的势能确是常数。

## 16.2　从联络直接证明双向对应

**引理 16.1（共形变换的联络）。** 若 $\rho>0$，则 $g_J=\rho g$ 的 Levi–Civita 联络满足
$$
\nabla^J_XY=\nabla^g_XY+
\frac{1}{2\rho}\bigl(d\rho(X)Y+d\rho(Y)X-g(X,Y)\operatorname{grad}_g\rho\bigr).
\tag{16.4}
$$

**证明。** 在右边加入的张量对 $X,Y$ 对称，故不改变无挠性。验证度量相容时，对 $g_J(Y,Z)=\rho g(Y,Z)$ 求 $X$ 导数。原联络的贡献给 $\rho X(g(Y,Z))$；右式两份添加项分别和 $Z,Y$ 配对，含 $d\rho(Y)$ 和 $d\rho(Z)$ 的交叉项两两抵消，余项相加恰给 $d\rho(X)g(Y,Z)$。这正是乘积求导多出的一项，故右式满足 $g_J$ 的度量相容性。由无挠相容联络的唯一性即得。$\square$

**定理 16.2（固定能量的 Jacobi–Maupertuis 原理）。** 在 $U_E$ 内，任何能量 $E$ 的物理轨道用（16.3）换时后是 $g_J$ 的单位速测地线。反过来，任何 $g_J$ 的单位速测地段用 $\mathrm dt/\mathrm ds=1/\rho$ 换回物理时间后，是（16.1）的能量 $E$ 的解。

**证明。** 先记 $v=\dot q$。由（16.1）及（16.2）有 $\nabla^g_v v=\tfrac12\operatorname{grad}_g\rho$，并有 $g(v,v)=\rho$。代入（16.4），两份梯度项抵消，得到 $\nabla^J_v v=(d\rho(v)/\rho)v$。令 $u=\mathrm dq/\mathrm ds=v/\rho$，直接用联络的乘积规则：
$$
\nabla^J_u u=\rho^{-2}\Bigl(\nabla^J_v v-\frac{d\rho(v)}{\rho}v\Bigr)=0.
$$
式（16.3）已保证 $|u|_{g_J}=1$。反过来，令 $v=\rho u$，则 $g(v,v)=\rho$；由 $\nabla^J_u u=0$ 倒读上述等式，再展开（16.4），就得 $\nabla^g_v v=\tfrac12\operatorname{grad}_g\rho=-\operatorname{grad}_gV$，且能量为 $E$。$\square$

这个对应只保证**局部测地线**，并不声明所有很长的受力轨道都使某个全局泛函最小。若到达 $V=E$，则 $\rho=0$，公式（16.4）与逆换时都不能在该点直接使用；物理方程仍可能光滑通过一个停速转向点。

## 16.3　固定能量的约化作用量正是新弧长

令动量协向量为 $p=g(\dot q,\cdot)$。在能量 $E$ 的物理轨道上，
$$
\int p(\mathrm dq)=\int g(\dot q,\dot q)\,\mathrm dt=\int\rho\,\mathrm dt=\int\mathrm ds.
\tag{16.5}
$$
也可不先找一条物理解：给任意处在 $U_E$ 的正则定向路径 $q(u)$，按照
$$
\frac{\mathrm dt}{\mathrm du}=\frac{|q'(u)|_g}{\sqrt{\rho(q(u))}}
$$
为它规定时钟，就有 $|\dot q|_g^2=\rho$，所以它在这个意义下也属于固定能量的候选路径。计算得到
$$
\int p(\mathrm dq)=\int\sqrt{\rho(q(u))}\,|q'(u)|_g\,\mathrm du=L_{g_J}(q).
$$
因此固定端点、固定能量但**不固定总物理时间**的缩减作用量驻定问题，等价于 $g_J$ 中的长度驻定。这与固定起止时刻的 Hamilton 原理是不同的变分问题。可对照 [Arnold 的《经典力学的数学方法》正则形式一章](https://link.springer.com/book/10.1007/978-1-4757-2063-1)。

例如欧氏平面上取 $V(x,y)=k y$，$k>0$，允许区域为 $y<E/k$。从物理方程得到 $x(t)=x_0+at,\ y(t)=y_0+bt-kt^2/2$；若 $a\ne0$，消去 $t$ 得一条抛物线。按定理 16.2，这些抛物线在保持能量的条件下，正是新度量 $2(E-ky)(\mathrm dx^2+\mathrm dy^2)$ 的测地轨迹。不是平面离开欧氏坐标后画弯了，而是用于测量长度的二次型已经改变。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**16.1** 自然力学系统的动能若写成 $\tfrac m2|\dot q|^2$，质量 $m>0$，且 $\langle\cdot,\cdot\rangle$ 为欧氏内积，判断应将 $g$ 设成什么。写出 $g_J$、物理速率和 $\mathrm ds/\mathrm dt$，并解释这两个速率为什么不同。

</div>

<div data-mb-exercise="ch16-ex02">

**16.2** 在 $V=ky$ 的平面例中，假定横向物理速度为 $a\ne0$。写出从初始点 $(x_0,y_0)$ 开始的轨道图像，给出总能量与初值的关系；再核对用（16.3）换参后，横向的 Jacobi 动量保持常数。

</div>

<div data-mb-exercise="ch16-ex03">

**16.3** 单位质量的一维谐振子有势 $V(x)=\tfrac12\omega^2x^2$，$\omega>0$。从 $0$ 正向出发直到振幅 $A$，求物理所需时间与其路径的 Jacobi 长度（走到边界取极限），并解释为何不能在 $A$ 直接用（16.4）。

</div>

<div data-mb-exercise="ch16-ex04">

**16.4** 对常势 $V=V_0$，比较两个不同能量 $E_1,E_2>V_0$ 对同一条 $g$ 测地轨迹的物理用时和 Jacobi 长度的比例。若同时给势与能量加一常数，哪些量会改变？

</div>

<div data-mb-exercise="ch16-ex05">

**16.5** 设光滑函数 $S$ 在一块 $U_E$ 内区域满足定能量 Hamilton–Jacobi 方程 $\tfrac12|dS|_{g^*}^2+V=E$。证明 $|\operatorname{grad}_{g_J}S|_{g_J}=1$，并说明沿其梯度曲线为什么可以用 $S$ 的端点差给出长度最短证据（限制所有竞争路径均在该区域）。

</div>
