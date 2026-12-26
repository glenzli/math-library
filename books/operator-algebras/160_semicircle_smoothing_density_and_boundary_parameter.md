# 第一百六十章　半圆平滑的密度界与实轴边界参数

自由热流的从属方程不仅确定上半平面的 Cauchy 变换，也能进一步约束实轴上的密度。即使初值测度具有原子或者奇异连续部分，加上任意正时间的自由半圆噪声后，所得分布都会绝对连续，并且密度具有统一的时间尺度上界。本章首先利用上一章从属方程解的虚部关系，证明这一全局密度估计。随后定义以从属变量实部为参数的正虚部边界曲线，使用隐函数与解析反函数定理，从局部正虚部根严格重建谱密度，并给出该参数化在正密度区间内的单调性。

## 160.1　从属方程给出的统一界

设 $\mu$ 是任意紧支撑实概率测度，$t>0$，令
$$
\mu_t=\mu\boxplus\sigma_{0,t},\qquad
G_t(z)=G_\mu(z-tG_t(z))\quad(z\in\mathbb H).
$$
其中 $G_\mu$ 为初值的 Cauchy 变换。由定理 159.4，$G_t(z)$ 是上述关系唯一的负虚部解。

**定理 160.1（半圆平滑的 Cauchy 界）。** 对每个 $z\in\mathbb H$，
$$
|G_t(z)|<\frac1{\sqrt t}.
\tag{160.1}
$$

**证明。** 令 $w=G_t(z)$、$u=z-tw\in\mathbb H$、$I=\int|u-x|^{-2}\,d\mu(x)$。从属方程给 $w=G_\mu(u)$，取虚部，得
$$
-\operatorname{Im}w=I\operatorname{Im}u,
\quad \operatorname{Im}u=\operatorname{Im}z+t(-\operatorname{Im}w).
$$
因 $\operatorname{Im}z>0$，两式说明 $tI<1$。另一方面，由 $\mu$ 为概率测度及 Cauchy–Schwarz，
$$
|G_\mu(u)|^2=\left|\int (u-x)^{-1}\,d\mu(x)\right|^2
\le\int|u-x|^{-2}\,d\mu(x)=I.
$$
所以 $|w|^2<1/t$，即得结论。证毕。

**定理 160.2（全局密度有界）。** 对任意 $t>0$，$\mu_t$ 绝对连续于 Lebesgue 测度，其密度 $f_t$ 满足
$$
0\le f_t(x)\le\frac1{\pi\sqrt t}\quad\text{几乎处处}.
\tag{160.2}
$$

**证明。** 由 (160.1) 以及原子识别 (145.4)，对每个实数 $x$ 均有
$$
\mu_t(\{x\})=\lim_{y\downarrow0}iyG_t(x+iy)=0.
$$
所以每个有限开区间 $(a,b)$ 的两个端点无原子。利用 (145.5)，并由 (160.1) 估计积分核，
$$
\mu_t((a,b))=\lim_{y\downarrow0}
-\frac1\pi\int_a^b\operatorname{Im}G_t(x+iy)\,dx
\le\frac{b-a}{\pi\sqrt t}.
$$
对任意 Borel 集，用可数开区间覆盖，由可数次可加性和上界得到 $\mu_t(B)\le(\pi\sqrt t)^{-1}|B|$，其中 $|B|$ 为 Lebesgue 测度（取覆盖长度的下确界）。因此 $\mu_t$ 绝对连续，由 Radon–Nikodym 定理有密度；测度支配不等式保证该密度几乎处处不超过 $(\pi\sqrt t)^{-1}$。证毕。

这里不仅排除原子，还排除了所有奇异连续部分。当初值 $\mu=\delta_a$ 时，$\mu_t$ 为中心 $a$、方差 $t$ 的半圆，密度在中心值恰为 $1/(\pi\sqrt t)$，所以上界作为一般测度的统一常数不能降低。

## 160.2　正虚部边界的参数

为更细致研究密度，定义对 $a\in\mathbb R,v>0$，
$$
I(a,v)=\int\frac{d\mu(x)}{(a-x)^2+v^2},\qquad
I(a,0)=\int\frac{d\mu(x)}{(a-x)^2},
$$
后者作扩展非负积分，可能为无穷；在 $x=a$ 当作 $+\infty$。若 $I(a,0)>1/t$，由于 $v\mapsto I(a,v)$ 严格递减且趋向零，存在唯一正数 $v_t(a)$ 满足
$$
tI(a,v_t(a))=1.
\tag{160.3}
$$
对于 $I(a,0)\le1/t$，定义 $v_t(a)=0$。这里存在性细节为：$I(a,v)$ 随 $v\downarrow0$ 单调增至 $I(a,0)$，由单调收敛；对 $v>0$ 连续，且积分核逐点严格递减并有 $I(a,v)\le v^{-2}$，故中值定理与严格单调给唯一正解。

在正集合
$$
\Omega_t=\{a\in\mathbb R:v_t(a)>0\}
$$
定义
$$
u(a)=a+iv_t(a),\qquad F_t(u)=u+tG_\mu(u),\qquad
\psi_t(a)=F_t(u(a)).
$$
由 (160.3)，$\operatorname{Im}F_t(u)=v-t v I(a,v)=0$，因此 $\psi_t(a)$ 为实数。

**命题 160.3（正集合上的光滑与单调参数）。** $\Omega_t$ 是开集，$v_t$ 在其上连续可微，$\psi_t$ 在每个连通区间内严格递增。更准确地，若 $u=a+iv_t(a)$，则
$$
\operatorname{Re}F_t'(u)=
2t v_t(a)^2\int\frac{d\mu(x)}{((a-x)^2+v_t(a)^2)^2}>0,
\qquad
\psi_t'(a)=\frac{|F_t'(u)|^2}{\operatorname{Re}F_t'(u)}>0.
\tag{160.4}
$$

**证明。** 对 $v>0$，函数 $I(a,v)$ 连续可微，导数可在局部统一正的 $v$ 下经有界积分核逐项求得；特别
$$
\partial_v I(a,v)=-2v\int ((a-x)^2+v^2)^{-2}\,d\mu(x)<0.
$$
对任一正解使用实隐函数定理，附近存在正且连续可微的解函数；由正解唯一性，这就是 $v_t$，故正集合开放，且 $v_t$ 在其上连续可微。

再利用 $G_\mu'(u)=-\int(u-x)^{-2}\,d\mu(x)$，取实部并由 $t I(a,v)=1$：
$$
\begin{aligned}
\operatorname{Re}F_t'(u)
&=1-t\int\frac{(a-x)^2-v^2}{((a-x)^2+v^2)^2}\,d\mu(x)\\
&=2tv^2\int\frac{d\mu(x)}{((a-x)^2+v^2)^2}>0.
\end{aligned}
$$
记 $F_t'(u)=A+iB$，$A>0$。对实值函数 $F_t(u(a))$ 求导，虚部为 $B+Av_t'(a)=0$，即 $v_t'(a)=-B/A$；实部为 $A-Bv_t'(a)=A+B^2/A=(A^2+B^2)/A$。由此得到两式和严格递增性。证毕。

## 160.3　正参数给出局部密度

**定理 160.4（正边界参数的密度公式）。** 对任意 $a\in\Omega_t$，令实数 $x_0=\psi_t(a)$。则 $G_t$ 从上半平面在 $x_0$ 附近具有解析延拓，其连续边界值满足
$$
G_t(x_0+i0)=G_\mu(a+iv_t(a)),\qquad
f_t(x_0)=\frac{v_t(a)}{\pi t}.
\tag{160.5}
$$
第二式在 $x_0$ 附近取连续的密度代表元。

**证明。** 设 $u_0=a+iv_t(a)\in\mathbb H$。由命题 160.3，$F_t'(u_0)\ne0$。复解析反函数定理给 $x_0=F_t(u_0)$ 邻域上的局部解析逆 $h(z)$，满足 $h(x_0)=u_0$、$F_t(h(z))=z$。可以缩小邻域使 $h(z)$ 始终在 $\mathbb H$，因为 $u_0$ 虚部严格正。

令 $w(z)=G_\mu(h(z))$，则 $\operatorname{Im}w(z)<0$ 且由逆式 $h(z)=z-tw(z)$，所以
$$
w(z)=G_\mu(z-tw(z)).
$$
当 $z$ 位于上述邻域与 $\mathbb H$ 的交内，由定理 159.4 的负虚部解唯一性，$w(z)$ 必等于真实 $G_t(z)$。因此 $w$ 给出所需解析延拓；取 $z=x_0$ 即得边界值。因 $tI(a,v_t(a))=1$，其虚部为 $-v_t(a)/t$。根据推论 145.3 连续边界值公式，局部密度即为 $-\pi^{-1}\operatorname{Im}w$ 的连续代表元，给出 (160.5)。证毕。

**推论 160.5（正参数图的无重叠）。** 若 $a_1,a_2\in\Omega_t$ 且 $\psi_t(a_1)=\psi_t(a_2)$，则 $a_1=a_2$。

**证明。** 在共同的实点 $x_0$，定理 160.4 的两个局部延拓都等于 $G_t$ 的上方极限，故 $G_\mu(u(a_1))=G_\mu(u(a_2))=w_0$。由 $u(a_j)=x_0-tw_0$，两个复数 $u$ 相等，因此实部 $a_1=a_2$。证毕。

本章已建立正参数区域对应的全部局部密度结论，但没有宣称任意初值测度的 $\Omega_t$ 补集上的参数图都自动连续或可逆。下一章对有限原子初值严格分析零参数区域，从而在该类中得到全实轴的支持描述。

## 习题

[查看本章题解](SOLUTIONS.md#第一百六十章)

<div data-mb-exercise="ch160-ex01">

**练习 160.1（统一密度界的最优性）。** 取初值为 $\delta_a$，证明 (160.2) 的常数作为几乎处处上界不能对全体初值统一缩小。

</div>

<div data-mb-exercise="ch160-ex02">

**练习 160.2（单原子边界参数）。** 取 $\mu=\delta_0$，计算正参数集合 $\Omega_t$、$v_t(a)$ 及 $\psi_t(a)$，再由密度公式恢复标准尺度半圆密度。

</div>

<div data-mb-exercise="ch160-ex03">

**练习 160.3（正参数区间内单调导数）。** 从 $tI(a,v_t(a))=1$ 隐式求导，得到 $v_t'(a)$ 的积分表达；说明 (160.4) 中为什么使用的是 $F_t'$ 的实部，而不是仅凭其复数绝对值为正。

</div>

<div data-mb-exercise="ch160-ex04">

**练习 160.4（半圆平滑的尾部测度界）。** 若 $A$ 是任意 Lebesgue 零测 Borel 集，证明 $\mu_t(A)=0$。若 $I\subset\mathbb R$ 为长度 $\ell$ 的区间，给出 $\mu_t(I)$ 的统一上界。

</div>

<div data-mb-exercise="ch160-ex05">

**练习 160.5（两个相同权重的原子）。** 对 $\mu=(\delta_{-c}+\delta_c)/2$、$c>0$，取正参数 $a=0$。判断何时 $0\in\Omega_t$，若在其中，求 $v_t(0)$、$\psi_t(0)$ 与热流在零处的连续密度值。

</div>
